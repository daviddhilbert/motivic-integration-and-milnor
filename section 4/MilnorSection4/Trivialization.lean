import MilnorSection4.SemialgebraicEuler

/-!
# Section 4.2 · Semialgebraic trivialization and fibre transfer

This module packages the semialgebraic trivialization theorem (in its bijection form over the open
intervals of a finite partition of the base line) as a literature input, together with the fibre
extraction, interval selection, and real-closed-field transfer lemmas needed for Section 4.2.1.

## Contents

1. **Open partition intervals and one-parameter families**:
   * `openPartitionInterval`, `familyFiber`, `familyProd`, `familyRestrict`, together with
     explicit semialgebraic defining formulas and their compatibility with scalar extension.
2. **Literature input**:
   * `SemialgebraicTrivialization` (L. van den Dries, *Tame topology and o-minimal structures*,
     1998, Chapter 9, (1.2), trivialization theorem, in its weaker bijection form).
3. **Fibre extraction and interval selection**:
   * `fiberBijOfTrivialization`: a projection-preserving semialgebraic bijection over an interval
     `J` induces a semialgebraic bijection between the distinguished fibre and any fibre over `J`.
   * `exists_pos_openPartitionInterval`: for strictly increasing points in an ordered field, some
     open interval of the partition contains `(0, a₀)` for some `a₀ > 0`, and likewise after
     strictly monotone scalar extension.
   * `exists_unit_openPartitionInterval_realPuiseux`: for strictly increasing points in
     `RealPuiseux`, some open interval of the partition contains all positive non-infinitesimals
     below some positive real constant `s`.
4. **Transfer across real closed field extensions**:
   * `baseChange_bij_of_formula` and `baseChange_trivialization`: under real closed field
     quantifier elimination, a projection-preserving trivialization over `R` transfers to a
     projection-preserving trivialization over any real closed extension `S`.
   * `ominimalEuler_family_real_eq_realPuiseux`: for any semialgebraic family over `ℝ`, the
     o-minimal Euler characteristic of its fibre over every sufficiently small positive real `a`
     agrees with the o-minimal Euler characteristic of its extended fibre over `t ∈ RealPuiseux`.
-/

set_option autoImplicit false

noncomputable section

open Classical DiamondIntegral.Section5
open MotivicMilnor.Section3
open MotivicMilnor.Section3.Variety.RealAlgebraicSets (tupleProdEquiv)

namespace MotivicMilnor.Section4

/-! ### Part 1: Open partition intervals and one-parameter families -/

section FamilyDefs

variable {R : Type}

/-- The `i`-th open interval in the partition of `R` determined by strictly increasing points
`a : Fin k → R`: `(-∞, a 0)` for `i = 0`, `(a (i - 1), a i)` for `0 < i < k`,
`(a (k - 1), +∞)` for `i = k`, and all of `R` when `k = 0`. -/
def openPartitionInterval [LinearOrder R] {k : ℕ} (a : Fin k → R) (i : Fin (k + 1)) : Set R :=
  {r : R |
    (∀ j : Fin k, j.val < i.val → a j < r) ∧ (∀ j : Fin k, i.val ≤ j.val → r < a j)}

theorem mem_openPartitionInterval [LinearOrder R] {k : ℕ} (a : Fin k → R) (i : Fin (k + 1))
    (r : R) :
    r ∈ openPartitionInterval a i ↔
      (∀ j : Fin k, j.val < i.val → a j < r) ∧ (∀ j : Fin k, i.val ≤ j.val → r < a j) :=
  Iff.rfl

theorem openPartitionInterval_zero [LinearOrder R] (a : Fin 0 → R) :
    openPartitionInterval a 0 = Set.univ := by
  ext r
  simp [openPartitionInterval]

/-- The fibre of a subset `A ⊆ R^(N + 1)` (written in `Fin.cons r x` coordinates) over `b : R`. -/
def familyFiber {N : ℕ} (A : Set (Fin (N + 1) → R)) (b : R) : Set (Fin N → R) :=
  {x | Fin.cons b x ∈ A}

/-- The product `J × B` inside `R^(N + 1)` in `Fin.cons r x` coordinates. -/
def familyProd {N : ℕ} (J : Set R) (B : Set (Fin N → R)) : Set (Fin (N + 1) → R) :=
  {z | z 0 ∈ J ∧ Fin.tail z ∈ B}

/-- The restriction `A ∩ (J × R^N)` of a family `A ⊆ R^(N + 1)` to base points in `J`. -/
def familyRestrict {N : ℕ} (A : Set (Fin (N + 1) → R)) (J : Set R) : Set (Fin (N + 1) → R) :=
  {z | z ∈ A ∧ z 0 ∈ J}

@[simp]
theorem mem_familyFiber {N : ℕ} (A : Set (Fin (N + 1) → R)) (b : R) (x : Fin N → R) :
    x ∈ familyFiber A b ↔ Fin.cons b x ∈ A := Iff.rfl

@[simp]
theorem cons_mem_familyProd {N : ℕ} (J : Set R) (B : Set (Fin N → R))
    (r : R) (x : Fin N → R) :
    Fin.cons r x ∈ familyProd J B ↔ r ∈ J ∧ x ∈ B := by
  simp [familyProd]

@[simp]
theorem cons_mem_familyRestrict {N : ℕ} (A : Set (Fin (N + 1) → R)) (J : Set R)
    (r : R) (x : Fin N → R) :
    Fin.cons r x ∈ familyRestrict A J ↔ Fin.cons r x ∈ A ∧ r ∈ J := by
  simp [familyRestrict]

end FamilyDefs

/-! ### Part 2: Formula combinators for partition intervals and families -/

namespace Trivialization

section Formulas

variable {R : Type} [Field R]

/-- Conjunction of a list of semialgebraic formulas. -/
def conjList {n : ℕ} : List (Semialgebraic.Formula R n) → Semialgebraic.Formula R n
  | [] => .zero 0
  | φ :: φs => .and φ (conjList φs)

/-- Implication between semialgebraic formulas. -/
def impFormula {n : ℕ} (φ ψ : Semialgebraic.Formula R n) : Semialgebraic.Formula R n :=
  .neg (.and φ (.neg ψ))

/-- Pullback of a semialgebraic formula along a coordinate map `Fin m → Fin n`. -/
def preimageFormula {n m : ℕ} (f : Fin m → Fin n) (φ : Semialgebraic.Formula R m) :
    Semialgebraic.Formula R n :=
  φ.subst (fun i => MvPolynomial.X (f i))

/-- Formula asserting equality of two coordinate blocks `x ∘ f = x ∘ g`. -/
def eqCoordsFormula {n m : ℕ} (f g : Fin m → Fin n) : Semialgebraic.Formula R n :=
  conjList ((List.finRange m).map fun i => .zero (MvPolynomial.X (f i) - MvPolynomial.X (g i)))

/-- Formula in `R^1` cutting out `openPartitionInterval a i`. -/
def openPartitionIntervalFormula {k : ℕ} (a : Fin k → R) (i : Fin (k + 1)) :
    Semialgebraic.Formula R 1 :=
  conjList ((List.finRange k).map fun j =>
    if j.val < i.val then
      .pos (MvPolynomial.X 0 - MvPolynomial.C (a j))
    else
      .pos (MvPolynomial.C (a j) - MvPolynomial.X 0))

/-- Formula in `R^N` cutting out the fibre of `φ` over `b : R` in `Fin.cons` coordinates. -/
def familyFiberFormula {N : ℕ} (φ : Semialgebraic.Formula R (N + 1)) (b : R) :
    Semialgebraic.Formula R N :=
  φ.subst (Fin.cons (MvPolynomial.C b) (fun i => MvPolynomial.X i))

/-- Formula in `R^(N + 1)` cutting out `familyProd (openPartitionInterval a i) {x | ψ.holds x}`. -/
def familyProdFormula {N k : ℕ} (a : Fin k → R) (i : Fin (k + 1))
    (ψ : Semialgebraic.Formula R N) : Semialgebraic.Formula R (N + 1) :=
  .and (preimageFormula (fun _ : Fin 1 => (0 : Fin (N + 1))) (openPartitionIntervalFormula a i))
    (preimageFormula Fin.succ ψ)

/-- Formula in `R^(N + 1)` cutting out
`familyRestrict {z | φ.holds z} (openPartitionInterval a i)`. -/
def familyRestrictFormula {N k : ℕ} (φ : Semialgebraic.Formula R (N + 1))
    (a : Fin k → R) (i : Fin (k + 1)) : Semialgebraic.Formula R (N + 1) :=
  .and φ (preimageFormula (fun _ : Fin 1 => (0 : Fin (N + 1))) (openPartitionIntervalFormula a i))

section Holds

variable [LinearOrder R]

theorem holds_conjList {n : ℕ} (l : List (Semialgebraic.Formula R n)) (x : Fin n → R) :
    (conjList l).holds x ↔ ∀ φ ∈ l, φ.holds x := by
  induction l with
  | nil => simp [conjList]
  | cons φ φs ih => simp [conjList, ih]

theorem holds_impFormula {n : ℕ} (φ ψ : Semialgebraic.Formula R n) (x : Fin n → R) :
    (impFormula φ ψ).holds x ↔ (φ.holds x → ψ.holds x) := by
  simp only [impFormula, Semialgebraic.Formula.holds]
  tauto

theorem holds_preimageFormula {n m : ℕ} (f : Fin m → Fin n) (φ : Semialgebraic.Formula R m)
    (x : Fin n → R) :
    (preimageFormula f φ).holds x ↔ φ.holds (x ∘ f) := by
  simp [preimageFormula, Function.comp_def]

theorem holds_eqCoordsFormula {n m : ℕ} (f g : Fin m → Fin n) (x : Fin n → R) :
    (eqCoordsFormula f g).holds x ↔ x ∘ f = x ∘ g := by
  simp only [eqCoordsFormula, holds_conjList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, Semialgebraic.Formula.holds, map_sub,
    MvPolynomial.eval_X, sub_eq_zero, funext_iff, Function.comp_apply]

theorem holds_openPartitionIntervalFormula [IsStrictOrderedRing R] {k : ℕ} (a : Fin k → R)
    (i : Fin (k + 1)) (u : Fin 1 → R) :
    (openPartitionIntervalFormula a i).holds u ↔ u 0 ∈ openPartitionInterval a i := by
  simp only [openPartitionIntervalFormula, holds_conjList, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, mem_openPartitionInterval]
  constructor
  · intro h
    constructor
    · intro j hj
      have h' := h j
      simp only [hj, ↓reduceIte, Semialgebraic.Formula.holds, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, sub_pos] at h'
      exact h'
    · intro j hj
      have h' := h j
      simp only [not_lt.mpr hj, ↓reduceIte, Semialgebraic.Formula.holds, map_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C, sub_pos] at h'
      exact h'
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j.val < i.val
    · simp only [hj, ↓reduceIte, Semialgebraic.Formula.holds, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, sub_pos]
      exact h1 j hj
    · simp only [hj, ↓reduceIte, Semialgebraic.Formula.holds, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, sub_pos]
      exact h2 j (le_of_not_gt hj)

theorem holds_familyFiberFormula {N : ℕ} (φ : Semialgebraic.Formula R (N + 1)) (b : R)
    (x : Fin N → R) :
    (familyFiberFormula φ b).holds x ↔ φ.holds (Fin.cons b x) := by
  rw [familyFiberFormula, Semialgebraic.Formula.holds_subst]
  have heq : (fun j : Fin (N + 1) =>
      MvPolynomial.eval x
        (Fin.cons (α := fun _ => MvPolynomial (Fin N) R) (MvPolynomial.C b)
          (fun i => MvPolynomial.X i) j)) =
      Fin.cons b x := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  rw [heq]

theorem holds_familyProdFormula [IsStrictOrderedRing R] {N k : ℕ} (a : Fin k → R)
    (i : Fin (k + 1)) (ψ : Semialgebraic.Formula R N) (z : Fin (N + 1) → R) :
    (familyProdFormula a i ψ).holds z ↔
      z ∈ familyProd (openPartitionInterval a i) {x | ψ.holds x} := by
  simp only [familyProdFormula, Semialgebraic.Formula.holds, holds_preimageFormula,
    holds_openPartitionIntervalFormula, familyProd, Set.mem_ofPred_eq, Function.comp_apply]
  rfl

theorem holds_familyRestrictFormula [IsStrictOrderedRing R] {N k : ℕ}
    (φ : Semialgebraic.Formula R (N + 1)) (a : Fin k → R) (i : Fin (k + 1))
    (z : Fin (N + 1) → R) :
    (familyRestrictFormula φ a i).holds z ↔
      z ∈ familyRestrict {w | φ.holds w} (openPartitionInterval a i) := by
  simp only [familyRestrictFormula, Semialgebraic.Formula.holds, holds_preimageFormula,
    holds_openPartitionIntervalFormula, familyRestrict, Set.mem_ofPred_eq, Function.comp_apply]

end Holds

section BaseChange

variable {S : Type} [Field S] [Algebra R S]

theorem baseChange_conjList {n : ℕ} (l : List (Semialgebraic.Formula R n)) :
    (conjList l).baseChange S = conjList (l.map (Semialgebraic.Formula.baseChange S)) := by
  induction l with
  | nil => simp [conjList, Semialgebraic.Formula.baseChange]
  | cons φ φs ih => simp [conjList, Semialgebraic.Formula.baseChange, ih]

theorem baseChange_impFormula {n : ℕ} (φ ψ : Semialgebraic.Formula R n) :
    (impFormula φ ψ).baseChange S = impFormula (φ.baseChange S) (ψ.baseChange S) := rfl

theorem baseChange_subst {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) R)
    (φ : Semialgebraic.Formula R m) :
    (φ.subst p).baseChange S =
      (φ.baseChange S).subst (fun i => MvPolynomial.map (algebraMap R S) (p i)) := by
  induction φ with
  | zero q =>
    simp [Semialgebraic.Formula.subst, Semialgebraic.Formula.baseChange, MvPolynomial.map_bind₁]
  | pos q =>
    simp [Semialgebraic.Formula.subst, Semialgebraic.Formula.baseChange, MvPolynomial.map_bind₁]
  | and φ ψ ih₁ ih₂ =>
    simp [Semialgebraic.Formula.subst, Semialgebraic.Formula.baseChange, ih₁, ih₂]
  | neg φ ih =>
    simp [Semialgebraic.Formula.subst, Semialgebraic.Formula.baseChange, ih]

theorem baseChange_preimageFormula {n m : ℕ} (f : Fin m → Fin n)
    (φ : Semialgebraic.Formula R m) :
    (preimageFormula f φ).baseChange S = preimageFormula f (φ.baseChange S) := by
  simp [preimageFormula, baseChange_subst]

theorem baseChange_eqCoordsFormula {n m : ℕ} (f g : Fin m → Fin n) :
    (eqCoordsFormula (R := R) f g).baseChange S = eqCoordsFormula (R := S) f g := by
  simp [eqCoordsFormula, baseChange_conjList, List.map_map, Function.comp_def,
    Semialgebraic.Formula.baseChange]

theorem baseChange_openPartitionIntervalFormula {k : ℕ} (a : Fin k → R) (i : Fin (k + 1)) :
    (openPartitionIntervalFormula a i).baseChange S =
      openPartitionIntervalFormula (algebraMap R S ∘ a) i := by
  simp only [openPartitionIntervalFormula, baseChange_conjList, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  change (if j.val < i.val then
      Semialgebraic.Formula.pos (MvPolynomial.X 0 - MvPolynomial.C (a j))
    else
      Semialgebraic.Formula.pos (MvPolynomial.C (a j) - MvPolynomial.X 0)).baseChange S = _
  split_ifs <;>
    simp [Semialgebraic.Formula.baseChange, Function.comp_apply]

theorem baseChange_familyFiberFormula {N : ℕ} (φ : Semialgebraic.Formula R (N + 1)) (b : R) :
    (familyFiberFormula φ b).baseChange S =
      familyFiberFormula (φ.baseChange S) (algebraMap R S b) := by
  rw [familyFiberFormula, familyFiberFormula, baseChange_subst]
  congr 1
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem baseChange_familyProdFormula {N k : ℕ} (a : Fin k → R) (i : Fin (k + 1))
    (ψ : Semialgebraic.Formula R N) :
    (familyProdFormula a i ψ).baseChange S =
      familyProdFormula (algebraMap R S ∘ a) i (ψ.baseChange S) := by
  simp only [familyProdFormula, Semialgebraic.Formula.baseChange, baseChange_preimageFormula,
    baseChange_openPartitionIntervalFormula]

theorem baseChange_familyRestrictFormula {N k : ℕ} (φ : Semialgebraic.Formula R (N + 1))
    (a : Fin k → R) (i : Fin (k + 1)) :
    (familyRestrictFormula φ a i).baseChange S =
      familyRestrictFormula (φ.baseChange S) (algebraMap R S ∘ a) i := by
  simp only [familyRestrictFormula, Semialgebraic.Formula.baseChange, baseChange_preimageFormula,
    baseChange_openPartitionIntervalFormula]

end BaseChange

end Formulas

end Trivialization

section FamilySemialgebraic

variable {R : Type} [Field R] [LinearOrder R]

theorem isSemialgebraic_familyFiber {N : ℕ} {A : Set (Fin (N + 1) → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (b : R) :
    Semialgebraic.IsSemialgebraic (familyFiber A b) := by
  obtain ⟨φ, rfl⟩ := hA
  exact ⟨Trivialization.familyFiberFormula φ b,
    Set.ext fun x => (Trivialization.holds_familyFiberFormula φ b x).symm⟩

theorem isSemialgebraic_openPartitionInterval [IsStrictOrderedRing R] {k : ℕ} (a : Fin k → R)
    (i : Fin (k + 1)) :
    Semialgebraic.IsSemialgebraic {u : Fin 1 → R | u 0 ∈ openPartitionInterval a i} :=
  ⟨Trivialization.openPartitionIntervalFormula a i,
    Set.ext fun u => (Trivialization.holds_openPartitionIntervalFormula a i u).symm⟩

theorem isSemialgebraic_familyProd [IsStrictOrderedRing R] {N k : ℕ} (a : Fin k → R)
    (i : Fin (k + 1)) {B : Set (Fin N → R)} (hB : Semialgebraic.IsSemialgebraic B) :
    Semialgebraic.IsSemialgebraic (familyProd (openPartitionInterval a i) B) := by
  obtain ⟨ψ, rfl⟩ := hB
  exact ⟨Trivialization.familyProdFormula a i ψ,
    Set.ext fun z => (Trivialization.holds_familyProdFormula a i ψ z).symm⟩

theorem isSemialgebraic_familyRestrict [IsStrictOrderedRing R] {N k : ℕ}
    {A : Set (Fin (N + 1) → R)} (hA : Semialgebraic.IsSemialgebraic A)
    (a : Fin k → R) (i : Fin (k + 1)) :
    Semialgebraic.IsSemialgebraic (familyRestrict A (openPartitionInterval a i)) := by
  obtain ⟨φ, rfl⟩ := hA
  exact ⟨Trivialization.familyRestrictFormula φ a i,
    Set.ext fun z => (Trivialization.holds_familyRestrictFormula φ a i z).symm⟩

end FamilySemialgebraic

/-! ### Part 3: Literature input `SemialgebraicTrivialization` -/

/-- Semialgebraic trivialization over a one-dimensional base, in the weaker bijection form, after
L. van den Dries, *Tame topology and o-minimal structures* (1998), Chapter 9, (1.2) (trivialization
theorem): for every real closed field `R` and every semialgebraic subset `A ⊆ R × R^N` (written
in `Fin.cons r x` coordinates on `Fin (N + 1) → R`), there are finitely many strictly increasing
points `a₀ < … < a_{k - 1}` of `R` such that over each open interval `J` of the resulting
partition of `R` (including the unbounded intervals, and `J = R` when `k = 0`) and each `b ∈ J`,
there is a semialgebraic bijection `J × A_b → A ∩ (J × R^N)` commuting with projection onto
`J`. -/
structure SemialgebraicTrivialization : Prop where
  /-- Every semialgebraic family `A ⊆ R^(N + 1)` over a real closed field `R` is semialgebraically
  bijectively trivial over each open interval of a finite partition of `R`, with bijections
  commuting with the first-coordinate projection. -/
  trivialize (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      {N : ℕ} (A : Set (Fin (N + 1) → R)) (hA : Semialgebraic.IsSemialgebraic A) :
      ∃ (k : ℕ) (a : Fin k → R),
        StrictMono a ∧
        ∀ (i : Fin (k + 1)) (b : R), b ∈ openPartitionInterval a i →
          ∃ e : SemialgebraicBij
              (familyProd (openPartitionInterval a i) (familyFiber A b))
              (familyRestrict A (openPartitionInterval a i)),
            ∀ z, (e.equiv z).val 0 = z.val 0

/-! ### Part 4: Fibre extraction and interval selection -/

section FiberExtraction

variable {R : Type} [Field R] [LinearOrder R]

/-- Restricting a projection-preserving semialgebraic bijection `J × B ≃ A ∩ (J × R^N)` to the
fibre over a point `c ∈ J` gives a semialgebraic bijection `B ≃ A_c`, with no projection theorem
needed for the graph. -/
def fiberBijOfTrivialization {N : ℕ} {J : Set R} {B : Set (Fin N → R)}
    {A : Set (Fin (N + 1) → R)}
    (e : SemialgebraicBij (familyProd J B) (familyRestrict A J))
    (hproj : ∀ z, (e.equiv z).val 0 = z.val 0)
    {c : R} (hc : c ∈ J) :
    SemialgebraicBij B (familyFiber A c) := by
  have hproj_symm : ∀ w : familyRestrict A J, (e.equiv.symm w).val 0 = w.val 0 := by
    intro w
    have h := hproj (e.equiv.symm w)
    rw [e.equiv.apply_symm_apply] at h
    exact h.symm
  let eqv : B ≃ familyFiber A c :=
    { toFun := fun x =>
        let hx' : Fin.cons c x.val ∈ familyProd J B :=
          (cons_mem_familyProd J B c x.val).mpr ⟨hc, x.property⟩
        let w : familyRestrict A J := e.equiv ⟨Fin.cons c x.val, hx'⟩
        ⟨Fin.tail w.val, by
          rw [mem_familyFiber]
          have h0 : w.val 0 = c := by simpa using hproj ⟨Fin.cons c x.val, hx'⟩
          have hcons : Fin.cons c (Fin.tail w.val) = w.val := by
            rw [← h0]
            exact Fin.cons_self_tail w.val
          rw [hcons]
          exact w.property.1⟩
      invFun := fun y =>
        let hy' : Fin.cons c y.val ∈ familyRestrict A J :=
          (cons_mem_familyRestrict A J c y.val).mpr ⟨y.property, hc⟩
        ⟨Fin.tail (e.equiv.symm ⟨Fin.cons c y.val, hy'⟩).val,
          (e.equiv.symm ⟨Fin.cons c y.val, hy'⟩).property.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        let hx' : Fin.cons c x.val ∈ familyProd J B :=
          (cons_mem_familyProd J B c x.val).mpr ⟨hc, x.property⟩
        let w : familyRestrict A J := e.equiv ⟨Fin.cons c x.val, hx'⟩
        have h0 : w.val 0 = c := by simpa using hproj ⟨Fin.cons c x.val, hx'⟩
        have hcons : Fin.cons c (Fin.tail w.val) = w.val := by
          rw [← h0]
          exact Fin.cons_self_tail w.val
        have hsub : (⟨Fin.cons c (Fin.tail w.val),
            (cons_mem_familyRestrict A J c (Fin.tail w.val)).mpr
              ⟨by rw [hcons]; exact w.property.1, hc⟩⟩ :
            familyRestrict A J) = w := Subtype.ext hcons
        change Fin.tail (e.equiv.symm _).val = x.val
        rw [hsub]
        have hback : e.equiv.symm w = ⟨Fin.cons c x.val, hx'⟩ := e.equiv.symm_apply_apply _
        rw [hback]
        simp
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only
        let hy' : Fin.cons c y.val ∈ familyRestrict A J :=
          (cons_mem_familyRestrict A J c y.val).mpr ⟨y.property, hc⟩
        let z : familyProd J B := e.equiv.symm ⟨Fin.cons c y.val, hy'⟩
        have h0 : z.val 0 = c := by simpa using hproj_symm ⟨Fin.cons c y.val, hy'⟩
        have hcons : Fin.cons c (Fin.tail z.val) = z.val := by
          rw [← h0]
          exact Fin.cons_self_tail z.val
        have hsub : (⟨Fin.cons c (Fin.tail z.val),
            (cons_mem_familyProd J B c (Fin.tail z.val)).mpr ⟨hc, z.property.2⟩⟩ :
            familyProd J B) = z := Subtype.ext hcons
        change Fin.tail (e.equiv _).val = y.val
        rw [hsub]
        have hfwd : e.equiv z = ⟨Fin.cons c y.val, hy'⟩ := e.equiv.apply_symm_apply _
        rw [hfwd]
        simp }
  refine ⟨eqv, ?_⟩
  let poly : Fin ((N + 1) + (N + 1)) → MvPolynomial (Fin (N + N)) R :=
    Fin.addCases
      (Fin.cons (MvPolynomial.C c) (fun i => MvPolynomial.X (Fin.castAdd N i)))
      (Fin.cons (MvPolynomial.C c) (fun i => MvPolynomial.X (Fin.natAdd N i)))
  have hpoly (x y : Fin N → R) :
      (fun k => MvPolynomial.eval (Fin.append x y) (poly k)) =
        Fin.append (Fin.cons c x) (Fin.cons c y) := by
    funext k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · dsimp only [poly]
      rw [Fin.addCases_left, Fin.append_left]
      refine Fin.cases ?_ (fun i => ?_) a
      · simp
      · simp only [Fin.cons_succ, MvPolynomial.eval_X]
        exact Fin.append_left x y i
    · dsimp only [poly]
      rw [Fin.addCases_right, Fin.append_right]
      refine Fin.cases ?_ (fun i => ?_) b
      · simp
      · simp only [Fin.cons_succ, MvPolynomial.eval_X]
        exact Fin.append_right x y i
  have hgraph : semialgebraicGraph eqv =
      (fun w : Fin (N + N) → R => fun k => MvPolynomial.eval w (poly k)) ⁻¹'
        semialgebraicGraph e.equiv := by
    ext w
    obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv N N R).surjective w
    change Fin.append x y ∈ semialgebraicGraph eqv ↔
      (fun k => MvPolynomial.eval (Fin.append x y) (poly k)) ∈ semialgebraicGraph e.equiv
    rw [hpoly, append_mem_semialgebraicGraph, append_mem_semialgebraicGraph]
    constructor
    · rintro ⟨hx, hy⟩
      have hx' : Fin.cons c x ∈ familyProd J B := (cons_mem_familyProd J B c x).mpr ⟨hc, hx⟩
      refine ⟨hx', ?_⟩
      let w0 := (e.equiv ⟨Fin.cons c x, hx'⟩).val
      have h0 : w0 0 = c := by simpa using hproj ⟨Fin.cons c x, hx'⟩
      have htail : Fin.tail w0 = y := hy
      have hcons : Fin.cons c (Fin.tail w0) = w0 := by
        rw [← h0]
        exact Fin.cons_self_tail w0
      rw [← htail, hcons]
    · rintro ⟨hx', hy'⟩
      have hx : x ∈ B := ((cons_mem_familyProd J B c x).mp hx').2
      refine ⟨hx, ?_⟩
      change Fin.tail (e.equiv ⟨Fin.cons c x, hx'⟩).val = y
      rw [hy']
      simp
  rw [hgraph]
  exact e.semialgebraic_graph.preimage_polynomial poly

/-- Set-level equivalence version of `fiberBijOfTrivialization`. -/
theorem fiberEquivOfTrivialization {N : ℕ} {J : Set R} {B : Set (Fin N → R)}
    {A : Set (Fin (N + 1) → R)}
    (e : SemialgebraicBij (familyProd J B) (familyRestrict A J))
    (hproj : ∀ z, (e.equiv z).val 0 = z.val 0)
    {c : R} (hc : c ∈ J) :
    SemialgebraicEquiv B (familyFiber A c) :=
  ⟨fiberBijOfTrivialization e hproj hc⟩

end FiberExtraction

section IntervalSelection

/-- Any field homomorphism from a real closed field to an ordered field is strictly monotone. -/
theorem algebraMap_strictMono_of_isRealClosed {R S : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field S] [LinearOrder S] [IsStrictOrderedRing S]
    [Algebra R S] :
    StrictMono (algebraMap R S) := by
  intro x y hxy
  have hpos : (0 : R) < y - x := sub_pos.mpr hxy
  obtain ⟨u, hu⟩ := (IsRealClosed.nonneg_iff_isSquare (x := y - x)).mp hpos.le
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu
    exact hpos.ne' hu
  have hmap : algebraMap R S y - algebraMap R S x =
      algebraMap R S u * algebraMap R S u := by
    rw [← map_sub, hu, map_mul]
  have hmap_ne : algebraMap R S u ≠ 0 :=
    (map_ne_zero (algebraMap R S)).mpr hu0
  exact sub_pos.mp (hmap ▸ mul_self_pos.mpr hmap_ne)

/-- Given strictly increasing points `a : Fin k → R` in an ordered field `R`, there exist an index
`i : Fin (k + 1)` and a positive `a₀ : R` such that `(0, a₀) ⊆ openPartitionInterval a i`, and
likewise `(0, algebraMap R S a₀) ⊆ openPartitionInterval (algebraMap R S ∘ a) i` for every
strictly monotone scalar extension `R → S`. -/
theorem exists_pos_openPartitionInterval {R : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : ℕ} (a : Fin k → R) (ha : StrictMono a) :
    ∃ (i : Fin (k + 1)) (a₀ : R), 0 < a₀ ∧
      Set.Ioo 0 a₀ ⊆ openPartitionInterval a i ∧
      ∀ (S : Type) [Field S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra R S],
        StrictMono (algebraMap R S) →
        Set.Ioo (0 : S) (algebraMap R S a₀) ⊆
          openPartitionInterval (algebraMap R S ∘ a) i := by
  let P : Finset (Fin k) := Finset.univ.filter fun j => 0 < a j
  by_cases hP : P.Nonempty
  · let j₀ : Fin k := P.min' hP
    have hj₀_mem : j₀ ∈ P := Finset.min'_mem P hP
    have hj₀_pos : 0 < a j₀ := (Finset.mem_filter.mp hj₀_mem).2
    have hlt_le : ∀ j : Fin k, j.val < j₀.val → a j ≤ 0 := by
      intro j hj
      by_contra hpos
      rw [not_le] at hpos
      have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
      exact (not_le_of_gt hj) (Finset.min'_le P j hjP)
    refine ⟨j₀.castSucc, a j₀, hj₀_pos, ?_, ?_⟩
    · intro x ⟨hx0, hxlt⟩
      refine ⟨fun j hj => (hlt_le j hj).trans_lt hx0, fun j hj => ?_⟩
      exact hxlt.trans_le (ha.monotone hj)
    · intro S _ _ _ _ hmono y ⟨hy0, hylt⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have hle : algebraMap R S (a j) ≤ 0 := by
          rw [← map_zero (algebraMap R S)]
          exact hmono.monotone (hlt_le j hj)
        exact hle.trans_lt hy0
      · exact hylt.trans_le (hmono.monotone (ha.monotone hj))
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    have hall : ∀ j : Fin k, a j ≤ 0 := by
      intro j
      by_contra hpos
      rw [not_le] at hpos
      have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
      rw [hP] at hjP
      exact Finset.notMem_empty j hjP
    refine ⟨Fin.last k, 1, zero_lt_one, ?_, ?_⟩
    · intro x ⟨hx0, _⟩
      exact ⟨fun j _ => (hall j).trans_lt hx0, fun j hj => absurd hj (not_le_of_gt j.isLt)⟩
    · intro S _ _ _ _ hmono y ⟨hy0, _⟩
      refine ⟨fun j _ => ?_, fun j hj => absurd hj (not_le_of_gt j.isLt)⟩
      have hle : algebraMap R S (a j) ≤ 0 := by
        rw [← map_zero (algebraMap R S)]
        exact hmono.monotone (hall j)
      exact hle.trans_lt hy0

/-- Every positive non-infinitesimal element of `RealPuiseux` strictly exceeds some positive real
constant. -/
theorem exists_pos_real_lt_of_not_mem_nonunits {d : RealPuiseux} (hd_pos : 0 < d)
    (hd_notM : d ∉ realPuiseuxValuationRing.nonunits) :
    ∃ s : ℝ, 0 < s ∧ realToRealPuiseux s < d := by
  have hnot_all : ¬ ∀ k : ℕ, |d| < ((k + 1 : ℕ) : RealPuiseux)⁻¹ := fun h =>
    hd_notM (OrderedPuiseux.mem_nonunits_of_abs_lt_inv_nat h)
  push Not at hnot_all
  obtain ⟨k, hk⟩ := hnot_all
  rw [abs_of_pos hd_pos] at hk
  refine ⟨((k + 2 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  have hcast :
      ((k + 1 : ℕ) : RealPuiseux)⁻¹ = realToRealPuiseux (((k + 1 : ℕ) : ℝ)⁻¹) := by
    rw [map_inv₀, map_natCast]
  have hlt_real : (((k + 2 : ℕ) : ℝ)⁻¹) < (((k + 1 : ℕ) : ℝ)⁻¹) := by
    have h1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have h2 : ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (k + 1)
    exact (inv_lt_inv₀ (by positivity) h1).mpr h2
  exact (realToRealPuiseux_strictMono hlt_real).trans_le (hcast ▸ hk)

/-- Order-convexity of `realPuiseuxValuationRing.nonunits` on positive elements: if `0 ≤ x ≤ y`
and `y ∈ 𝓜`, then `x ∈ 𝓜`. -/
theorem mem_nonunits_of_nonneg_of_le {x y : RealPuiseux} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ∈ realPuiseuxValuationRing.nonunits) :
    x ∈ realPuiseuxValuationRing.nonunits := by
  refine OrderedPuiseux.mem_nonunits_of_abs_lt_inv_nat fun k => ?_
  rw [abs_of_nonneg hx]
  have hcast :
      ((k + 1 : ℕ) : RealPuiseux)⁻¹ = realToRealPuiseux (((k + 1 : ℕ) : ℝ)⁻¹) := by
    rw [map_inv₀, map_natCast]
  rw [hcast]
  have hy_lt := OrderedPuiseux.abs_lt_real_of_mem_nonunits hy (c := ((k + 1 : ℕ) : ℝ)⁻¹)
    (by positivity)
  rw [abs_of_nonneg (hx.trans hxy)] at hy_lt
  exact hxy.trans_lt hy_lt

/-- Given strictly increasing points `a : Fin k → RealPuiseux`, there exist an open interval
`openPartitionInterval a i` of the partition and a positive real `s : ℝ` such that every positive
non-infinitesimal `r < realToRealPuiseux s` lies in `openPartitionInterval a i`. -/
theorem exists_unit_openPartitionInterval_realPuiseux {k : ℕ} (a : Fin k → RealPuiseux)
    (ha : StrictMono a) :
    ∃ (i : Fin (k + 1)) (s : ℝ), 0 < s ∧
      ∀ r : RealPuiseux, 0 < r → r ∉ realPuiseuxValuationRing.nonunits →
        r < realToRealPuiseux s → r ∈ openPartitionInterval a i := by
  let U : Finset (Fin k) :=
    Finset.univ.filter fun j => 0 < a j ∧ a j ∉ realPuiseuxValuationRing.nonunits
  have hbelow : ∀ (x r : RealPuiseux),
      (x ≤ 0 ∨ x ∈ realPuiseuxValuationRing.nonunits) →
      0 < r → r ∉ realPuiseuxValuationRing.nonunits → x < r := by
    intro x r hx hr_pos hr_notM
    rcases hx with hx0 | hxM
    · exact hx0.trans_lt hr_pos
    · by_contra hle
      rw [not_lt] at hle
      exact hr_notM (mem_nonunits_of_nonneg_of_le hr_pos.le hle hxM)
  by_cases hU : U.Nonempty
  · let j₀ : Fin k := U.min' hU
    have hj₀_spec : 0 < a j₀ ∧ a j₀ ∉ realPuiseuxValuationRing.nonunits :=
      (Finset.mem_filter.mp (Finset.min'_mem U hU)).2
    obtain ⟨s, hs_pos, hs_lt⟩ :=
      exists_pos_real_lt_of_not_mem_nonunits hj₀_spec.1 hj₀_spec.2
    refine ⟨j₀.castSucc, s, hs_pos, fun r hr_pos hr_notM hr_lt => ⟨?_, ?_⟩⟩
    · intro j hj
      have hj_notU : j ∉ U := fun hjU => (not_le_of_gt hj) (Finset.min'_le U j hjU)
      have hj_le : a j ≤ 0 ∨ a j ∈ realPuiseuxValuationRing.nonunits := by
        by_contra h
        push Not at h
        exact hj_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.1, h.2⟩)
      exact hbelow (a j) r hj_le hr_pos hr_notM
    · intro j hj
      exact (hr_lt.trans hs_lt).trans_le (ha.monotone hj)
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    refine ⟨Fin.last k, 1, zero_lt_one, fun r hr_pos hr_notM _ => ⟨?_, ?_⟩⟩
    · intro j _
      have hj_le : a j ≤ 0 ∨ a j ∈ realPuiseuxValuationRing.nonunits := by
        by_contra h
        push Not at h
        have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.1, h.2⟩
        rw [hU] at hjU
        exact Finset.notMem_empty j hjU
      exact hbelow (a j) r hj_le hr_pos hr_notM
    · intro j hj
      exact absurd hj (not_le_of_gt j.isLt)

end IntervalSelection

/-! ### Part 5: First-order transfer of trivializations across real closed field extensions -/

section Transfer

variable {R S : Type} [Field R] [Field S] [LinearOrder R] [LinearOrder S]
  [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S] [Algebra R S]

@[simp]
private theorem append_comp_castAdd {K : Type} {n m : ℕ} (x : Fin n → K) (y : Fin m → K) :
    Fin.append x y ∘ Fin.castAdd m = x :=
  funext (Fin.append_left x y)

@[simp]
private theorem append_comp_natAdd {K : Type} {n m : ℕ} (x : Fin n → K) (y : Fin m → K) :
    Fin.append x y ∘ Fin.natAdd n = y :=
  funext (Fin.append_right x y)

/-- Formula-preserving transfer of a semialgebraic bijection across a real closed field extension:
if `φA`, `φB`, `φG` define the domain, codomain, and graph of `e` over `R`, then
`φG.baseChange S` is the graph of a semialgebraic bijection between the base-changed domain and
codomain over `S`. -/
theorem baseChange_bij_of_formula (hQE : RealClosedQuantifierElimination)
    {n m : ℕ} (φA : Semialgebraic.Formula R n) (φB : Semialgebraic.Formula R m)
    (φG : Semialgebraic.Formula R (n + m))
    (e : SemialgebraicBij {x : Fin n → R | φA.holds x} {y : Fin m → R | φB.holds y})
    (hφG : semialgebraicGraph e.equiv = {w | φG.holds w}) :
    ∃ eS : SemialgebraicBij
        {x : Fin n → S | (φA.baseChange S).holds x}
        {y : Fin m → S | (φB.baseChange S).holds y},
      semialgebraicGraph eS.equiv = {w | (φG.baseChange S).holds w} := by
  let A_S : Set (Fin n → S) := {x | (φA.baseChange S).holds x}
  let B_S : Set (Fin m → S) := {y | (φB.baseChange S).holds y}
  have hmemG (x : Fin n → R) (y : Fin m → R) :
      φG.holds (Fin.append x y) ↔ ∃ hx : φA.holds x, (e.equiv ⟨x, hx⟩).val = y := by
    have h1 : Fin.append x y ∈ semialgebraicGraph e.equiv ↔ φG.holds (Fin.append x y) := by
      rw [hφG]; rfl
    exact h1.symm.trans (append_mem_semialgebraicGraph e.equiv x y)
  have hdom : ∀ x : Fin n → S, ∀ y : Fin m → S,
      (φG.baseChange S).holds (Fin.append x y) →
      (φA.baseChange S).holds x ∧ (φB.baseChange S).holds y := by
    let ψ := Trivialization.impFormula φG
      (.and (Trivialization.preimageFormula (Fin.castAdd m) φA)
        (Trivialization.preimageFormula (Fin.natAdd n) φB))
    have hR : ∀ z : Fin (n + m) → R, ψ.holds z := by
      intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv n m R).surjective z
      change ψ.holds (Fin.append x y)
      rw [Trivialization.holds_impFormula]
      intro hz
      obtain ⟨hx, hy⟩ := (hmemG x y).mp hz
      have hB' : φB.holds y := hy ▸ (e.equiv ⟨x, hx⟩).property
      simp only [Semialgebraic.Formula.holds, Trivialization.holds_preimageFormula,
        append_comp_castAdd, append_comp_natAdd]
      exact ⟨hx, hB'⟩
    have hS := (SemialgebraicEuler.forall_baseChange_iff (S := S) hQE ψ).mpr hR
    intro x y hxy
    have hz := hS (Fin.append x y)
    simp only [ψ, Trivialization.baseChange_impFormula, Semialgebraic.Formula.baseChange,
      Trivialization.baseChange_preimageFormula, Trivialization.holds_impFormula,
      Semialgebraic.Formula.holds, Trivialization.holds_preimageFormula,
      append_comp_castAdd, append_comp_natAdd] at hz
    exact hz hxy
  have htot : ∀ x : Fin n → S, (φA.baseChange S).holds x →
      ∃ y : Fin m → S, (φG.baseChange S).holds (Fin.append x y) := by
    refine (SemialgebraicEuler.forall_imp_exists_baseChange_iff (S := S) hQE φA φG).mpr ?_
    intro x hx
    exact ⟨(e.equiv ⟨x, hx⟩).val, (hmemG x _).mpr ⟨hx, rfl⟩⟩
  have hfunc : ∀ x : Fin n → S, ∀ y₁ y₂ : Fin m → S,
      (φG.baseChange S).holds (Fin.append x y₁) →
      (φG.baseChange S).holds (Fin.append x y₂) → y₁ = y₂ := by
    let p₁ : Fin (n + m) → Fin ((n + m) + m) := Fin.castAdd m
    let p₂ : Fin (n + m) → Fin ((n + m) + m) :=
      Fin.addCases (fun i => Fin.castAdd m (Fin.castAdd m i)) (Fin.natAdd (n + m))
    let q₁ : Fin m → Fin ((n + m) + m) := fun j => Fin.castAdd m (Fin.natAdd n j)
    let q₂ : Fin m → Fin ((n + m) + m) := Fin.natAdd (n + m)
    let ψ := Trivialization.impFormula
      (.and (Trivialization.preimageFormula p₁ φG) (Trivialization.preimageFormula p₂ φG))
      (Trivialization.eqCoordsFormula q₁ q₂)
    have hp₁ (K : Type) (x : Fin n → K) (y₁ y₂ : Fin m → K) :
        Fin.append (Fin.append x y₁) y₂ ∘ p₁ = Fin.append x y₁ :=
      append_comp_castAdd _ _
    have hp₂ (K : Type) (x : Fin n → K) (y₁ y₂ : Fin m → K) :
        Fin.append (Fin.append x y₁) y₂ ∘ p₂ = Fin.append x y₂ := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · dsimp only [Function.comp_apply, p₂]
        rw [Fin.addCases_left, Fin.append_left, Fin.append_left, Fin.append_left]
      · dsimp only [Function.comp_apply, p₂]
        rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
    have hq₁ (K : Type) (x : Fin n → K) (y₁ y₂ : Fin m → K) :
        Fin.append (Fin.append x y₁) y₂ ∘ q₁ = y₁ := by
      funext j
      dsimp only [Function.comp_apply, q₁]
      rw [Fin.append_left, Fin.append_right]
    have hq₂ (K : Type) (x : Fin n → K) (y₁ y₂ : Fin m → K) :
        Fin.append (Fin.append x y₁) y₂ ∘ q₂ = y₂ :=
      append_comp_natAdd _ _
    have hR : ∀ w : Fin ((n + m) + m) → R, ψ.holds w := by
      intro w
      obtain ⟨⟨xy₁, y₂⟩, rfl⟩ := (tupleProdEquiv (n + m) m R).surjective w
      obtain ⟨⟨x, y₁⟩, rfl⟩ := (tupleProdEquiv n m R).surjective xy₁
      change ψ.holds (Fin.append (Fin.append x y₁) y₂)
      simp only [ψ, Trivialization.holds_impFormula, Semialgebraic.Formula.holds,
        Trivialization.holds_preimageFormula, Trivialization.holds_eqCoordsFormula,
        hp₁, hp₂, hq₁, hq₂]
      rintro ⟨h1, h2⟩
      obtain ⟨_, rfl⟩ := (hmemG x y₁).mp h1
      obtain ⟨_, hy₂⟩ := (hmemG x y₂).mp h2
      exact hy₂
    have hS := (SemialgebraicEuler.forall_baseChange_iff (S := S) hQE ψ).mpr hR
    intro x y₁ y₂ h1 h2
    have hw := hS (Fin.append (Fin.append x y₁) y₂)
    simp only [ψ, Trivialization.baseChange_impFormula, Semialgebraic.Formula.baseChange,
      Trivialization.baseChange_preimageFormula, Trivialization.baseChange_eqCoordsFormula,
      Trivialization.holds_impFormula, Semialgebraic.Formula.holds,
      Trivialization.holds_preimageFormula, Trivialization.holds_eqCoordsFormula,
      hp₁, hp₂, hq₁, hq₂] at hw
    exact hw ⟨h1, h2⟩
  have hinj : ∀ x₁ x₂ : Fin n → S, ∀ y : Fin m → S,
      (φG.baseChange S).holds (Fin.append x₁ y) →
      (φG.baseChange S).holds (Fin.append x₂ y) → x₁ = x₂ := by
    let p₁ : Fin (n + m) → Fin ((n + n) + m) :=
      Fin.addCases (fun i => Fin.castAdd m (Fin.castAdd n i)) (Fin.natAdd (n + n))
    let p₂ : Fin (n + m) → Fin ((n + n) + m) :=
      Fin.addCases (fun i => Fin.castAdd m (Fin.natAdd n i)) (Fin.natAdd (n + n))
    let q₁ : Fin n → Fin ((n + n) + m) := fun i => Fin.castAdd m (Fin.castAdd n i)
    let q₂ : Fin n → Fin ((n + n) + m) := fun i => Fin.castAdd m (Fin.natAdd n i)
    let ψ := Trivialization.impFormula
      (.and (Trivialization.preimageFormula p₁ φG) (Trivialization.preimageFormula p₂ φG))
      (Trivialization.eqCoordsFormula q₁ q₂)
    have hp₁ (K : Type) (x₁ x₂ : Fin n → K) (y : Fin m → K) :
        Fin.append (Fin.append x₁ x₂) y ∘ p₁ = Fin.append x₁ y := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · dsimp only [Function.comp_apply, p₁]
        rw [Fin.addCases_left, Fin.append_left, Fin.append_left, Fin.append_left]
      · dsimp only [Function.comp_apply, p₁]
        rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
    have hp₂ (K : Type) (x₁ x₂ : Fin n → K) (y : Fin m → K) :
        Fin.append (Fin.append x₁ x₂) y ∘ p₂ = Fin.append x₂ y := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · dsimp only [Function.comp_apply, p₂]
        rw [Fin.addCases_left, Fin.append_left, Fin.append_right, Fin.append_left]
      · dsimp only [Function.comp_apply, p₂]
        rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
    have hq₁ (K : Type) (x₁ x₂ : Fin n → K) (y : Fin m → K) :
        Fin.append (Fin.append x₁ x₂) y ∘ q₁ = x₁ := by
      funext i
      dsimp only [Function.comp_apply, q₁]
      rw [Fin.append_left, Fin.append_left]
    have hq₂ (K : Type) (x₁ x₂ : Fin n → K) (y : Fin m → K) :
        Fin.append (Fin.append x₁ x₂) y ∘ q₂ = x₂ := by
      funext i
      dsimp only [Function.comp_apply, q₂]
      rw [Fin.append_left, Fin.append_right]
    have hR : ∀ w : Fin ((n + n) + m) → R, ψ.holds w := by
      intro w
      obtain ⟨⟨xx, y⟩, rfl⟩ := (tupleProdEquiv (n + n) m R).surjective w
      obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (tupleProdEquiv n n R).surjective xx
      change ψ.holds (Fin.append (Fin.append x₁ x₂) y)
      simp only [ψ, Trivialization.holds_impFormula, Semialgebraic.Formula.holds,
        Trivialization.holds_preimageFormula, Trivialization.holds_eqCoordsFormula,
        hp₁, hp₂, hq₁, hq₂]
      rintro ⟨h1, h2⟩
      obtain ⟨_, hy₁⟩ := (hmemG x₁ y).mp h1
      obtain ⟨_, hy₂⟩ := (hmemG x₂ y).mp h2
      exact congrArg Subtype.val (e.equiv.injective (Subtype.ext (hy₁.trans hy₂.symm)))
    have hS := (SemialgebraicEuler.forall_baseChange_iff (S := S) hQE ψ).mpr hR
    intro x₁ x₂ y h1 h2
    have hw := hS (Fin.append (Fin.append x₁ x₂) y)
    simp only [ψ, Trivialization.baseChange_impFormula, Semialgebraic.Formula.baseChange,
      Trivialization.baseChange_preimageFormula, Trivialization.baseChange_eqCoordsFormula,
      Trivialization.holds_impFormula, Semialgebraic.Formula.holds,
      Trivialization.holds_preimageFormula, Trivialization.holds_eqCoordsFormula,
      hp₁, hp₂, hq₁, hq₂] at hw
    exact hw ⟨h1, h2⟩
  have hsurj : ∀ y : Fin m → S, (φB.baseChange S).holds y →
      ∃ x : Fin n → S, (φG.baseChange S).holds (Fin.append x y) := by
    let swap : Fin (n + m) → Fin (m + n) := Fin.addCases (Fin.natAdd m) (Fin.castAdd n)
    have hswap (K : Type) (y : Fin m → K) (x : Fin n → K) :
        Fin.append y x ∘ swap = Fin.append x y := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · dsimp only [Function.comp_apply, swap]
        rw [Fin.addCases_left, Fin.append_right, Fin.append_left]
      · dsimp only [Function.comp_apply, swap]
        rw [Fin.addCases_right, Fin.append_left, Fin.append_right]
    have hR : ∀ y : Fin m → R, φB.holds y →
        ∃ x : Fin n → R, (Trivialization.preimageFormula swap φG).holds (Fin.append y x) := by
      intro y hy
      refine ⟨(e.equiv.symm ⟨y, hy⟩).val, ?_⟩
      rw [Trivialization.holds_preimageFormula, hswap]
      exact (hmemG _ y).mpr ⟨(e.equiv.symm ⟨y, hy⟩).property,
        congrArg Subtype.val (e.equiv.apply_symm_apply ⟨y, hy⟩)⟩
    have hS := (SemialgebraicEuler.forall_imp_exists_baseChange_iff (S := S) hQE φB
      (Trivialization.preimageFormula swap φG)).mpr hR
    intro y hy
    obtain ⟨x, hx⟩ := hS y hy
    rw [Trivialization.baseChange_preimageFormula,
      Trivialization.holds_preimageFormula, hswap] at hx
    exact ⟨x, hx⟩
  let toFun (x : A_S) : B_S :=
    ⟨(htot x.val x.property).choose, (hdom x.val _ (htot x.val x.property).choose_spec).2⟩
  let invFun (y : B_S) : A_S :=
    ⟨(hsurj y.val y.property).choose, (hdom _ y.val (hsurj y.val y.property).choose_spec).1⟩
  have hto_mem (x : A_S) : (φG.baseChange S).holds (Fin.append x.val (toFun x).val) :=
    (htot x.val x.property).choose_spec
  have hinv_mem (y : B_S) : (φG.baseChange S).holds (Fin.append (invFun y).val y.val) :=
    (hsurj y.val y.property).choose_spec
  let equivS : A_S ≃ B_S :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => Subtype.ext (hinj _ _ _ (hinv_mem (toFun x)) (hto_mem x))
      right_inv := fun y => Subtype.ext (hfunc _ _ _ (hto_mem (invFun y)) (hinv_mem y)) }
  have hgraphS : semialgebraicGraph equivS = {w | (φG.baseChange S).holds w} := by
    ext w
    obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv n m S).surjective w
    change Fin.append x y ∈ semialgebraicGraph equivS ↔
      (φG.baseChange S).holds (Fin.append x y)
    rw [append_mem_semialgebraicGraph]
    constructor
    · rintro ⟨hx, rfl⟩
      exact hto_mem ⟨x, hx⟩
    · intro hxy
      have hx : x ∈ A_S := (hdom x y hxy).1
      exact ⟨hx, hfunc x _ y (hto_mem ⟨x, hx⟩) hxy⟩
  exact ⟨⟨equivS, ⟨φG.baseChange S, hgraphS⟩⟩, hgraphS⟩

private def castSemialgebraicBij {K : Type} [Field K] [LinearOrder K] {n m : ℕ}
    {A A' : Set (Fin n → K)} {B B' : Set (Fin m → K)}
    (hA : A = A') (hB : B = B') (e : SemialgebraicBij A B) : SemialgebraicBij A' B' :=
  let eqv : A' ≃ B' :=
    { toFun := fun x => ⟨(e.equiv ⟨x.val, hA.symm ▸ x.property⟩).val,
        hB ▸ (e.equiv ⟨x.val, hA.symm ▸ x.property⟩).property⟩
      invFun := fun y => ⟨(e.equiv.symm ⟨y.val, hB.symm ▸ y.property⟩).val,
        hA ▸ (e.equiv.symm ⟨y.val, hB.symm ▸ y.property⟩).property⟩
      left_inv := fun x => Subtype.ext (by
        dsimp only
        have h : (⟨(e.equiv ⟨x.val, hA.symm ▸ x.property⟩).val, _⟩ : B) =
            e.equiv ⟨x.val, hA.symm ▸ x.property⟩ := rfl
        rw [h, e.equiv.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        dsimp only
        have h : (⟨(e.equiv.symm ⟨y.val, hB.symm ▸ y.property⟩).val, _⟩ : A) =
            e.equiv.symm ⟨y.val, hB.symm ▸ y.property⟩ := rfl
        rw [h, e.equiv.apply_symm_apply]) }
  { equiv := eqv
    semialgebraic_graph := by
      have heq : semialgebraicGraph eqv = semialgebraicGraph e.equiv := by
        ext w
        obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv n m K).surjective w
        change Fin.append x y ∈ semialgebraicGraph eqv ↔
          Fin.append x y ∈ semialgebraicGraph e.equiv
        rw [append_mem_semialgebraicGraph, append_mem_semialgebraicGraph]
        subst hA
        subst hB
        rfl
      rw [heq]
      exact e.semialgebraic_graph }

private theorem castSemialgebraicBij_apply_val {K : Type} [Field K] [LinearOrder K] {n m : ℕ}
    {A A' : Set (Fin n → K)} {B B' : Set (Fin m → K)}
    (hA : A = A') (hB : B = B') (e : SemialgebraicBij A B) (x : A') :
    ((castSemialgebraicBij hA hB e).equiv x).val =
      (e.equiv ⟨x.val, hA.symm ▸ x.property⟩).val :=
  rfl

/-- First-order transfer of a projection-preserving semialgebraic trivialization across a real
closed field extension `R → S`. -/
theorem baseChange_trivialization (hQE : RealClosedQuantifierElimination)
    {N k : ℕ} (φ : Semialgebraic.Formula R (N + 1)) (a : Fin k → R) (i : Fin (k + 1)) (b : R)
    (e : SemialgebraicBij
      (familyProd (openPartitionInterval a i) (familyFiber {z | φ.holds z} b))
      (familyRestrict {z | φ.holds z} (openPartitionInterval a i)))
    (hproj : ∀ z, (e.equiv z).val 0 = z.val 0) :
    ∃ eS : SemialgebraicBij
        (familyProd (openPartitionInterval (algebraMap R S ∘ a) i)
          (familyFiber {z | (φ.baseChange S).holds z} (algebraMap R S b)))
        (familyRestrict {z | (φ.baseChange S).holds z}
          (openPartitionInterval (algebraMap R S ∘ a) i)),
      ∀ z, (eS.equiv z).val 0 = z.val 0 := by
  let φDom : Semialgebraic.Formula R (N + 1) :=
    Trivialization.familyProdFormula a i (Trivialization.familyFiberFormula φ b)
  let φCod : Semialgebraic.Formula R (N + 1) :=
    Trivialization.familyRestrictFormula φ a i
  have hDomR : familyProd (openPartitionInterval a i) (familyFiber {z | φ.holds z} b) =
      {z : Fin (N + 1) → R | φDom.holds z} := by
    ext z
    simp only [φDom, Set.mem_ofPred_eq, Trivialization.holds_familyProdFormula, familyProd,
      Trivialization.holds_familyFiberFormula, familyFiber]
  have hCodR : familyRestrict {z | φ.holds z} (openPartitionInterval a i) =
      {z : Fin (N + 1) → R | φCod.holds z} := by
    ext z
    simp only [φCod, Set.mem_ofPred_eq, Trivialization.holds_familyRestrictFormula]
  have hDomS : {z : Fin (N + 1) → S | (φDom.baseChange S).holds z} =
      familyProd (openPartitionInterval (algebraMap R S ∘ a) i)
        (familyFiber {z | (φ.baseChange S).holds z} (algebraMap R S b)) := by
    ext z
    simp only [φDom, Set.mem_ofPred_eq, Trivialization.baseChange_familyProdFormula,
      Trivialization.baseChange_familyFiberFormula, Trivialization.holds_familyProdFormula,
      familyProd, Trivialization.holds_familyFiberFormula, familyFiber]
  have hCodS : {z : Fin (N + 1) → S | (φCod.baseChange S).holds z} =
      familyRestrict {z | (φ.baseChange S).holds z}
        (openPartitionInterval (algebraMap R S ∘ a) i) := by
    ext z
    simp only [φCod, Set.mem_ofPred_eq, Trivialization.baseChange_familyRestrictFormula,
      Trivialization.holds_familyRestrictFormula]
  let e' : SemialgebraicBij {z : Fin (N + 1) → R | φDom.holds z}
      {z : Fin (N + 1) → R | φCod.holds z} :=
    castSemialgebraicBij hDomR hCodR e
  obtain ⟨φG, hφG⟩ := e'.semialgebraic_graph
  obtain ⟨eS', hgraphS'⟩ := baseChange_bij_of_formula (S := S) hQE φDom φCod φG e' hφG
  let ψProj : Semialgebraic.Formula R ((N + 1) + (N + 1)) :=
    Trivialization.impFormula φG
      (.zero (MvPolynomial.X (Fin.castAdd (N + 1) 0) - MvPolynomial.X (Fin.natAdd (N + 1) 0)))
  have hProjR : ∀ w : Fin ((N + 1) + (N + 1)) → R, ψProj.holds w := by
    intro w
    obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv (N + 1) (N + 1) R).surjective w
    change ψProj.holds (Fin.append x y)
    rw [Trivialization.holds_impFormula]
    intro hxy
    have hmem : Fin.append x y ∈ semialgebraicGraph e'.equiv := by rw [hφG]; exact hxy
    obtain ⟨hx, rfl⟩ := (append_mem_semialgebraicGraph e'.equiv x y).mp hmem
    have hproj' : (e'.equiv ⟨x, hx⟩).val 0 = x 0 := by
      rw [castSemialgebraicBij_apply_val hDomR hCodR e ⟨x, hx⟩]
      exact hproj ⟨x, hDomR.symm ▸ hx⟩
    simp only [Semialgebraic.Formula.holds, map_sub, MvPolynomial.eval_X, Fin.append_left,
      Fin.append_right, sub_eq_zero]
    exact hproj'.symm
  have hProjS := (SemialgebraicEuler.forall_baseChange_iff (S := S) hQE ψProj).mpr hProjR
  have hprojS' : ∀ z, (eS'.equiv z).val 0 = z.val 0 := by
    intro z
    have hmem : Fin.append z.val (eS'.equiv z).val ∈ semialgebraicGraph eS'.equiv :=
      (append_mem_semialgebraicGraph eS'.equiv z.val (eS'.equiv z).val).mpr ⟨z.property, rfl⟩
    rw [hgraphS'] at hmem
    have hw := hProjS (Fin.append z.val (eS'.equiv z).val)
    simp only [ψProj, Trivialization.baseChange_impFormula, Semialgebraic.Formula.baseChange,
      Trivialization.holds_impFormula, Semialgebraic.Formula.holds, map_sub, MvPolynomial.map_X,
      MvPolynomial.eval_X, Fin.append_left, Fin.append_right, sub_eq_zero] at hw
    exact (hw hmem).symm
  refine ⟨castSemialgebraicBij hDomS hCodS eS', fun z => ?_⟩
  rw [castSemialgebraicBij_apply_val hDomS hCodS eS' z]
  exact hprojS' ⟨z.val, hDomS.symm ▸ z.property⟩

end Transfer

/-! ### Part 6: Constancy of o-minimal Euler characteristic across small positive fibres -/

/-- For any semialgebraic family `φ` over `ℝ` in `Fin.cons a x` coordinates, there exists
`a₀ > 0` such that for every real `a ∈ (0, a₀)`, the o-minimal Euler characteristic of the
fibre over `a` in `ℝ` equals the o-minimal Euler characteristic of the base-changed fibre over
the uniformizer `t = puiseuxRoot 1` in `RealPuiseux`. -/
theorem ominimalEuler_family_real_eq_realPuiseux
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    {N : ℕ} (φ : Semialgebraic.Formula ℝ (N + 1)) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ominimalEuler hcell heuler ℝ
        (KDef.clsSet (familyFiber {z : Fin (N + 1) → ℝ | φ.holds z} a)
          (isSemialgebraic_familyFiber ⟨φ, rfl⟩ a)) =
      ominimalEuler hcell heuler RealPuiseux
        (KDef.clsSet
          (familyFiber {z : Fin (N + 1) → RealPuiseux | (φ.baseChange RealPuiseux).holds z}
            (puiseuxRoot (k := ℝ) 1))
          (isSemialgebraic_familyFiber ⟨φ.baseChange RealPuiseux, rfl⟩
            (puiseuxRoot (k := ℝ) 1))) := by
  let A_R : Set (Fin (N + 1) → ℝ) := {z | φ.holds z}
  let A_puR : Set (Fin (N + 1) → RealPuiseux) := {z | (φ.baseChange RealPuiseux).holds z}
  have hA_R : Semialgebraic.IsSemialgebraic A_R := ⟨φ, rfl⟩
  have hA_puR : Semialgebraic.IsSemialgebraic A_puR := ⟨φ.baseChange RealPuiseux, rfl⟩
  obtain ⟨k, p, hp, htriv_p⟩ := htriv.trivialize ℝ A_R hA_R
  obtain ⟨i, a₀, ha₀_pos, hIoo_R, hIoo_S⟩ := exists_pos_openPartitionInterval p hp
  let a₁ : ℝ := a₀ / 2
  have ha₁_mem : a₁ ∈ openPartitionInterval p i :=
    hIoo_R ⟨by positivity, half_lt_self ha₀_pos⟩
  obtain ⟨e, hproj⟩ := htriv_p i a₁ ha₁_mem
  obtain ⟨eS, hprojS⟩ :=
    baseChange_trivialization (S := RealPuiseux) hQE φ p i a₁ e hproj
  have ht_pos : (0 : RealPuiseux) < puiseuxRoot (k := ℝ) 1 := puiseuxRoot_real_pos 1
  have ht_lt : puiseuxRoot (k := ℝ) 1 < algebraMap ℝ RealPuiseux a₀ := by
    rw [algebraMap_real_realPuiseux_eq]
    have ht_nonu : puiseuxRoot (k := ℝ) 1 ∈ realPuiseuxValuationRing.nonunits := by
      rw [mem_realPuiseuxValuationRing_nonunits_iff, puiseuxRoot_coe,
        HahnSeries.orderTop_single one_ne_zero]
      exact WithTop.coe_lt_coe.mpr (by norm_num)
    have habs := OrderedPuiseux.abs_lt_real_of_mem_nonunits ht_nonu ha₀_pos
    rwa [abs_of_pos ht_pos] at habs
  have ht_mem : puiseuxRoot (k := ℝ) 1 ∈
      openPartitionInterval (algebraMap ℝ RealPuiseux ∘ p) i :=
    hIoo_S RealPuiseux algebraMap_strictMono_of_isRealClosed ⟨ht_pos, ht_lt⟩
  have hfib_t : SemialgebraicEquiv
      (familyFiber A_puR (algebraMap ℝ RealPuiseux a₁))
      (familyFiber A_puR (puiseuxRoot (k := ℝ) 1)) :=
    fiberEquivOfTrivialization eS hprojS ht_mem
  have hEuler_base :
      ominimalEuler hcell heuler RealPuiseux
          (KDef.clsSet (familyFiber A_puR (algebraMap ℝ RealPuiseux a₁))
            (isSemialgebraic_familyFiber hA_puR (algebraMap ℝ RealPuiseux a₁))) =
        ominimalEuler hcell heuler ℝ
          (KDef.clsSet (familyFiber A_R a₁) (isSemialgebraic_familyFiber hA_R a₁)) := by
    have hR_eq : familyFiber A_R a₁ =
        (formulaObject (Trivialization.familyFiberFormula φ a₁)).domain :=
      Set.ext fun x => (Trivialization.holds_familyFiberFormula φ a₁ x).symm
    have hpuR_eq : familyFiber A_puR (algebraMap ℝ RealPuiseux a₁) =
        (formulaObject
          ((Trivialization.familyFiberFormula φ a₁).baseChange RealPuiseux)).domain := by
      ext x
      rw [Trivialization.baseChange_familyFiberFormula]
      exact (Trivialization.holds_familyFiberFormula (φ.baseChange RealPuiseux)
        (algebraMap ℝ RealPuiseux a₁) x).symm
    have hclsR : KDef.clsSet (familyFiber A_R a₁) (isSemialgebraic_familyFiber hA_R a₁) =
        KDef.cls (formulaObject (Trivialization.familyFiberFormula φ a₁)) :=
      KDef.cls_eq_of_domain_eq _ (formulaObject _).semialgebraic hR_eq
    have hclsPuR :
        KDef.clsSet (familyFiber A_puR (algebraMap ℝ RealPuiseux a₁))
          (isSemialgebraic_familyFiber hA_puR (algebraMap ℝ RealPuiseux a₁)) =
        KDef.cls (formulaObject
          ((Trivialization.familyFiberFormula φ a₁).baseChange RealPuiseux)) :=
      KDef.cls_eq_of_domain_eq _ (formulaObject _).semialgebraic hpuR_eq
    rw [hclsR, hclsPuR]
    exact ominimalEuler_realToRealPuiseux_formula hQE hcell heuler
      (Trivialization.familyFiberFormula φ a₁)
  refine ⟨a₀, ha₀_pos, fun a ha_pos ha_lt => ?_⟩
  have ha_mem : a ∈ openPartitionInterval p i := hIoo_R ⟨ha_pos, ha_lt⟩
  have hfib_a : SemialgebraicEquiv (familyFiber A_R a₁) (familyFiber A_R a) :=
    fiberEquivOfTrivialization e hproj ha_mem
  have h1 : KDef.clsSet (familyFiber A_R a) (isSemialgebraic_familyFiber hA_R a) =
      KDef.clsSet (familyFiber A_R a₁) (isSemialgebraic_familyFiber hA_R a₁) :=
    KDef.clsSet_bij _ _ hfib_a.symm
  have h2 : KDef.clsSet (familyFiber A_puR (puiseuxRoot (k := ℝ) 1))
        (isSemialgebraic_familyFiber hA_puR (puiseuxRoot (k := ℝ) 1)) =
      KDef.clsSet (familyFiber A_puR (algebraMap ℝ RealPuiseux a₁))
        (isSemialgebraic_familyFiber hA_puR (algebraMap ℝ RealPuiseux a₁)) :=
    KDef.clsSet_bij _ _ hfib_t.symm
  rw [h1, h2, hEuler_base]

end MotivicMilnor.Section4
