import MilnorSection3.Variety.RealPointQuotient

/-!
# Section 3 · Real algebraically constructible sets, regular maps, and `RealConstructible.K k`

Foundation for the independent Bochnak–Coste–Roy ([BCR]) side of the Grothendieck ring `K RVar`
of real algebraic varieties in Section 3.2 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

## Relation to the category `RVar` of real algebraic varieties in [BCR]

In [BCR, §3.2], an affine real algebraic set is the zero locus in `ℝ^n` of a collection of
polynomials in `ℝ[X₁, ..., Xₙ]`, equipped with its sheaf of regular functions (functions that are
Zariski-locally quotients `p / q` of polynomials with nonvanishing denominator `q`). By
[BCR, Theorem 3.4.4], every quasi-projective real algebraic variety is biregularly isomorphic to an
affine real algebraic set; moreover, over `ℝ`, any finite system of polynomial equations
`g₁ = ⋯ = gᵣ = 0` is equivalent to the single equation `∑ gᵢ² = 0`, so every Zariski-open subset
`V \ W` of an affine real algebraic set `V ⊆ ℝ^n` is biregularly isomorphic to the affine real
algebraic set `{(x, t) ∈ V × ℝ | t · ∑ gᵢ(x)² = 1} ⊆ ℝ^{n+1}`.

Consequently, at the level of the Grothendieck ring `K RVar` (where every real algebraic variety
decomposes into finitely many disjoint Zariski-locally closed subsets of affine charts, and
conversely every algebraically constructible subset of `ℝ^n` decomposes into finitely many disjoint
Zariski-locally closed sets `Vᵢ \ Wᵢ`), the ring `K RVar` is presented by algebraically
constructible subsets of `ℝ^n` with piecewise biregular isomorphisms, Cartesian products, and
constructible cuts. Keeping algebraic constructibility distinct
from semialgebraic definability preserves both the virtual Poincaré polynomial and the compactly
supported Euler characteristic.

## Contents

All constructions are field-polymorphic over an arbitrary field `k : Type` (used primarily at
`k = ℝ`):

* **Syntax and algebraically constructible sets** (`RealConstructible.AlgFormula`,
  `AlgFormula.holdsIn`, `AlgFormula.holds`, `IsAlgConstructible`): Boolean combinations of
  polynomial zero sets in `k^n`, evaluable in any commutative `k`-algebra, together with closure
  under Boolean operations, finite intersections/unions, Cartesian products, polynomial preimages,
  and the canonical finite disjoint decomposition into locally closed basic cells
  `V(A) ∩ D(g)` (`exists_basicCell_partition`).
* **Regular maps and biregular isomorphisms** (`RealConstructible.RegularAt`, `Regular`,
  `RegularMap`, `BiregularIso`, `ConstructiblePartition`, `PiecewiseBiregularIso`): Zariski-local
  rational maps in the sense of [BCR, §3.2], closed under polynomial maps, restriction, products,
  and composition (via explicit denominator clearing), admitting finite principal-open regular
  charts (via Hilbert's Basis Theorem on `MvPolynomial (Fin n) k`), pulling back algebraically
  constructible sets to algebraically constructible sets (`IsAlgConstructible.preimage_regular`),
  and yielding equivalence-relation structures on both `BiregularIso` and `PiecewiseBiregularIso`.
* **Positive presentation and Grothendieck ring** (`RealConstructible.Object`, `presentation`,
  `KPlus`, `K`, `clsPlus`, `cls`, `Invariant`, `Invariant.ofBiregular`, `liftPlus`, `lift`,
  `universalEquivPlus`, `universalEquiv`, `homPlus_ext`, `hom_ext`, `clsPlus_partition`,
  `cls_partition`, `subring_closure_cls_eq_top`): built via
  `SpecialTransformations.Section4.PositiveGrothendieck.Presentation`, matching the existing
  variety rings.

## Namespace conventions

* Auxiliary technical lemmas on tuple products, denominator clearing, and Noetherian principal-open
  subcovers live in `MotivicMilnor.Section3.Variety.RealAlgebraicSets`.
* Algebraically constructible sets, regular maps, biregular and piecewise biregular isomorphisms,
  and the Grothendieck ring `RealConstructible.K k` live in
  `MotivicMilnor.Section3.RealConstructible`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical SpecialTransformations.Section4

namespace MotivicMilnor.Section3

/-! ### Auxiliary lemmas: tuple products, denominator clearing, and Noetherian subcovers -/

namespace Variety.RealAlgebraicSets

/-- Canonical equivalence `(k^n) × (k^m) ≃ k^(n + m)` given by `Fin.append`. -/
def tupleProdEquiv (n m : ℕ) (α : Type*) : ((Fin n → α) × (Fin m → α)) ≃ (Fin (n + m) → α) where
  toFun xy := Fin.append xy.1 xy.2
  invFun z := (fun i => z (Fin.castAdd m i), fun j => z (Fin.natAdd n j))
  left_inv xy := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left xy.1 xy.2 i
    · exact Fin.append_right xy.1 xy.2 i
  right_inv z := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      exact Fin.append_left (fun i => z (Fin.castAdd m i)) (fun j => z (Fin.natAdd n j)) a
    · intro b
      exact Fin.append_right (fun i => z (Fin.castAdd m i)) (fun j => z (Fin.natAdd n j)) b

@[simp]
theorem tupleProdEquiv_apply_castAdd {n m : ℕ} {α : Type*} (x : Fin n → α) (y : Fin m → α)
    (i : Fin n) :
    tupleProdEquiv n m α (x, y) (Fin.castAdd m i) = x i :=
  Fin.append_left x y i

@[simp]
theorem tupleProdEquiv_apply_natAdd {n m : ℕ} {α : Type*} (x : Fin n → α) (y : Fin m → α)
    (j : Fin m) :
    tupleProdEquiv n m α (x, y) (Fin.natAdd n j) = y j :=
  Fin.append_right x y j

@[simp]
theorem tupleProdEquiv_symm_fst {n m : ℕ} {α : Type*} (z : Fin (n + m) → α) (i : Fin n) :
    ((tupleProdEquiv n m α).symm z).1 i = z (Fin.castAdd m i) := rfl

@[simp]
theorem tupleProdEquiv_symm_snd {n m : ℕ} {α : Type*} (z : Fin (n + m) → α) (j : Fin m) :
    ((tupleProdEquiv n m α).symm z).2 j = z (Fin.natAdd n j) := rfl

section DenomClearing

variable {k : Type} [Field k] {n m : ℕ}

/-- Common denominator `∏ j, q j` for a tuple of denominator polynomials. -/
def commonDenom (q : Fin m → MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  ∏ j : Fin m, q j

/-- Scaled numerator `p j * ∏_{i ≠ j} q i` so that `scaledNum p q j / commonDenom q = p j / q j`. -/
def scaledNum (p q : Fin m → MvPolynomial (Fin n) k) (j : Fin m) : MvPolynomial (Fin n) k :=
  p j * ∏ i ∈ Finset.univ.erase j, q i

theorem eval_commonDenom (q : Fin m → MvPolynomial (Fin n) k) (y : Fin n → k) :
    MvPolynomial.eval y (commonDenom q) = ∏ j : Fin m, MvPolynomial.eval y (q j) := by
  unfold commonDenom
  exact map_prod (MvPolynomial.eval y) q Finset.univ

theorem eval_commonDenom_ne_zero (q : Fin m → MvPolynomial (Fin n) k) (y : Fin n → k)
    (hq : ∀ j, MvPolynomial.eval y (q j) ≠ 0) :
    MvPolynomial.eval y (commonDenom q) ≠ 0 := by
  rw [eval_commonDenom]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hq j)

theorem eval_scaledNum_div_commonDenom (p q : Fin m → MvPolynomial (Fin n) k) (y : Fin n → k)
    (hq : ∀ j, MvPolynomial.eval y (q j) ≠ 0) (j : Fin m) :
    MvPolynomial.eval y (scaledNum p q j) / MvPolynomial.eval y (commonDenom q) =
      MvPolynomial.eval y (p j) / MvPolynomial.eval y (q j) := by
  unfold scaledNum commonDenom
  rw [map_mul, map_prod, map_prod]
  have hsplit :
      (∏ i : Fin m, MvPolynomial.eval y (q i)) =
        MvPolynomial.eval y (q j) * ∏ i ∈ Finset.univ.erase j, MvPolynomial.eval y (q i) :=
    (Finset.mul_prod_erase Finset.univ (fun i => MvPolynomial.eval y (q i)) (Finset.mem_univ j)).symm
  have hprod_ne : (∏ i ∈ Finset.univ.erase j, MvPolynomial.eval y (q i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hq i)
  rw [hsplit, mul_div_mul_right _ _ hprod_ne]

/-- Denominator-cleared substitution of `P j / Q` into a polynomial `h` of total degree `≤ N`:
`clearDenom P Q N h` evaluates at `y` to `(eval (P(y) / Q(y)) h) * Q(y)^N`. -/
def clearDenom (P : Fin m → MvPolynomial (Fin n) k) (Q : MvPolynomial (Fin n) k) (N : ℕ)
    (h : MvPolynomial (Fin m) k) : MvPolynomial (Fin n) k :=
  ∑ s ∈ h.support,
    MvPolynomial.C (h.coeff s) * (∏ j : Fin m, P j ^ s j) * Q ^ (N - ∑ j : Fin m, s j)

theorem eval_clearDenom (P : Fin m → MvPolynomial (Fin n) k) (Q : MvPolynomial (Fin n) k)
    (N : ℕ) (h : MvPolynomial (Fin m) k) (hN : h.totalDegree ≤ N)
    (y : Fin n → k) (hQ : MvPolynomial.eval y Q ≠ 0) :
    MvPolynomial.eval y (clearDenom P Q N h) =
      MvPolynomial.eval (fun j => MvPolynomial.eval y (P j) / MvPolynomial.eval y Q) h *
        (MvPolynomial.eval y Q) ^ N := by
  let z : Fin m → k := fun j => MvPolynomial.eval y (P j) / MvPolynomial.eval y Q
  have hPz : ∀ j : Fin m, MvPolynomial.eval y (P j) = z j * MvPolynomial.eval y Q := fun j =>
    (div_mul_cancel₀ (MvPolynomial.eval y (P j)) hQ).symm
  have heval_h : MvPolynomial.eval z h =
      ∑ s ∈ h.support, h.coeff s * ∏ j : Fin m, z j ^ s j := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [MvPolynomial.eval_monomial]
    congr 1
    exact Finsupp.prod_fintype s (fun j e => z j ^ e) (fun _ => pow_zero _)
  rw [clearDenom, map_sum, heval_h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have hs_le : (∑ j : Fin m, s j) ≤ N := by
    have hdeg : s.sum (fun _ e => e) ≤ h.totalDegree := MvPolynomial.le_totalDegree hs
    have hsum : s.sum (fun _ e => e) = ∑ j : Fin m, s j :=
      Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)
    omega
  rw [map_mul, map_mul, MvPolynomial.eval_C, map_prod, map_pow]
  have hprod :
      (∏ j : Fin m, MvPolynomial.eval y (P j ^ s j)) =
        (∏ j : Fin m, z j ^ s j) * (MvPolynomial.eval y Q) ^ (∑ j : Fin m, s j) := by
    have h1 : ∀ j : Fin m, MvPolynomial.eval y (P j ^ s j) =
        z j ^ s j * (MvPolynomial.eval y Q) ^ s j := fun j => by
      rw [map_pow, hPz j, mul_pow]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, mul_assoc (h.coeff s), mul_assoc (∏ j : Fin m, z j ^ s j),
    ← pow_add, Nat.add_sub_of_le hs_le, ← mul_assoc]

end DenomClearing

/-- Hilbert's Basis Theorem finite subcover for principal opens on any subset `D ⊆ k^n`:
if every point `x ∈ D` has a polynomial `d x` nonvanishing at `x`, then finitely many `d x`
already cover all of `D`. -/
theorem finite_principal_subcover {k : Type} [Field k] {n : ℕ} {D : Set (Fin n → k)}
    (d : D → MvPolynomial (Fin n) k) (hd : ∀ x : D, MvPolynomial.eval x.val (d x) ≠ 0) :
    ∃ S : Finset D, ∀ y : D, ∃ x ∈ S, MvPolynomial.eval y.val (d x) ≠ 0 := by
  let J : Ideal (MvPolynomial (Fin n) k) := Ideal.span (Set.range d)
  obtain ⟨G, hG⟩ := J.fg_of_isNoetherianRing
  have hGmem : ∀ g : G, ∃ F : Finset D, g.val ∈ Ideal.span (d '' (F : Set D)) := by
    intro g
    have hgJ : g.val ∈ J := by
      rw [← hG]
      exact Ideal.subset_span g.property
    obtain ⟨f, hf⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := MvPolynomial (Fin n) k)
      (M := MvPolynomial (Fin n) k)).mp hgJ
    refine ⟨f.support, ?_⟩
    rw [← hf, Finsupp.sum]
    refine Ideal.sum_mem _ fun x hx => ?_
    exact Ideal.mul_mem_left _ (f x) (Ideal.subset_span ⟨x, hx, rfl⟩)
  choose F hF using hGmem
  let S : Finset D := G.attach.biUnion F
  have hJle : J ≤ Ideal.span (d '' (S : Set D)) := by
    rw [← hG, Ideal.span_le]
    intro g hg
    have hsub : d '' (F ⟨g, hg⟩ : Set D) ⊆ d '' (S : Set D) := by
      apply Set.image_mono
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, hx⟩)
    exact Ideal.span_mono hsub (hF ⟨g, hg⟩)
  refine ⟨S, fun y => ?_⟩
  by_contra hno
  push Not at hno
  have hle : Ideal.span (d '' (S : Set D)) ≤ RingHom.ker (MvPolynomial.eval y.val) := by
    rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hno x (Finset.mem_coe.mp hx)
  have hdy : d y ∈ RingHom.ker (MvPolynomial.eval y.val) :=
    hle (hJle (Ideal.subset_span ⟨y, rfl⟩))
  exact hd y hdy

end Variety.RealAlgebraicSets

/-! ### Algebraically constructible sets, regular maps, and `RealConstructible.K k` -/

namespace RealConstructible

open Variety.RealAlgebraicSets

/-! #### Syntax and Boolean algebra of algebraically constructible subsets of `k^n` -/

/-- Syntax of Boolean combinations of polynomial equations in `n` variables over a field `k`.

Formulas are evaluable in any commutative `k`-algebra via
`AlgFormula.holdsIn` and in `k^n` via `AlgFormula.holds`. -/
inductive AlgFormula (k : Type) [Field k] (n : ℕ) : Type
  /-- The polynomial zero-locus atom `p(x) = 0`. -/
  | zero (p : MvPolynomial (Fin n) k)
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and (φ ψ : AlgFormula k n)
  /-- Logical negation `¬ φ`. -/
  | neg (φ : AlgFormula k n)

namespace AlgFormula

section Eval

variable {k : Type} [Field k] {n : ℕ}

/-- Evaluate an `AlgFormula k n` at a tuple `x : Fin n → K` in any commutative `k`-algebra `K`. -/
def holdsIn {K : Type*} [CommRing K] [Algebra k K] : AlgFormula k n → (Fin n → K) → Prop
  | .zero p, x => MvPolynomial.aeval x p = 0
  | .and φ ψ, x => φ.holdsIn x ∧ ψ.holdsIn x
  | .neg φ, x => ¬ φ.holdsIn x

@[simp]
theorem holdsIn_zero {K : Type*} [CommRing K] [Algebra k K]
    (p : MvPolynomial (Fin n) k) (x : Fin n → K) :
    (zero p).holdsIn x ↔ MvPolynomial.aeval x p = 0 := Iff.rfl

@[simp]
theorem holdsIn_and {K : Type*} [CommRing K] [Algebra k K]
    (φ ψ : AlgFormula k n) (x : Fin n → K) :
    (and φ ψ).holdsIn x ↔ φ.holdsIn x ∧ ψ.holdsIn x := Iff.rfl

@[simp]
theorem holdsIn_neg {K : Type*} [CommRing K] [Algebra k K]
    (φ : AlgFormula k n) (x : Fin n → K) :
    (neg φ).holdsIn x ↔ ¬ φ.holdsIn x := Iff.rfl

/-- Evaluate an `AlgFormula k n` at a `k`-tuple `x : Fin n → k`. -/
def holds (φ : AlgFormula k n) (x : Fin n → k) : Prop :=
  φ.holdsIn x

@[simp]
theorem holds_zero (p : MvPolynomial (Fin n) k) (x : Fin n → k) :
    (zero p).holds x ↔ MvPolynomial.eval x p = 0 := by
  change MvPolynomial.aeval x p = 0 ↔ MvPolynomial.eval x p = 0
  have heq : MvPolynomial.aeval x p = MvPolynomial.eval x p := by
    rw [MvPolynomial.aeval_def]
    rfl
  rw [heq]

@[simp]
theorem holds_and (φ ψ : AlgFormula k n) (x : Fin n → k) :
    (and φ ψ).holds x ↔ φ.holds x ∧ ψ.holds x := Iff.rfl

@[simp]
theorem holds_neg (φ : AlgFormula k n) (x : Fin n → k) :
    (neg φ).holds x ↔ ¬ φ.holds x := Iff.rfl

/-- Constant true formula `0 = 0`. -/
def top : AlgFormula k n := .zero 0

/-- Constant false formula `1 = 0`. -/
def bot : AlgFormula k n := .zero 1

/-- Disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
def or (φ ψ : AlgFormula k n) : AlgFormula k n :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Difference `φ ∧ ¬ ψ`. -/
def sdiff (φ ψ : AlgFormula k n) : AlgFormula k n :=
  .and φ (.neg ψ)

/-- Non-vanishing atom `p(x) ≠ 0`. -/
def nonzero (p : MvPolynomial (Fin n) k) : AlgFormula k n :=
  .neg (.zero p)

/-- Conjunction of a list of formulas. -/
def conjList : List (AlgFormula k n) → AlgFormula k n
  | [] => top
  | φ :: l => .and φ (conjList l)

/-- Disjunction of a list of formulas. -/
def disjList : List (AlgFormula k n) → AlgFormula k n
  | [] => bot
  | φ :: l => or φ (disjList l)

/-- Pull back a formula along a polynomial map `f : Fin m → MvPolynomial (Fin n) k`. -/
def subst {m : ℕ} (f : Fin m → MvPolynomial (Fin n) k) : AlgFormula k m → AlgFormula k n
  | .zero p => .zero (MvPolynomial.bind₁ f p)
  | .and φ ψ => .and (subst f φ) (subst f ψ)
  | .neg φ => .neg (subst f φ)

/-- Pull back a formula along an index map `f : Fin m → Fin n`. -/
def rename {m : ℕ} (f : Fin m → Fin n) : AlgFormula k m → AlgFormula k n
  | .zero p => .zero (MvPolynomial.rename f p)
  | .and φ ψ => .and (rename f φ) (rename f ψ)
  | .neg φ => .neg (rename f φ)

/-- Product of two formulas in `n` and `m` variables, evaluated in `n + m` variables. -/
def prod {m : ℕ} (φ : AlgFormula k n) (ψ : AlgFormula k m) : AlgFormula k (n + m) :=
  .and (rename (Fin.castAdd m) φ) (rename (Fin.natAdd n) ψ)

@[simp]
theorem holds_top (x : Fin n → k) : (top : AlgFormula k n).holds x := by
  simp [top]

@[simp]
theorem holds_bot (x : Fin n → k) : ¬ (bot : AlgFormula k n).holds x := by
  simp [bot]

@[simp]
theorem holds_or (φ ψ : AlgFormula k n) (x : Fin n → k) :
    (or φ ψ).holds x ↔ φ.holds x ∨ ψ.holds x := by
  simp only [or, holds_neg, holds_and]
  tauto

@[simp]
theorem holds_sdiff (φ ψ : AlgFormula k n) (x : Fin n → k) :
    (sdiff φ ψ).holds x ↔ φ.holds x ∧ ¬ ψ.holds x := Iff.rfl

@[simp]
theorem holds_nonzero (p : MvPolynomial (Fin n) k) (x : Fin n → k) :
    (nonzero p).holds x ↔ MvPolynomial.eval x p ≠ 0 := by
  simp [nonzero]

@[simp]
theorem holds_conjList (l : List (AlgFormula k n)) (x : Fin n → k) :
    (conjList l).holds x ↔ ∀ φ ∈ l, φ.holds x := by
  induction l with
  | nil => simp [conjList]
  | cons φ l ih => simp [conjList, ih]

@[simp]
theorem holds_disjList (l : List (AlgFormula k n)) (x : Fin n → k) :
    (disjList l).holds x ↔ ∃ φ ∈ l, φ.holds x := by
  induction l with
  | nil => simp [disjList]
  | cons φ l ih => simp [disjList, ih]

@[simp]
theorem holds_subst {m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    (φ : AlgFormula k m) (x : Fin n → k) :
    (subst f φ).holds x ↔ φ.holds (fun j => MvPolynomial.eval x (f j)) := by
  induction φ with
  | zero p =>
    simp only [subst, holds_zero]
    have hbind : MvPolynomial.eval x (MvPolynomial.bind₁ f p) =
        MvPolynomial.eval (fun j => MvPolynomial.eval x (f j)) p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p j ihp => simp [map_mul, ihp]
    rw [hbind]
  | and φ ψ ihφ ihψ =>
    simp only [subst, holds_and, ihφ, ihψ]
  | neg φ ih =>
    simp only [subst, holds_neg, ih]

@[simp]
theorem holds_rename {m : ℕ} (f : Fin m → Fin n) (φ : AlgFormula k m) (x : Fin n → k) :
    (rename f φ).holds x ↔ φ.holds (x ∘ f) := by
  induction φ with
  | zero p =>
    simp only [rename, holds_zero, MvPolynomial.eval_rename]
  | and φ ψ ihφ ihψ =>
    simp only [rename, holds_and, ihφ, ihψ]
  | neg φ ih =>
    simp only [rename, holds_neg, ih]

@[simp]
theorem holds_prod {m : ℕ} (φ : AlgFormula k n) (ψ : AlgFormula k m) (z : Fin (n + m) → k) :
    (prod φ ψ).holds z ↔
      φ.holds (fun i => z (Fin.castAdd m i)) ∧ ψ.holds (fun j => z (Fin.natAdd n j)) := by
  simp only [prod, holds_and, holds_rename]
  rfl

/-- The finite set of polynomials appearing in the atomic equations of `φ`. -/
def atoms : AlgFormula k n → Finset (MvPolynomial (Fin n) k)
  | .zero p => {p}
  | .and φ ψ => φ.atoms ∪ ψ.atoms
  | .neg φ => φ.atoms

/-- Boolean truth value of `φ` on an atom where exactly the polynomials in `A` vanish. -/
def evalTruth (A : Finset (MvPolynomial (Fin n) k)) : AlgFormula k n → Bool
  | .zero p => decide (p ∈ A)
  | .and φ ψ => φ.evalTruth A && ψ.evalTruth A
  | .neg φ => !(φ.evalTruth A)

/-- On any point `x` whose vanishing set inside `S ⊇ φ.atoms` is `A`, `φ.holds x` is determined
purely by `φ.evalTruth A`. -/
theorem holds_iff_evalTruth {S A : Finset (MvPolynomial (Fin n) k)}
    (φ : AlgFormula k n) (hφ : φ.atoms ⊆ S) (x : Fin n → k)
    (hzero : ∀ p ∈ A, MvPolynomial.eval x p = 0)
    (hnz : ∀ p ∈ S \ A, MvPolynomial.eval x p ≠ 0) :
    φ.holds x ↔ φ.evalTruth A = true := by
  induction φ with
  | zero p =>
    simp only [holds_zero, evalTruth, decide_eq_true_eq]
    have hpS : p ∈ S := hφ (Finset.mem_singleton_self p)
    constructor
    · intro hp0
      by_contra hpA
      exact hnz p (Finset.mem_sdiff.mpr ⟨hpS, hpA⟩) hp0
    · intro hpA
      exact hzero p hpA
  | and φ ψ ihφ ihψ =>
    simp only [atoms, Finset.union_subset_iff] at hφ
    simp only [holds_and, evalTruth, Bool.and_eq_true, ihφ hφ.1, ihψ hφ.2]
  | neg φ ih =>
    simp only [atoms] at hφ
    simp only [holds_neg, evalTruth, Bool.not_eq_true', Bool.eq_false_iff, ih hφ]

end Eval

end AlgFormula

section ConstructibleSets

variable {k : Type} [Field k]

/-- A subset `D ⊆ k^n` is *algebraically constructible* if it is defined by a Boolean combination
of polynomial equations over `k` (`AlgFormula k n`).

This keeps real algebraic constructibility strictly distinct from semialgebraic definability. -/
def IsAlgConstructible {n : ℕ} (D : Set (Fin n → k)) : Prop :=
  ∃ φ : AlgFormula k n, D = {x | φ.holds x}

theorem isAlgConstructible_of_formula {n : ℕ} (φ : AlgFormula k n) :
    IsAlgConstructible {x : Fin n → k | φ.holds x} :=
  ⟨φ, rfl⟩

theorem isAlgConstructible_zeroSet {n : ℕ} (p : MvPolynomial (Fin n) k) :
    IsAlgConstructible {x : Fin n → k | MvPolynomial.eval x p = 0} :=
  ⟨.zero p, by ext x; simp⟩

theorem isAlgConstructible_nonzeroSet {n : ℕ} (p : MvPolynomial (Fin n) k) :
    IsAlgConstructible {x : Fin n → k | MvPolynomial.eval x p ≠ 0} :=
  ⟨.nonzero p, by ext x; simp⟩

theorem isAlgConstructible_empty {n : ℕ} : IsAlgConstructible (∅ : Set (Fin n → k)) :=
  ⟨.bot, by ext x; simp⟩

theorem isAlgConstructible_univ {n : ℕ} : IsAlgConstructible (Set.univ : Set (Fin n → k)) :=
  ⟨.top, by ext x; simp⟩

theorem IsAlgConstructible.inter {n : ℕ} {D E : Set (Fin n → k)}
    (hD : IsAlgConstructible D) (hE : IsAlgConstructible E) :
    IsAlgConstructible (D ∩ E) := by
  obtain ⟨φ, rfl⟩ := hD
  obtain ⟨ψ, rfl⟩ := hE
  exact ⟨.and φ ψ, by ext x; simp⟩

theorem IsAlgConstructible.compl {n : ℕ} {D : Set (Fin n → k)}
    (hD : IsAlgConstructible D) : IsAlgConstructible Dᶜ := by
  obtain ⟨φ, rfl⟩ := hD
  exact ⟨.neg φ, by ext x; simp⟩

theorem IsAlgConstructible.union {n : ℕ} {D E : Set (Fin n → k)}
    (hD : IsAlgConstructible D) (hE : IsAlgConstructible E) :
    IsAlgConstructible (D ∪ E) := by
  obtain ⟨φ, rfl⟩ := hD
  obtain ⟨ψ, rfl⟩ := hE
  exact ⟨.or φ ψ, by ext x; simp⟩

theorem IsAlgConstructible.sdiff {n : ℕ} {D E : Set (Fin n → k)}
    (hD : IsAlgConstructible D) (hE : IsAlgConstructible E) :
    IsAlgConstructible (D \ E) :=
  hD.inter hE.compl

theorem isAlgConstructible_biInter {n : ℕ} {ι : Type*} (s : Finset ι)
    (D : ι → Set (Fin n → k)) (hD : ∀ i ∈ s, IsAlgConstructible (D i)) :
    IsAlgConstructible (⋂ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isAlgConstructible_univ (k := k) (n := n))
  | insert a s ha ih =>
    have h1 : IsAlgConstructible (D a) := hD a (Finset.mem_insert_self a s)
    have h2 : IsAlgConstructible (⋂ i ∈ s, D i) :=
      ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
    have heq : (⋂ i ∈ insert a s, D i) = D a ∩ (⋂ i ∈ s, D i) := by
      ext x
      simp
    rw [heq]
    exact h1.inter h2

theorem isAlgConstructible_biUnion {n : ℕ} {ι : Type*} (s : Finset ι)
    (D : ι → Set (Fin n → k)) (hD : ∀ i ∈ s, IsAlgConstructible (D i)) :
    IsAlgConstructible (⋃ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isAlgConstructible_empty (k := k) (n := n))
  | insert a s ha ih =>
    have h1 : IsAlgConstructible (D a) := hD a (Finset.mem_insert_self a s)
    have h2 : IsAlgConstructible (⋃ i ∈ s, D i) :=
      ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
    have heq : (⋃ i ∈ insert a s, D i) = D a ∪ (⋃ i ∈ s, D i) := by
      ext x
      simp
    rw [heq]
    exact h1.union h2

theorem isAlgConstructible_finset_zeroSet {n : ℕ} (s : Finset (MvPolynomial (Fin n) k)) :
    IsAlgConstructible {x : Fin n → k | ∀ p ∈ s, MvPolynomial.eval x p = 0} := by
  have heq : {x : Fin n → k | ∀ p ∈ s, MvPolynomial.eval x p = 0} =
      ⋂ p ∈ s, {x : Fin n → k | MvPolynomial.eval x p = 0} := by
    ext x
    simp
  rw [heq]
  exact isAlgConstructible_biInter s _ (fun p _ => isAlgConstructible_zeroSet p)

theorem isAlgConstructible_singleton {n : ℕ} (x₀ : Fin n → k) :
    IsAlgConstructible ({x₀} : Set (Fin n → k)) := by
  have heq : ({x₀} : Set (Fin n → k)) =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)),
        {x : Fin n → k | MvPolynomial.eval x (MvPolynomial.X i - MvPolynomial.C (x₀ i)) = 0} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_univ, forall_const,
      Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    exact funext_iff
  rw [heq]
  exact isAlgConstructible_biInter Finset.univ _ (fun i _ => isAlgConstructible_zeroSet _)

theorem IsAlgConstructible.prod {n m : ℕ} {D : Set (Fin n → k)} {E : Set (Fin m → k)}
    (hD : IsAlgConstructible D) (hE : IsAlgConstructible E) :
    IsAlgConstructible
      {z : Fin (n + m) → k |
        (fun i => z (Fin.castAdd m i)) ∈ D ∧ (fun j => z (Fin.natAdd n j)) ∈ E} := by
  obtain ⟨φ, rfl⟩ := hD
  obtain ⟨ψ, rfl⟩ := hE
  exact ⟨AlgFormula.prod φ ψ, by ext z; simp⟩

theorem IsAlgConstructible.preimage_poly {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    {E : Set (Fin m → k)} (hE : IsAlgConstructible E) :
    IsAlgConstructible {x : Fin n → k | (fun j => MvPolynomial.eval x (f j)) ∈ E} := by
  obtain ⟨φ, rfl⟩ := hE
  exact ⟨AlgFormula.subst f φ, by ext x; simp⟩

/-- A locally closed basic polynomial cell `V(A) ∩ D(g)` in `k^n`: points where every polynomial
in `A` vanishes and `g` does not vanish. -/
def basicCell {n : ℕ} (A : Finset (MvPolynomial (Fin n) k)) (g : MvPolynomial (Fin n) k) :
    Set (Fin n → k) :=
  {x | (∀ p ∈ A, MvPolynomial.eval x p = 0) ∧ MvPolynomial.eval x g ≠ 0}

theorem isAlgConstructible_basicCell {n : ℕ}
    (A : Finset (MvPolynomial (Fin n) k)) (g : MvPolynomial (Fin n) k) :
    IsAlgConstructible (basicCell A g) :=
  (isAlgConstructible_finset_zeroSet A).inter (isAlgConstructible_nonzeroSet g)

/-- Every algebraically constructible subset `D ⊆ k^n` is a finite disjoint union of locally closed
basic polynomial cells `V(Aᵢ) ∩ D(gᵢ)`. -/
theorem exists_basicCell_partition {n : ℕ} {D : Set (Fin n → k)} (hD : IsAlgConstructible D) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Finset (MvPolynomial (Fin n) k))
      (g : ι → MvPolynomial (Fin n) k),
      (∀ i, basicCell (A i) (g i) ⊆ D) ∧
      Pairwise (fun i j => Disjoint (basicCell (A i) (g i)) (basicCell (A j) (g j))) ∧
      (∀ x ∈ D, ∃ i, x ∈ basicCell (A i) (g i)) := by
  obtain ⟨φ, rfl⟩ := hD
  let S := φ.atoms
  let ι : Type := {A : S.powerset // φ.evalTruth A.val = true}
  let A : ι → Finset (MvPolynomial (Fin n) k) := fun i => i.val.val
  let g : ι → MvPolynomial (Fin n) k := fun i => ∏ p ∈ S \ i.val.val, p
  have hmem_cell : ∀ (i : ι) (x : Fin n → k),
      x ∈ basicCell (A i) (g i) ↔
        (∀ p ∈ i.val.val, MvPolynomial.eval x p = 0) ∧
          (∀ p ∈ S \ i.val.val, MvPolynomial.eval x p ≠ 0) := fun i x => by
    simp only [basicCell, Set.mem_ofPred_eq, A, g, map_prod, Finset.prod_ne_zero_iff]
  refine ⟨ι, inferInstance, A, g, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨hz, hnz⟩ := (hmem_cell i x).mp hx
    exact (φ.holds_iff_evalTruth (Finset.Subset.refl S) x hz hnz).mpr i.property
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hzi, hnzi⟩ := (hmem_cell i x).mp hxi
    obtain ⟨hzj, hnzj⟩ := (hmem_cell j x).mp hxj
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    ext p
    constructor
    · intro hpi
      have hpS : p ∈ S := Finset.mem_powerset.mp i.val.property hpi
      by_contra hpj
      exact hnzj p (Finset.mem_sdiff.mpr ⟨hpS, hpj⟩) (hzi p hpi)
    · intro hpj
      have hpS : p ∈ S := Finset.mem_powerset.mp j.val.property hpj
      by_contra hpi
      exact hnzi p (Finset.mem_sdiff.mpr ⟨hpS, hpi⟩) (hzj p hpj)
  · intro x hx
    let Ax : Finset (MvPolynomial (Fin n) k) := S.filter (fun p => MvPolynomial.eval x p = 0)
    have hAxS : Ax ⊆ S := Finset.filter_subset _ S
    have hzx : ∀ p ∈ Ax, MvPolynomial.eval x p = 0 := fun p hp => (Finset.mem_filter.mp hp).2
    have hnzx : ∀ p ∈ S \ Ax, MvPolynomial.eval x p ≠ 0 := fun p hp => by
      obtain ⟨hpS, hpAx⟩ := Finset.mem_sdiff.mp hp
      intro hp0
      exact hpAx (Finset.mem_filter.mpr ⟨hpS, hp0⟩)
    have htruth : φ.evalTruth Ax = true :=
      (φ.holds_iff_evalTruth (Finset.Subset.refl S) x hzx hnzx).mp hx
    let i : ι := ⟨⟨Ax, Finset.mem_powerset.mpr hAxS⟩, htruth⟩
    exact ⟨i, (hmem_cell i x).mpr ⟨hzx, hnzx⟩⟩

end ConstructibleSets

/-! #### Regular maps in the sense of [BCR, §3.2] -/

section RegularMaps

variable {k : Type} [Field k]

/-- A map `f : D → k^m` on a subset `D ⊆ k^n` is *regular at `x ∈ D`* in the sense of [BCR, §3.2]
if on some Zariski principal open neighborhood `D(d)` of `x`, each coordinate `f y j` is given by
a quotient of polynomials `p j (y) / q j (y)` with nonvanishing denominator `q j (y) ≠ 0`. -/
def RegularAt {n m : ℕ} (D : Set (Fin n → k)) (f : D → Fin m → k) (x : D) : Prop :=
  ∃ d : MvPolynomial (Fin n) k,
    MvPolynomial.eval x.val d ≠ 0 ∧
    ∃ p : Fin m → MvPolynomial (Fin n) k,
    ∃ q : Fin m → MvPolynomial (Fin n) k,
      ∀ y : D, MvPolynomial.eval y.val d ≠ 0 →
        ∀ j,
          MvPolynomial.eval y.val (q j) ≠ 0 ∧
          f y j = MvPolynomial.eval y.val (p j) / MvPolynomial.eval y.val (q j)

/-- A map `f : D → k^m` is *regular* on `D` if it is regular at every point of `D`. -/
def Regular {n m : ℕ} (D : Set (Fin n → k)) (f : D → Fin m → k) : Prop :=
  ∀ x : D, RegularAt D f x

/-- Any globally polynomial map `y ↦ fun j => eval y (p j)` is regular. -/
theorem regular_of_poly {n m : ℕ} (D : Set (Fin n → k))
    (p : Fin m → MvPolynomial (Fin n) k) (f : D → Fin m → k)
    (hf : ∀ y j, f y j = MvPolynomial.eval y.val (p j)) :
    Regular D f := by
  intro x
  refine ⟨1, by simp, p, fun _ => 1, fun y _ j => ?_⟩
  simp [hf y j]

/-- The inclusion `D → k^n` is regular. -/
theorem regular_val {n : ℕ} (D : Set (Fin n → k)) :
    Regular D (fun x : D => x.val) :=
  regular_of_poly D MvPolynomial.X _ (fun y j => by simp)

/-- Every constant map `D → k^m` is regular. -/
theorem regular_const {n m : ℕ} (D : Set (Fin n → k)) (c : Fin m → k) :
    Regular D (fun _ : D => c) :=
  regular_of_poly D (fun j => MvPolynomial.C (c j)) _ (fun _ j => by simp)

/-- Regularity is invariant under pointwise equality of functions. -/
theorem Regular.congr {n m : ℕ} {D : Set (Fin n → k)} {f g : D → Fin m → k}
    (hf : Regular D f) (h : ∀ y, f y = g y) : Regular D g := by
  intro x
  obtain ⟨d, hdx, p, q, hreg⟩ := hf x
  refine ⟨d, hdx, p, q, fun y hyd j => ?_⟩
  rw [← h y]
  exact hreg y hyd j

/-- The restriction of a regular map to a subset `D' ⊆ D` is regular. -/
theorem Regular.restrict {n m : ℕ} {D D' : Set (Fin n → k)} (hsub : D' ⊆ D)
    {f : D → Fin m → k} (hf : Regular D f) :
    Regular D' (fun y => f ⟨y.val, hsub y.property⟩) := by
  intro x
  obtain ⟨d, hdx, p, q, hreg⟩ := hf ⟨x.val, hsub x.property⟩
  exact ⟨d, hdx, p, q, fun y hyd j => hreg ⟨y.val, hsub y.property⟩ hyd j⟩

/-- Composition of regular maps is regular (proved by clearing denominators via `clearDenom`). -/
theorem Regular.comp {n m l : ℕ} {D : Set (Fin n → k)} {E : Set (Fin m → k)}
    {f : D → E} {g : E → Fin l → k}
    (hf : Regular D (fun x => (f x).val)) (hg : Regular E g) :
    Regular D (fun x => g (f x)) := by
  intro x
  obtain ⟨d₁, hd₁x, p₁, q₁, hreg₁⟩ := hf x
  obtain ⟨d₂, hd₂fx, p₂, q₂, hreg₂⟩ := hg (f x)
  let Q : MvPolynomial (Fin n) k := commonDenom q₁
  let P : Fin m → MvPolynomial (Fin n) k := scaledNum p₁ q₁
  let Nd : ℕ := d₂.totalDegree
  let D₂ : MvPolynomial (Fin n) k := clearDenom P Q Nd d₂
  let Nr : Fin l → ℕ := fun r => max (p₂ r).totalDegree (q₂ r).totalDegree
  let P₂ : Fin l → MvPolynomial (Fin n) k := fun r => clearDenom P Q (Nr r) (p₂ r)
  let Q₂ : Fin l → MvPolynomial (Fin n) k := fun r => clearDenom P Q (Nr r) (q₂ r)
  have hf_eq : ∀ y : D, MvPolynomial.eval y.val d₁ ≠ 0 →
      MvPolynomial.eval y.val Q ≠ 0 ∧
      (f y).val = fun j => MvPolynomial.eval y.val (P j) / MvPolynomial.eval y.val Q := by
    intro y hyd₁
    have hq₁ : ∀ j, MvPolynomial.eval y.val (q₁ j) ≠ 0 := fun j => (hreg₁ y hyd₁ j).1
    refine ⟨eval_commonDenom_ne_zero q₁ y.val hq₁, funext fun j => ?_⟩
    exact (hreg₁ y hyd₁ j).2.trans (eval_scaledNum_div_commonDenom p₁ q₁ y.val hq₁ j).symm
  refine ⟨d₁ * D₂, ?_, P₂, Q₂, ?_⟩
  · rw [map_mul]
    obtain ⟨hQx, hfx⟩ := hf_eq x hd₁x
    have hD₂x : MvPolynomial.eval x.val D₂ =
        MvPolynomial.eval (f x).val d₂ * (MvPolynomial.eval x.val Q) ^ Nd := by
      rw [hfx]
      exact eval_clearDenom P Q Nd d₂ le_rfl x.val hQx
    exact mul_ne_zero hd₁x (by rw [hD₂x]; exact mul_ne_zero hd₂fx (pow_ne_zero Nd hQx))
  · intro y hyd r
    rw [map_mul] at hyd
    have hyd₁ : MvPolynomial.eval y.val d₁ ≠ 0 := left_ne_zero_of_mul hyd
    have hyD₂ : MvPolynomial.eval y.val D₂ ≠ 0 := right_ne_zero_of_mul hyd
    obtain ⟨hQy, hfy⟩ := hf_eq y hyd₁
    have hD₂y : MvPolynomial.eval y.val D₂ =
        MvPolynomial.eval (f y).val d₂ * (MvPolynomial.eval y.val Q) ^ Nd := by
      rw [hfy]
      exact eval_clearDenom P Q Nd d₂ le_rfl y.val hQy
    have hyd₂ : MvPolynomial.eval (f y).val d₂ ≠ 0 := by
      rw [hD₂y] at hyD₂
      exact left_ne_zero_of_mul hyD₂
    obtain ⟨hq₂r, hgr⟩ := hreg₂ (f y) hyd₂ r
    have hP₂y : MvPolynomial.eval y.val (P₂ r) =
        MvPolynomial.eval (f y).val (p₂ r) * (MvPolynomial.eval y.val Q) ^ (Nr r) := by
      rw [hfy]
      exact eval_clearDenom P Q (Nr r) (p₂ r) (le_max_left _ _) y.val hQy
    have hQ₂y : MvPolynomial.eval y.val (Q₂ r) =
        MvPolynomial.eval (f y).val (q₂ r) * (MvPolynomial.eval y.val Q) ^ (Nr r) := by
      rw [hfy]
      exact eval_clearDenom P Q (Nr r) (q₂ r) (le_max_right _ _) y.val hQy
    have hQpow : (MvPolynomial.eval y.val Q) ^ (Nr r) ≠ 0 := pow_ne_zero (Nr r) hQy
    refine ⟨by rw [hQ₂y]; exact mul_ne_zero hq₂r hQpow, ?_⟩
    dsimp only
    rw [hP₂y, hQ₂y, mul_div_mul_right _ _ hQpow, hgr]

/-- Cartesian product of two regular maps is regular. -/
theorem Regular.prod {n₁ m₁ n₂ m₂ : ℕ}
    {D₁ : Set (Fin n₁ → k)} {D₂ : Set (Fin n₂ → k)}
    {f₁ : D₁ → Fin m₁ → k} {f₂ : D₂ → Fin m₂ → k}
    (hf₁ : Regular D₁ f₁) (hf₂ : Regular D₂ f₂) :
    let D : Set (Fin (n₁ + n₂) → k) :=
      {z | (fun i => z (Fin.castAdd n₂ i)) ∈ D₁ ∧ (fun j => z (Fin.natAdd n₁ j)) ∈ D₂}
    Regular D (fun z =>
      tupleProdEquiv m₁ m₂ k
        (f₁ ⟨fun i => z.val (Fin.castAdd n₂ i), z.property.1⟩,
         f₂ ⟨fun j => z.val (Fin.natAdd n₁ j), z.property.2⟩)) := by
  intro D z
  obtain ⟨d₁, hd₁, p₁, q₁, hreg₁⟩ := hf₁ ⟨fun i => z.val (Fin.castAdd n₂ i), z.property.1⟩
  obtain ⟨d₂, hd₂, p₂, q₂, hreg₂⟩ := hf₂ ⟨fun j => z.val (Fin.natAdd n₁ j), z.property.2⟩
  let d : MvPolynomial (Fin (n₁ + n₂)) k :=
    MvPolynomial.rename (Fin.castAdd n₂) d₁ * MvPolynomial.rename (Fin.natAdd n₁) d₂
  let p : Fin (m₁ + m₂) → MvPolynomial (Fin (n₁ + n₂)) k :=
    Fin.append (fun j => MvPolynomial.rename (Fin.castAdd n₂) (p₁ j))
      (fun j => MvPolynomial.rename (Fin.natAdd n₁) (p₂ j))
  let q : Fin (m₁ + m₂) → MvPolynomial (Fin (n₁ + n₂)) k :=
    Fin.append (fun j => MvPolynomial.rename (Fin.castAdd n₂) (q₁ j))
      (fun j => MvPolynomial.rename (Fin.natAdd n₁) (q₂ j))
  refine ⟨d, ?_, p, q, ?_⟩
  · dsimp only [d]
    rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    exact mul_ne_zero hd₁ hd₂
  · intro y hyd j
    dsimp only [d] at hyd
    rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hyd
    have hyd₁ : MvPolynomial.eval (fun i => y.val (Fin.castAdd n₂ i)) d₁ ≠ 0 :=
      left_ne_zero_of_mul hyd
    have hyd₂ : MvPolynomial.eval (fun i => y.val (Fin.natAdd n₁ i)) d₂ ≠ 0 :=
      right_ne_zero_of_mul hyd
    refine Fin.addCases ?_ ?_ j
    · intro a
      dsimp only [p, q]
      rw [Fin.append_left, Fin.append_left, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
        tupleProdEquiv_apply_castAdd]
      exact hreg₁ ⟨fun i => y.val (Fin.castAdd n₂ i), y.property.1⟩ hyd₁ a
    · intro b
      dsimp only [p, q]
      rw [Fin.append_right, Fin.append_right, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
        tupleProdEquiv_apply_natAdd]
      exact hreg₂ ⟨fun i => y.val (Fin.natAdd n₁ i), y.property.2⟩ hyd₂ b

/-- Finite regular charts: every regular map on `D ⊆ k^n` is covered by finitely many Zariski
principal opens `D(dᵢ)` on each of which it is given by quotients of polynomials. -/
theorem Regular.exists_finite_charts {n m : ℕ} {D : Set (Fin n → k)}
    {f : D → Fin m → k} (hf : Regular D f) :
    ∃ (S : Finset D)
      (d : D → MvPolynomial (Fin n) k)
      (p : D → Fin m → MvPolynomial (Fin n) k)
      (q : D → Fin m → MvPolynomial (Fin n) k),
      (∀ y : D, ∃ x ∈ S, MvPolynomial.eval y.val (d x) ≠ 0) ∧
      (∀ x : D, ∀ y : D, MvPolynomial.eval y.val (d x) ≠ 0 →
        ∀ j, MvPolynomial.eval y.val (q x j) ≠ 0 ∧
          f y j = MvPolynomial.eval y.val (p x j) / MvPolynomial.eval y.val (q x j)) := by
  choose d hdx p q hreg using hf
  obtain ⟨S, hS⟩ := finite_principal_subcover d hdx
  exact ⟨S, d, p, q, hS, hreg⟩

/-- The preimage of an algebraically constructible set under a regular map is algebraically
constructible. -/
theorem IsAlgConstructible.preimage_regular {n m : ℕ}
    {D : Set (Fin n → k)} (hD : IsAlgConstructible D)
    {f : D → Fin m → k} (hf : Regular D f)
    {E : Set (Fin m → k)} (hE : IsAlgConstructible E) :
    IsAlgConstructible {x : Fin n → k | ∃ hx : x ∈ D, f ⟨x, hx⟩ ∈ E} := by
  obtain ⟨φ, rfl⟩ := hE
  obtain ⟨S, d, p, q, hcov, hreg⟩ := hf.exists_finite_charts
  have hchart : ∀ x : D,
      IsAlgConstructible
        {y : Fin n → k | ∃ hy : y ∈ D, MvPolynomial.eval y (d x) ≠ 0 ∧ φ.holds (f ⟨y, hy⟩)} := by
    intro x
    let Q : MvPolynomial (Fin n) k := commonDenom (q x)
    let P : Fin m → MvPolynomial (Fin n) k := scaledNum (p x) (q x)
    have hpull : ∀ ψ : AlgFormula k m, ∃ ψ' : AlgFormula k n,
        ∀ (y : D), MvPolynomial.eval y.val (d x) ≠ 0 →
          (ψ.holds (f y) ↔ ψ'.holds y.val) := by
      intro ψ
      induction ψ with
      | zero h =>
        refine ⟨.zero (clearDenom P Q h.totalDegree h), fun y hyd => ?_⟩
        have hq : ∀ j, MvPolynomial.eval y.val (q x j) ≠ 0 := fun j => (hreg x y hyd j).1
        have hQy : MvPolynomial.eval y.val Q ≠ 0 := eval_commonDenom_ne_zero (q x) y.val hq
        have hfy : f y = fun j => MvPolynomial.eval y.val (P j) / MvPolynomial.eval y.val Q :=
          funext fun j => (hreg x y hyd j).2.trans
            (eval_scaledNum_div_commonDenom (p x) (q x) y.val hq j).symm
        simp only [AlgFormula.holds_zero]
        rw [hfy, eval_clearDenom P Q h.totalDegree h le_rfl y.val hQy, mul_eq_zero]
        exact ⟨fun h0 => Or.inl h0,
          fun h0 => h0.resolve_right (pow_ne_zero h.totalDegree hQy)⟩
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        obtain ⟨ψ₁', h₁⟩ := ih₁
        obtain ⟨ψ₂', h₂⟩ := ih₂
        exact ⟨.and ψ₁' ψ₂', fun y hyd => by
          simp only [AlgFormula.holds_and, h₁ y hyd, h₂ y hyd]⟩
      | neg ψ ih =>
        obtain ⟨ψ', h₁⟩ := ih
        exact ⟨.neg ψ', fun y hyd => by
          simp only [AlgFormula.holds_neg, h₁ y hyd]⟩
    obtain ⟨φ', hφ'⟩ := hpull φ
    have heq :
        {y : Fin n → k | ∃ hy : y ∈ D, MvPolynomial.eval y (d x) ≠ 0 ∧ φ.holds (f ⟨y, hy⟩)} =
          D ∩ {y | MvPolynomial.eval y (d x) ≠ 0} ∩ {y | φ'.holds y} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hy, hyd, hφy⟩
        exact ⟨⟨hy, hyd⟩, (hφ' ⟨y, hy⟩ hyd).mp hφy⟩
      · rintro ⟨⟨hy, hyd⟩, hφ'y⟩
        exact ⟨hy, hyd, (hφ' ⟨y, hy⟩ hyd).mpr hφ'y⟩
    rw [heq]
    exact (hD.inter (isAlgConstructible_nonzeroSet (d x))).inter
      (isAlgConstructible_of_formula φ')
  have hunion :
      {y : Fin n → k | ∃ hy : y ∈ D, φ.holds (f ⟨y, hy⟩)} =
        ⋃ x ∈ S,
          {y : Fin n → k | ∃ hy : y ∈ D, MvPolynomial.eval y (d x) ≠ 0 ∧ φ.holds (f ⟨y, hy⟩)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hy, hφy⟩
      obtain ⟨x, hxS, hyd⟩ := hcov ⟨y, hy⟩
      exact ⟨x, hxS, hy, hyd, hφy⟩
    · rintro ⟨_, _, hy, _, hφy⟩
      exact ⟨hy, hφy⟩
  change IsAlgConstructible {y : Fin n → k | ∃ hy : y ∈ D, φ.holds (f ⟨y, hy⟩)}
  rw [hunion]
  exact isAlgConstructible_biUnion S _ (fun x _ => hchart x)

end RegularMaps

/-! #### Objects, biregular isomorphisms, and piecewise biregular isomorphisms -/

/-- An algebraically constructible subset of affine space `k^arity`.

For `k = ℝ`, these objects (together with piecewise biregular isomorphisms and constructible cuts)
present the Grothendieck ring `K RVar` of real algebraic varieties in the sense of [BCR]. -/
structure Object (k : Type) [Field k] where
  /-- Ambient affine dimension `n`. -/
  arity : ℕ
  /-- Underlying subset of `k^n`. -/
  domain : Set (Fin arity → k)
  /-- Witness that `domain` is algebraically constructible. -/
  constructible : IsAlgConstructible domain

namespace Object

variable {k : Type} [Field k]

/-- Intersection of an object `X` with an algebraically constructible subset `A ⊆ k^(X.arity)`. -/
def inter (X : Object k) (A : Set (Fin X.arity → k)) (hA : IsAlgConstructible A) : Object k where
  arity := X.arity
  domain := X.domain ∩ A
  constructible := X.constructible.inter hA

/-- Difference of an object `X` and an algebraically constructible subset `A ⊆ k^(X.arity)`. -/
def sdiff (X : Object k) (A : Set (Fin X.arity → k)) (hA : IsAlgConstructible A) : Object k where
  arity := X.arity
  domain := X.domain \ A
  constructible := X.constructible.sdiff hA

end Object

/-- The empty algebraically constructible set (in `k^0`). -/
def emptyObject (k : Type) [Field k] : Object k where
  arity := 0
  domain := ∅
  constructible := isAlgConstructible_empty

/-- The one-point algebraically constructible set `k^0`. -/
def pointObject (k : Type) [Field k] : Object k where
  arity := 0
  domain := Set.univ
  constructible := isAlgConstructible_univ

/-- Full affine space `k^n` as an algebraically constructible set. -/
def affineSpaceObject (k : Type) [Field k] (n : ℕ) : Object k where
  arity := n
  domain := Set.univ
  constructible := isAlgConstructible_univ

/-- Cartesian product of two algebraically constructible sets `X ⊆ k^n` and `Y ⊆ k^m`, realized in
`k^(n + m)` via `tupleProdEquiv`. -/
def product {k : Type} [Field k] (X Y : Object k) : Object k where
  arity := X.arity + Y.arity
  domain :=
    {z : Fin (X.arity + Y.arity) → k |
      (fun i => z (Fin.castAdd Y.arity i)) ∈ X.domain ∧
        (fun j => z (Fin.natAdd X.arity j)) ∈ Y.domain}
  constructible := X.constructible.prod Y.constructible

/-- Canonical set-level bijection `(product X Y).domain ≃ X.domain × Y.domain`. -/
def productDomainEquiv {k : Type} [Field k] (X Y : Object k) :
    (product X Y).domain ≃ X.domain × Y.domain where
  toFun z :=
    (⟨fun i => z.val (Fin.castAdd Y.arity i), z.property.1⟩,
     ⟨fun j => z.val (Fin.natAdd X.arity j), z.property.2⟩)
  invFun xy :=
    ⟨tupleProdEquiv X.arity Y.arity k (xy.1.val, xy.2.val),
      ⟨by simp, by simp⟩⟩
  left_inv z := by
    apply Subtype.ext
    exact (tupleProdEquiv X.arity Y.arity k).apply_symm_apply z.val
  right_inv xy := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · exact tupleProdEquiv_apply_castAdd xy.1.val xy.2.val i
    · exact tupleProdEquiv_apply_natAdd xy.1.val xy.2.val i

/-- A regular map between algebraically constructible sets in the sense of [BCR, §3.2]. -/
structure RegularMap {k : Type} [Field k] (X Y : Object k) where
  /-- Underlying function on domains. -/
  toFun : X.domain → Y.domain
  /-- Regularity of the coordinate map `X.domain → k^(Y.arity)`. -/
  regular : Regular X.domain (fun x => (toFun x).val)

namespace RegularMap

variable {k : Type} [Field k]

/-- The identity regular map on `X`. -/
def id (X : Object k) : RegularMap X X where
  toFun := _root_.id
  regular := regular_val X.domain

/-- Composition of regular maps. -/
def comp {X Y Z : Object k} (g : RegularMap Y Z) (f : RegularMap X Y) : RegularMap X Z where
  toFun := g.toFun ∘ f.toFun
  regular := f.regular.comp g.regular

end RegularMap

/-- A biregular isomorphism between two algebraically constructible sets `X` and `Y` in the sense
of [BCR, §3.2]: a bijection whose forward and inverse maps are both regular. -/
structure BiregularIso {k : Type} [Field k] (X Y : Object k) where
  /-- Underlying bijection between domains. -/
  equiv : X.domain ≃ Y.domain
  /-- Regularity of the forward map. -/
  regular_toFun : Regular X.domain (fun x => (equiv x).val)
  /-- Regularity of the inverse map. -/
  regular_invFun : Regular Y.domain (fun y => (equiv.symm y).val)

namespace BiregularIso

variable {k : Type} [Field k]

/-- Reflexivity of biregular isomorphism. -/
def refl (X : Object k) : BiregularIso X X where
  equiv := Equiv.refl _
  regular_toFun := regular_val X.domain
  regular_invFun := regular_val X.domain

/-- Symmetry (inverse) of a biregular isomorphism. -/
def symm {X Y : Object k} (e : BiregularIso X Y) : BiregularIso Y X where
  equiv := e.equiv.symm
  regular_toFun := e.regular_invFun
  regular_invFun := e.regular_toFun

/-- Transitivity (composition) of biregular isomorphisms. -/
def trans {X Y Z : Object k} (e₁ : BiregularIso X Y) (e₂ : BiregularIso Y Z) :
    BiregularIso X Z where
  equiv := e₁.equiv.trans e₂.equiv
  regular_toFun := e₁.regular_toFun.comp e₂.regular_toFun
  regular_invFun := e₂.regular_invFun.comp e₁.regular_invFun

/-- Product of two biregular isomorphisms. -/
def prod {X₁ Y₁ X₂ Y₂ : Object k} (e₁ : BiregularIso X₁ Y₁) (e₂ : BiregularIso X₂ Y₂) :
    BiregularIso (product X₁ X₂) (product Y₁ Y₂) where
  equiv :=
    (productDomainEquiv X₁ X₂).trans
      ((Equiv.prodCongr e₁.equiv e₂.equiv).trans (productDomainEquiv Y₁ Y₂).symm)
  regular_toFun := e₁.regular_toFun.prod e₂.regular_toFun
  regular_invFun := e₁.regular_invFun.prod e₂.regular_invFun

/-- Restrict a biregular isomorphism `e : BiregularIso X Y` to subsets `A ⊆ X.domain` and
`B ⊆ Y.domain` corresponding under `e`. -/
def restrict {X Y : Object k} (e : BiregularIso X Y)
    {A : Set (Fin X.arity → k)} {B : Set (Fin Y.arity → k)}
    (hA : IsAlgConstructible A) (hB : IsAlgConstructible B)
    (hAX : A ⊆ X.domain) (hBY : B ⊆ Y.domain)
    (hAB : ∀ x : X.domain, x.val ∈ A ↔ (e.equiv x).val ∈ B) :
    BiregularIso ⟨X.arity, A, hA⟩ ⟨Y.arity, B, hB⟩ where
  equiv :=
    { toFun := fun x => ⟨(e.equiv ⟨x.val, hAX x.property⟩).val,
        (hAB ⟨x.val, hAX x.property⟩).mp x.property⟩
      invFun := fun y => ⟨(e.equiv.symm ⟨y.val, hBY y.property⟩).val,
        (hAB (e.equiv.symm ⟨y.val, hBY y.property⟩)).mpr (by
          rw [e.equiv.apply_symm_apply]
          exact y.property)⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.equiv.symm_apply_apply ⟨x.val, hAX x.property⟩)
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.equiv.apply_symm_apply ⟨y.val, hBY y.property⟩) }
  regular_toFun := e.regular_toFun.restrict hAX
  regular_invFun := e.regular_invFun.restrict hBY

/-- Any two empty algebraically constructible sets are biregularly isomorphic. -/
def ofIsEmpty {X Y : Object k} (hX : IsEmpty X.domain) (hY : IsEmpty Y.domain) :
    BiregularIso X Y where
  equiv := Equiv.equivOfIsEmpty X.domain Y.domain
  regular_toFun := fun x => False.elim (hX.false x)
  regular_invFun := fun y => False.elim (hY.false y)

/-- Any object with empty domain is biregularly isomorphic to `emptyObject k`. -/
def isoEmpty {X : Object k} (hX : X.domain = ∅) : BiregularIso X (emptyObject k) :=
  ofIsEmpty ⟨fun x => by simpa [hX] using x.property⟩ ⟨fun y => y.property⟩

/-- Any two objects whose domains are singletons are biregularly isomorphic. -/
def ofUnique {X Y : Object k} (x₀ : X.domain) (hx : ∀ x : X.domain, x = x₀)
    (y₀ : Y.domain) (hy : ∀ y : Y.domain, y = y₀) :
    BiregularIso X Y where
  equiv :=
    { toFun := fun _ => y₀
      invFun := fun _ => x₀
      left_inv := fun x => (hx x).symm
      right_inv := fun y => (hy y).symm }
  regular_toFun := regular_const X.domain y₀.val
  regular_invFun := regular_const Y.domain x₀.val

/-- Any object whose domain is a singleton `{x₀}` is biregularly isomorphic to `pointObject k`. -/
def isoPoint {X : Object k} (x₀ : Fin X.arity → k) (hX : X.domain = {x₀}) :
    BiregularIso X (pointObject k) :=
  ofUnique
    ⟨x₀, by simp [hX]⟩
    (fun x => Subtype.ext (by simpa [hX] using x.property))
    ⟨Fin.elim0, trivial⟩
    (fun y => Subtype.ext (funext fun i => Fin.elim0 i))

/-- Objects in the same ambient space `k^n` with equal domains are biregularly isomorphic. -/
def ofEqDomain {n : ℕ} {D E : Set (Fin n → k)}
    (hD : IsAlgConstructible D) (hE : IsAlgConstructible E) (h : D = E) :
    BiregularIso ⟨n, D, hD⟩ ⟨n, E, hE⟩ := by
  subst h
  exact refl ⟨n, D, hD⟩

end BiregularIso

/-- A finite disjoint partition of an algebraically constructible set `X` into algebraically
constructible pieces. -/
structure ConstructiblePartition {k : Type} [Field k] (X : Object k) where
  /-- Index type of the pieces. -/
  index : Type
  /-- Finiteness of the index type. -/
  finite : Fintype index
  /-- Underlying subset of each piece. -/
  piece : index → Set (Fin X.arity → k)
  /-- Each piece is algebraically constructible. -/
  constructible : ∀ i, IsAlgConstructible (piece i)
  /-- Each piece is contained in `X.domain`. -/
  subset : ∀ i, piece i ⊆ X.domain
  /-- Pieces are pairwise disjoint. -/
  disjoint : Pairwise (fun i j => Disjoint (piece i) (piece j))
  /-- Pieces cover `X.domain`. -/
  cover : ∀ x ∈ X.domain, ∃ i, x ∈ piece i

namespace ConstructiblePartition

/-- View piece `i` of a `ConstructiblePartition X` as a `RealConstructible.Object k`. -/
def pieceObj {k : Type} [Field k] {X : Object k} (P : ConstructiblePartition X) (i : P.index) :
    Object k where
  arity := X.arity
  domain := P.piece i
  constructible := P.constructible i

end ConstructiblePartition

/-- A piecewise biregular isomorphism between two algebraically constructible sets `X` and `Y`:
finite disjoint algebraically constructible partitions on both sides with the same index type,
equipped with paired biregular isomorphisms. -/
structure PiecewiseBiregularIso {k : Type} [Field k] (X Y : Object k) where
  /-- Index type of the paired pieces. -/
  index : Type
  /-- Finiteness of the index type. -/
  finite : Fintype index
  /-- Source partition pieces in `X.domain`. -/
  srcPiece : index → Set (Fin X.arity → k)
  /-- Target partition pieces in `Y.domain`. -/
  dstPiece : index → Set (Fin Y.arity → k)
  /-- Source pieces are algebraically constructible. -/
  srcConstructible : ∀ i, IsAlgConstructible (srcPiece i)
  /-- Target pieces are algebraically constructible. -/
  dstConstructible : ∀ i, IsAlgConstructible (dstPiece i)
  /-- Source pieces lie in `X.domain`. -/
  srcSubset : ∀ i, srcPiece i ⊆ X.domain
  /-- Target pieces lie in `Y.domain`. -/
  dstSubset : ∀ i, dstPiece i ⊆ Y.domain
  /-- Source pieces are pairwise disjoint. -/
  srcDisjoint : Pairwise (fun i j => Disjoint (srcPiece i) (srcPiece j))
  /-- Target pieces are pairwise disjoint. -/
  dstDisjoint : Pairwise (fun i j => Disjoint (dstPiece i) (dstPiece j))
  /-- Source pieces cover `X.domain`. -/
  srcCover : ∀ x ∈ X.domain, ∃ i, x ∈ srcPiece i
  /-- Target pieces cover `Y.domain`. -/
  dstCover : ∀ y ∈ Y.domain, ∃ i, y ∈ dstPiece i
  /-- Paired biregular isomorphisms between corresponding pieces. -/
  iso : ∀ i, BiregularIso ⟨X.arity, srcPiece i, srcConstructible i⟩
    ⟨Y.arity, dstPiece i, dstConstructible i⟩

namespace PiecewiseBiregularIso

variable {k : Type} [Field k]

/-- The source `ConstructiblePartition` of a `PiecewiseBiregularIso`. -/
def srcPartition {X Y : Object k} (e : PiecewiseBiregularIso X Y) : ConstructiblePartition X where
  index := e.index
  finite := e.finite
  piece := e.srcPiece
  constructible := e.srcConstructible
  subset := e.srcSubset
  disjoint := e.srcDisjoint
  cover := e.srcCover

/-- The target `ConstructiblePartition` of a `PiecewiseBiregularIso`. -/
def dstPartition {X Y : Object k} (e : PiecewiseBiregularIso X Y) : ConstructiblePartition Y where
  index := e.index
  finite := e.finite
  piece := e.dstPiece
  constructible := e.dstConstructible
  subset := e.dstSubset
  disjoint := e.dstDisjoint
  cover := e.dstCover

/-- Every `BiregularIso` is a one-piece `PiecewiseBiregularIso`. -/
def ofBiregular {X Y : Object k} (e : BiregularIso X Y) : PiecewiseBiregularIso X Y where
  index := PUnit
  finite := inferInstance
  srcPiece := fun _ => X.domain
  dstPiece := fun _ => Y.domain
  srcConstructible := fun _ => X.constructible
  dstConstructible := fun _ => Y.constructible
  srcSubset := fun _ => Set.Subset.rfl
  dstSubset := fun _ => Set.Subset.rfl
  srcDisjoint := fun i j h => False.elim (h (Subsingleton.elim i j))
  dstDisjoint := fun i j h => False.elim (h (Subsingleton.elim i j))
  srcCover := fun _ hx => ⟨PUnit.unit, hx⟩
  dstCover := fun _ hy => ⟨PUnit.unit, hy⟩
  iso := fun _ => e

/-- Reflexivity of piecewise biregular isomorphism. -/
def refl (X : Object k) : PiecewiseBiregularIso X X :=
  ofBiregular (BiregularIso.refl X)

/-- Symmetry (inverse) of a piecewise biregular isomorphism. -/
def symm {X Y : Object k} (e : PiecewiseBiregularIso X Y) : PiecewiseBiregularIso Y X where
  index := e.index
  finite := e.finite
  srcPiece := e.dstPiece
  dstPiece := e.srcPiece
  srcConstructible := e.dstConstructible
  dstConstructible := e.srcConstructible
  srcSubset := e.dstSubset
  dstSubset := e.srcSubset
  srcDisjoint := e.dstDisjoint
  dstDisjoint := e.srcDisjoint
  srcCover := e.dstCover
  dstCover := e.srcCover
  iso := fun i => (e.iso i).symm

/-- Transitivity (composition) of piecewise biregular isomorphisms, formed by intersecting the two
partitions on the middle object `Y` and pulling the refined pieces back via regular maps. -/
def trans {X Y Z : Object k} (e₁ : PiecewiseBiregularIso X Y) (e₂ : PiecewiseBiregularIso Y Z) :
    PiecewiseBiregularIso X Z := by
  letI := e₁.finite
  letI := e₂.finite
  let mid : e₁.index × e₂.index → Set (Fin Y.arity → k) :=
    fun p => e₁.dstPiece p.1 ∩ e₂.srcPiece p.2
  have hmid : ∀ p, IsAlgConstructible (mid p) :=
    fun p => (e₁.dstConstructible p.1).inter (e₂.srcConstructible p.2)
  let src : e₁.index × e₂.index → Set (Fin X.arity → k) :=
    fun p => {x | ∃ hx : x ∈ e₁.srcPiece p.1, ((e₁.iso p.1).equiv ⟨x, hx⟩).val ∈ mid p}
  let dst : e₁.index × e₂.index → Set (Fin Z.arity → k) :=
    fun p => {z | ∃ hz : z ∈ e₂.dstPiece p.2, ((e₂.iso p.2).equiv.symm ⟨z, hz⟩).val ∈ mid p}
  have hsrc : ∀ p, IsAlgConstructible (src p) := fun p =>
    (e₁.srcConstructible p.1).preimage_regular (e₁.iso p.1).regular_toFun (hmid p)
  have hdst : ∀ p, IsAlgConstructible (dst p) := fun p =>
    (e₂.dstConstructible p.2).preimage_regular (e₂.iso p.2).regular_invFun (hmid p)
  refine
    { index := e₁.index × e₂.index
      finite := inferInstance
      srcPiece := src
      dstPiece := dst
      srcConstructible := hsrc
      dstConstructible := hdst
      srcSubset := fun p x hx => e₁.srcSubset p.1 hx.1
      dstSubset := fun p z hz => e₂.dstSubset p.2 hz.1
      srcDisjoint := ?_
      dstDisjoint := ?_
      srcCover := ?_
      dstCover := ?_
      iso := ?_ }
  · intro p q hne
    apply Set.disjoint_left.mpr
    intro x hxp hxq
    have hp1 : p.1 = q.1 := by
      by_contra h1
      exact Set.disjoint_left.mp (e₁.srcDisjoint h1) hxp.1 hxq.1
    cases p with | mk i₁ j₁ =>
    cases q with | mk i₂ j₂ =>
    dsimp only at hp1
    subst hp1
    have hj : j₁ ≠ j₂ := fun h => hne (congrArg (Prod.mk i₁) h)
    exact Set.disjoint_left.mp (e₂.srcDisjoint hj) hxp.2.2 hxq.2.2
  · intro p q hne
    apply Set.disjoint_left.mpr
    intro z hzp hzq
    have hp2 : p.2 = q.2 := by
      by_contra h2
      exact Set.disjoint_left.mp (e₂.dstDisjoint h2) hzp.1 hzq.1
    cases p with | mk i₁ j₁ =>
    cases q with | mk i₂ j₂ =>
    dsimp only at hp2
    subst hp2
    have hi : i₁ ≠ i₂ := fun h => hne (congrArg (fun i => (i, j₁)) h)
    exact Set.disjoint_left.mp (e₁.dstDisjoint hi) hzp.2.1 hzq.2.1
  · intro x hx
    obtain ⟨i, hxi⟩ := e₁.srcCover x hx
    let y := (e₁.iso i).equiv ⟨x, hxi⟩
    obtain ⟨j, hyj⟩ := e₂.srcCover y.val (e₁.dstSubset i y.property)
    exact ⟨(i, j), hxi, y.property, hyj⟩
  · intro z hz
    obtain ⟨j, hzj⟩ := e₂.dstCover z hz
    let y := (e₂.iso j).equiv.symm ⟨z, hzj⟩
    obtain ⟨i, hyi⟩ := e₁.dstCover y.val (e₂.srcSubset j y.property)
    exact ⟨(i, j), hzj, hyi, y.property⟩
  · intro p
    have eL : BiregularIso ⟨X.arity, src p, hsrc p⟩ ⟨Y.arity, mid p, hmid p⟩ :=
      (e₁.iso p.1).restrict (hsrc p) (hmid p) (fun _ hx => hx.1) Set.inter_subset_left
        (fun x => ⟨fun hx => hx.2, fun hy => ⟨x.property, hy⟩⟩)
    have eR : BiregularIso ⟨Y.arity, mid p, hmid p⟩ ⟨Z.arity, dst p, hdst p⟩ :=
      (e₂.iso p.2).restrict (hmid p) (hdst p) Set.inter_subset_right (fun _ hz => hz.1)
        (fun y => by
          constructor
          · intro hy
            refine ⟨((e₂.iso p.2).equiv y).property, ?_⟩
            have hinv : (e₂.iso p.2).equiv.symm ((e₂.iso p.2).equiv y) = y :=
              (e₂.iso p.2).equiv.symm_apply_apply y
            change ((e₂.iso p.2).equiv.symm ((e₂.iso p.2).equiv y)).val ∈ mid p
            rw [hinv]
            exact hy
          · rintro ⟨_, hmy⟩
            have hinv : (e₂.iso p.2).equiv.symm ((e₂.iso p.2).equiv y) = y :=
              (e₂.iso p.2).equiv.symm_apply_apply y
            change ((e₂.iso p.2).equiv.symm ((e₂.iso p.2).equiv y)).val ∈ mid p at hmy
            rwa [hinv] at hmy)
    exact eL.trans eR

/-- Product of two piecewise biregular isomorphisms. -/
def prod {X₁ Y₁ X₂ Y₂ : Object k}
    (e₁ : PiecewiseBiregularIso X₁ Y₁) (e₂ : PiecewiseBiregularIso X₂ Y₂) :
    PiecewiseBiregularIso (product X₁ X₂) (product Y₁ Y₂) := by
  letI := e₁.finite
  letI := e₂.finite
  refine
    { index := e₁.index × e₂.index
      finite := inferInstance
      srcPiece := fun p =>
        {z | (fun i => z (Fin.castAdd X₂.arity i)) ∈ e₁.srcPiece p.1 ∧
          (fun j => z (Fin.natAdd X₁.arity j)) ∈ e₂.srcPiece p.2}
      dstPiece := fun p =>
        {z | (fun i => z (Fin.castAdd Y₂.arity i)) ∈ e₁.dstPiece p.1 ∧
          (fun j => z (Fin.natAdd Y₁.arity j)) ∈ e₂.dstPiece p.2}
      srcConstructible := fun p => (e₁.srcConstructible p.1).prod (e₂.srcConstructible p.2)
      dstConstructible := fun p => (e₁.dstConstructible p.1).prod (e₂.dstConstructible p.2)
      srcSubset := fun p z hz => ⟨e₁.srcSubset p.1 hz.1, e₂.srcSubset p.2 hz.2⟩
      dstSubset := fun p z hz => ⟨e₁.dstSubset p.1 hz.1, e₂.dstSubset p.2 hz.2⟩
      srcDisjoint := ?_
      dstDisjoint := ?_
      srcCover := fun z hz => by
        obtain ⟨i, hi⟩ := e₁.srcCover _ hz.1
        obtain ⟨j, hj⟩ := e₂.srcCover _ hz.2
        exact ⟨(i, j), hi, hj⟩
      dstCover := fun z hz => by
        obtain ⟨i, hi⟩ := e₁.dstCover _ hz.1
        obtain ⟨j, hj⟩ := e₂.dstCover _ hz.2
        exact ⟨(i, j), hi, hj⟩
      iso := fun p => (e₁.iso p.1).prod (e₂.iso p.2) }
  · intro p q hne
    apply Set.disjoint_left.mpr
    intro z hzp hzq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (e₂.srcDisjoint h2) hzp.2 hzq.2
    · exact Set.disjoint_left.mp (e₁.srcDisjoint h1) hzp.1 hzq.1
  · intro p q hne
    apply Set.disjoint_left.mpr
    intro z hzp hzq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (e₂.dstDisjoint h2) hzp.2 hzq.2
    · exact Set.disjoint_left.mp (e₁.dstDisjoint h1) hzp.1 hzq.1

end PiecewiseBiregularIso

/-! #### Positive presentation and Grothendieck ring `RealConstructible.K k` -/

section GrothendieckRing

variable {k : Type} [Field k]

/-- A constructible cut of `X`: an algebraically constructible subset `A ⊆ k^(X.arity)` splitting
`X` into `X ∩ A` and `X \ A`. -/
def ConstructibleCut (X Y Z : Object k) : Prop :=
  ∃ (A : Set (Fin X.arity → k)) (hA : IsAlgConstructible A),
    Y = X.inter A hA ∧ Z = X.sdiff A hA

/-- The positive scissor presentation of algebraically constructible sets over `k`, with piecewise
biregular isomorphisms, empty set, point, Cartesian products, and constructible cuts. -/
def presentation (k : Type) [Field k] : PositiveGrothendieck.Presentation (Object k) where
  iso X Y := Nonempty (PiecewiseBiregularIso X Y)
  empty := emptyObject k
  unit := pointObject k
  product := product
  scissor Y Z X E := ConstructibleCut X Y Z ∧ E = emptyObject k

/-- The positive Grothendieck semiring `K_+` of algebraically constructible sets over `k`. -/
abbrev KPlus (k : Type) [Field k] := PositiveGrothendieck.KPlus (presentation k)

/-- The Grothendieck ring of algebraically constructible sets over `k` with piecewise biregular
isomorphisms and constructible cuts.

For `k = ℝ`, this models the Grothendieck ring `K RVar` of real algebraic varieties in the sense of
[BCR]: every quasi-projective real algebraic variety is affine by
[BCR, Theorem 3.4.4], every Zariski-open subset of an affine real algebraic set is affine over `ℝ`,
and every algebraically constructible set is a finite disjoint union of Zariski-locally closed
subsets of `ℝ^n`. -/
abbrev K (k : Type) [Field k] := PositiveGrothendieck.KRing (presentation k)

/-- The class of an algebraically constructible set in the positive Grothendieck semiring
`KPlus k`. -/
def clsPlus (X : Object k) : KPlus k :=
  PositiveGrothendieck.of (presentation k) X

/-- The class of an algebraically constructible set in the Grothendieck ring `K k`. -/
def cls (X : Object k) : K k :=
  PositiveGrothendieck.ringOf (presentation k) X

/-- The canonical group-completion semiring homomorphism `KPlus k →+* K k`. -/
def completionHom (k : Type) [Field k] : KPlus k →+* K k :=
  PositiveGrothendieck.completionHom (presentation k)

@[simp]
theorem completionHom_clsPlus (X : Object k) : completionHom k (clsPlus X) = cls X := rfl

/-! #### Defining class relations in `KPlus k` and `K k` -/

theorem clsPlus_iso {X Y : Object k} (e : PiecewiseBiregularIso X Y) : clsPlus X = clsPlus Y :=
  PositiveGrothendieck.of_iso (presentation k) ⟨e⟩

theorem clsPlus_biregular {X Y : Object k} (e : BiregularIso X Y) : clsPlus X = clsPlus Y :=
  clsPlus_iso (PiecewiseBiregularIso.ofBiregular e)

@[simp]
theorem clsPlus_emptyObject (k : Type) [Field k] : clsPlus (emptyObject k) = 0 :=
  PositiveGrothendieck.of_empty (presentation k)

theorem clsPlus_empty (X : Object k) (h : X.domain = ∅) : clsPlus X = 0 :=
  (clsPlus_biregular (BiregularIso.isoEmpty h)).trans (clsPlus_emptyObject k)

theorem clsPlus_of_isEmpty (X : Object k) (h : IsEmpty X.domain) : clsPlus X = 0 :=
  clsPlus_empty X (Set.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩)

@[simp]
theorem clsPlus_pointObject (k : Type) [Field k] : clsPlus (pointObject k) = 1 :=
  PositiveGrothendieck.of_unit (presentation k)

theorem clsPlus_singleton (X : Object k) (x₀ : Fin X.arity → k) (h : X.domain = {x₀}) :
    clsPlus X = 1 :=
  (clsPlus_biregular (BiregularIso.isoPoint x₀ h)).trans (clsPlus_pointObject k)

theorem clsPlus_product (X Y : Object k) : clsPlus (product X Y) = clsPlus X * clsPlus Y :=
  PositiveGrothendieck.of_product (presentation k) X Y

theorem clsPlus_scissor {X Y Z : Object k} (h : ConstructibleCut X Y Z) :
    clsPlus X = clsPlus Y + clsPlus Z := by
  have hs := PositiveGrothendieck.of_scissor (presentation k)
    (show (presentation k).scissor Y Z X (emptyObject k) from ⟨h, rfl⟩)
  change clsPlus Y + clsPlus Z = clsPlus X + clsPlus (emptyObject k) at hs
  rw [clsPlus_emptyObject, add_zero] at hs
  exact hs.symm

theorem clsPlus_cut (X : Object k) (A : Set (Fin X.arity → k)) (hA : IsAlgConstructible A) :
    clsPlus X = clsPlus (X.inter A hA) + clsPlus (X.sdiff A hA) :=
  clsPlus_scissor ⟨A, hA, rfl, rfl⟩

theorem cls_iso {X Y : Object k} (e : PiecewiseBiregularIso X Y) : cls X = cls Y :=
  congrArg (completionHom k) (clsPlus_iso e)

theorem cls_biregular {X Y : Object k} (e : BiregularIso X Y) : cls X = cls Y :=
  cls_iso (PiecewiseBiregularIso.ofBiregular e)

@[simp]
theorem cls_emptyObject (k : Type) [Field k] : cls (emptyObject k) = 0 := by
  rw [← completionHom_clsPlus, clsPlus_emptyObject, map_zero]

theorem cls_empty (X : Object k) (h : X.domain = ∅) : cls X = 0 :=
  (cls_biregular (BiregularIso.isoEmpty h)).trans (cls_emptyObject k)

theorem cls_of_isEmpty (X : Object k) (h : IsEmpty X.domain) : cls X = 0 :=
  cls_empty X (Set.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩)

@[simp]
theorem cls_pointObject (k : Type) [Field k] : cls (pointObject k) = 1 := by
  rw [← completionHom_clsPlus, clsPlus_pointObject, map_one]

theorem cls_singleton (X : Object k) (x₀ : Fin X.arity → k) (h : X.domain = {x₀}) :
    cls X = 1 :=
  (cls_biregular (BiregularIso.isoPoint x₀ h)).trans (cls_pointObject k)

theorem cls_product (X Y : Object k) : cls (product X Y) = cls X * cls Y := by
  rw [← completionHom_clsPlus, clsPlus_product, map_mul]
  rfl

theorem cls_scissor {X Y Z : Object k} (h : ConstructibleCut X Y Z) :
    cls X = cls Y + cls Z := by
  rw [← completionHom_clsPlus, clsPlus_scissor h, map_add]
  rfl

theorem cls_cut (X : Object k) (A : Set (Fin X.arity → k)) (hA : IsAlgConstructible A) :
    cls X = cls (X.inter A hA) + cls (X.sdiff A hA) :=
  cls_scissor ⟨A, hA, rfl, rfl⟩

/-! #### Finite disjoint unions and constructible partitions -/

private theorem add_finite_disjoint_union {R : Type*} [CommSemiring R]
    (F : Object k → R)
    (hbireg : ∀ {X Y : Object k}, BiregularIso X Y → F X = F Y)
    (hempty : F (emptyObject k) = 0)
    (hcut : ∀ {X Y Z : Object k}, ConstructibleCut X Y Z → F X = F Y + F Z)
    {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (D : ι → Set (Fin n → k)) (hD : ∀ i ∈ s, IsAlgConstructible (D i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j)) :
    F ⟨n, ⋃ i ∈ s, D i, isAlgConstructible_biUnion s D hD⟩ =
      ∑ i ∈ s.attach, F ⟨n, D i.val, hD i.val i.property⟩ := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (⋃ i ∈ (∅ : Finset ι), D i) = ∅ := by simp
    rw [Finset.attach_empty, Finset.sum_empty]
    exact (hbireg (BiregularIso.isoEmpty he)).trans hempty
  | insert a s ha ih =>
    have hDa : IsAlgConstructible (D a) := hD a (Finset.mem_insert_self a s)
    have hDs : ∀ i ∈ s, IsAlgConstructible (D i) := fun i hi => hD i (Finset.mem_insert_of_mem hi)
    have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j) :=
      fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    let U : Object k := ⟨n, ⋃ i ∈ insert a s, D i, isAlgConstructible_biUnion (insert a s) D hD⟩
    have hUinter : (U.inter (D a) hDa).domain = D a := by
      ext x
      simp only [Object.inter, U, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert,
        exists_prop]
      exact ⟨fun h => h.2, fun h => ⟨⟨a, Or.inl rfl, h⟩, h⟩⟩
    have hUsdiff : (U.sdiff (D a) hDa).domain = ⋃ i ∈ s, D i := by
      ext x
      simp only [Object.sdiff, U, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_insert, exists_prop]
      constructor
      · rintro ⟨⟨i, rfl | his, hxi⟩, hxa⟩
        · exact False.elim (hxa hxi)
        · exact ⟨i, his, hxi⟩
      · rintro ⟨i, his, hxi⟩
        refine ⟨⟨i, Or.inr his, hxi⟩, fun hxa => ?_⟩
        have hne : i ≠ a := fun h => ha (h ▸ his)
        exact Set.disjoint_left.mp
          (hdisj i (Finset.mem_insert_of_mem his) a (Finset.mem_insert_self a s) hne) hxi hxa
    have hsplit : F U = F (U.inter (D a) hDa) + F (U.sdiff (D a) hDa) :=
      hcut ⟨D a, hDa, rfl, rfl⟩
    have h1 : F (U.inter (D a) hDa) = F ⟨n, D a, hDa⟩ :=
      hbireg (BiregularIso.ofEqDomain (U.inter (D a) hDa).constructible hDa hUinter)
    have h2 : F (U.sdiff (D a) hDa) = F ⟨n, ⋃ i ∈ s, D i, isAlgConstructible_biUnion s D hDs⟩ :=
      hbireg (BiregularIso.ofEqDomain (U.sdiff (D a) hDa).constructible
        (isAlgConstructible_biUnion s D hDs) hUsdiff)
    rw [hsplit, h1, h2, ih hDs hdisj_s]
    have hsum :
        (∑ i ∈ (insert a s).attach, F ⟨n, D i.val, hD i.val i.property⟩) =
          F ⟨n, D a, hDa⟩ + ∑ i ∈ s.attach, F ⟨n, D i.val, hDs i.val i.property⟩ := by
      let a' : {x // x ∈ insert a s} := ⟨a, Finset.mem_insert_self a s⟩
      have ha'_mem : a' ∈ (insert a s).attach := Finset.mem_attach _ a'
      rw [← Finset.add_sum_erase _ _ ha'_mem]
      congr 1
      symm
      refine Finset.sum_nbij (fun i => ⟨i.val, Finset.mem_insert_of_mem i.property⟩) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_erase.mpr
          ⟨fun h => ha (by
            have h' : i.val = a := congrArg (Subtype.val : {x // x ∈ insert a s} → ι) h
            rw [← h']
            exact i.property), Finset.mem_attach _ _⟩
      · intro i₁ _ i₂ _ h
        exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ insert a s} → ι) h)
      · intro j hj
        obtain ⟨hne, _⟩ := Finset.mem_erase.mp hj
        have hjs : j.val ∈ s := (Finset.mem_insert.mp j.property).resolve_left
          (fun h => hne (Subtype.ext h))
        exact ⟨⟨j.val, hjs⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · intro i _
        rfl
    exact hsum.symm

theorem clsPlus_disjoint_union {n : ℕ} {A B : Set (Fin n → k)}
    (hA : IsAlgConstructible A) (hB : IsAlgConstructible B) (hdisj : Disjoint A B) :
    clsPlus ⟨n, A ∪ B, hA.union hB⟩ = clsPlus ⟨n, A, hA⟩ + clsPlus ⟨n, B, hB⟩ := by
  let X : Object k := ⟨n, A ∪ B, hA.union hB⟩
  rw [clsPlus_cut X A hA]
  have h1 : (X.inter A hA).domain = A := Set.union_inter_cancel_left
  have h2 : (X.sdiff A hA).domain = B := by
    ext x
    simp only [Object.sdiff, X, Set.mem_sdiff, Set.mem_union]
    exact ⟨fun ⟨hx, hna⟩ => hx.resolve_left hna,
      fun hxb => ⟨Or.inr hxb, fun hxa => Set.disjoint_left.mp hdisj hxa hxb⟩⟩
  congr 1
  · exact clsPlus_biregular (BiregularIso.ofEqDomain (X.inter A hA).constructible hA h1)
  · exact clsPlus_biregular (BiregularIso.ofEqDomain (X.sdiff A hA).constructible hB h2)

theorem cls_disjoint_union {n : ℕ} {A B : Set (Fin n → k)}
    (hA : IsAlgConstructible A) (hB : IsAlgConstructible B) (hdisj : Disjoint A B) :
    cls ⟨n, A ∪ B, hA.union hB⟩ = cls ⟨n, A, hA⟩ + cls ⟨n, B, hB⟩ := by
  rw [← completionHom_clsPlus, clsPlus_disjoint_union hA hB hdisj, map_add]
  rfl

/-- Additivity of `clsPlus` over any finite disjoint constructible partition of `X`. -/
theorem clsPlus_partition (X : Object k) (P : ConstructiblePartition X) :
    let _ := P.finite
    clsPlus X = ∑ i, clsPlus (P.pieceObj i) := by
  let _ := P.finite
  have hcov : X.domain = ⋃ i ∈ (Finset.univ : Finset P.index), P.piece i := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨fun hx => P.cover x hx, fun ⟨i, hi⟩ => P.subset i hi⟩
  have h0 : clsPlus X =
      clsPlus ⟨X.arity, ⋃ i ∈ (Finset.univ : Finset P.index), P.piece i,
        isAlgConstructible_biUnion Finset.univ P.piece (fun i _ => P.constructible i)⟩ :=
    clsPlus_biregular (BiregularIso.ofEqDomain X.constructible
      (isAlgConstructible_biUnion Finset.univ P.piece (fun i _ => P.constructible i)) hcov)
  rw [h0, add_finite_disjoint_union clsPlus clsPlus_biregular (clsPlus_emptyObject k) clsPlus_scissor
    Finset.univ P.piece (fun i _ => P.constructible i) (fun i _ j _ hne => P.disjoint hne)]
  exact Finset.sum_attach Finset.univ (fun i => clsPlus (P.pieceObj i))

/-- Additivity of `cls` over any finite disjoint constructible partition of `X`. -/
theorem cls_partition (X : Object k) (P : ConstructiblePartition X) :
    let _ := P.finite
    cls X = ∑ i, cls (P.pieceObj i) := by
  let _ := P.finite
  have h := congrArg (completionHom k) (clsPlus_partition X P)
  simpa only [completionHom_clsPlus, map_sum] using h

/-! #### Universal property of `KPlus k` and `K k` -/

/-- A scissor-multiplicative invariant of algebraically constructible sets over `k` valued in a
commutative semiring `R`. -/
structure Invariant (k : Type) [Field k] (R : Type*) [CommSemiring R] where
  /-- The value assigned to each algebraically constructible set. -/
  toFun : Object k → R
  /-- Invariance under piecewise biregular isomorphisms. -/
  iso : ∀ {X Y : Object k}, PiecewiseBiregularIso X Y → toFun X = toFun Y
  /-- The empty set maps to `0`. -/
  empty : toFun (emptyObject k) = 0
  /-- The point `k^0` maps to `1`. -/
  unit : toFun (pointObject k) = 1
  /-- Cartesian products map to products in `R`. -/
  product : ∀ X Y : Object k, toFun (product X Y) = toFun X * toFun Y
  /-- Constructible cuts map to addition in `R`. -/
  scissor : ∀ {X Y Z : Object k}, ConstructibleCut X Y Z → toFun X = toFun Y + toFun Z

namespace Invariant

@[ext]
theorem ext {R : Type*} [CommSemiring R] {I J : Invariant k R}
    (h : ∀ X, I.toFun X = J.toFun X) : I = J := by
  cases I
  cases J
  congr
  exact funext h

/-- Build a `RealConstructible.Invariant` by checking invariance only under `BiregularIso`
(piecewise biregular invariance follows automatically from additivity over constructible cuts). -/
def ofBiregular {R : Type*} [CommSemiring R]
    (toFun : Object k → R)
    (biregular : ∀ {X Y : Object k}, BiregularIso X Y → toFun X = toFun Y)
    (empty : toFun (emptyObject k) = 0)
    (unit : toFun (pointObject k) = 1)
    (product : ∀ X Y : Object k, toFun (RealConstructible.product X Y) = toFun X * toFun Y)
    (scissor : ∀ {X Y Z : Object k}, ConstructibleCut X Y Z → toFun X = toFun Y + toFun Z) :
    Invariant k R where
  toFun := toFun
  iso := fun {X Y} e => by
    let _ := e.finite
    have hXcov : X.domain = ⋃ i ∈ (Finset.univ : Finset e.index), e.srcPiece i := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      exact ⟨fun hx => e.srcCover x hx, fun ⟨i, hi⟩ => e.srcSubset i hi⟩
    have hYcov : Y.domain = ⋃ i ∈ (Finset.univ : Finset e.index), e.dstPiece i := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      exact ⟨fun hy => e.dstCover y hy, fun ⟨i, hi⟩ => e.dstSubset i hi⟩
    have hX : toFun X = ∑ i : e.index, toFun ⟨X.arity, e.srcPiece i, e.srcConstructible i⟩ := by
      rw [biregular (BiregularIso.ofEqDomain X.constructible
          (isAlgConstructible_biUnion Finset.univ e.srcPiece (fun i _ => e.srcConstructible i))
          hXcov),
        add_finite_disjoint_union toFun biregular empty scissor Finset.univ e.srcPiece
          (fun i _ => e.srcConstructible i) (fun i _ j _ hne => e.srcDisjoint hne)]
      exact Finset.sum_attach Finset.univ
        (fun i => toFun ⟨X.arity, e.srcPiece i, e.srcConstructible i⟩)
    have hY : toFun Y = ∑ i : e.index, toFun ⟨Y.arity, e.dstPiece i, e.dstConstructible i⟩ := by
      rw [biregular (BiregularIso.ofEqDomain Y.constructible
          (isAlgConstructible_biUnion Finset.univ e.dstPiece (fun i _ => e.dstConstructible i))
          hYcov),
        add_finite_disjoint_union toFun biregular empty scissor Finset.univ e.dstPiece
          (fun i _ => e.dstConstructible i) (fun i _ j _ hne => e.dstDisjoint hne)]
      exact Finset.sum_attach Finset.univ
        (fun i => toFun ⟨Y.arity, e.dstPiece i, e.dstConstructible i⟩)
    rw [hX, hY]
    exact Finset.sum_congr rfl (fun i _ => biregular (e.iso i))
  empty := empty
  unit := unit
  product := product
  scissor := scissor

/-- Convert a `RealConstructible.Invariant` into a `PositiveGrothendieck.Invariant` for
`presentation k`. -/
def toPositive {R : Type*} [CommSemiring R] (I : Invariant k R) :
    PositiveGrothendieck.Invariant (presentation k) (R := R) where
  toFun := I.toFun
  iso h := h.elim I.iso
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor h := by
    rcases h with ⟨hcut, rfl⟩
    rw [I.empty, add_zero]
    exact (I.scissor hcut).symm

/-- Convert a `PositiveGrothendieck.Invariant` for `presentation k` into a
`RealConstructible.Invariant`. -/
def ofPositive {R : Type*} [CommSemiring R]
    (I : PositiveGrothendieck.Invariant (presentation k) (R := R)) : Invariant k R where
  toFun := I.toFun
  iso e := I.iso ⟨e⟩
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor hcut := by
    have hs := I.scissor (show (presentation k).scissor _ _ _ (emptyObject k) from ⟨hcut, rfl⟩)
    have hemp : I.toFun (emptyObject k) = 0 := I.empty
    rw [hemp, add_zero] at hs
    exact hs.symm

end Invariant

/-- Lift a scissor invariant valued in a commutative semiring `R` to a semiring homomorphism
`KPlus k →+* R`. -/
def liftPlus {R : Type*} [CommSemiring R] (I : Invariant k R) : KPlus k →+* R :=
  PositiveGrothendieck.lift (presentation k) I.toPositive

@[simp]
theorem liftPlus_clsPlus {R : Type*} [CommSemiring R] (I : Invariant k R) (X : Object k) :
    liftPlus I (clsPlus X) = I.toFun X :=
  PositiveGrothendieck.lift_of (presentation k) I.toPositive X

/-- Two semiring homomorphisms out of `KPlus k` agree as soon as they agree on all classes
`clsPlus X`. -/
theorem homPlus_ext {R : Type*} [CommSemiring R] {F G : KPlus k →+* R}
    (h : ∀ X : Object k, F (clsPlus X) = G (clsPlus X)) : F = G :=
  PositiveGrothendieck.hom_ext (presentation k) h

/-- Universal property of the positive Grothendieck semiring `KPlus k`. -/
def universalEquivPlus {R : Type*} [CommSemiring R] : Invariant k R ≃ (KPlus k →+* R) where
  toFun := liftPlus
  invFun F :=
    { toFun := fun X => F (clsPlus X)
      iso := fun e => congrArg F (clsPlus_iso e)
      empty := by rw [clsPlus_emptyObject, map_zero]
      unit := by rw [clsPlus_pointObject, map_one]
      product := fun X Y => by rw [clsPlus_product, map_mul]
      scissor := fun h => by rw [clsPlus_scissor h, map_add] }
  left_inv I := by
    apply Invariant.ext
    intro X
    exact liftPlus_clsPlus I X
  right_inv F := by
    apply homPlus_ext
    intro X
    exact liftPlus_clsPlus _ X

/-- Lift a scissor invariant valued in a commutative ring `R` to a ring homomorphism
`K k →+* R`. -/
def lift {R : Type*} [CommRing R] (I : Invariant k R) : K k →+* R :=
  PositiveGrothendieck.ringUniversalEquiv (presentation k) I.toPositive

@[simp]
theorem lift_cls {R : Type*} [CommRing R] (I : Invariant k R) (X : Object k) :
    lift I (cls X) = I.toFun X :=
  PositiveGrothendieck.ringUniversalEquiv_of (presentation k) I.toPositive X

/-- Two ring homomorphisms out of `K k` agree as soon as they agree on all classes `cls X`. -/
theorem hom_ext {R : Type*} [CommRing R] {F G : K k →+* R}
    (h : ∀ X : Object k, F (cls X) = G (cls X)) : F = G := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro x
  have hplus : F.comp (completionHom k) = G.comp (completionHom k) :=
    homPlus_ext h
  exact DFunLike.congr_fun hplus x

/-- Universal property of the Grothendieck ring `RealConstructible.K k`. -/
def universalEquiv {R : Type*} [CommRing R] : Invariant k R ≃ (K k →+* R) where
  toFun := lift
  invFun F :=
    { toFun := fun X => F (cls X)
      iso := fun e => congrArg F (cls_iso e)
      empty := by rw [cls_emptyObject, map_zero]
      unit := by rw [cls_pointObject, map_one]
      product := fun X Y => by rw [cls_product, map_mul]
      scissor := fun h => by rw [cls_scissor h, map_add] }
  left_inv I := by
    apply Invariant.ext
    intro X
    exact lift_cls I X
  right_inv F := by
    apply hom_ext
    intro X
    exact lift_cls _ X

/-- Every element of `KPlus k` is a finite sum of classes `clsPlus X`. -/
theorem exists_eq_sum_clsPlus (a : KPlus k) :
    ∃ (n : ℕ) (X : Fin n → Object k), a = ∑ i, clsPlus (X i) := by
  obtain ⟨p, rfl⟩ := (PositiveGrothendieck.congruence (presentation k)).mk'_surjective a
  induction p using MvPolynomial.induction_on with
  | C m =>
    refine ⟨m, fun _ => pointObject k, ?_⟩
    have hm : MvPolynomial.C m = (m : MvPolynomial (Object k) ℕ) := map_natCast MvPolynomial.C m
    change PositiveGrothendieck.quotientHom (presentation k) (MvPolynomial.C m) = _
    rw [hm, map_natCast]
    simp [clsPlus_pointObject]
  | add p q ihp ihq =>
    obtain ⟨n₁, X₁, hp⟩ := ihp
    obtain ⟨n₂, X₂, hq⟩ := ihq
    refine ⟨n₁ + n₂, Fin.append X₁ X₂, ?_⟩
    rw [map_add, hp, hq, Fin.sum_univ_add]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  | mul_X p Y ihp =>
    obtain ⟨n₁, X₁, hp⟩ := ihp
    refine ⟨n₁, fun i => product (X₁ i) Y, ?_⟩
    rw [map_mul, hp]
    change (∑ i, clsPlus (X₁ i)) * clsPlus Y = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (clsPlus_product (X₁ i) Y).symm)

/-- The classes `cls X` generate `RealConstructible.K k` as an additive group. -/
theorem addSubgroup_closure_cls_eq_top (k : Type) [Field k] :
    AddSubgroup.closure (Set.range (cls (k := k))) = ⊤ := by
  let H : AddSubgroup (K k) := AddSubgroup.closure (Set.range (cls (k := k)))
  have hof : ∀ a : KPlus k, completionHom k a ∈ H := fun a => by
    obtain ⟨n, X, rfl⟩ := exists_eq_sum_clsPlus a
    rw [map_sum]
    exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨X i, rfl⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  exact H.sub_mem (hof a) (hof b)

/-- A ring homomorphism `F : R →+* RealConstructible.K k` is surjective as soon as every
constructible-set class `cls X` lies in its range. -/
theorem surjective_of_cls_mem_range {R : Type*} [CommRing R] (F : R →+* K k)
    (h : ∀ X : Object k, cls X ∈ F.range) : Function.Surjective F := by
  have htop : F.range.toAddSubgroup = ⊤ := by
    rw [eq_top_iff, ← addSubgroup_closure_cls_eq_top k, AddSubgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    exact h X
  intro z
  have hz : z ∈ F.range.toAddSubgroup := by
    rw [htop]
    trivial
  exact hz

end GrothendieckRing

end RealConstructible

end MotivicMilnor.Section3
