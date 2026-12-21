import MilnorSection3.KummerReal
import FubiniTheorems.Decomposition.DiagonalConstructibleRing
import FubiniTheorems.Decomposition.DiagonalFinitePartitions
import HilbertMathlib.Foundation.Grothendieck.PositivePresentation
import HilbertMathlib.Foundation.Grothendieck.PositiveCompletion

/-!
# Section 3 · Dihedral constructible sets and their raw Grothendieck ring

Formalization of dihedral constructible objects (`DihedralConstructible.Object`), simultaneous
conjugation-invariant constructible isomorphisms (`DihedralConstructible.Iso`), and their raw
Grothendieck semiring and ring (`DihedralConstructible.KPlus`, `DihedralConstructible.Raw`).

This is the constructible middle ring in the real realization chain for the homomorphism `Θ` at the
start of Section 3.3 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

Concretely, this module constructs:

* `tupleConj` (an alias for `complexTupleConj`, coordinatewise complex conjugation on `ℂ^n`) and
  the predicate `ConjInvariant` of conjugation-invariant subsets of `ℂ^n`;
* `DihedralConstructible.Object`: a `DiagonalConstructible.Object` (carrying an arity `n`, rational
  weights `q : Fin n → ℚ`, a `ℂ`-constructible domain `D ⊆ ℂ^n`, and `RationalInvariant q D`) whose
  domain is also `ConjInvariant`;
* `DihedralConstructible.Iso X Y`: a `DiagonalConstructible.Iso X.rot Y.rot` whose framed bijection
  graph in `ℂ^{n + m}` is `ConjInvariant`, together with the equivariance characterization
  `DihedralConstructible.graph_conj_iff`, reflexivity, symmetry, empty isomorphisms, and
  compatibility with the finite dihedral action `deltaNWeightedAction` and real constructibility
  `IsRealConstructible` from `KummerReal.lean`;
* unit, empty object, products, invariant cuts and complements, and finite unions;
* the positive scissor presentation `DihedralConstructible.presentation`, the positive Grothendieck
  semiring `DihedralConstructible.KPlus`, and the raw Grothendieck ring
  `DihedralConstructible.Raw`, with class maps `clsPlus` and `cls`, universal properties
  (`Invariant`, `liftPlus`, `lift`, `homPlus_ext`, `hom_ext`, `universalEquivPlus`,
  `universalEquiv`), and finite-partition additivity (`finite_partition_class`);
* the forgetful ring homomorphism
  `DihedralConstructible.forgetReal : DihedralConstructible.Raw →+* DiagonalConstructible.Ring`
  dropping the real structure, and the pullback adapter `Invariant.ofDiagonal`.

## Namespace conventions

* `tupleConj` and `ConjInvariant` live in `MotivicMilnor.Section3`.
* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Theta.DihedralConstructible`.
* The dihedral constructible category and Grothendieck ring API live in
  `MotivicMilnor.Section3.DihedralConstructible`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open SpecialTransformations.Section4

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace MotivicMilnor.Section3

/-! ### Coordinatewise complex conjugation and conjugation invariance -/

/-- Coordinatewise complex conjugation on `ℂ^n` (`Fin n → ℂ`), definitionally identical to
`complexTupleConj` from `KummerReal.lean`. -/
abbrev tupleConj {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ :=
  complexTupleConj x

@[simp]
theorem tupleConj_apply {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    tupleConj x i = Complex.conjAe (x i) := rfl

@[simp]
theorem tupleConj_conj {n : ℕ} (x : Fin n → ℂ) :
    tupleConj (tupleConj x) = x :=
  complexTupleConj_conj x

theorem tupleConj_involutive {n : ℕ} : Function.Involutive (tupleConj (n := n)) :=
  tupleConj_conj

theorem tupleConj_append {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) :
    tupleConj (Fin.append x y) = Fin.append (tupleConj x) (tupleConj y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- A subset `D ⊆ ℂ^n` is conjugation-invariant if `tupleConj x ∈ D ↔ x ∈ D` for all `x ∈ ℂ^n`. -/
def ConjInvariant {n : ℕ} (D : Set (Fin n → ℂ)) : Prop :=
  ∀ x, tupleConj x ∈ D ↔ x ∈ D

namespace Theta.DihedralConstructible

theorem conjInvariant_of_closed {n : ℕ} {D : Set (Fin n → ℂ)}
    (h : ∀ x ∈ D, tupleConj x ∈ D) : ConjInvariant D := fun x =>
  ⟨fun hx => by simpa only [tupleConj_conj] using h (tupleConj x) hx, h x⟩

theorem conjInvariant_univ {n : ℕ} : ConjInvariant (Set.univ : Set (Fin n → ℂ)) :=
  fun _ => Iff.rfl

theorem conjInvariant_empty {n : ℕ} : ConjInvariant (∅ : Set (Fin n → ℂ)) :=
  fun _ => Iff.rfl

theorem conjInvariant_inter {n : ℕ} {D E : Set (Fin n → ℂ)}
    (hD : ConjInvariant D) (hE : ConjInvariant E) : ConjInvariant (D ∩ E) :=
  fun x => and_congr (hD x) (hE x)

theorem conjInvariant_union {n : ℕ} {D E : Set (Fin n → ℂ)}
    (hD : ConjInvariant D) (hE : ConjInvariant E) : ConjInvariant (D ∪ E) :=
  fun x => or_congr (hD x) (hE x)

theorem conjInvariant_compl {n : ℕ} {D : Set (Fin n → ℂ)}
    (hD : ConjInvariant D) : ConjInvariant Dᶜ :=
  fun x => not_congr (hD x)

theorem conjInvariant_sdiff {n : ℕ} {D E : Set (Fin n → ℂ)}
    (hD : ConjInvariant D) (hE : ConjInvariant E) : ConjInvariant (D \ E) :=
  fun x => and_congr (hD x) (not_congr (hE x))

theorem conjInvariant_product {n m : ℕ} {D : Set (Fin n → ℂ)} {E : Set (Fin m → ℂ)}
    (hD : ConjInvariant D) (hE : ConjInvariant E) :
    ConjInvariant (tupleProductSet D E) := fun z => by
  change (fun i => tupleConj z (Fin.castAdd m i)) ∈ D ∧
      (fun j => tupleConj z (Fin.natAdd n j)) ∈ E ↔
    (fun i => z (Fin.castAdd m i)) ∈ D ∧ (fun j => z (Fin.natAdd n j)) ∈ E
  exact and_congr (hD (fun i => z (Fin.castAdd m i))) (hE (fun j => z (Fin.natAdd n j)))

theorem conjInvariant_finset_sup {n : ℕ} {I : Type} (s : Finset I)
    (D : I → Set (Fin n → ℂ)) (hD : ∀ i, ConjInvariant (D i)) :
    ConjInvariant (s.sup D) := fun x => by
  rw [DiagonalConstructible.finsetSup_mem, DiagonalConstructible.finsetSup_mem]
  exact exists_congr (fun i => and_congr Iff.rfl (hD i x))

/-- Coordinate swap `Fin (m + n) → Fin (n + m)` exchanging the two blocks of an appended tuple. -/
def swapIndex (n m : ℕ) : Fin (m + n) → Fin (n + m) :=
  Fin.addCases (fun j => Fin.natAdd n j) (fun i => Fin.castAdd m i)

theorem swapIndex_castAdd (n m : ℕ) (j : Fin m) :
    swapIndex n m (Fin.castAdd n j) = Fin.natAdd n j :=
  Fin.addCases_left j

theorem swapIndex_natAdd (n m : ℕ) (i : Fin n) :
    swapIndex n m (Fin.natAdd m i) = Fin.castAdd m i :=
  Fin.addCases_right i

theorem swapIndex_involutive (n m : ℕ) (k : Fin (m + n)) :
    swapIndex m n (swapIndex n m k) = k := by
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k
  · rw [swapIndex_castAdd, swapIndex_natAdd]
  · rw [swapIndex_natAdd, swapIndex_castAdd]

theorem framedEquivGraph_symm_eq_preimage {n m : ℕ}
    {X : Set (Fin n → ℂ)} {Y : Set (Fin m → ℂ)} (e : X ≃ Y) :
    framedEquivGraph Y X e.symm =
      {z : Fin (m + n) → ℂ | (z ∘ swapIndex m n) ∈ framedEquivGraph X Y e} := by
  ext z
  simp only [framedEquivGraph, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hx⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · funext i
      simpa only [Function.comp_apply, swapIndex_castAdd] using congrFun hx i
    · rw [e.apply_symm_apply]
      funext j
      simpa only [Function.comp_apply, swapIndex_natAdd] using congrFun hy j
  · rintro ⟨x, hx, hy⟩
    refine ⟨e x, ?_, ?_⟩
    · funext j
      simpa only [Function.comp_apply, swapIndex_natAdd] using congrFun hy j
    · rw [e.symm_apply_apply]
      funext i
      simpa only [Function.comp_apply, swapIndex_castAdd] using congrFun hx i

theorem framedEquivGraph_refl_eq {n : ℕ} (X : Set (Fin n → ℂ)) :
    framedEquivGraph X X (Equiv.refl X) =
      {z : Fin (n + n) → ℂ | (fun i => z (Fin.castAdd n i)) ∈ X} ∩
        ⋂ i : Fin n, {z : Fin (n + n) → ℂ | z (Fin.castAdd n i) = z (Fin.natAdd n i)} := by
  ext z
  simp only [framedEquivGraph, Equiv.refl_apply, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨hx ▸ x.property, fun i => ?_⟩
    exact (congrFun hx i).trans (congrFun hy i).symm
  · rintro ⟨hx, heq⟩
    refine ⟨⟨fun i => z (Fin.castAdd n i), hx⟩, rfl, ?_⟩
    funext i
    exact (heq i).symm

theorem definable_coord_eq {n : ℕ} (i j : Fin n) :
    (Set.univ : Set ℂ).Definable Language.ring {z : Fin n → ℂ | z i = z j} := by
  have hsub : (Set.univ : Set ℂ).DefinableFun Language.ring (fun z : Fin n → ℂ => z i - z j) := by
    let negj : Language.ring.Term (Fin n) := Term.func FirstOrder.ringFunc.neg ![Term.var j]
    let t : Language.ring.Term (Fin n) := Term.func FirstOrder.ringFunc.add ![Term.var i, negj]
    have hreal : ∀ z : Fin n → ℂ, t.realize z = z i - z j := fun z => by
      change Structure.funMap (L := Language.ring) FirstOrder.ringFunc.add
        (fun k => (![Term.var i, negj] k).realize z) = _
      rw [FirstOrder.Ring.CompatibleRing.funMap_add]
      have hneg : negj.realize z = -z j := by
        change Structure.funMap (L := Language.ring) FirstOrder.ringFunc.neg
          (fun k => (![Term.var j] k).realize z) = -z j
        rw [FirstOrder.Ring.CompatibleRing.funMap_neg]
        rfl
      simp [hneg, sub_eq_add_neg]
    have ht := Set.DefinableFun.of_empty (A := (Set.univ : Set ℂ)) t.definableFun_realize
    convert ht using 1
    funext z
    exact (hreal z).symm
  have h0 := hsub.ofPred_eq_const (Set.mem_univ (0 : ℂ))
  convert h0 using 1
  ext z
  simp [sub_eq_zero]

end Theta.DihedralConstructible

/-! ### Dihedral constructible objects and isomorphisms -/

namespace DihedralConstructible

open Theta.DihedralConstructible

/-- A dihedral constructible object: a `DiagonalConstructible.Object` (arity `n`, rational weights
`q : Fin n → ℚ`, `ℂ`-constructible domain `D ⊆ ℂ^n` invariant under the diagonal `μ̂`-action of
weight `q`) whose domain is also invariant under coordinatewise complex conjugation. -/
structure Object where
  /-- The underlying complex diagonal constructible object with its `μ̂`-action. -/
  rot : DiagonalConstructible.Object
  /-- Conjugation invariance of the domain. -/
  real : ConjInvariant rot.domain

/-- A dihedral constructible isomorphism: a `DiagonalConstructible.Iso` whose framed bijection
graph is invariant under coordinatewise complex conjugation. -/
structure Iso (X Y : Object) where
  /-- The underlying `μ̂`-equivariant constructible isomorphism. -/
  rot : DiagonalConstructible.Iso X.rot Y.rot
  /-- Conjugation invariance of the simultaneous graph in `ℂ^{n + m}`. -/
  realGraph : ConjInvariant
    (framedEquivGraph X.rot.domain Y.rot.domain rot.equiv)

/-- Conjugation invariance of the framed bijection graph is equivalent to the bijection commuting
with coordinatewise complex conjugation. -/
theorem graph_conj_iff (X Y : Object)
    (f : DiagonalConstructible.Iso X.rot Y.rot) :
    ConjInvariant (framedEquivGraph X.rot.domain Y.rot.domain f.equiv) ↔
      ∀ x : X.rot.domain,
        (f.equiv ⟨tupleConj x.val, (X.real x.val).mpr x.property⟩).val =
          tupleConj (f.equiv x).val := by
  constructor
  · intro hG x
    have hmem : Fin.append x.val (f.equiv x).val ∈
        framedEquivGraph X.rot.domain Y.rot.domain f.equiv :=
      (framedEquivGraph_append_mem X.rot.domain Y.rot.domain f.equiv x (f.equiv x)).mpr rfl
    have hconj := (hG _).mpr hmem
    rw [tupleConj_append] at hconj
    let x' : X.rot.domain := ⟨tupleConj x.val, (X.real x.val).mpr x.property⟩
    let y' : Y.rot.domain := ⟨tupleConj (f.equiv x).val, (Y.real (f.equiv x).val).mpr (f.equiv x).property⟩
    have heq : f.equiv x' = y' :=
      (framedEquivGraph_append_mem X.rot.domain Y.rot.domain f.equiv x' y').mp hconj
    exact congrArg Subtype.val heq
  · intro hcomm
    apply conjInvariant_of_closed
    intro z hz
    obtain ⟨x, hx, hy⟩ := hz
    refine ⟨⟨tupleConj x.val, (X.real x.val).mpr x.property⟩, ?_, ?_⟩
    · funext i
      exact congrArg (starRingEnd ℂ) (congrFun hx i)
    · rw [hcomm x]
      funext j
      exact congrArg (starRingEnd ℂ) (congrFun hy j)

/-- Construct a `DihedralConstructible.Iso` from a `DiagonalConstructible.Iso` that commutes
pointwise with coordinatewise complex conjugation. -/
def Iso.ofComm {X Y : Object} (f : DiagonalConstructible.Iso X.rot Y.rot)
    (hcomm : ∀ x : X.rot.domain,
      (f.equiv ⟨tupleConj x.val, (X.real x.val).mpr x.property⟩).val =
        tupleConj (f.equiv x).val) : Iso X Y :=
  ⟨f, (graph_conj_iff X Y f).mpr hcomm⟩

/-- Identity dihedral constructible isomorphism. -/
def Iso.refl (X : Object) : Iso X X where
  rot :=
    { equiv := Equiv.refl X.rot.domain
      graph_definable := by
        rw [framedEquivGraph_refl_eq]
        exact (X.rot.definable.preimage_comp (Fin.castAdd X.rot.arity)).inter
          (Set.definable_iInter_of_finite (fun i =>
            definable_coord_eq (Fin.castAdd X.rot.arity i) (Fin.natAdd X.rot.arity i)))
      graph_invariant := fun η z => by
        rw [framedEquivGraph_refl_eq]
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        have hcast : (fun i => rationalAction (Fin.append X.rot.weights X.rot.weights) η z
            (Fin.castAdd X.rot.arity i)) =
            rationalAction X.rot.weights η (fun i => z (Fin.castAdd X.rot.arity i)) := by
          funext i; simp [rationalAction, Fin.append_left]
        rw [hcast, X.rot.invariant]
        refine and_congr Iff.rfl (forall_congr' fun i => ?_)
        simp only [rationalAction, Fin.append_left, Fin.append_right]
        exact mul_right_inj' (Units.ne_zero _) }
  realGraph := by
    apply (graph_conj_iff X X _).mpr
    intro x
    rfl

/-- Inverse of a dihedral constructible isomorphism. -/
def Iso.symm {X Y : Object} (e : Iso X Y) : Iso Y X where
  rot :=
    { equiv := e.rot.equiv.symm
      graph_definable := by
        rw [framedEquivGraph_symm_eq_preimage]
        exact e.rot.graph_definable.preimage_comp (swapIndex Y.rot.arity X.rot.arity)
      graph_invariant := fun η z => by
        rw [framedEquivGraph_symm_eq_preimage]
        simp only [Set.mem_ofPred_eq]
        have hcomp : rationalAction (Fin.append Y.rot.weights X.rot.weights) η z ∘
            swapIndex Y.rot.arity X.rot.arity =
            rationalAction (Fin.append X.rot.weights Y.rot.weights) η
              (z ∘ swapIndex Y.rot.arity X.rot.arity) := by
          funext i
          refine Fin.addCases (fun j => ?_) (fun k => ?_) i
          · simp [rationalAction, swapIndex_castAdd, Fin.append_left, Fin.append_right]
          · simp [rationalAction, swapIndex_natAdd, Fin.append_left, Fin.append_right]
        rw [hcomp]
        exact e.rot.graph_invariant η (z ∘ swapIndex Y.rot.arity X.rot.arity) }
  realGraph := fun z => by
    rw [framedEquivGraph_symm_eq_preimage]
    simp only [Set.mem_ofPred_eq]
    have hcomp : tupleConj z ∘ swapIndex Y.rot.arity X.rot.arity =
        tupleConj (z ∘ swapIndex Y.rot.arity X.rot.arity) := rfl
    rw [hcomp]
    exact e.realGraph (z ∘ swapIndex Y.rot.arity X.rot.arity)

/-! ### Connection with `KummerReal`: finite `δ_N`-action and real constructibility -/

/-- At any common denominator `N` with `X.rot.weights i = a i / N`, the domain of a dihedral
constructible object `X` is invariant under the finite dihedral action `deltaNWeightedAction N a`
of `KummerReal.lean`. -/
theorem Object.deltaN_invariant (X : Object) (N : ℕ+) (a : Fin X.rot.arity → ℤ)
    (hq : ∀ i, X.rot.weights i = (a i : ℚ) / (N : ℕ)) (g : deltaN N)
    (x : Fin X.rot.arity → ℂ) :
    deltaNWeightedAction N a g x ∈ X.rot.domain ↔ x ∈ X.rot.domain := by
  have hmu : FiniteInvariant N a X.rot.domain :=
    (rationalInvariant_iff_finite N a X.rot.domain).mp (by simpa only [← funext hq] using X.rot.invariant)
  rcases Dihedral.galComplex_eq_one_or_conj g.right with hr | hr
  · have h : deltaNWeightedAction N a g x = weightedAction a g.left.val x := by
      funext i
      rw [deltaNWeightedAction_apply, hr]
      simp [weightedAction, Units.val_zpow_eq_zpow_val]
    rw [h]
    exact hmu g.left x
  · have h : deltaNWeightedAction N a g x = weightedAction a g.left.val (tupleConj x) := by
      funext i
      rw [deltaNWeightedAction_apply, hr]
      simp [weightedAction, Units.val_zpow_eq_zpow_val]
    rw [h, hmu g.left, X.real x]

/-- By Galois descent `ℂ → ℝ` (`galois_descent_complex_to_real`), the domain of every dihedral
constructible object is defined by real polynomial equations (`IsRealConstructible`). -/
theorem Object.isRealConstructible (X : Object) : IsRealConstructible X.rot.domain :=
  galois_descent_complex_to_real X.rot.domain
    ((KummerReal.isComplexConstructible_iff_definable X.rot.domain).mpr X.rot.definable)
    X.real

/-- The domain of every dihedral constructible object is `ℝ`-definable in `(ℂ, Language.ring)`. -/
theorem Object.realDefinable (X : Object) :
    (Complex.ofRealHom.fieldRange : Set ℂ).Definable Language.ring X.rot.domain :=
  (KummerReal.isRealConstructible_iff_definable X.rot.domain).mp X.isRealConstructible

/-! ### Operations: unit, empty, sets, products, cuts, and finite unions -/

/-- The unit dihedral constructible object `ℂ^0 = {0}` with trivial action. -/
def unit : Object where
  rot := DiagonalConstructible.unit
  real := conjInvariant_univ

/-- The canonical empty dihedral constructible object (empty subset of `ℂ^0`). -/
def emptyObject : Object where
  rot := DiagonalConstructible.ofSet (n := 0) Fin.elim0 ∅ Set.definable_empty (fun _ _ => Iff.rfl)
  real := conjInvariant_empty

/-- Any dihedral constructible object with empty domain is isomorphic to `emptyObject`. -/
def isoEmptyOfEmpty (X : Object) (hX : X.rot.domain = ∅) : Iso X emptyObject := by
  have hEmptyX : IsEmpty X.rot.domain := Set.isEmpty_coe_sort.mpr hX
  have hEmpty0 : IsEmpty emptyObject.rot.domain := Set.isEmpty_coe_sort.mpr rfl
  let e : X.rot.domain ≃ emptyObject.rot.domain := Equiv.equivOfIsEmpty _ _
  have hGraph : framedEquivGraph X.rot.domain emptyObject.rot.domain e = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨x, _, _⟩
    exact hEmptyX.false x
  refine ⟨⟨e, ?_, ?_⟩, ?_⟩
  · rw [hGraph]; exact Set.definable_empty
  · rw [hGraph]; exact fun _ _ => Iff.rfl
  · rw [hGraph]; exact conjInvariant_empty

/-- Construct a dihedral constructible object from rational weights and a definable, rotation- and
conjugation-invariant subset of `ℂ^n`. -/
def ofSet {n : ℕ} (q : Fin n → ℚ) (D : Set (Fin n → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant q D) (hcD : ConjInvariant D) : Object where
  rot := DiagonalConstructible.ofSet q D hD hiD
  real := hcD

/-- Product of two dihedral constructible objects, with appended rational weights and coordinatewise
complex conjugation. -/
def product (X Y : Object) : Object where
  rot := DiagonalConstructible.product X.rot Y.rot
  real := conjInvariant_product X.real Y.real

/-- Intersection cut of a dihedral constructible object by a definable, rotation- and
conjugation-invariant subset `D ⊆ ℂ^n`. -/
def cut (X : Object) (D : Set (Fin X.rot.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.rot.weights D) (hcD : ConjInvariant D) : Object where
  rot := DiagonalConstructible.cut X.rot D hD hiD
  real := conjInvariant_inter X.real hcD

/-- Complementary cut `X \ D` of a dihedral constructible object by a definable, rotation- and
conjugation-invariant subset `D ⊆ ℂ^n`. -/
def outside (X : Object) (D : Set (Fin X.rot.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.rot.weights D) (hcD : ConjInvariant D) : Object where
  rot := DiagonalConstructible.outside X.rot D hD hiD
  real := conjInvariant_sdiff X.real hcD

/-- Finite union of definable, rotation- and conjugation-invariant subsets of `ℂ^n` with common
rational weights `q`. -/
def finiteUnion {n : ℕ} {I : Type} (q : Fin n → ℚ) (s : Finset I)
    (D : I → Set (Fin n → ℂ))
    (hD : ∀ i, (Set.univ : Set ℂ).Definable Language.ring (D i))
    (hiD : ∀ i, RationalInvariant q (D i))
    (hcD : ∀ i, ConjInvariant (D i)) : Object where
  rot := DiagonalConstructible.finiteUnion q s D hD hiD
  real := conjInvariant_finset_sup s D hcD

/-! ### Positive presentation, Grothendieck semiring `KPlus`, and raw ring `Raw` -/

/-- An invariant constructible scissor cut `X = (X ∩ D) ⊔ (X \ D)` of a dihedral constructible
object. -/
def Scissor (X Y Z : Object) : Prop :=
  ∃ (D : Set (Fin X.rot.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.rot.weights D)
    (hcD : ConjInvariant D),
    Y = cut X D hD hiD hcD ∧ Z = outside X D hD hiD hcD

/-- The positive scissor presentation of dihedral constructible objects. -/
def presentation : PositiveGrothendieck.Presentation Object where
  iso X Y := Nonempty (Iso X Y)
  empty := emptyObject
  unit := unit
  product := product
  scissor Y Z X E := Scissor X Y Z ∧ E = emptyObject

/-- The positive Grothendieck semiring of dihedral constructible sets. -/
abbrev KPlus := PositiveGrothendieck.KPlus presentation

/-- The raw Grothendieck ring of dihedral constructible sets,
groupifying `DihedralConstructible.presentation`. -/
abbrev Raw := PositiveGrothendieck.KRing presentation

/-- The class of a dihedral constructible object in `KPlus`. -/
def clsPlus (X : Object) : KPlus :=
  PositiveGrothendieck.of presentation X

/-- The class of a dihedral constructible object in `Raw`. -/
def cls (X : Object) : Raw :=
  PositiveGrothendieck.ringOf presentation X

/-- The canonical group-completion semiring homomorphism `KPlus →+* Raw`. -/
def completionHom : KPlus →+* Raw :=
  PositiveGrothendieck.completionHom presentation

@[simp]
theorem completionHom_clsPlus (X : Object) : completionHom (clsPlus X) = cls X := rfl

/-! ### Defining class relations in `KPlus` and `Raw` -/

theorem clsPlus_iso {X Y : Object} (e : Iso X Y) : clsPlus X = clsPlus Y :=
  PositiveGrothendieck.of_iso presentation ⟨e⟩

@[simp]
theorem clsPlus_emptyObject : clsPlus emptyObject = 0 :=
  PositiveGrothendieck.of_empty presentation

theorem clsPlus_empty (X : Object) (hX : X.rot.domain = ∅) : clsPlus X = 0 :=
  (clsPlus_iso (isoEmptyOfEmpty X hX)).trans clsPlus_emptyObject

@[simp]
theorem clsPlus_unit : clsPlus unit = 1 :=
  PositiveGrothendieck.of_unit presentation

theorem clsPlus_product (X Y : Object) : clsPlus (product X Y) = clsPlus X * clsPlus Y :=
  PositiveGrothendieck.of_product presentation X Y

theorem clsPlus_scissor (X : Object) (D : Set (Fin X.rot.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.rot.weights D) (hcD : ConjInvariant D) :
    clsPlus X = clsPlus (cut X D hD hiD hcD) + clsPlus (outside X D hD hiD hcD) := by
  have hs := PositiveGrothendieck.of_scissor presentation
    (show presentation.scissor (cut X D hD hiD hcD) (outside X D hD hiD hcD) X emptyObject from
      ⟨⟨D, hD, hiD, hcD, rfl, rfl⟩, rfl⟩)
  change clsPlus (cut X D hD hiD hcD) + clsPlus (outside X D hD hiD hcD) =
    clsPlus X + clsPlus emptyObject at hs
  rw [clsPlus_emptyObject, add_zero] at hs
  exact hs.symm

theorem cls_iso {X Y : Object} (e : Iso X Y) : cls X = cls Y :=
  congrArg completionHom (clsPlus_iso e)

@[simp]
theorem cls_emptyObject : cls emptyObject = 0 := by
  rw [← completionHom_clsPlus, clsPlus_emptyObject, map_zero]

theorem cls_empty (X : Object) (hX : X.rot.domain = ∅) : cls X = 0 :=
  (cls_iso (isoEmptyOfEmpty X hX)).trans cls_emptyObject

@[simp]
theorem cls_unit : cls unit = 1 := by
  rw [← completionHom_clsPlus, clsPlus_unit, map_one]

theorem cls_product (X Y : Object) : cls (product X Y) = cls X * cls Y :=
  (congrArg completionHom (clsPlus_product X Y)).trans
    (completionHom.map_mul (clsPlus X) (clsPlus Y))

theorem cls_scissor (X : Object) (D : Set (Fin X.rot.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.rot.weights D) (hcD : ConjInvariant D) :
    cls X = cls (cut X D hD hiD hcD) + cls (outside X D hD hiD hcD) :=
  (congrArg completionHom (clsPlus_scissor X D hD hiD hcD)).trans
    (completionHom.map_add (clsPlus (cut X D hD hiD hcD)) (clsPlus (outside X D hD hiD hcD)))

/-! ### Set classes and finite-partition additivity -/

/-- The class in `Raw` of a definable, rotation- and conjugation-invariant subset `D ⊆ ℂ^n` with
rational weights `q`. -/
def setClass {n : ℕ} (q : Fin n → ℚ) (D : Set (Fin n → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant q D) (hcD : ConjInvariant D) : Raw :=
  cls (ofSet q D hD hiD hcD)

theorem setClass_congr {n : ℕ} (q : Fin n → ℚ) (D E : Set (Fin n → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D) (hiD : RationalInvariant q D)
    (hcD : ConjInvariant D)
    (hE : (Set.univ : Set ℂ).Definable Language.ring E) (hiE : RationalInvariant q E)
    (hcE : ConjInvariant E)
    (he : D = E) : setClass q D hD hiD hcD = setClass q E hE hiE hcE := by
  subst E
  rfl

theorem setClass_disjoint_union {n : ℕ} (q : Fin n → ℚ) (D E : Set (Fin n → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D) (hiD : RationalInvariant q D)
    (hcD : ConjInvariant D)
    (hE : (Set.univ : Set ℂ).Definable Language.ring E) (hiE : RationalInvariant q E)
    (hcE : ConjInvariant E)
    (hd : Disjoint D E) :
    setClass q (D ∪ E) (hD.union hE) (DiagonalConstructible.rationalInvariant_union q D E hiD hiE)
      (conjInvariant_union hcD hcE) =
      setClass q D hD hiD hcD + setClass q E hE hiE hcE := by
  let U := ofSet q (D ∪ E) (hD.union hE)
    (DiagonalConstructible.rationalInvariant_union q D E hiD hiE)
    (conjInvariant_union hcD hcE)
  have h := cls_scissor U D hD hiD hcD
  have heI : (D ∪ E) ∩ D = D := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have heO : (D ∪ E) \ D = E := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      exact hx.resolve_left hn
    · intro hx
      exact ⟨Or.inr hx, fun hxd => Set.disjoint_left.mp hd hxd hx⟩
  have hi : cls (cut U D hD hiD hcD) = setClass q D hD hiD hcD :=
    setClass_congr q _ D _ _ _ hD hiD hcD heI
  have ho : cls (outside U D hD hiD hcD) = setClass q E hE hiE hcE :=
    setClass_congr q _ E _ _ _ hE hiE hcE heO
  exact h.trans (congrArg₂ (· + ·) hi ho)

theorem finiteUnion_class {n : ℕ} {I : Type} (q : Fin n → ℚ) (s : Finset I)
    (D : I → Set (Fin n → ℂ))
    (hD : ∀ i, (Set.univ : Set ℂ).Definable Language.ring (D i))
    (hiD : ∀ i, RationalInvariant q (D i))
    (hcD : ∀ i, ConjInvariant (D i))
    (hd : Set.PairwiseDisjoint (s : Set I) D) :
    cls (finiteUnion q s D hD hiD hcD) = ∑ i ∈ s, setClass q (D i) (hD i) (hiD i) (hcD i) := by
  induction s using Finset.induction_on with
  | empty => exact cls_empty _ rfl
  | @insert i s hi ih =>
    have hdis : Disjoint (D i) (s.sup D) := by
      apply Set.disjoint_left.mpr
      intro x hx hs
      obtain ⟨j, hj, hxj⟩ := (DiagonalConstructible.finsetSup_mem s D x).mp hs
      exact Set.disjoint_left.mp (hd (by simp) (by simp [hj]) (by intro he; exact hi (he ▸ hj))) hx hxj
    have hrest : Set.PairwiseDisjoint (s : Set I) D :=
      fun j hj k hk hjk => hd (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk
    have hunion := setClass_disjoint_union q (D i) (s.sup D) (hD i) (hiD i) (hcD i)
      (Set.definable_finset_sup hD s) (DiagonalConstructible.finsetSup_invariant q s D hiD)
      (conjInvariant_finset_sup s D hcD) hdis
    have he : cls (finiteUnion q (insert i s) D hD hiD hcD) =
        setClass q (D i) (hD i) (hiD i) (hcD i) + cls (finiteUnion q s D hD hiD hcD) :=
      (setClass_congr q _ _ _ _ _ _ _ _ (Finset.sup_insert (f := D))).trans hunion
    rw [he, ih hrest, Finset.sum_insert hi]

/-- Finite disjoint invariant constructible partitions are additive in `DihedralConstructible.Raw`
(dihedral analogue of `DiagonalConstructible.finite_partition_class`). -/
theorem finite_partition_class {n : ℕ} {I : Type} [Fintype I] (q : Fin n → ℚ)
    (X : Set (Fin n → ℂ)) (hX : (Set.univ : Set ℂ).Definable Language.ring X)
    (hiX : RationalInvariant q X) (hcX : ConjInvariant X)
    (D : I → Set (Fin n → ℂ))
    (hD : ∀ i, (Set.univ : Set ℂ).Definable Language.ring (D i))
    (hiD : ∀ i, RationalInvariant q (D i))
    (hcD : ∀ i, ConjInvariant (D i))
    (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hc : ∀ x, x ∈ X ↔ ∃ i, x ∈ D i) :
    setClass q X hX hiX hcX = ∑ i, setClass q (D i) (hD i) (hiD i) (hcD i) := by
  have he : X = Finset.univ.sup D := by
    ext x
    rw [hc, DiagonalConstructible.finsetSup_mem]
    simp
  exact (setClass_congr q X _ hX hiX hcX _ _ _ he).trans
    (finiteUnion_class q Finset.univ D hD hiD hcD (fun _ _ _ _ h => hd h))

/-! ### Universal property of `KPlus` and `Raw` -/

/-- A scissor-multiplicative invariant of dihedral constructible objects valued in a commutative
semiring `R`. -/
structure Invariant (R : Type*) [CommSemiring R] where
  /-- The value assigned to each dihedral constructible object. -/
  toFun : Object → R
  /-- Invariance under dihedral constructible isomorphisms. -/
  iso : ∀ {X Y : Object}, Iso X Y → toFun X = toFun Y
  /-- The empty object maps to `0`. -/
  empty : toFun emptyObject = 0
  /-- The unit object maps to `1`. -/
  unit : toFun unit = 1
  /-- Products map to products in `R`. -/
  product : ∀ X Y : Object, toFun (product X Y) = toFun X * toFun Y
  /-- Invariant constructible cuts map to addition in `R`. -/
  scissor : ∀ (X : Object) (D : Set (Fin X.rot.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.rot.weights D) (hcD : ConjInvariant D),
    toFun X = toFun (cut X D hD hiD hcD) + toFun (outside X D hD hiD hcD)

namespace Invariant

@[ext]
theorem ext {R : Type*} [CommSemiring R] {I J : Invariant R}
    (h : ∀ X, I.toFun X = J.toFun X) : I = J := by
  cases I
  cases J
  congr
  exact funext h

theorem empty_of_eq_empty {R : Type*} [CommSemiring R] (I : Invariant R)
    (X : Object) (hX : X.rot.domain = ∅) : I.toFun X = 0 :=
  (I.iso (isoEmptyOfEmpty X hX)).trans I.empty

/-- Convert a `DihedralConstructible.Invariant` into a `PositiveGrothendieck.Invariant` for
`DihedralConstructible.presentation`. -/
def toPositive {R : Type*} [CommSemiring R] (I : Invariant R) :
    PositiveGrothendieck.Invariant presentation (R := R) where
  toFun := I.toFun
  iso h := h.elim I.iso
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor h := by
    rcases h with ⟨⟨D, hD, hiD, hcD, rfl, rfl⟩, rfl⟩
    rw [I.empty, add_zero]
    exact (I.scissor _ D hD hiD hcD).symm

/-- Convert a `PositiveGrothendieck.Invariant` for `DihedralConstructible.presentation` into a
`DihedralConstructible.Invariant`. -/
def ofPositive {R : Type*} [CommSemiring R]
    (I : PositiveGrothendieck.Invariant presentation (R := R)) : Invariant R where
  toFun := I.toFun
  iso e := I.iso ⟨e⟩
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor X D hD hiD hcD := by
    have hs := I.scissor
      (show presentation.scissor (cut X D hD hiD hcD) (outside X D hD hiD hcD) X emptyObject from
        ⟨⟨D, hD, hiD, hcD, rfl, rfl⟩, rfl⟩)
    have hemp : I.toFun emptyObject = 0 := I.empty
    rw [hemp, add_zero] at hs
    exact hs.symm

end Invariant

/-- Lift a dihedral constructible invariant valued in a commutative semiring `R` to a semiring
homomorphism `KPlus →+* R`. -/
def liftPlus {R : Type*} [CommSemiring R] (I : Invariant R) : KPlus →+* R :=
  PositiveGrothendieck.lift presentation I.toPositive

@[simp]
theorem liftPlus_clsPlus {R : Type*} [CommSemiring R] (I : Invariant R) (X : Object) :
    liftPlus I (clsPlus X) = I.toFun X :=
  PositiveGrothendieck.lift_of presentation I.toPositive X

/-- Two semiring homomorphisms out of `KPlus` agree if they agree on all classes `clsPlus X`. -/
theorem homPlus_ext {R : Type*} [CommSemiring R] (f g : KPlus →+* R)
    (h : ∀ X : Object, f (clsPlus X) = g (clsPlus X)) : f = g :=
  PositiveGrothendieck.hom_ext presentation h

/-- Universal property of `DihedralConstructible.KPlus`. -/
def universalEquivPlus {R : Type*} [CommSemiring R] : Invariant R ≃ (KPlus →+* R) where
  toFun := liftPlus
  invFun F :=
    { toFun := fun X => F (clsPlus X)
      iso := fun e => congrArg F (clsPlus_iso e)
      empty := (congrArg F clsPlus_emptyObject).trans F.map_zero
      unit := (congrArg F clsPlus_unit).trans F.map_one
      product := fun X Y => (congrArg F (clsPlus_product X Y)).trans (F.map_mul _ _)
      scissor := fun X D hD hiD hcD =>
        (congrArg F (clsPlus_scissor X D hD hiD hcD)).trans (F.map_add _ _) }
  left_inv I := by
    apply Invariant.ext
    intro X
    exact liftPlus_clsPlus I X
  right_inv F := by
    apply homPlus_ext
    intro X
    exact liftPlus_clsPlus _ X

/-- Lift a dihedral constructible invariant valued in a commutative ring `R` to a ring homomorphism
`Raw →+* R`. -/
def lift {R : Type*} [CommRing R] (I : Invariant R) : Raw →+* R :=
  PositiveGrothendieck.ringUniversalEquiv presentation I.toPositive

@[simp]
theorem lift_cls {R : Type*} [CommRing R] (I : Invariant R) (X : Object) :
    lift I (cls X) = I.toFun X :=
  PositiveGrothendieck.ringUniversalEquiv_of presentation I.toPositive X

/-- Two ring homomorphisms out of `DihedralConstructible.Raw` agree if they agree on all classes
`cls X`. -/
theorem hom_ext {R : Type*} [CommRing R] (f g : Raw →+* R)
    (h : ∀ X : Object, f (cls X) = g (cls X)) : f = g := by
  apply (PositiveGrothendieck.ringUniversalEquiv presentation).symm.injective
  apply PositiveGrothendieck.Invariant.ext
  intro X
  exact h X

/-- Universal property of `DihedralConstructible.Raw`: ring homomorphisms `Raw →+* R` correspond
bijectively to scissor-multiplicative dihedral constructible invariants valued in `R`. -/
def universalEquiv {R : Type*} [CommRing R] : Invariant R ≃ (Raw →+* R) where
  toFun := lift
  invFun F :=
    { toFun := fun X => F (cls X)
      iso := fun e => congrArg F (cls_iso e)
      empty := (congrArg F cls_emptyObject).trans F.map_zero
      unit := (congrArg F cls_unit).trans F.map_one
      product := fun X Y => (congrArg F (cls_product X Y)).trans (F.map_mul _ _)
      scissor := fun X D hD hiD hcD =>
        (congrArg F (cls_scissor X D hD hiD hcD)).trans (F.map_add _ _) }
  left_inv I := by
    apply Invariant.ext
    intro X
    exact lift_cls I X
  right_inv F := by
    apply hom_ext
    intro X
    exact lift_cls _ X

/-! ### Forgetful homomorphism to `DiagonalConstructible.Ring` -/

/-- The invariant sending a dihedral constructible object `X` to the class of `X.rot` in
`DiagonalConstructible.Ring`. -/
def forgetRealInvariant : Invariant DiagonalConstructible.Ring where
  toFun X := DiagonalConstructible.objectClass X.rot
  iso e := DiagonalConstructible.objectClass_iso e.rot
  empty := DiagonalConstructible.objectClass_empty emptyObject.rot rfl
  unit := DiagonalConstructible.objectClass_unit
  product X Y := DiagonalConstructible.objectClass_product X.rot Y.rot
  scissor X D hD hiD _ := DiagonalConstructible.objectClass_scissor X.rot D hD hiD

/-- Forgetful ring homomorphism `DihedralConstructible.Raw →+* DiagonalConstructible.Ring`
dropping conjugation invariance. -/
def forgetReal : Raw →+* DiagonalConstructible.Ring :=
  lift forgetRealInvariant

@[simp]
theorem forgetReal_cls (X : Object) :
    forgetReal (cls X) = DiagonalConstructible.objectClass X.rot :=
  lift_cls forgetRealInvariant X

/-- Pull back a `DiagonalConstructible.Invariant R` along `X ↦ X.rot` to obtain a
`DihedralConstructible.Invariant R`. -/
def Invariant.ofDiagonal {R : Type*} [CommRing R]
    (I : DiagonalConstructible.Invariant R) : Invariant R where
  toFun X := I.value X.rot
  iso e := I.iso _ _ e.rot
  empty := I.empty emptyObject.rot rfl
  unit := I.unit
  product X Y := I.product X.rot Y.rot
  scissor X D hD hiD _ := I.scissor X.rot D hD hiD

theorem lift_ofDiagonal {R : Type*} [CommRing R]
    (I : DiagonalConstructible.Invariant R) :
    lift (Invariant.ofDiagonal I) = (DiagonalConstructible.lift I).comp forgetReal := by
  apply hom_ext
  intro X
  simp only [lift_cls, RingHom.comp_apply, forgetReal_cls, DiagonalConstructible.lift_objectClass]
  rfl

end DihedralConstructible

end MotivicMilnor.Section3
