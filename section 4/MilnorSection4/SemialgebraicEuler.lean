import MilnorSection4.OrderedPuiseux
import Section4.SemiringGroupification

/-!
# Section 4.2 · Semialgebraic bijections, `KDef`, and the o-minimal Euler characteristic

This module develops the category of semialgebraic sets and semialgebraic bijections over a real
closed field, its Grothendieck semiring `KDefPlus R` and Grothendieck ring `KDef R`, the
o-minimal Euler characteristic isomorphism `ominimalEuler : KDef R ≃+* ℤ`, and invariance under
real closed field extensions (in particular `ℝ → RealPuiseux`).

## Contents

1. **Semialgebraic bijections and products**:
   * `semialgebraicProd`, `openBox`, `semialgebraicGraph`, `SemialgebraicBij`, `SemialgebraicEquiv`,
     with identity, inverse, products, and (under `Semialgebraic.TarskiSeidenberg R` or quantifier
     elimination) composition, together with the category wrapper `DefCat R`.
2. **Grothendieck semiring and ring**:
   * `KDefPlus R` and `KDef R`, class maps, relations for semialgebraic bijections, empty sets,
     the zero-dimensional point `R^0`, disjoint unions in one ambient space, and `Fin.append`
     products, universal lifting principles, and `KDef.hom_ext`.
3. **Literature inputs and o-minimal Euler characteristic**:
   * `SemialgebraicCellDecomposition` (L. van den Dries, *Tame topology and o-minimal structures*,
     1998, Chapter 3, (2.11)) and `SemialgebraicEulerExistence` (Chapter 4, (2.1)–(2.2));
   * `ominimalEuler : KDef R ≃+* ℤ`, characterized on classes by any function satisfying the
     three Euler characteristic properties, taking values `1` on a point, `-1` on `(0, 1)`, and
     `(-1)^d` on `(0, 1)^d`, and unique among all ring homomorphisms `KDef R →+* ℤ`.
4. **Base change between real closed fields**:
   * Under real closed field quantifier elimination, scalar extension of semialgebraic formulas
     induces a ring homomorphism `KDef.baseChange : KDef R →+* KDef S` independent of the chosen
     defining formula, commuting with `ominimalEuler`; instantiated for `ℝ → RealPuiseux` via
     `realToRealPuiseux`.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open GeneralizedEuler.Section4
open MotivicMilnor.Section3
open MotivicMilnor.Section3.Variety.RealAlgebraicSets (tupleProdEquiv)

namespace MotivicMilnor.Section4

/-! ### Part 1: Semialgebraic products, open boxes, and semialgebraic bijections -/

section SetHelpers

variable {R : Type}

@[simp]
private theorem append_comp_castAdd {n m : ℕ} (x : Fin n → R) (y : Fin m → R) :
    Fin.append x y ∘ Fin.castAdd m = x :=
  funext (Fin.append_left x y)

@[simp]
private theorem append_comp_natAdd {n m : ℕ} (x : Fin n → R) (y : Fin m → R) :
    Fin.append x y ∘ Fin.natAdd n = y :=
  funext (Fin.append_right x y)

/-- Product of subsets `A ⊆ R^n` and `B ⊆ R^m` inside `R^(n + m)` using `Fin.append`
coordinates. -/
def semialgebraicProd {n m : ℕ} (A : Set (Fin n → R)) (B : Set (Fin m → R)) :
    Set (Fin (n + m) → R) :=
  {z | z ∘ Fin.castAdd m ∈ A ∧ z ∘ Fin.natAdd n ∈ B}

@[simp]
theorem append_mem_semialgebraicProd {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (x : Fin n → R) (y : Fin m → R) :
    Fin.append x y ∈ semialgebraicProd A B ↔ x ∈ A ∧ y ∈ B := by
  simp only [semialgebraicProd, Set.mem_ofPred_eq, append_comp_castAdd, append_comp_natAdd]

/-- The graph of a map `f : A → B` between subsets `A ⊆ R^n` and `B ⊆ R^m`, with source
coordinates first inside `R^(n + m)`. This agrees definitionally with `Semialgebraic.graph` when
`A` and `B` are the domains of `Semialgebraic.Object`s. -/
def semialgebraicGraph {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)} (f : A → B) :
    Set (Fin (n + m) → R) :=
  {z | ∃ hx : z ∘ Fin.castAdd m ∈ A, (f ⟨_, hx⟩).val = z ∘ Fin.natAdd n}

@[simp]
theorem append_mem_semialgebraicGraph {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (f : A → B) (x : Fin n → R) (y : Fin m → R) :
    Fin.append x y ∈ semialgebraicGraph f ↔ ∃ hx : x ∈ A, (f ⟨x, hx⟩).val = y := by
  simp only [semialgebraicGraph, Set.mem_ofPred_eq, append_comp_castAdd, append_comp_natAdd]

end SetHelpers

section SemialgebraicBasics

variable {R : Type} [Field R] [LinearOrder R]

theorem isSemialgebraic_empty {n : ℕ} :
    Semialgebraic.IsSemialgebraic (∅ : Set (Fin n → R)) := by
  simpa only [Set.compl_univ] using (Semialgebraic.isSemialgebraic_univ (R := R) (n := n)).compl

theorem isSemialgebraic_sdiff {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
    Semialgebraic.IsSemialgebraic (A \ B) :=
  hA.inter hB.compl

theorem isSemialgebraic_biUnion {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → R)) (hA : ∀ i ∈ s, Semialgebraic.IsSemialgebraic (A i)) :
    Semialgebraic.IsSemialgebraic (⋃ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using
      (isSemialgebraic_empty (R := R) (n := n))
  | insert i s _ ih =>
    have heq : (⋃ j ∈ insert i s, A j) = A i ∪ ⋃ j ∈ s, A j := by
      ext x
      simp
    rw [heq]
    exact (hA i (Finset.mem_insert_self i s)).union
      (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))

theorem isSemialgebraic_iUnion {n : ℕ} {ι : Type*} [Fintype ι] {A : ι → Set (Fin n → R)}
    (hA : ∀ i, Semialgebraic.IsSemialgebraic (A i)) :
    Semialgebraic.IsSemialgebraic (⋃ i, A i) := by
  simpa using isSemialgebraic_biUnion Finset.univ A (fun i _ => hA i)

theorem isSemialgebraic_prod {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
    Semialgebraic.IsSemialgebraic (semialgebraicProd A B) :=
  (hA.preimage_coordinates (Fin.castAdd m)).inter (hB.preimage_coordinates (Fin.natAdd n))

theorem isSemialgebraic_singleton {n : ℕ} (a : Fin n → R) :
    Semialgebraic.IsSemialgebraic ({a} : Set (Fin n → R)) := by
  have heq : ({a} : Set (Fin n → R)) =
      ⋂ i : Fin n, {x : Fin n → R |
        MvPolynomial.eval x (MvPolynomial.X i - MvPolynomial.C (a i)) = 0} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    exact funext_iff
  rw [heq]
  exact Semialgebraic.isSemialgebraic_iInter fun _ => Semialgebraic.isSemialgebraic_eq_zero _

/-- The zero-dimensional singleton `R^0` as a semialgebraic object. -/
def defUnitObject (R : Type) [Field R] [LinearOrder R] : Semialgebraic.Object R where
  arity := 0
  domain := Set.univ
  semialgebraic := Semialgebraic.isSemialgebraic_univ

/-- The empty subset of `R^0` as a semialgebraic object. -/
def defEmptyObject (R : Type) [Field R] [LinearOrder R] : Semialgebraic.Object R where
  arity := 0
  domain := ∅
  semialgebraic := isSemialgebraic_empty

/-- The product of two semialgebraic objects in `Fin.append` coordinates. -/
def defProdObject (X Y : Semialgebraic.Object R) : Semialgebraic.Object R where
  arity := X.arity + Y.arity
  domain := semialgebraicProd X.domain Y.domain
  semialgebraic := isSemialgebraic_prod X.semialgebraic Y.semialgebraic

/-- The `d`-dimensional open unit box `(0, 1)^d ⊆ R^d`. -/
def openBox (R : Type) [Field R] [LinearOrder R] (d : ℕ) : Set (Fin d → R) :=
  {x | ∀ i : Fin d, 0 < x i ∧ x i < 1}

theorem openBox_zero : openBox R 0 = Set.univ := by
  ext x
  simp [openBox]

theorem semialgebraicProd_openBox (d₁ d₂ : ℕ) :
    semialgebraicProd (openBox R d₁) (openBox R d₂) = openBox R (d₁ + d₂) := by
  ext z
  simp only [semialgebraicProd, openBox, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨h₁, h₂⟩ k
    refine Fin.addCases (fun i => h₁ i) (fun j => h₂ j) k
  · intro h
    exact ⟨fun i => h (Fin.castAdd d₂ i), fun j => h (Fin.natAdd d₁ j)⟩

theorem isSemialgebraic_openBox [IsStrictOrderedRing R] (d : ℕ) :
    Semialgebraic.IsSemialgebraic (openBox R d) := by
  have heq : openBox R d =
      ⋂ i : Fin d,
        ({x : Fin d → R | 0 < MvPolynomial.eval x (MvPolynomial.X i)} ∩
          {x : Fin d → R | 0 < MvPolynomial.eval x (1 - MvPolynomial.X i)}) := by
    ext x
    simp only [openBox, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, map_sub, map_one,
      MvPolynomial.eval_X, sub_pos]
  rw [heq]
  exact Semialgebraic.isSemialgebraic_iInter fun _ =>
    (Semialgebraic.isSemialgebraic_pos _).inter (Semialgebraic.isSemialgebraic_pos _)

/-- The `d`-dimensional open unit box `(0, 1)^d` as a semialgebraic object. -/
def openBoxObject (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ) :
    Semialgebraic.Object R where
  arity := d
  domain := openBox R d
  semialgebraic := isSemialgebraic_openBox d

/-- A semialgebraic bijection between subsets `A ⊆ R^n` and `B ⊆ R^m`: a bijection `A ≃ B`
whose graph in `R^(n + m)` is semialgebraic. -/
structure SemialgebraicBij {R : Type} [Field R] [LinearOrder R]
    {n m : ℕ} (A : Set (Fin n → R)) (B : Set (Fin m → R)) where
  /-- The underlying bijection. -/
  equiv : A ≃ B
  /-- The graph of the bijection is semialgebraic. -/
  semialgebraic_graph : Semialgebraic.IsSemialgebraic (semialgebraicGraph equiv)

/-- Existence of a semialgebraic bijection between `A ⊆ R^n` and `B ⊆ R^m`. -/
def SemialgebraicEquiv {R : Type} [Field R] [LinearOrder R]
    {n m : ℕ} (A : Set (Fin n → R)) (B : Set (Fin m → R)) : Prop :=
  Nonempty (SemialgebraicBij A B)

namespace SemialgebraicBij

@[ext]
theorem ext {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    {f g : SemialgebraicBij A B} (h : ∀ x, f.equiv x = g.equiv x) : f = g := by
  cases f
  cases g
  congr
  exact Equiv.ext h

/-- The identity semialgebraic bijection on any semialgebraic set. -/
def refl {n : ℕ} {A : Set (Fin n → R)} (hA : Semialgebraic.IsSemialgebraic A) :
    SemialgebraicBij A A where
  equiv := Equiv.refl A
  semialgebraic_graph := by
    let eqCoord (i : Fin n) : Set (Fin (n + n) → R) :=
      {z | MvPolynomial.eval z
        (MvPolynomial.X (Fin.castAdd n i) - MvPolynomial.X (Fin.natAdd n i)) = 0}
    have heq : semialgebraicGraph (Equiv.refl A) =
        ((fun z : Fin (n + n) → R => z ∘ Fin.castAdd n) ⁻¹' A) ∩
          ⋂ i : Fin n, eqCoord i := by
      ext z
      simp only [semialgebraicGraph, Equiv.refl_apply, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_iInter, eqCoord, map_sub, MvPolynomial.eval_X, sub_eq_zero]
      rw [← funext_iff]
      exact exists_prop
    rw [heq]
    exact (hA.preimage_coordinates (Fin.castAdd n)).inter
      (Semialgebraic.isSemialgebraic_iInter fun _ => Semialgebraic.isSemialgebraic_eq_zero _)

/-- A semialgebraic bijection induced by set equality in the same ambient space. -/
def ofEq {n : ℕ} {A B : Set (Fin n → R)} (hA : Semialgebraic.IsSemialgebraic A) (h : A = B) :
    SemialgebraicBij A B :=
  h ▸ refl hA

/-- The inverse of a semialgebraic bijection, obtained by swapping source and target coordinates
in its graph. -/
def symm {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (e : SemialgebraicBij A B) : SemialgebraicBij B A where
  equiv := e.equiv.symm
  semialgebraic_graph := by
    let swap : Fin (n + m) → Fin (m + n) := Fin.addCases (Fin.natAdd m) (Fin.castAdd n)
    have hswap (b : Fin m → R) (a : Fin n → R) :
        Fin.append b a ∘ swap = Fin.append a b := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
        simp [swap, Fin.append_left, Fin.append_right]
    have heq : semialgebraicGraph e.equiv.symm =
        (fun z : Fin (m + n) → R => z ∘ swap) ⁻¹' semialgebraicGraph e.equiv := by
      ext w
      obtain ⟨⟨b, a⟩, rfl⟩ := (tupleProdEquiv m n R).surjective w
      change Fin.append b a ∈ semialgebraicGraph e.equiv.symm ↔
        Fin.append b a ∘ swap ∈ semialgebraicGraph e.equiv
      rw [hswap, append_mem_semialgebraicGraph, append_mem_semialgebraicGraph]
      constructor
      · rintro ⟨hb, ha⟩
        have ha' : a ∈ A := ha ▸ (e.equiv.symm ⟨b, hb⟩).property
        refine ⟨ha', ?_⟩
        have hsub : e.equiv.symm ⟨b, hb⟩ = ⟨a, ha'⟩ := Subtype.ext ha
        exact congrArg Subtype.val ((e.equiv.symm_apply_eq).mp hsub).symm
      · rintro ⟨ha, hb⟩
        have hb' : b ∈ B := hb ▸ (e.equiv ⟨a, ha⟩).property
        refine ⟨hb', ?_⟩
        have hsub : e.equiv ⟨a, ha⟩ = ⟨b, hb'⟩ := Subtype.ext hb
        exact congrArg Subtype.val ((e.equiv.symm_apply_eq).mpr hsub.symm)
    rw [heq]
    exact e.semialgebraic_graph.preimage_coordinates swap

/-- Composition of semialgebraic bijections using semialgebraic projection
(`Semialgebraic.TarskiSeidenberg R`). -/
def trans [Semialgebraic.TarskiSeidenberg R] {n m k : ℕ}
    {A : Set (Fin n → R)} {B : Set (Fin m → R)} {C : Set (Fin k → R)}
    (e₁ : SemialgebraicBij A B) (e₂ : SemialgebraicBij B C) : SemialgebraicBij A C where
  equiv := e₁.equiv.trans e₂.equiv
  semialgebraic_graph := by
    let a := n + k
    let left : Fin (n + m) → Fin (a + m) :=
      Fin.addCases (fun i => Fin.castAdd m (Fin.castAdd k i)) (Fin.natAdd a)
    let right : Fin (m + k) → Fin (a + m) :=
      Fin.addCases (Fin.natAdd a) (fun i => Fin.castAdd m (Fin.natAdd n i))
    let S : Set (Fin (a + m) → R) :=
      ((fun z => z ∘ left) ⁻¹' semialgebraicGraph e₁.equiv) ∩
        ((fun z => z ∘ right) ⁻¹' semialgebraicGraph e₂.equiv)
    have hS : Semialgebraic.IsSemialgebraic S :=
      (e₁.semialgebraic_graph.preimage_coordinates left).inter
        (e₂.semialgebraic_graph.preimage_coordinates right)
    have heq : semialgebraicGraph (e₁.equiv.trans e₂.equiv) =
        {w | ∃ y : Fin m → R, Fin.append w y ∈ S} := by
      ext w
      obtain ⟨⟨x, z⟩, rfl⟩ := (tupleProdEquiv n k R).surjective w
      change Fin.append x z ∈ semialgebraicGraph (e₁.equiv.trans e₂.equiv) ↔
        ∃ y : Fin m → R, Fin.append (Fin.append x z) y ∈ S
      have hl (y : Fin m → R) :
          Fin.append (Fin.append x z) y ∘ left = Fin.append x y := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
          simp [left, a, Fin.append_left, Fin.append_right]
      have hr (y : Fin m → R) :
          Fin.append (Fin.append x z) y ∘ right = Fin.append y z := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
          simp [right, a, Fin.append_left, Fin.append_right]
      simp only [S, Set.mem_inter_iff, Set.mem_preimage, hl, hr, append_mem_semialgebraicGraph,
        Equiv.trans_apply]
      constructor
      · rintro ⟨hx, hz⟩
        exact ⟨(e₁.equiv ⟨x, hx⟩).val, ⟨hx, rfl⟩,
          (e₁.equiv ⟨x, hx⟩).property, hz⟩
      · rintro ⟨y, ⟨hx, rfl⟩, _, hz⟩
        exact ⟨hx, hz⟩
    rw [heq]
    exact Semialgebraic.TarskiSeidenberg.project hS

/-- Composition of semialgebraic bijections over a real closed field using quantifier
elimination. -/
def trans_of_qe (hQE : RealClosedQuantifierElimination) [IsStrictOrderedRing R] [IsRealClosed R]
    {n m k : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)} {C : Set (Fin k → R)}
    (e₁ : SemialgebraicBij A B) (e₂ : SemialgebraicBij B C) : SemialgebraicBij A C :=
  letI := hQE.tarskiSeidenberg R
  e₁.trans e₂

/-- Product of two semialgebraic bijections in `Fin.append` coordinates (no projection needed). -/
def prod {n₁ m₁ n₂ m₂ : ℕ}
    {A₁ : Set (Fin n₁ → R)} {B₁ : Set (Fin m₁ → R)}
    {A₂ : Set (Fin n₂ → R)} {B₂ : Set (Fin m₂ → R)}
    (e₁ : SemialgebraicBij A₁ B₁) (e₂ : SemialgebraicBij A₂ B₂) :
    SemialgebraicBij (semialgebraicProd A₁ A₂) (semialgebraicProd B₁ B₂) := by
  let e : semialgebraicProd A₁ A₂ ≃ semialgebraicProd B₁ B₂ :=
    { toFun := fun z =>
        ⟨Fin.append (e₁.equiv ⟨z.val ∘ Fin.castAdd n₂, z.property.1⟩).val
          (e₂.equiv ⟨z.val ∘ Fin.natAdd n₁, z.property.2⟩).val,
         (append_mem_semialgebraicProd _ _).mpr
           ⟨(e₁.equiv _).property, (e₂.equiv _).property⟩⟩
      invFun := fun w =>
        ⟨Fin.append (e₁.equiv.symm ⟨w.val ∘ Fin.castAdd m₂, w.property.1⟩).val
          (e₂.equiv.symm ⟨w.val ∘ Fin.natAdd m₁, w.property.2⟩).val,
         (append_mem_semialgebraicProd _ _).mpr
           ⟨(e₁.equiv.symm _).property, (e₂.equiv.symm _).property⟩⟩
      left_inv := fun z => by
        apply Subtype.ext
        dsimp only
        have hs1 : (⟨Fin.append (e₁.equiv ⟨z.val ∘ Fin.castAdd n₂, z.property.1⟩).val
              (e₂.equiv ⟨z.val ∘ Fin.natAdd n₁, z.property.2⟩).val ∘ Fin.castAdd m₂,
            by rw [append_comp_castAdd]; exact (e₁.equiv _).property⟩ : B₁) =
            e₁.equiv ⟨z.val ∘ Fin.castAdd n₂, z.property.1⟩ :=
          Subtype.ext (append_comp_castAdd _ _)
        have hs2 : (⟨Fin.append (e₁.equiv ⟨z.val ∘ Fin.castAdd n₂, z.property.1⟩).val
              (e₂.equiv ⟨z.val ∘ Fin.natAdd n₁, z.property.2⟩).val ∘ Fin.natAdd m₁,
            by rw [append_comp_natAdd]; exact (e₂.equiv _).property⟩ : B₂) =
            e₂.equiv ⟨z.val ∘ Fin.natAdd n₁, z.property.2⟩ :=
          Subtype.ext (append_comp_natAdd _ _)
        rw [hs1, hs2, e₁.equiv.symm_apply_apply, e₂.equiv.symm_apply_apply]
        exact (tupleProdEquiv n₁ n₂ R).right_inv z.val
      right_inv := fun w => by
        apply Subtype.ext
        dsimp only
        let u₁ := e₁.equiv.symm ⟨w.val ∘ Fin.castAdd m₂, w.property.1⟩
        let u₂ := e₂.equiv.symm ⟨w.val ∘ Fin.natAdd m₁, w.property.2⟩
        have hs1 : (⟨Fin.append u₁.val u₂.val ∘ Fin.castAdd n₂,
            by rw [append_comp_castAdd]; exact u₁.property⟩ : A₁) = u₁ :=
          Subtype.ext (append_comp_castAdd _ _)
        have hs2 : (⟨Fin.append u₁.val u₂.val ∘ Fin.natAdd n₁,
            by rw [append_comp_natAdd]; exact u₂.property⟩ : A₂) = u₂ :=
          Subtype.ext (append_comp_natAdd _ _)
        rw [hs1, hs2, e₁.equiv.apply_symm_apply, e₂.equiv.apply_symm_apply]
        exact (tupleProdEquiv m₁ m₂ R).right_inv w.val }
  refine ⟨e, ?_⟩
  let p₁ : Fin (n₁ + m₁) → Fin ((n₁ + n₂) + (m₁ + m₂)) :=
    Fin.addCases (fun i => Fin.castAdd (m₁ + m₂) (Fin.castAdd n₂ i))
      (fun j => Fin.natAdd (n₁ + n₂) (Fin.castAdd m₂ j))
  let p₂ : Fin (n₂ + m₂) → Fin ((n₁ + n₂) + (m₁ + m₂)) :=
    Fin.addCases (fun i => Fin.castAdd (m₁ + m₂) (Fin.natAdd n₁ i))
      (fun j => Fin.natAdd (n₁ + n₂) (Fin.natAdd m₁ j))
  have hp₁ (x₁ : Fin n₁ → R) (x₂ : Fin n₂ → R)
      (y₁ : Fin m₁ → R) (y₂ : Fin m₂ → R) :
      Fin.append (Fin.append x₁ x₂) (Fin.append y₁ y₂) ∘ p₁ = Fin.append x₁ y₁ := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      simp [p₁, Fin.append_left, Fin.append_right]
  have hp₂ (x₁ : Fin n₁ → R) (x₂ : Fin n₂ → R)
      (y₁ : Fin m₁ → R) (y₂ : Fin m₂ → R) :
      Fin.append (Fin.append x₁ x₂) (Fin.append y₁ y₂) ∘ p₂ = Fin.append x₂ y₂ := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      simp [p₂, Fin.append_left, Fin.append_right]
  have heq : semialgebraicGraph e =
      ((fun w => w ∘ p₁) ⁻¹' semialgebraicGraph e₁.equiv) ∩
        ((fun w => w ∘ p₂) ⁻¹' semialgebraicGraph e₂.equiv) := by
    ext w
    obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv (n₁ + n₂) (m₁ + m₂) R).surjective w
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (tupleProdEquiv n₁ n₂ R).surjective x
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (tupleProdEquiv m₁ m₂ R).surjective y
    change Fin.append (Fin.append x₁ x₂) (Fin.append y₁ y₂) ∈ semialgebraicGraph e ↔
      Fin.append (Fin.append x₁ x₂) (Fin.append y₁ y₂) ∘ p₁ ∈
          semialgebraicGraph e₁.equiv ∧
        Fin.append (Fin.append x₁ x₂) (Fin.append y₁ y₂) ∘ p₂ ∈
          semialgebraicGraph e₂.equiv
    rw [hp₁, hp₂, append_mem_semialgebraicGraph, append_mem_semialgebraicGraph,
      append_mem_semialgebraicGraph]
    constructor
    · rintro ⟨hx, hval⟩
      obtain ⟨h₁, h₂⟩ := (append_mem_semialgebraicProd x₁ x₂).mp hx
      have hs1 : (⟨Fin.append x₁ x₂ ∘ Fin.castAdd n₂,
          by rw [append_comp_castAdd]; exact h₁⟩ : A₁) = ⟨x₁, h₁⟩ :=
        Subtype.ext (append_comp_castAdd x₁ x₂)
      have hs2 : (⟨Fin.append x₁ x₂ ∘ Fin.natAdd n₁,
          by rw [append_comp_natAdd]; exact h₂⟩ : A₂) = ⟨x₂, h₂⟩ :=
        Subtype.ext (append_comp_natAdd x₁ x₂)
      have hval' : Fin.append (e₁.equiv ⟨x₁, h₁⟩).val (e₂.equiv ⟨x₂, h₂⟩).val =
          Fin.append y₁ y₂ := by
        simpa only [e, Equiv.coe_fn_mk, hs1, hs2] using hval
      refine ⟨⟨h₁, ?_⟩, ⟨h₂, ?_⟩⟩
      · have := congrArg (fun f => f ∘ Fin.castAdd m₂) hval'
        simpa only [append_comp_castAdd] using this
      · have := congrArg (fun f => f ∘ Fin.natAdd m₁) hval'
        simpa only [append_comp_natAdd] using this
    · rintro ⟨⟨h₁, hv1⟩, ⟨h₂, hv2⟩⟩
      refine ⟨(append_mem_semialgebraicProd x₁ x₂).mpr ⟨h₁, h₂⟩, ?_⟩
      have hs1 : (⟨Fin.append x₁ x₂ ∘ Fin.castAdd n₂,
          by rw [append_comp_castAdd]; exact h₁⟩ : A₁) = ⟨x₁, h₁⟩ :=
        Subtype.ext (append_comp_castAdd x₁ x₂)
      have hs2 : (⟨Fin.append x₁ x₂ ∘ Fin.natAdd n₁,
          by rw [append_comp_natAdd]; exact h₂⟩ : A₂) = ⟨x₂, h₂⟩ :=
        Subtype.ext (append_comp_natAdd x₁ x₂)
      change Fin.append (e₁.equiv ⟨Fin.append x₁ x₂ ∘ Fin.castAdd n₂, _⟩).val
          (e₂.equiv ⟨Fin.append x₁ x₂ ∘ Fin.natAdd n₁, _⟩).val = Fin.append y₁ y₂
      rw [hs1, hs2, hv1, hv2]
  rw [heq]
  exact (e₁.semialgebraic_graph.preimage_coordinates p₁).inter
    (e₂.semialgebraic_graph.preimage_coordinates p₂)

/-- Any two empty subsets in any arities are semialgebraically bijective. -/
def ofEmpty {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : A = ∅) (hB : B = ∅) : SemialgebraicBij A B := by
  let e : A ≃ B :=
    { toFun := fun x => False.elim (by rw [hA] at x; exact x.property)
      invFun := fun y => False.elim (by rw [hB] at y; exact y.property)
      left_inv := fun x => False.elim (by rw [hA] at x; exact x.property)
      right_inv := fun y => False.elim (by rw [hB] at y; exact y.property) }
  refine ⟨e, ?_⟩
  have heq : semialgebraicGraph e = ∅ := by
    ext z
    simp [semialgebraicGraph, hA]
  rw [heq]
  exact isSemialgebraic_empty

/-- Any two singleton subsets in any arities are semialgebraically bijective. -/
def ofSingleton {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    {a : Fin n → R} {b : Fin m → R} (hA : A = {a}) (hB : B = {b}) :
    SemialgebraicBij A B := by
  let e : A ≃ B :=
    { toFun := fun _ => ⟨b, by rw [hB]; exact Set.mem_singleton b⟩
      invFun := fun _ => ⟨a, by rw [hA]; exact Set.mem_singleton a⟩
      left_inv := fun x => Subtype.ext (by
        have hx : x.val ∈ ({a} : Set (Fin n → R)) := hA ▸ x.property
        exact (Set.mem_singleton_iff.mp hx).symm)
      right_inv := fun y => Subtype.ext (by
        have hy : y.val ∈ ({b} : Set (Fin m → R)) := hB ▸ y.property
        exact (Set.mem_singleton_iff.mp hy).symm) }
  refine ⟨e, ?_⟩
  have heq : semialgebraicGraph e = {Fin.append a b} := by
    ext w
    obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv n m R).surjective w
    change Fin.append x y ∈ semialgebraicGraph e ↔ Fin.append x y = Fin.append a b
    rw [append_mem_semialgebraicGraph]
    constructor
    · rintro ⟨hx, hy⟩
      have hxa : x = a := Set.mem_singleton_iff.mp (hA ▸ hx)
      have hyb : y = b := hy.symm
      rw [hxa, hyb]
    · intro h
      have hx : x = a := by
        have := congrArg (fun f => f ∘ Fin.castAdd m) h
        simpa only [append_comp_castAdd] using this
      have hy : y = b := by
        have := congrArg (fun f => f ∘ Fin.natAdd n) h
        simpa only [append_comp_natAdd] using this
      exact ⟨by rw [hA, hx]; exact Set.mem_singleton a, hy.symm⟩
  rw [heq]
  exact isSemialgebraic_singleton (Fin.append a b)

end SemialgebraicBij

namespace SemialgebraicEquiv

theorem refl {n : ℕ} {A : Set (Fin n → R)} (hA : Semialgebraic.IsSemialgebraic A) :
    SemialgebraicEquiv A A :=
  ⟨SemialgebraicBij.refl hA⟩

theorem ofEq {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (h : A = B) :
    SemialgebraicEquiv A B :=
  ⟨SemialgebraicBij.ofEq hA h⟩

theorem symm {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (h : SemialgebraicEquiv A B) : SemialgebraicEquiv B A :=
  h.elim fun e => ⟨e.symm⟩

theorem trans [Semialgebraic.TarskiSeidenberg R] {n m k : ℕ}
    {A : Set (Fin n → R)} {B : Set (Fin m → R)} {C : Set (Fin k → R)}
    (h₁ : SemialgebraicEquiv A B) (h₂ : SemialgebraicEquiv B C) : SemialgebraicEquiv A C :=
  h₁.elim fun e₁ => h₂.elim fun e₂ => ⟨e₁.trans e₂⟩

theorem prod {n₁ m₁ n₂ m₂ : ℕ}
    {A₁ : Set (Fin n₁ → R)} {B₁ : Set (Fin m₁ → R)}
    {A₂ : Set (Fin n₂ → R)} {B₂ : Set (Fin m₂ → R)}
    (h₁ : SemialgebraicEquiv A₁ B₁) (h₂ : SemialgebraicEquiv A₂ B₂) :
    SemialgebraicEquiv (semialgebraicProd A₁ A₂) (semialgebraicProd B₁ B₂) :=
  h₁.elim fun e₁ => h₂.elim fun e₂ => ⟨e₁.prod e₂⟩

theorem ofEmpty {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : A = ∅) (hB : B = ∅) : SemialgebraicEquiv A B :=
  ⟨SemialgebraicBij.ofEmpty hA hB⟩

theorem ofSingleton {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    {a : Fin n → R} {b : Fin m → R} (hA : A = {a}) (hB : B = {b}) :
    SemialgebraicEquiv A B :=
  ⟨SemialgebraicBij.ofSingleton hA hB⟩

end SemialgebraicEquiv

/-- Wrapper equipping semialgebraic sets over `R` with the category structure whose morphisms are
all semialgebraic bijections (requiring semialgebraic projection for composition). -/
structure DefCat (R : Type) [Field R] [LinearOrder R] where
  /-- The underlying semialgebraic object. -/
  obj : Semialgebraic.Object R

instance [Semialgebraic.TarskiSeidenberg R] : SmallCategory (DefCat R) where
  Hom X Y := SemialgebraicBij X.obj.domain Y.obj.domain
  id X := SemialgebraicBij.refl X.obj.semialgebraic
  comp f g := f.trans g
  id_comp _ := SemialgebraicBij.ext (fun _ => rfl)
  comp_id _ := SemialgebraicBij.ext (fun _ => rfl)
  assoc _ _ _ := SemialgebraicBij.ext (fun _ => rfl)

/-- Every morphism in `DefCat R` is an isomorphism. -/
def DefCat.isoOfHom [Semialgebraic.TarskiSeidenberg R] {X Y : DefCat R} (f : X ⟶ Y) : X ≅ Y :=
  let e : SemialgebraicBij X.obj.domain Y.obj.domain := f
  { hom := e
    inv := e.symm
    hom_inv_id := SemialgebraicBij.ext (fun x => e.equiv.symm_apply_apply x)
    inv_hom_id := SemialgebraicBij.ext (fun y => e.equiv.apply_symm_apply y) }

end SemialgebraicBasics

/-! ### Part 2: The Grothendieck semiring `KDefPlus R` and Grothendieck ring `KDef R` -/

section GrothendieckRing

variable {R : Type} [Field R] [LinearOrder R]

/-- Generating scissor-congruence relations for the Grothendieck semiring `KDefPlus R` of
semialgebraic sets over an ordered field `R`. -/
inductive DefRelation (R : Type) [Field R] [LinearOrder R] :
    MvPolynomial (Semialgebraic.Object R) ℕ →
      MvPolynomial (Semialgebraic.Object R) ℕ → Prop where
  | bij (X Y : Semialgebraic.Object R) (h : SemialgebraicEquiv X.domain Y.domain) :
      DefRelation R (MvPolynomial.X X) (MvPolynomial.X Y)
  | empty (X : Semialgebraic.Object R) (h : X.domain = ∅) :
      DefRelation R (MvPolynomial.X X) 0
  | unit :
      DefRelation R (MvPolynomial.X (defUnitObject R)) 1
  | disjointUnion {n : ℕ} {A B : Set (Fin n → R)}
      (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
      (hdisj : Disjoint A B) :
      DefRelation R
        (MvPolynomial.X ⟨n, A ∪ B, hA.union hB⟩)
        (MvPolynomial.X ⟨n, A, hA⟩ + MvPolynomial.X ⟨n, B, hB⟩)
  | prod (X Y : Semialgebraic.Object R) :
      DefRelation R
        (MvPolynomial.X (defProdObject X Y))
        (MvPolynomial.X X * MvPolynomial.X Y)

/-- The positive Grothendieck semiring of semialgebraic sets over `R`. -/
abbrev KDefPlus (R : Type) [Field R] [LinearOrder R] :=
  (ringConGen (DefRelation R)).Quotient

/-- The Grothendieck ring of semialgebraic sets over `R`, obtained by groupifying `KDefPlus R`. -/
abbrev KDef (R : Type) [Field R] [LinearOrder R] :=
  SemiringGroupification.Ring (KDefPlus R)

namespace KDefPlus

/-- The class `[X]` of a semialgebraic object `X` in `KDefPlus R`. -/
def cls (X : Semialgebraic.Object R) : KDefPlus R :=
  (ringConGen (DefRelation R)).mk' (MvPolynomial.X X)

/-- The class `[A]` of a semialgebraic subset `A ⊆ R^n` in `KDefPlus R`. -/
def clsSet {n : ℕ} (A : Set (Fin n → R)) (hA : Semialgebraic.IsSemialgebraic A) : KDefPlus R :=
  cls ⟨n, A, hA⟩

theorem sound {a b : MvPolynomial (Semialgebraic.Object R) ℕ} (h : DefRelation R a b) :
    (ringConGen (DefRelation R)).mk' a = (ringConGen (DefRelation R)).mk' b :=
  Quotient.sound (RingConGen.Rel.of _ _ h)

theorem cls_bij {X Y : Semialgebraic.Object R} (h : SemialgebraicEquiv X.domain Y.domain) :
    cls X = cls Y :=
  sound (.bij X Y h)

theorem clsSet_bij {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
    (h : SemialgebraicEquiv A B) :
    clsSet A hA = clsSet B hB :=
  cls_bij h

theorem cls_eq_of_domain_eq {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) (h : A = B) :
    clsSet A hA = clsSet B hB :=
  clsSet_bij hA hB (SemialgebraicEquiv.ofEq hA h)

theorem cls_empty (X : Semialgebraic.Object R) (h : X.domain = ∅) : cls X = 0 :=
  sound (.empty X h)

@[simp]
theorem cls_emptyObject : cls (defEmptyObject R) = 0 :=
  cls_empty (defEmptyObject R) rfl

@[simp]
theorem cls_unit : cls (defUnitObject R) = 1 :=
  sound (.unit : DefRelation R _ _)

theorem cls_singleton (X : Semialgebraic.Object R) {a : Fin X.arity → R} (h : X.domain = {a}) :
    cls X = 1 := by
  have hunit : (defUnitObject R).domain = {Fin.elim0} :=
    Set.ext fun x => ⟨fun _ => funext fun i => i.elim0, fun _ => trivial⟩
  exact (cls_bij (SemialgebraicEquiv.ofSingleton h hunit)).trans cls_unit

theorem cls_disjointUnion {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
    (hdisj : Disjoint A B) :
    clsSet (A ∪ B) (hA.union hB) = clsSet A hA + clsSet B hB :=
  sound (.disjointUnion hA hB hdisj)

theorem cls_prod (X Y : Semialgebraic.Object R) :
    cls (defProdObject X Y) = cls X * cls Y :=
  sound (.prod X Y)

theorem clsSet_prod {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
    clsSet (semialgebraicProd A B) (isSemialgebraic_prod hA hB) = clsSet A hA * clsSet B hB :=
  cls_prod ⟨n, A, hA⟩ ⟨m, B, hB⟩

/-- Lifting principle for `KDefPlus R`: any function on semialgebraic objects into a commutative
semiring that satisfies the defining relations descends to a semiring homomorphism out of
`KDefPlus R`. -/
def lift {T : Type*} [CommSemiring T] (f : Semialgebraic.Object R → T)
    (hbij : ∀ {X Y : Semialgebraic.Object R}, SemialgebraicEquiv X.domain Y.domain → f X = f Y)
    (hempty : ∀ {X : Semialgebraic.Object R}, X.domain = ∅ → f X = 0)
    (hunit : f (defUnitObject R) = 1)
    (hdisj : ∀ {n : ℕ} {A B : Set (Fin n → R)}
      (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B),
      Disjoint A B → f ⟨n, A ∪ B, hA.union hB⟩ = f ⟨n, A, hA⟩ + f ⟨n, B, hB⟩)
    (hprod : ∀ X Y : Semialgebraic.Object R, f (defProdObject X Y) = f X * f Y) :
    KDefPlus R →+* T :=
  (ringConGen (DefRelation R)).lift (MvPolynomial.eval₂Hom (Nat.castRingHom T) f)
    (RingCon.ringConGen_le.mpr fun a b hab => by
      cases hab with
      | bij X Y h => simpa using hbij h
      | empty X h => simpa using hempty h
      | unit => simpa using hunit
      | disjointUnion hA hB hd => simpa using hdisj hA hB hd
      | prod X Y => simpa using hprod X Y)

@[simp]
theorem lift_cls {T : Type*} [CommSemiring T] (f : Semialgebraic.Object R → T)
    (hbij hempty hunit hdisj hprod) (X : Semialgebraic.Object R) :
    lift f hbij hempty hunit hdisj hprod (cls X) = f X :=
  MvPolynomial.eval₂_X _ _ _

/-- Two semiring homomorphisms out of `KDefPlus R` agreeing on all object classes are equal. -/
theorem hom_ext {T : Type*} [CommSemiring T] {f g : KDefPlus R →+* T}
    (h : ∀ X : Semialgebraic.Object R, f (cls X) = g (cls X)) : f = g := by
  let q := (ringConGen (DefRelation R)).mk'
  have hcomp : f.comp q = g.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro n
      exact DFunLike.congr_fun
        (Subsingleton.elim ((f.comp q).comp MvPolynomial.C) ((g.comp q).comp MvPolynomial.C)) n
    · exact h
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  exact DFunLike.congr_fun hcomp p

end KDefPlus

namespace KDef

/-- Canonical semiring homomorphism from `KDefPlus R` into its groupification `KDef R`. -/
def ofPlus (R : Type) [Field R] [LinearOrder R] : KDefPlus R →+* KDef R :=
  SemiringGroupification.of (KDefPlus R)

/-- The class `[X]` of a semialgebraic object `X` in `KDef R`. -/
def cls (X : Semialgebraic.Object R) : KDef R :=
  ofPlus R (KDefPlus.cls X)

/-- The class `[A]` of a semialgebraic subset `A ⊆ R^n` in `KDef R`. -/
def clsSet {n : ℕ} (A : Set (Fin n → R)) (hA : Semialgebraic.IsSemialgebraic A) : KDef R :=
  cls ⟨n, A, hA⟩

@[simp]
theorem ofPlus_cls (X : Semialgebraic.Object R) : ofPlus R (KDefPlus.cls X) = cls X := rfl

theorem cls_bij {X Y : Semialgebraic.Object R} (h : SemialgebraicEquiv X.domain Y.domain) :
    cls X = cls Y :=
  congrArg (ofPlus R) (KDefPlus.cls_bij h)

theorem clsSet_bij {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
    (h : SemialgebraicEquiv A B) :
    clsSet A hA = clsSet B hB :=
  cls_bij h

theorem cls_eq_of_domain_eq {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) (h : A = B) :
    clsSet A hA = clsSet B hB :=
  clsSet_bij hA hB (SemialgebraicEquiv.ofEq hA h)

theorem cls_empty (X : Semialgebraic.Object R) (h : X.domain = ∅) : cls X = 0 := by
  rw [cls, KDefPlus.cls_empty X h, map_zero]

@[simp]
theorem cls_emptyObject : cls (defEmptyObject R) = 0 :=
  cls_empty (defEmptyObject R) rfl

@[simp]
theorem cls_unit : cls (defUnitObject R) = 1 := by
  rw [cls, KDefPlus.cls_unit, map_one]

theorem cls_singleton (X : Semialgebraic.Object R) {a : Fin X.arity → R} (h : X.domain = {a}) :
    cls X = 1 := by
  rw [cls, KDefPlus.cls_singleton X h, map_one]

theorem cls_disjointUnion {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
    (hdisj : Disjoint A B) :
    clsSet (A ∪ B) (hA.union hB) = clsSet A hA + clsSet B hB := by
  rw [clsSet, cls]
  exact (congrArg (ofPlus R) (KDefPlus.cls_disjointUnion hA hB hdisj)).trans (map_add _ _ _)

theorem cls_prod (X Y : Semialgebraic.Object R) :
    cls (defProdObject X Y) = cls X * cls Y := by
  rw [cls, KDefPlus.cls_prod, map_mul]
  rfl

theorem clsSet_prod {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
    clsSet (semialgebraicProd A B) (isSemialgebraic_prod hA hB) = clsSet A hA * clsSet B hB :=
  cls_prod ⟨n, A, hA⟩ ⟨m, B, hB⟩

/-- Finite additivity of `KDef.clsSet` on pairwise disjoint unions indexed by a `Finset`. -/
theorem clsSet_biUnion {n : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Set (Fin n → R))
    (hA : ∀ i ∈ s, Semialgebraic.IsSemialgebraic (A i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    clsSet (⋃ i ∈ s, A i) (isSemialgebraic_biUnion s A hA) =
      ∑ i ∈ s.attach, clsSet (A i.1) (hA i.1 i.2) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.attach_empty, Finset.sum_empty]
    exact cls_empty _ (by simp)
  | insert a s ha ih =>
    have hAa := hA a (Finset.mem_insert_self a s)
    have hAs : ∀ i ∈ s, Semialgebraic.IsSemialgebraic (A i) :=
      fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j) :=
      fun i hi j hj hne =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x
      simp
    rw [cls_eq_of_domain_eq _ (hAa.union (isSemialgebraic_biUnion s A hAs)) hunion,
      cls_disjointUnion hAa (isSemialgebraic_biUnion s A hAs) hdisj_a, ih hAs hdisj_s]
    let a' : {x // x ∈ insert a s} := ⟨a, Finset.mem_insert_self a s⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ a')]
    congr 1
    refine Finset.sum_nbij (fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_erase.mpr
        ⟨fun h => ha (by
          have h' : i.1 = a := congrArg (Subtype.val : {x // x ∈ insert a s} → ι) h
          rw [← h']
          exact i.2), Finset.mem_attach _ _⟩
    · intro i₁ _ i₂ _ h
      exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ insert a s} → ι) h)
    · intro j hj
      obtain ⟨hne, _⟩ := Finset.mem_erase.mp hj
      have hjs : j.1 ∈ s := (Finset.mem_insert.mp j.2).resolve_left (fun h => hne (Subtype.ext h))
      exact ⟨⟨j.1, hjs⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro _ _
      rfl

/-- Finite additivity of `KDef.clsSet` on pairwise disjoint unions indexed by `Fin k`. -/
theorem clsSet_finUnion {n k : ℕ} (C : Fin k → Set (Fin n → R))
    (hC : ∀ i, Semialgebraic.IsSemialgebraic (C i))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) :
    clsSet (⋃ i, C i) (isSemialgebraic_iUnion hC) = ∑ i : Fin k, clsSet (C i) (hC i) := by
  have heq : (⋃ i, C i) = ⋃ i ∈ (Finset.univ : Finset (Fin k)), C i := by
    ext x
    simp
  rw [cls_eq_of_domain_eq _ (isSemialgebraic_biUnion Finset.univ C (fun i _ => hC i)) heq,
    clsSet_biUnion Finset.univ C (fun i _ => hC i) (fun i _ j _ hij => hdisj hij)]
  refine Finset.sum_nbij (fun i => i.1) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun i _ => ⟨⟨i, Finset.mem_univ i⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ => rfl)

/-- Lifting principle for `KDef R`: a function on semialgebraic objects into a commutative ring
that respects semialgebraic bijections, unit, disjoint unions, and products descends to a ring
homomorphism `KDef R →+* T`. Vanishing on empty sets follows automatically from disjoint-union
additivity in a ring. -/
def lift {T : Type*} [CommRing T] (f : Semialgebraic.Object R → T)
    (hbij : ∀ {X Y : Semialgebraic.Object R}, SemialgebraicEquiv X.domain Y.domain → f X = f Y)
    (hunit : f (defUnitObject R) = 1)
    (hdisj : ∀ {n : ℕ} {A B : Set (Fin n → R)}
      (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B),
      Disjoint A B → f ⟨n, A ∪ B, hA.union hB⟩ = f ⟨n, A, hA⟩ + f ⟨n, B, hB⟩)
    (hprod : ∀ X Y : Semialgebraic.Object R, f (defProdObject X Y) = f X * f Y) :
    KDef R →+* T :=
  have hempty : ∀ {X : Semialgebraic.Object R}, X.domain = ∅ → f X = 0 := by
    intro X hX
    have h0 : f ⟨X.arity, ∅, isSemialgebraic_empty⟩ =
        f ⟨X.arity, ∅, isSemialgebraic_empty⟩ +
          f ⟨X.arity, ∅, isSemialgebraic_empty⟩ := by
      have h := hdisj (isSemialgebraic_empty (R := R) (n := X.arity))
        (isSemialgebraic_empty (R := R) (n := X.arity)) (Set.disjoint_empty _)
      simpa only [Set.union_empty] using h
    have hzero : f ⟨X.arity, ∅, isSemialgebraic_empty⟩ = 0 := by
      have hsub := congrArg (fun t => t - f ⟨X.arity, ∅, isSemialgebraic_empty⟩) h0
      simpa only [sub_self, add_sub_cancel_right] using hsub.symm
    exact (hbij (SemialgebraicEquiv.ofEmpty hX rfl)).trans hzero
  SemiringGroupification.lift (KDefPlus.lift f hbij hempty hunit hdisj hprod)

@[simp]
theorem lift_cls {T : Type*} [CommRing T] (f : Semialgebraic.Object R → T)
    (hbij hunit hdisj hprod) (X : Semialgebraic.Object R) :
    lift f hbij hunit hdisj hprod (cls X) = f X := by
  unfold lift cls ofPlus
  rw [SemiringGroupification.lift_of, KDefPlus.lift_cls]

/-- Two ring homomorphisms out of `KDef R` that agree on all classes of semialgebraic sets are
equal. -/
theorem hom_ext {T : Type*} [CommRing T] {f g : KDef R →+* T}
    (h : ∀ X : Semialgebraic.Object R, f (cls X) = g (cls X)) : f = g := by
  apply SemiringGroupification.hom_ext
  intro a
  exact DFunLike.congr_fun
    (KDefPlus.hom_ext (f := f.comp (ofPlus R)) (g := g.comp (ofPlus R)) h) a

end KDef

end GrothendieckRing

/-! ### Part 3: Splitting open boxes at the midpoint `1/2` -/

namespace SemialgebraicEuler

section BoxSplit

variable (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def half : R := (2 : R)⁻¹

private theorem half_pos : (0 : R) < half R := by
  unfold half
  positivity

private theorem half_lt_one : half R < 1 := by
  unfold half
  rw [inv_lt_one_iff₀]
  right
  norm_num

private theorem two_ne_zero : (2 : R) ≠ 0 := by norm_num

private theorem two_pos : (0 : R) < (2 : R) := by norm_num

/-- Lower half of `(0, 1)^(d + 1)` with last coordinate in `(0, 1/2)`. -/
def openBoxLower (d : ℕ) : Set (Fin (d + 1) → R) :=
  {x | x ∈ openBox R (d + 1) ∧ x (Fin.last d) < half R}

/-- Middle slice of `(0, 1)^(d + 1)` with last coordinate equal to `1/2`. -/
def openBoxMid (d : ℕ) : Set (Fin (d + 1) → R) :=
  {x | x ∈ openBox R (d + 1) ∧ x (Fin.last d) = half R}

/-- Upper half of `(0, 1)^(d + 1)` with last coordinate in `(1/2, 1)`. -/
def openBoxUpper (d : ℕ) : Set (Fin (d + 1) → R) :=
  {x | x ∈ openBox R (d + 1) ∧ half R < x (Fin.last d)}

theorem isSemialgebraic_openBoxLower (d : ℕ) :
    Semialgebraic.IsSemialgebraic (openBoxLower R d) := by
  have heq : openBoxLower R d =
      openBox R (d + 1) ∩
        {x : Fin (d + 1) → R |
          0 < MvPolynomial.eval x (MvPolynomial.C (half R) - MvPolynomial.X (Fin.last d))} := by
    ext x
    simp [openBoxLower, sub_pos]
  rw [heq]
  exact (isSemialgebraic_openBox (R := R) (d + 1)).inter (Semialgebraic.isSemialgebraic_pos _)

theorem isSemialgebraic_openBoxMid (d : ℕ) :
    Semialgebraic.IsSemialgebraic (openBoxMid R d) := by
  have heq : openBoxMid R d =
      openBox R (d + 1) ∩
        {x : Fin (d + 1) → R |
          MvPolynomial.eval x (MvPolynomial.X (Fin.last d) - MvPolynomial.C (half R)) = 0} := by
    ext x
    simp [openBoxMid, sub_eq_zero]
  rw [heq]
  exact (isSemialgebraic_openBox (R := R) (d + 1)).inter (Semialgebraic.isSemialgebraic_eq_zero _)

theorem isSemialgebraic_openBoxUpper (d : ℕ) :
    Semialgebraic.IsSemialgebraic (openBoxUpper R d) := by
  have heq : openBoxUpper R d =
      openBox R (d + 1) ∩
        {x : Fin (d + 1) → R |
          0 < MvPolynomial.eval x (MvPolynomial.X (Fin.last d) - MvPolynomial.C (half R))} := by
    ext x
    simp [openBoxUpper, sub_pos]
  rw [heq]
  exact (isSemialgebraic_openBox (R := R) (d + 1)).inter (Semialgebraic.isSemialgebraic_pos _)

omit [IsStrictOrderedRing R] in
theorem openBoxLower_disjoint_mid (d : ℕ) : Disjoint (openBoxLower R d) (openBoxMid R d) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hx₁.2.ne hx₂.2

omit [IsStrictOrderedRing R] in
theorem openBoxLower_union_mid_disjoint_upper (d : ℕ) :
    Disjoint (openBoxLower R d ∪ openBoxMid R d) (openBoxUpper R d) := by
  rw [Set.disjoint_left]
  rintro x (hx | hx) hu
  · exact (hx.2.trans hu.2).false
  · exact hu.2.ne' hx.2

omit [IsStrictOrderedRing R] in
theorem openBox_split_union (d : ℕ) :
    openBoxLower R d ∪ openBoxMid R d ∪ openBoxUpper R d = openBox R (d + 1) := by
  ext x
  simp only [Set.mem_union, openBoxLower, openBoxMid, openBoxUpper, Set.mem_ofPred_eq]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro hx
    rcases lt_trichotomy (x (Fin.last d)) (half R) with h | h | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩

/-- Doubling the last coordinate gives a semialgebraic bijection from the lower half of
`(0, 1)^(d + 1)` onto `(0, 1)^(d + 1)`. -/
def openBoxLowerBij (d : ℕ) : SemialgebraicBij (openBoxLower R d) (openBox R (d + 1)) := by
  let e : openBoxLower R d ≃ openBox R (d + 1) :=
    { toFun := fun x =>
        ⟨Fin.snoc (Fin.init x.val) (2 * x.val (Fin.last d)), by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]
            constructor
            · exact mul_pos (two_pos R) (x.property.1 (Fin.last d)).1
            · have hmul := mul_lt_mul_of_pos_left x.property.2 (two_pos R)
              simpa only [half, mul_inv_cancel₀ (two_ne_zero R)] using hmul
          · rw [Fin.snoc_castSucc]
            exact x.property.1 j.castSucc⟩
      invFun := fun y =>
        ⟨Fin.snoc (Fin.init y.val) (half R * y.val (Fin.last d)), by
          have hy := y.property (Fin.last d)
          have hpos : 0 < half R * y.val (Fin.last d) := mul_pos (half_pos R) hy.1
          have hlt : half R * y.val (Fin.last d) < half R := by
            simpa only [mul_one] using mul_lt_mul_of_pos_left hy.2 (half_pos R)
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.snoc_last]
              exact ⟨hpos, hlt.trans (half_lt_one R)⟩
            · rw [Fin.snoc_castSucc]
              exact y.property j.castSucc
          · rw [Fin.snoc_last]
            exact hlt⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, half, inv_mul_cancel_left₀ (two_ne_zero R)]
        · simp only [Fin.snoc_castSucc, Fin.init_def]
      right_inv := fun y => by
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, half, mul_inv_cancel_left₀ (two_ne_zero R)]
        · simp only [Fin.snoc_castSucc, Fin.init_def] }
  refine ⟨e, ?_⟩
  let p : Fin (d + 1) → MvPolynomial (Fin (d + 1)) R :=
    Fin.lastCases (MvPolynomial.C (2 : R) * MvPolynomial.X (Fin.last d))
      (fun j => MvPolynomial.X j.castSucc)
  have hpeval (x : Fin (d + 1) → R) (i : Fin (d + 1)) :
      MvPolynomial.eval x (p i) = Fin.snoc (Fin.init x) (2 * x (Fin.last d)) i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [p]
    · simp [p, Fin.init_def]
  let eqCoord (i : Fin (d + 1)) : Set (Fin ((d + 1) + (d + 1)) → R) :=
    {z | MvPolynomial.eval z
      (MvPolynomial.rename (Fin.castAdd (d + 1)) (p i) -
        MvPolynomial.X (Fin.natAdd (d + 1) i)) = 0}
  have heq : semialgebraicGraph e =
      ((fun z => z ∘ Fin.castAdd (d + 1)) ⁻¹' openBoxLower R d) ∩ ⋂ i, eqCoord i := by
    ext z
    simp only [semialgebraicGraph, e, Equiv.coe_fn_mk, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, eqCoord, map_sub, MvPolynomial.eval_rename,
      MvPolynomial.eval_X, sub_eq_zero, hpeval]
    rw [← funext_iff]
    exact exists_prop
  rw [heq]
  exact ((isSemialgebraic_openBoxLower R d).preimage_coordinates _).inter
    (Semialgebraic.isSemialgebraic_iInter fun _ => Semialgebraic.isSemialgebraic_eq_zero _)

/-- Rescaling the last coordinate by `t ↦ 2 t - 1` gives a semialgebraic bijection from the upper
half of `(0, 1)^(d + 1)` onto `(0, 1)^(d + 1)`. -/
def openBoxUpperBij (d : ℕ) : SemialgebraicBij (openBoxUpper R d) (openBox R (d + 1)) := by
  let e : openBoxUpper R d ≃ openBox R (d + 1) :=
    { toFun := fun x =>
        ⟨Fin.snoc (Fin.init x.val) (2 * x.val (Fin.last d) - 1), by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]
            constructor
            · have hmul := mul_lt_mul_of_pos_left x.property.2 (two_pos R)
              rw [half, mul_inv_cancel₀ (two_ne_zero R)] at hmul
              exact sub_pos.mpr hmul
            · have hlt := (x.property.1 (Fin.last d)).2
              linarith
          · rw [Fin.snoc_castSucc]
            exact x.property.1 j.castSucc⟩
      invFun := fun y =>
        ⟨Fin.snoc (Fin.init y.val) (half R * (y.val (Fin.last d) + 1)), by
          have hy := y.property (Fin.last d)
          have hgt : half R < half R * (y.val (Fin.last d) + 1) := by
            have h1 : (1 : R) < y.val (Fin.last d) + 1 := by linarith
            simpa only [mul_one] using mul_lt_mul_of_pos_left h1 (half_pos R)
          have hlt : half R * (y.val (Fin.last d) + 1) < 1 := by
            have h2 : y.val (Fin.last d) + 1 < 2 := by linarith
            have hmul := mul_lt_mul_of_pos_left h2 (half_pos R)
            simpa only [half, inv_mul_cancel₀ (two_ne_zero R)] using hmul
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.snoc_last]
              exact ⟨(half_pos R).trans hgt, hlt⟩
            · rw [Fin.snoc_castSucc]
              exact y.property j.castSucc
          · rw [Fin.snoc_last]
            exact hgt⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, sub_add_cancel, half, inv_mul_cancel_left₀ (two_ne_zero R)]
        · simp only [Fin.snoc_castSucc, Fin.init_def]
      right_inv := fun y => by
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, half, mul_inv_cancel_left₀ (two_ne_zero R),
            add_sub_cancel_right]
        · simp only [Fin.snoc_castSucc, Fin.init_def] }
  refine ⟨e, ?_⟩
  let p : Fin (d + 1) → MvPolynomial (Fin (d + 1)) R :=
    Fin.lastCases (MvPolynomial.C (2 : R) * MvPolynomial.X (Fin.last d) - 1)
      (fun j => MvPolynomial.X j.castSucc)
  have hpeval (x : Fin (d + 1) → R) (i : Fin (d + 1)) :
      MvPolynomial.eval x (p i) = Fin.snoc (Fin.init x) (2 * x (Fin.last d) - 1) i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [p]
    · simp [p, Fin.init_def]
  let eqCoord (i : Fin (d + 1)) : Set (Fin ((d + 1) + (d + 1)) → R) :=
    {z | MvPolynomial.eval z
      (MvPolynomial.rename (Fin.castAdd (d + 1)) (p i) -
        MvPolynomial.X (Fin.natAdd (d + 1) i)) = 0}
  have heq : semialgebraicGraph e =
      ((fun z => z ∘ Fin.castAdd (d + 1)) ⁻¹' openBoxUpper R d) ∩ ⋂ i, eqCoord i := by
    ext z
    simp only [semialgebraicGraph, e, Equiv.coe_fn_mk, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, eqCoord, map_sub, MvPolynomial.eval_rename,
      MvPolynomial.eval_X, sub_eq_zero, hpeval]
    rw [← funext_iff]
    exact exists_prop
  rw [heq]
  exact ((isSemialgebraic_openBoxUpper R d).preimage_coordinates _).inter
    (Semialgebraic.isSemialgebraic_iInter fun _ => Semialgebraic.isSemialgebraic_eq_zero _)

/-- Dropping the constant last coordinate `1/2` gives a semialgebraic bijection from the middle
slice of `(0, 1)^(d + 1)` onto `(0, 1)^d`. -/
def openBoxMidBij (d : ℕ) : SemialgebraicBij (openBoxMid R d) (openBox R d) := by
  let e : openBoxMid R d ≃ openBox R d :=
    { toFun := fun x => ⟨Fin.init x.val, fun j => x.property.1 j.castSucc⟩
      invFun := fun y =>
        ⟨Fin.snoc y.val (half R), by
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.snoc_last]
              exact ⟨half_pos R, half_lt_one R⟩
            · rw [Fin.snoc_castSucc]
              exact y.property j
          · rw [Fin.snoc_last]⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, x.property.2]
        · simp only [Fin.snoc_castSucc, Fin.init_def]
      right_inv := fun y => by
        apply Subtype.ext
        funext j
        simp only [Fin.init_def, Fin.snoc_castSucc] }
  refine ⟨e, ?_⟩
  let eqCoord (j : Fin d) : Set (Fin ((d + 1) + d) → R) :=
    {z | MvPolynomial.eval z
      (MvPolynomial.X (Fin.castAdd d j.castSucc) - MvPolynomial.X (Fin.natAdd (d + 1) j)) = 0}
  have heq : semialgebraicGraph e =
      ((fun z => z ∘ Fin.castAdd d) ⁻¹' openBoxMid R d) ∩ ⋂ j : Fin d, eqCoord j := by
    ext z
    simp only [semialgebraicGraph, e, Equiv.coe_fn_mk, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, eqCoord, map_sub, MvPolynomial.eval_X, sub_eq_zero]
    constructor
    · rintro ⟨hx, hval⟩
      exact ⟨hx, fun j => congrFun hval j⟩
    · rintro ⟨hx, hval⟩
      exact ⟨hx, funext hval⟩
  rw [heq]
  exact ((isSemialgebraic_openBoxMid R d).preimage_coordinates _).inter
    (Semialgebraic.isSemialgebraic_iInter fun _ => Semialgebraic.isSemialgebraic_eq_zero _)

end BoxSplit

end SemialgebraicEuler

section BoxClasses

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem KDef.cls_openBox_zero : KDef.cls (openBoxObject R 0) = 1 := by
  have h : KDef.clsSet (openBox R 0) (isSemialgebraic_openBox 0) =
      KDef.clsSet (Set.univ : Set (Fin 0 → R)) Semialgebraic.isSemialgebraic_univ :=
    KDef.cls_eq_of_domain_eq _ _ openBox_zero
  simpa only [KDef.clsSet, openBoxObject] using h.trans KDef.cls_unit

theorem KDef.cls_openBox_succ (d : ℕ) :
    KDef.cls (openBoxObject R (d + 1)) = -KDef.cls (openBoxObject R d) := by
  have hL := SemialgebraicEuler.isSemialgebraic_openBoxLower R d
  have hM := SemialgebraicEuler.isSemialgebraic_openBoxMid R d
  have hU := SemialgebraicEuler.isSemialgebraic_openBoxUpper R d
  have hsplit :
      KDef.cls (openBoxObject R (d + 1)) =
        KDef.clsSet (SemialgebraicEuler.openBoxLower R d) hL +
          KDef.clsSet (SemialgebraicEuler.openBoxMid R d) hM +
          KDef.clsSet (SemialgebraicEuler.openBoxUpper R d) hU := by
    calc KDef.cls (openBoxObject R (d + 1))
        = KDef.clsSet (SemialgebraicEuler.openBoxLower R d ∪ SemialgebraicEuler.openBoxMid R d ∪
            SemialgebraicEuler.openBoxUpper R d) ((hL.union hM).union hU) :=
          KDef.cls_eq_of_domain_eq _ _ (SemialgebraicEuler.openBox_split_union R d).symm
      _ = KDef.clsSet (SemialgebraicEuler.openBoxLower R d ∪ SemialgebraicEuler.openBoxMid R d)
            (hL.union hM) + KDef.clsSet (SemialgebraicEuler.openBoxUpper R d) hU :=
          KDef.cls_disjointUnion (hL.union hM) hU
            (SemialgebraicEuler.openBoxLower_union_mid_disjoint_upper R d)
      _ = _ := by
          rw [KDef.cls_disjointUnion hL hM (SemialgebraicEuler.openBoxLower_disjoint_mid R d)]
  have hLeq : KDef.clsSet (SemialgebraicEuler.openBoxLower R d) hL =
      KDef.cls (openBoxObject R (d + 1)) :=
    KDef.cls_bij ⟨SemialgebraicEuler.openBoxLowerBij R d⟩
  have hMeq : KDef.clsSet (SemialgebraicEuler.openBoxMid R d) hM =
      KDef.cls (openBoxObject R d) :=
    KDef.cls_bij ⟨SemialgebraicEuler.openBoxMidBij R d⟩
  have hUeq : KDef.clsSet (SemialgebraicEuler.openBoxUpper R d) hU =
      KDef.cls (openBoxObject R (d + 1)) :=
    KDef.cls_bij ⟨SemialgebraicEuler.openBoxUpperBij R d⟩
  rw [hLeq, hMeq, hUeq] at hsplit
  have hsub := congrArg (fun t => t - KDef.cls (openBoxObject R (d + 1))) hsplit
  simp only [sub_self, add_sub_cancel_right] at hsub
  exact eq_neg_of_add_eq_zero_left hsub.symm

@[simp]
theorem KDef.cls_openBox_one : KDef.cls (openBoxObject R 1) = -1 := by
  rw [KDef.cls_openBox_succ 0, KDef.cls_openBox_zero]

@[simp]
theorem KDef.cls_openBox (d : ℕ) : KDef.cls (openBoxObject R d) = (-1 : KDef R) ^ d := by
  induction d with
  | zero => simp [KDef.cls_openBox_zero]
  | succ d ih =>
    rw [KDef.cls_openBox_succ, ih, pow_succ]
    ring

end BoxClasses

/-! ### Part 4: Literature inputs and the o-minimal Euler characteristic `ominimalEuler` -/

/-- Cell decomposition for semialgebraic sets over a real closed field, after L. van den Dries,
*Tame topology and o-minimal structures* (1998), Chapter 3, (2.11): every semialgebraic subset of
`R^n` is a finite pairwise disjoint union of semialgebraic sets, each semialgebraically bijective
to an open unit box `(0, 1)^d ⊆ R^d` for some `d`. -/
structure SemialgebraicCellDecomposition : Prop where
  /-- Every semialgebraic subset of `R^n` decomposes as a finite pairwise disjoint union of
  semialgebraic pieces, each semialgebraically bijective to an open unit box `(0, 1)^d`. -/
  decompose (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      {n : ℕ} (A : Set (Fin n → R)) (hA : Semialgebraic.IsSemialgebraic A) :
      ∃ (k : ℕ) (C : Fin k → Set (Fin n → R)) (d : Fin k → ℕ),
        (∀ i, Semialgebraic.IsSemialgebraic (C i)) ∧
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        (⋃ i, C i) = A ∧
        ∀ i, SemialgebraicEquiv (C i) (openBox R (d i))

/-- The three characterizing properties of the o-minimal Euler characteristic on semialgebraic sets
over an ordered field `R`: invariance under semialgebraic bijections across arities, finite
additivity on disjoint semialgebraic subsets in a common ambient space, and normalization `1` on
`R^0`. -/
structure IsSemialgebraicEuler (R : Type) [Field R] [LinearOrder R]
    (χ : (n : ℕ) → Set (Fin n → R) → ℤ) : Prop where
  /-- Invariance under semialgebraic bijections between semialgebraic sets of possibly different
  arities. -/
  bij_inv {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
      (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
      SemialgebraicEquiv A B → χ n A = χ m B
  /-- Additivity on disjoint semialgebraic subsets in one ambient space. -/
  add_disjoint {n : ℕ} {A B : Set (Fin n → R)}
      (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
      Disjoint A B → χ n (A ∪ B) = χ n A + χ n B
  /-- Normalization on the zero-dimensional singleton `R^0`. -/
  point_eq_one : χ 0 Set.univ = 1

/-- Existence of the o-minimal Euler characteristic on semialgebraic sets over every real closed
field, after L. van den Dries, *Tame topology and o-minimal structures* (1998), Chapter 4,
(2.1)–(2.2). -/
structure SemialgebraicEulerExistence : Prop where
  /-- Over every real closed field `R`, there exists an integer-valued function on semialgebraic
  sets that is invariant under semialgebraic bijections across arities, additive on disjoint
  semialgebraic sets in one ambient space, and equal to `1` on `R^0`. -/
  exists_euler (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
      ∃ χ : (n : ℕ) → Set (Fin n → R) → ℤ, IsSemialgebraicEuler R χ

namespace IsSemialgebraicEuler

section Properties

variable {R : Type} [Field R] [LinearOrder R] {χ : (n : ℕ) → Set (Fin n → R) → ℤ}

theorem eval_empty (hχ : IsSemialgebraicEuler R χ) (n : ℕ) : χ n ∅ = 0 := by
  have h := hχ.add_disjoint (isSemialgebraic_empty (R := R) (n := n))
    (isSemialgebraic_empty (R := R) (n := n)) (Set.disjoint_empty _)
  rw [Set.union_empty] at h
  omega

theorem eval_biUnion (hχ : IsSemialgebraicEuler R χ) {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → R)) (hA : ∀ i ∈ s, Semialgebraic.IsSemialgebraic (A i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    χ n (⋃ i ∈ s, A i) = ∑ i ∈ s, χ n (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty] using
      hχ.eval_empty n
  | insert a s ha ih =>
    have hAa := hA a (Finset.mem_insert_self a s)
    have hAs : ∀ i ∈ s, Semialgebraic.IsSemialgebraic (A i) :=
      fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j) :=
      fun i hi j hj hne =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x
      simp
    rw [hunion, hχ.add_disjoint hAa (isSemialgebraic_biUnion s A hAs) hdisj_a,
      ih hAs hdisj_s, Finset.sum_insert ha]

theorem eval_finUnion (hχ : IsSemialgebraicEuler R χ) {n k : ℕ}
    (C : Fin k → Set (Fin n → R))
    (hC : ∀ i, Semialgebraic.IsSemialgebraic (C i))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) :
    χ n (⋃ i, C i) = ∑ i : Fin k, χ n (C i) := by
  have heq : (⋃ i, C i) = ⋃ i ∈ (Finset.univ : Finset (Fin k)), C i := by
    ext x
    simp
  rw [heq]
  exact hχ.eval_biUnion Finset.univ C (fun i _ => hC i) (fun i _ j _ hij => hdisj hij)

theorem eval_openBox [IsStrictOrderedRing R] (hχ : IsSemialgebraicEuler R χ) (d : ℕ) :
    χ d (openBox R d) = (-1 : ℤ) ^ d := by
  induction d with
  | zero =>
    rw [openBox_zero, pow_zero]
    exact hχ.point_eq_one
  | succ d ih =>
    have hL := SemialgebraicEuler.isSemialgebraic_openBoxLower R d
    have hM := SemialgebraicEuler.isSemialgebraic_openBoxMid R d
    have hU := SemialgebraicEuler.isSemialgebraic_openBoxUpper R d
    have hsplit : χ (d + 1) (openBox R (d + 1)) =
        χ (d + 1) (SemialgebraicEuler.openBoxLower R d) +
          χ (d + 1) (SemialgebraicEuler.openBoxMid R d) +
          χ (d + 1) (SemialgebraicEuler.openBoxUpper R d) := by
      rw [← SemialgebraicEuler.openBox_split_union R d,
        hχ.add_disjoint (hL.union hM) hU
          (SemialgebraicEuler.openBoxLower_union_mid_disjoint_upper R d),
        hχ.add_disjoint hL hM (SemialgebraicEuler.openBoxLower_disjoint_mid R d)]
    have hLeq := hχ.bij_inv hL (isSemialgebraic_openBox (d + 1))
      ⟨SemialgebraicEuler.openBoxLowerBij R d⟩
    have hMeq := hχ.bij_inv hM (isSemialgebraic_openBox d)
      ⟨SemialgebraicEuler.openBoxMidBij R d⟩
    have hUeq := hχ.bij_inv hU (isSemialgebraic_openBox (d + 1))
      ⟨SemialgebraicEuler.openBoxUpperBij R d⟩
    rw [hLeq, hMeq, hUeq, ih] at hsplit
    rw [pow_succ]
    omega

theorem eval_eq_of_partition [IsStrictOrderedRing R] (hχ : IsSemialgebraicEuler R χ)
    {n k : ℕ} {A : Set (Fin n → R)} (C : Fin k → Set (Fin n → R)) (d : Fin k → ℕ)
    (hC : ∀ i, Semialgebraic.IsSemialgebraic (C i))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcov : (⋃ i, C i) = A)
    (hbij : ∀ i, SemialgebraicEquiv (C i) (openBox R (d i))) :
    χ n A = ∑ i : Fin k, (-1 : ℤ) ^ (d i) := by
  rw [← hcov, hχ.eval_finUnion C hC hdisj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hχ.bij_inv (hC i) (isSemialgebraic_openBox (d i)) (hbij i), hχ.eval_openBox (d i)]

/-- Cell decomposition uniquely determines the value of any function satisfying the three
properties of `SemialgebraicEulerExistence` on every semialgebraic set. -/
theorem unique_of_cellDecomposition [IsStrictOrderedRing R] [IsRealClosed R]
    (hcell : SemialgebraicCellDecomposition)
    {χ₁ χ₂ : (n : ℕ) → Set (Fin n → R) → ℤ}
    (h₁ : IsSemialgebraicEuler R χ₁) (h₂ : IsSemialgebraicEuler R χ₂)
    {n : ℕ} {A : Set (Fin n → R)} (hA : Semialgebraic.IsSemialgebraic A) :
    χ₁ n A = χ₂ n A := by
  obtain ⟨k, C, d, hC, hdisj, hcov, hbij⟩ := hcell.decompose R A hA
  rw [h₁.eval_eq_of_partition C d hC hdisj hcov hbij,
    h₂.eval_eq_of_partition C d hC hdisj hcov hbij]

/-- Multiplicativity on products follows from cell decomposition and the values `(-1)^d` on open
boxes. -/
theorem eval_prod [IsStrictOrderedRing R] [IsRealClosed R]
    (hcell : SemialgebraicCellDecomposition) (hχ : IsSemialgebraicEuler R χ)
    {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
    χ (n + m) (semialgebraicProd A B) = χ n A * χ m B := by
  obtain ⟨r, C, d, hC, hdisjC, hcovC, hbijC⟩ := hcell.decompose R A hA
  obtain ⟨s, D, e, hD, hdisjD, hcovD, hbijD⟩ := hcell.decompose R B hB
  let P : Fin r × Fin s → Set (Fin (n + m) → R) := fun p => semialgebraicProd (C p.1) (D p.2)
  have hP : ∀ p ∈ (Finset.univ : Finset (Fin r × Fin s)),
      Semialgebraic.IsSemialgebraic (P p) :=
    fun p _ => isSemialgebraic_prod (hC p.1) (hD p.2)
  have hdisjP : ∀ p ∈ (Finset.univ : Finset (Fin r × Fin s)),
      ∀ q ∈ (Finset.univ : Finset (Fin r × Fin s)), p ≠ q → Disjoint (P p) (P q) := by
    intro p _ q _ hpq
    rw [Set.disjoint_left]
    intro z hzp hzq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (hdisjD h2) hzp.2 hzq.2
    · exact Set.disjoint_left.mp (hdisjC h1) hzp.1 hzq.1
  have hcovP : (⋃ p ∈ (Finset.univ : Finset (Fin r × Fin s)), P p) =
      semialgebraicProd A B := by
    ext w
    obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv n m R).surjective w
    change Fin.append x y ∈ _ ↔ Fin.append x y ∈ semialgebraicProd A B
    rw [append_mem_semialgebraicProd, ← hcovC, ← hcovD]
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, P, append_mem_semialgebraicProd,
      Prod.exists]
    exact ⟨fun ⟨i, j, hx, hy⟩ => ⟨⟨i, hx⟩, ⟨j, hy⟩⟩,
      fun ⟨⟨i, hx⟩, ⟨j, hy⟩⟩ => ⟨i, j, hx, hy⟩⟩
  rw [← hcovP, hχ.eval_biUnion Finset.univ P hP hdisjP,
    hχ.eval_eq_of_partition C d hC hdisjC hcovC hbijC,
    hχ.eval_eq_of_partition D e hD hdisjD hcovD hbijD,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hbij : SemialgebraicEquiv (P (i, j)) (openBox R (d i + e j)) := by
    rw [← semialgebraicProd_openBox]
    exact (hbijC i).prod (hbijD j)
  rw [hχ.bij_inv (hP (i, j) (Finset.mem_univ _)) (isSemialgebraic_openBox (d i + e j)) hbij,
    hχ.eval_openBox (d i + e j), pow_add]

end Properties

end IsSemialgebraicEuler

section OminimalEuler

private theorem cls_eq_intCast_euler (hcell : SemialgebraicCellDecomposition) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {χ : (n : ℕ) → Set (Fin n → R) → ℤ} (hχ : IsSemialgebraicEuler R χ)
    (X : Semialgebraic.Object R) :
    KDef.cls X = (χ X.arity X.domain : KDef R) := by
  obtain ⟨k, C, d, hC, hdisj, hcov, hbij⟩ := hcell.decompose R X.domain X.semialgebraic
  rw [hχ.eval_eq_of_partition C d hC hdisj hcov hbij, Int.cast_sum]
  calc KDef.cls X
      = KDef.clsSet (⋃ i, C i) (isSemialgebraic_iUnion hC) :=
        KDef.cls_eq_of_domain_eq X.semialgebraic (isSemialgebraic_iUnion hC) hcov.symm
    _ = ∑ i : Fin k, KDef.clsSet (C i) (hC i) :=
        KDef.clsSet_finUnion C hC hdisj
    _ = ∑ i : Fin k, KDef.cls (openBoxObject R (d i)) :=
        Finset.sum_congr rfl fun i _ => KDef.cls_bij (hbij i)
    _ = ∑ i : Fin k, ((-1 : KDef R) ^ (d i)) :=
        Finset.sum_congr rfl fun i _ => KDef.cls_openBox (d i)
    _ = ∑ i : Fin k, (((-1 : ℤ) ^ (d i) : ℤ) : KDef R) :=
        Finset.sum_congr rfl fun i _ => by simp

/-- The o-minimal Euler characteristic ring isomorphism `KDef R ≃+* ℤ` for a real closed field
`R`, constructed from cell decomposition and existence of the Euler characteristic (L. van den
Dries, *Tame topology and o-minimal structures*, 1998, Chapter 3, (2.11) and Chapter 4,
(2.1)–(2.2)). -/
def ominimalEuler (hcell : SemialgebraicCellDecomposition) (heuler : SemialgebraicEulerExistence)
    (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    KDef R ≃+* ℤ := by
  let χ : (n : ℕ) → Set (Fin n → R) → ℤ := (heuler.exists_euler R).choose
  have hχ : IsSemialgebraicEuler R χ := (heuler.exists_euler R).choose_spec
  let toHom : KDef R →+* ℤ :=
    KDef.lift (fun X => χ X.arity X.domain)
      (fun {X Y} h => hχ.bij_inv X.semialgebraic Y.semialgebraic h)
      hχ.point_eq_one
      (fun hA hB hdisj => hχ.add_disjoint hA hB hdisj)
      (fun X Y => hχ.eval_prod hcell X.semialgebraic Y.semialgebraic)
  have hleft : (Int.castRingHom (KDef R)).comp toHom = RingHom.id (KDef R) := by
    apply KDef.hom_ext
    intro X
    change ((toHom (KDef.cls X)) : KDef R) = KDef.cls X
    have hval : toHom (KDef.cls X) = χ X.arity X.domain := KDef.lift_cls _ _ _ _ _ X
    rw [hval]
    exact (cls_eq_intCast_euler hcell R hχ X).symm
  have hright : toHom.comp (Int.castRingHom (KDef R)) = RingHom.id ℤ := RingHom.ext_int _ _
  exact
    { toFun := toHom
      invFun := Int.castRingHom (KDef R)
      left_inv := fun x => DFunLike.congr_fun hleft x
      right_inv := fun n => DFunLike.congr_fun hright n
      map_mul' := toHom.map_mul
      map_add' := toHom.map_add }

/-- On any semialgebraic object `X`, `ominimalEuler` agrees with any function satisfying the three
properties of `SemialgebraicEulerExistence`. -/
theorem ominimalEuler_class (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {χ : (n : ℕ) → Set (Fin n → R) → ℤ} (hχ : IsSemialgebraicEuler R χ)
    (X : Semialgebraic.Object R) :
    ominimalEuler hcell heuler R (KDef.cls X) = χ X.arity X.domain := by
  let χ₀ : (n : ℕ) → Set (Fin n → R) → ℤ := (heuler.exists_euler R).choose
  have hχ₀ : IsSemialgebraicEuler R χ₀ := (heuler.exists_euler R).choose_spec
  have hval : ominimalEuler hcell heuler R (KDef.cls X) = χ₀ X.arity X.domain :=
    KDef.lift_cls _ _ _ _ _ X
  exact hval.trans
    (IsSemialgebraicEuler.unique_of_cellDecomposition hcell hχ₀ hχ X.semialgebraic)

/-- Set-level form of `ominimalEuler_class`. -/
theorem ominimalEuler_clsSet (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {χ : (n : ℕ) → Set (Fin n → R) → ℤ} (hχ : IsSemialgebraicEuler R χ)
    {n : ℕ} (A : Set (Fin n → R)) (hA : Semialgebraic.IsSemialgebraic A) :
    ominimalEuler hcell heuler R (KDef.clsSet A hA) = χ n A :=
  ominimalEuler_class hcell heuler R hχ ⟨n, A, hA⟩

@[simp]
theorem ominimalEuler_unit (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    ominimalEuler hcell heuler R (KDef.cls (defUnitObject R)) = 1 := by
  rw [KDef.cls_unit, map_one]

theorem ominimalEuler_singleton (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (X : Semialgebraic.Object R) {a : Fin X.arity → R} (h : X.domain = {a}) :
    ominimalEuler hcell heuler R (KDef.cls X) = 1 := by
  rw [KDef.cls_singleton X h, map_one]

@[simp]
theorem ominimalEuler_openInterval (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    ominimalEuler hcell heuler R (KDef.cls (openBoxObject R 1)) = -1 := by
  rw [KDef.cls_openBox_one, map_neg, map_one]

@[simp]
theorem ominimalEuler_openBox (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (d : ℕ) :
    ominimalEuler hcell heuler R (KDef.cls (openBoxObject R d)) = (-1 : ℤ) ^ d := by
  rw [KDef.cls_openBox, map_pow, map_neg, map_one]

/-- Uniqueness: because `ominimalEuler` identifies `KDef R` with `ℤ`, every ring homomorphism
`KDef R →+* ℤ` coincides with `(ominimalEuler hcell heuler R).toRingHom`. -/
theorem ominimalEuler_unique (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (f : KDef R →+* ℤ) :
    f = (ominimalEuler hcell heuler R).toRingHom := by
  let e := ominimalEuler hcell heuler R
  have hcomp : f.comp e.symm.toRingHom = RingHom.id ℤ := RingHom.ext_int _ _
  apply RingHom.ext
  intro x
  have hx := DFunLike.congr_fun hcomp (e x)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, RingHom.id_apply] using hx

end OminimalEuler

/-! ### Part 5: Base change between real closed fields and `ℝ → RealPuiseux` -/

/-- The semialgebraic object defined by a semialgebraic formula `φ`. -/
def formulaObject {R : Type} [Field R] [LinearOrder R] {n : ℕ}
    (φ : Semialgebraic.Formula R n) : Semialgebraic.Object R where
  arity := n
  domain := {x | φ.holds x}
  semialgebraic := ⟨φ, rfl⟩

namespace SemialgebraicEuler

section FormulaCombinators

variable {R : Type} [Field R]

private def formulaOr {n : ℕ} (φ ψ : Semialgebraic.Formula R n) : Semialgebraic.Formula R n :=
  .neg (.and (.neg φ) (.neg ψ))

private def formulaImp {n : ℕ} (φ ψ : Semialgebraic.Formula R n) : Semialgebraic.Formula R n :=
  .neg (.and φ (.neg ψ))

private def formulaIff {n : ℕ} (φ ψ : Semialgebraic.Formula R n) : Semialgebraic.Formula R n :=
  .and (formulaImp φ ψ) (formulaImp ψ φ)

private def formulaPreimage {n m : ℕ} (f : Fin m → Fin n) (φ : Semialgebraic.Formula R m) :
    Semialgebraic.Formula R n :=
  φ.subst (fun i => MvPolynomial.X (f i))

private def formulaConjList {n : ℕ} :
    List (Semialgebraic.Formula R n) → Semialgebraic.Formula R n
  | [] => .zero 0
  | φ :: φs => .and φ (formulaConjList φs)

private def formulaEqCoords {n m : ℕ} (f g : Fin m → Fin n) : Semialgebraic.Formula R n :=
  formulaConjList
    ((List.finRange m).map fun i => .zero (MvPolynomial.X (f i) - MvPolynomial.X (g i)))

private theorem holds_formulaOr [LinearOrder R] {n : ℕ}
    (φ ψ : Semialgebraic.Formula R n) (x : Fin n → R) :
    (formulaOr φ ψ).holds x ↔ φ.holds x ∨ ψ.holds x := by
  simp only [formulaOr, Semialgebraic.Formula.holds]
  tauto

private theorem holds_formulaImp [LinearOrder R] {n : ℕ}
    (φ ψ : Semialgebraic.Formula R n) (x : Fin n → R) :
    (formulaImp φ ψ).holds x ↔ (φ.holds x → ψ.holds x) := by
  simp only [formulaImp, Semialgebraic.Formula.holds]
  tauto

private theorem holds_formulaIff [LinearOrder R] {n : ℕ}
    (φ ψ : Semialgebraic.Formula R n) (x : Fin n → R) :
    (formulaIff φ ψ).holds x ↔ (φ.holds x ↔ ψ.holds x) := by
  simp only [formulaIff, Semialgebraic.Formula.holds, holds_formulaImp]
  tauto

private theorem holds_formulaPreimage [LinearOrder R] {n m : ℕ} (f : Fin m → Fin n)
    (φ : Semialgebraic.Formula R m) (x : Fin n → R) :
    (formulaPreimage f φ).holds x ↔ φ.holds (x ∘ f) := by
  simp [formulaPreimage, Function.comp_def]

private theorem holds_formulaConjList [LinearOrder R] {n : ℕ}
    (l : List (Semialgebraic.Formula R n)) (x : Fin n → R) :
    (formulaConjList l).holds x ↔ ∀ φ ∈ l, φ.holds x := by
  induction l with
  | nil => simp [formulaConjList]
  | cons φ φs ih => simp [formulaConjList, ih]

private theorem holds_formulaEqCoords [LinearOrder R] {n m : ℕ} (f g : Fin m → Fin n)
    (x : Fin n → R) :
    (formulaEqCoords f g).holds x ↔ x ∘ f = x ∘ g := by
  simp only [formulaEqCoords, holds_formulaConjList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, Semialgebraic.Formula.holds, map_sub,
    MvPolynomial.eval_X, sub_eq_zero, funext_iff, Function.comp_apply]

variable {S : Type} [Field S] [Algebra R S]

private theorem baseChange_formulaOr {n : ℕ} (φ ψ : Semialgebraic.Formula R n) :
    (formulaOr φ ψ).baseChange S = formulaOr (φ.baseChange S) (ψ.baseChange S) := rfl

private theorem baseChange_formulaImp {n : ℕ} (φ ψ : Semialgebraic.Formula R n) :
    (formulaImp φ ψ).baseChange S = formulaImp (φ.baseChange S) (ψ.baseChange S) := rfl

private theorem baseChange_formulaIff {n : ℕ} (φ ψ : Semialgebraic.Formula R n) :
    (formulaIff φ ψ).baseChange S = formulaIff (φ.baseChange S) (ψ.baseChange S) := rfl

private theorem baseChange_subst {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) R)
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

private theorem baseChange_formulaPreimage {n m : ℕ} (f : Fin m → Fin n)
    (φ : Semialgebraic.Formula R m) :
    (formulaPreimage f φ).baseChange S = formulaPreimage f (φ.baseChange S) := by
  simp [formulaPreimage, baseChange_subst]

private theorem baseChange_formulaConjList {n : ℕ} (l : List (Semialgebraic.Formula R n)) :
    (formulaConjList l).baseChange S =
      formulaConjList (l.map (Semialgebraic.Formula.baseChange S)) := by
  induction l with
  | nil => simp [formulaConjList, Semialgebraic.Formula.baseChange]
  | cons φ φs ih => simp [formulaConjList, Semialgebraic.Formula.baseChange, ih]

private theorem baseChange_formulaEqCoords {n m : ℕ} (f g : Fin m → Fin n) :
    (formulaEqCoords (R := R) f g).baseChange S = formulaEqCoords (R := S) f g := by
  simp [formulaEqCoords, baseChange_formulaConjList, List.map_map, Function.comp_def,
    Semialgebraic.Formula.baseChange]

end FormulaCombinators

section BaseChangeDefs

variable {R : Type} (S : Type) [Field R] [Field S] [LinearOrder R] [LinearOrder S] [Algebra R S]

/-- Base change of a semialgebraic subset `A ⊆ R^n` to `S^n`, defined via a chosen defining
formula. Under real closed field quantifier elimination, this is independent of the choice of
formula (`setBaseChange_eq_of_formula`). -/
def setBaseChange {n : ℕ} (A : Set (Fin n → R)) (hA : Semialgebraic.IsSemialgebraic A) :
    Set (Fin n → S) :=
  {x | ((Classical.choose hA).baseChange S).holds x}

theorem setBaseChange_isSemialgebraic {n : ℕ} (A : Set (Fin n → R))
    (hA : Semialgebraic.IsSemialgebraic A) :
    Semialgebraic.IsSemialgebraic (setBaseChange S A hA) :=
  ⟨(Classical.choose hA).baseChange S, rfl⟩

/-- Base change of a semialgebraic object from `R` to `S`. -/
def objectBaseChange (X : Semialgebraic.Object R) : Semialgebraic.Object S where
  arity := X.arity
  domain := setBaseChange S X.domain X.semialgebraic
  semialgebraic := setBaseChange_isSemialgebraic S X.domain X.semialgebraic

end BaseChangeDefs

section BaseChangeTransfer

variable {R S : Type} [Field R] [Field S] [LinearOrder R] [LinearOrder S]
  [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S] [Algebra R S]

/-- Universal transfer for semialgebraic formulas across a real closed field extension. -/
theorem forall_baseChange_iff (hQE : RealClosedQuantifierElimination)
    {n : ℕ} (φ : Semialgebraic.Formula R n) :
    (∀ x : Fin n → S, (φ.baseChange S).holds x) ↔ (∀ x : Fin n → R, φ.holds x) := by
  have h := hQE.baseChange_nonempty_iff (S := S) (.neg φ)
  simp only [Semialgebraic.Formula.baseChange, Semialgebraic.Formula.holds] at h
  constructor
  · intro hall x
    by_contra hx
    obtain ⟨y, hy⟩ := h.mpr ⟨x, hx⟩
    exact hy (hall y)
  · intro hall y
    by_contra hy
    obtain ⟨x, hx⟩ := h.mp ⟨y, hy⟩
    exact hx (hall x)

/-- `∀ x, φA(x) → ∃ y, φG(x, y)` transfers across a real closed field extension. -/
theorem forall_imp_exists_baseChange_iff (hQE : RealClosedQuantifierElimination)
    {n m : ℕ} (φA : Semialgebraic.Formula R n) (φG : Semialgebraic.Formula R (n + m)) :
    (∀ x : Fin n → S, (φA.baseChange S).holds x →
      ∃ y : Fin m → S, (φG.baseChange S).holds (Fin.append x y)) ↔
    (∀ x : Fin n → R, φA.holds x →
      ∃ y : Fin m → R, φG.holds (Fin.append x y)) := by
  let ψA : orderedRingLanguage.Formula (R ⊕ Fin n) := RealClosedQESemialgebraic.toFirstOrder φA
  let ψG : orderedRingLanguage.Formula (R ⊕ Fin (n + m)) :=
    RealClosedQESemialgebraic.toFirstOrder φG
  let proj : orderedRingLanguage.Formula (R ⊕ Fin n) :=
    (DiamondIntegral.Section5.splitTupleFormula ψG).iExs (Fin m)
  let impF : orderedRingLanguage.Formula (R ⊕ Fin n) := ψA ⟹ proj
  let sent : orderedRingLanguage.Formula R := impF.iAlls (Fin n)
  have htr := hQE.realize_algebraMap (S := S) sent id
  have hS : sent.Realize (algebraMap R S ∘ id) ↔
      ∀ x : Fin n → S, (φA.baseChange S).holds x →
        ∃ y : Fin m → S, (φG.baseChange S).holds (Fin.append x y) := by
    simp only [sent, impF, proj, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
      Function.comp_id]
    refine forall_congr' fun x => imp_congr ?_ (exists_congr fun y => ?_)
    · exact RealClosedQESemialgebraic.realize_toFirstOrder φA S x
    · rw [DiamondIntegral.Section5.splitTupleFormula_realize]
      exact RealClosedQESemialgebraic.realize_toFirstOrder φG S (Fin.append x y)
  have hR : sent.Realize id ↔
      ∀ x : Fin n → R, φA.holds x → ∃ y : Fin m → R, φG.holds (Fin.append x y) := by
    simp only [sent, impF, proj, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs]
    refine forall_congr' fun x => imp_congr ?_ (exists_congr fun y => ?_)
    · exact RealClosedQESemialgebraic.realize_toFirstOrder_self φA x
    · rw [DiamondIntegral.Section5.splitTupleFormula_realize]
      exact RealClosedQESemialgebraic.realize_toFirstOrder_self φG (Fin.append x y)
  exact hS.symm.trans (htr.trans hR)

/-- Two formulas defining the same semialgebraic set over `R` define the same set after base
change to `S`. -/
theorem formula_baseChange_set_eq (hQE : RealClosedQuantifierElimination)
    {n : ℕ} {φ ψ : Semialgebraic.Formula R n}
    (h : {x : Fin n → R | φ.holds x} = {x : Fin n → R | ψ.holds x}) :
    {x : Fin n → S | (φ.baseChange S).holds x} =
      {x : Fin n → S | (ψ.baseChange S).holds x} := by
  have hallR : ∀ x : Fin n → R, (formulaIff φ ψ).holds x := fun x => by
    rw [holds_formulaIff]
    exact Set.ext_iff.mp h x
  have hallS := (forall_baseChange_iff (S := S) hQE (formulaIff φ ψ)).mpr hallR
  ext x
  have hx := hallS x
  rw [baseChange_formulaIff, holds_formulaIff] at hx
  exact hx

/-- `setBaseChange` agrees with coefficient extension of any defining formula of `A`. -/
theorem setBaseChange_eq_of_formula (hQE : RealClosedQuantifierElimination)
    {n : ℕ} {A : Set (Fin n → R)} (hA : Semialgebraic.IsSemialgebraic A)
    (φ : Semialgebraic.Formula R n) (hφ : A = {x | φ.holds x}) :
    setBaseChange S A hA = {x | (φ.baseChange S).holds x} :=
  formula_baseChange_set_eq hQE ((Classical.choose_spec hA).symm.trans hφ)

theorem setBaseChange_empty (hQE : RealClosedQuantifierElimination) (n : ℕ) :
    setBaseChange S (∅ : Set (Fin n → R)) isSemialgebraic_empty = ∅ := by
  have h : (∅ : Set (Fin n → R)) = {x | (Semialgebraic.Formula.neg (.zero 0)).holds x} := by
    ext x
    simp
  rw [setBaseChange_eq_of_formula hQE isSemialgebraic_empty _ h]
  ext x
  simp [Semialgebraic.Formula.baseChange]

theorem setBaseChange_univ (hQE : RealClosedQuantifierElimination) (n : ℕ) :
    setBaseChange S (Set.univ : Set (Fin n → R)) Semialgebraic.isSemialgebraic_univ =
      Set.univ := by
  have h : (Set.univ : Set (Fin n → R)) = {x | (Semialgebraic.Formula.zero 0).holds x} := by
    ext x
    simp
  rw [setBaseChange_eq_of_formula hQE Semialgebraic.isSemialgebraic_univ _ h]
  ext x
  simp [Semialgebraic.Formula.baseChange]

theorem setBaseChange_union (hQE : RealClosedQuantifierElimination)
    {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
    setBaseChange S (A ∪ B) (hA.union hB) = setBaseChange S A hA ∪ setBaseChange S B hB := by
  obtain ⟨φ, rfl⟩ := hA
  obtain ⟨ψ, rfl⟩ := hB
  have hu : {x : Fin n → R | φ.holds x} ∪ {x | ψ.holds x} =
      {x | (formulaOr φ ψ).holds x} := by
    ext x
    exact (holds_formulaOr φ ψ x).symm
  rw [setBaseChange_eq_of_formula hQE _ _ hu,
    setBaseChange_eq_of_formula hQE ⟨φ, rfl⟩ φ rfl,
    setBaseChange_eq_of_formula hQE ⟨ψ, rfl⟩ ψ rfl,
    baseChange_formulaOr]
  ext x
  exact holds_formulaOr (φ.baseChange S) (ψ.baseChange S) x

theorem setBaseChange_disjoint (hQE : RealClosedQuantifierElimination)
    {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
    (hdisj : Disjoint A B) :
    Disjoint (setBaseChange S A hA) (setBaseChange S B hB) := by
  obtain ⟨φ, rfl⟩ := hA
  obtain ⟨ψ, rfl⟩ := hB
  have hinter : ∀ x : Fin n → R, (Semialgebraic.Formula.neg (.and φ ψ)).holds x := fun x h =>
    Set.disjoint_left.mp hdisj h.1 h.2
  have hinterS := (forall_baseChange_iff (S := S) hQE (.neg (.and φ ψ))).mpr hinter
  rw [setBaseChange_eq_of_formula hQE ⟨φ, rfl⟩ φ rfl,
    setBaseChange_eq_of_formula hQE ⟨ψ, rfl⟩ ψ rfl, Set.disjoint_left]
  intro x h1 h2
  exact hinterS x ⟨h1, h2⟩

theorem setBaseChange_prod (hQE : RealClosedQuantifierElimination)
    {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B) :
    setBaseChange S (semialgebraicProd A B) (isSemialgebraic_prod hA hB) =
      semialgebraicProd (setBaseChange S A hA) (setBaseChange S B hB) := by
  obtain ⟨φ, rfl⟩ := hA
  obtain ⟨ψ, rfl⟩ := hB
  let χ : Semialgebraic.Formula R (n + m) :=
    .and (formulaPreimage (Fin.castAdd m) φ) (formulaPreimage (Fin.natAdd n) ψ)
  have hχ : semialgebraicProd {x : Fin n → R | φ.holds x} {y : Fin m → R | ψ.holds y} =
      {z | χ.holds z} := by
    ext z
    simp [χ, semialgebraicProd, holds_formulaPreimage]
  rw [setBaseChange_eq_of_formula hQE _ χ hχ,
    setBaseChange_eq_of_formula hQE ⟨φ, rfl⟩ φ rfl,
    setBaseChange_eq_of_formula hQE ⟨ψ, rfl⟩ ψ rfl]
  ext z
  simp [χ, Semialgebraic.Formula.baseChange, baseChange_formulaPreimage, holds_formulaPreimage,
    semialgebraicProd]

/-- Transfer of semialgebraic bijections across a real closed field extension. -/
theorem setBaseChange_equiv (hQE : RealClosedQuantifierElimination)
    {n m : ℕ} {A : Set (Fin n → R)} {B : Set (Fin m → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
    (h : SemialgebraicEquiv A B) :
    SemialgebraicEquiv (setBaseChange S A hA) (setBaseChange S B hB) := by
  obtain ⟨e⟩ := h
  obtain ⟨φA, rfl⟩ := hA
  obtain ⟨φB, rfl⟩ := hB
  obtain ⟨φG, hφG⟩ := e.semialgebraic_graph
  rw [setBaseChange_eq_of_formula hQE ⟨φA, rfl⟩ φA rfl,
    setBaseChange_eq_of_formula hQE ⟨φB, rfl⟩ φB rfl]
  let A_S : Set (Fin n → S) := {x | (φA.baseChange S).holds x}
  let B_S : Set (Fin m → S) := {y | (φB.baseChange S).holds y}
  have hmemG (x : Fin n → R) (y : Fin m → R) :
      φG.holds (Fin.append x y) ↔ ∃ hx : φA.holds x, (e.equiv ⟨x, hx⟩).val = y := by
    have h1 : Fin.append x y ∈ semialgebraicGraph e.equiv ↔ φG.holds (Fin.append x y) := by
      rw [hφG]; rfl
    exact h1.symm.trans (append_mem_semialgebraicGraph e.equiv x y)
  -- (i) Graph entries lie in A_S × B_S
  have hdom : ∀ x : Fin n → S, ∀ y : Fin m → S,
      (φG.baseChange S).holds (Fin.append x y) →
      (φA.baseChange S).holds x ∧ (φB.baseChange S).holds y := by
    let ψ := formulaImp φG (.and (formulaPreimage (Fin.castAdd m) φA)
      (formulaPreimage (Fin.natAdd n) φB))
    have hR : ∀ z : Fin (n + m) → R, ψ.holds z := by
      intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv n m R).surjective z
      change ψ.holds (Fin.append x y)
      rw [holds_formulaImp]
      intro hz
      obtain ⟨hx, hy⟩ := (hmemG x y).mp hz
      have hB' : φB.holds y := hy ▸ (e.equiv ⟨x, hx⟩).property
      simp only [Semialgebraic.Formula.holds, holds_formulaPreimage, append_comp_castAdd,
        append_comp_natAdd]
      exact ⟨hx, hB'⟩
    have hS := (forall_baseChange_iff (S := S) hQE ψ).mpr hR
    intro x y hxy
    have hz := hS (Fin.append x y)
    simp only [ψ, baseChange_formulaImp, Semialgebraic.Formula.baseChange,
      baseChange_formulaPreimage, holds_formulaImp, Semialgebraic.Formula.holds,
      holds_formulaPreimage, append_comp_castAdd, append_comp_natAdd] at hz
    exact hz hxy
  -- (ii) Total on A_S
  have htot : ∀ x : Fin n → S, (φA.baseChange S).holds x →
      ∃ y : Fin m → S, (φG.baseChange S).holds (Fin.append x y) := by
    refine (forall_imp_exists_baseChange_iff (S := S) hQE φA φG).mpr ?_
    intro x hx
    exact ⟨(e.equiv ⟨x, hx⟩).val, (hmemG x _).mpr ⟨hx, rfl⟩⟩
  -- (iii) Single-valued (functional)
  have hfunc : ∀ x : Fin n → S, ∀ y₁ y₂ : Fin m → S,
      (φG.baseChange S).holds (Fin.append x y₁) →
      (φG.baseChange S).holds (Fin.append x y₂) → y₁ = y₂ := by
    let p₁ : Fin (n + m) → Fin ((n + m) + m) := Fin.castAdd m
    let p₂ : Fin (n + m) → Fin ((n + m) + m) :=
      Fin.addCases (fun i => Fin.castAdd m (Fin.castAdd m i)) (Fin.natAdd (n + m))
    let q₁ : Fin m → Fin ((n + m) + m) := fun j => Fin.castAdd m (Fin.natAdd n j)
    let q₂ : Fin m → Fin ((n + m) + m) := Fin.natAdd (n + m)
    let ψ := formulaImp (.and (formulaPreimage p₁ φG) (formulaPreimage p₂ φG))
      (formulaEqCoords q₁ q₂)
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
      simp only [ψ, holds_formulaImp, Semialgebraic.Formula.holds, holds_formulaPreimage,
        holds_formulaEqCoords, hp₁, hp₂, hq₁, hq₂]
      rintro ⟨h1, h2⟩
      obtain ⟨hx, rfl⟩ := (hmemG x y₁).mp h1
      obtain ⟨_, hy₂⟩ := (hmemG x y₂).mp h2
      exact hy₂
    have hS := (forall_baseChange_iff (S := S) hQE ψ).mpr hR
    intro x y₁ y₂ h1 h2
    have hw := hS (Fin.append (Fin.append x y₁) y₂)
    simp only [ψ, baseChange_formulaImp, Semialgebraic.Formula.baseChange,
      baseChange_formulaPreimage, baseChange_formulaEqCoords, holds_formulaImp,
      Semialgebraic.Formula.holds, holds_formulaPreimage, holds_formulaEqCoords,
      hp₁, hp₂, hq₁, hq₂] at hw
    exact hw ⟨h1, h2⟩
  -- (iv) Injective
  have hinj : ∀ x₁ x₂ : Fin n → S, ∀ y : Fin m → S,
      (φG.baseChange S).holds (Fin.append x₁ y) →
      (φG.baseChange S).holds (Fin.append x₂ y) → x₁ = x₂ := by
    let p₁ : Fin (n + m) → Fin ((n + n) + m) :=
      Fin.addCases (fun i => Fin.castAdd m (Fin.castAdd n i)) (Fin.natAdd (n + n))
    let p₂ : Fin (n + m) → Fin ((n + n) + m) :=
      Fin.addCases (fun i => Fin.castAdd m (Fin.natAdd n i)) (Fin.natAdd (n + n))
    let q₁ : Fin n → Fin ((n + n) + m) := fun i => Fin.castAdd m (Fin.castAdd n i)
    let q₂ : Fin n → Fin ((n + n) + m) := fun i => Fin.castAdd m (Fin.natAdd n i)
    let ψ := formulaImp (.and (formulaPreimage p₁ φG) (formulaPreimage p₂ φG))
      (formulaEqCoords q₁ q₂)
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
      simp only [ψ, holds_formulaImp, Semialgebraic.Formula.holds, holds_formulaPreimage,
        holds_formulaEqCoords, hp₁, hp₂, hq₁, hq₂]
      rintro ⟨h1, h2⟩
      obtain ⟨hx₁, hy₁⟩ := (hmemG x₁ y).mp h1
      obtain ⟨hx₂, hy₂⟩ := (hmemG x₂ y).mp h2
      exact congrArg Subtype.val (e.equiv.injective (Subtype.ext (hy₁.trans hy₂.symm)))
    have hS := (forall_baseChange_iff (S := S) hQE ψ).mpr hR
    intro x₁ x₂ y h1 h2
    have hw := hS (Fin.append (Fin.append x₁ x₂) y)
    simp only [ψ, baseChange_formulaImp, Semialgebraic.Formula.baseChange,
      baseChange_formulaPreimage, baseChange_formulaEqCoords, holds_formulaImp,
      Semialgebraic.Formula.holds, holds_formulaPreimage, holds_formulaEqCoords,
      hp₁, hp₂, hq₁, hq₂] at hw
    exact hw ⟨h1, h2⟩
  -- (v) Surjective onto B_S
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
        ∃ x : Fin n → R, (formulaPreimage swap φG).holds (Fin.append y x) := by
      intro y hy
      refine ⟨(e.equiv.symm ⟨y, hy⟩).val, ?_⟩
      rw [holds_formulaPreimage, hswap]
      exact (hmemG _ y).mpr ⟨(e.equiv.symm ⟨y, hy⟩).property,
        congrArg Subtype.val (e.equiv.apply_symm_apply ⟨y, hy⟩)⟩
    have hS := (forall_imp_exists_baseChange_iff (S := S) hQE φB (formulaPreimage swap φG)).mpr hR
    intro y hy
    obtain ⟨x, hx⟩ := hS y hy
    rw [baseChange_formulaPreimage, holds_formulaPreimage, hswap] at hx
    exact ⟨x, hx⟩
  -- Assemble the bijection over S with graph defined by φG.baseChange S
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
  refine ⟨⟨equivS, ⟨φG.baseChange S, ?_⟩⟩⟩
  ext w
  obtain ⟨⟨x, y⟩, rfl⟩ := (tupleProdEquiv n m S).surjective w
  change Fin.append x y ∈ semialgebraicGraph equivS ↔ (φG.baseChange S).holds (Fin.append x y)
  rw [append_mem_semialgebraicGraph]
  constructor
  · rintro ⟨hx, rfl⟩
    exact hto_mem ⟨x, hx⟩
  · intro hxy
    have hx : x ∈ A_S := (hdom x y hxy).1
    exact ⟨hx, hfunc x _ y (hto_mem ⟨x, hx⟩) hxy⟩

end BaseChangeTransfer

end SemialgebraicEuler

section BaseChange

private theorem baseChange_empty_cls (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] {X : Semialgebraic.Object R} (hX : X.domain = ∅) :
    KDefPlus.cls (SemialgebraicEuler.objectBaseChange S X) = 0 := by
  apply KDefPlus.cls_empty
  have h : X.domain = {x | (Semialgebraic.Formula.neg (.zero 0)).holds x} := by
    ext x
    simp [hX]
  change SemialgebraicEuler.setBaseChange S X.domain X.semialgebraic = ∅
  rw [SemialgebraicEuler.setBaseChange_eq_of_formula hQE X.semialgebraic _ h]
  ext x
  simp [Semialgebraic.Formula.baseChange]

private theorem baseChange_unit_cls (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] :
    KDefPlus.cls (SemialgebraicEuler.objectBaseChange S (defUnitObject R)) = 1 := by
  have h := SemialgebraicEuler.setBaseChange_univ (R := R) (S := S) hQE 0
  exact (KDefPlus.cls_eq_of_domain_eq
    (SemialgebraicEuler.setBaseChange_isSemialgebraic S _ Semialgebraic.isSemialgebraic_univ)
    Semialgebraic.isSemialgebraic_univ h).trans KDefPlus.cls_unit

private theorem baseChange_disjointUnion_cls (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] {n : ℕ} {A B : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
    (hdisj : Disjoint A B) :
    KDefPlus.cls (SemialgebraicEuler.objectBaseChange S ⟨n, A ∪ B, hA.union hB⟩) =
      KDefPlus.cls (SemialgebraicEuler.objectBaseChange S ⟨n, A, hA⟩) +
        KDefPlus.cls (SemialgebraicEuler.objectBaseChange S ⟨n, B, hB⟩) := by
  have hAs := SemialgebraicEuler.setBaseChange_isSemialgebraic S A hA
  have hBs := SemialgebraicEuler.setBaseChange_isSemialgebraic S B hB
  have hu := SemialgebraicEuler.setBaseChange_union (S := S) hQE hA hB
  have hd := SemialgebraicEuler.setBaseChange_disjoint (S := S) hQE hA hB hdisj
  exact (KDefPlus.cls_eq_of_domain_eq
    (SemialgebraicEuler.setBaseChange_isSemialgebraic S (A ∪ B) (hA.union hB))
    (hAs.union hBs) hu).trans (KDefPlus.cls_disjointUnion hAs hBs hd)

private theorem baseChange_prod_cls (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] (X Y : Semialgebraic.Object R) :
    KDefPlus.cls (SemialgebraicEuler.objectBaseChange S (defProdObject X Y)) =
      KDefPlus.cls (SemialgebraicEuler.objectBaseChange S X) *
        KDefPlus.cls (SemialgebraicEuler.objectBaseChange S Y) := by
  have hXs := SemialgebraicEuler.setBaseChange_isSemialgebraic S X.domain X.semialgebraic
  have hYs := SemialgebraicEuler.setBaseChange_isSemialgebraic S Y.domain Y.semialgebraic
  have hp := SemialgebraicEuler.setBaseChange_prod (S := S) hQE X.semialgebraic Y.semialgebraic
  exact (KDefPlus.cls_eq_of_domain_eq
    (SemialgebraicEuler.setBaseChange_isSemialgebraic S _
      (isSemialgebraic_prod X.semialgebraic Y.semialgebraic))
    (isSemialgebraic_prod hXs hYs) hp).trans
    (KDefPlus.cls_prod (SemialgebraicEuler.objectBaseChange S X)
      (SemialgebraicEuler.objectBaseChange S Y))

/-- Base change semiring homomorphism `KDefPlus R →+* KDefPlus S` for an extension of real closed
fields, induced by extending coefficients of defining formulas. -/
def KDefPlus.baseChange (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] : KDefPlus R →+* KDefPlus S :=
  KDefPlus.lift (fun X => KDefPlus.cls (SemialgebraicEuler.objectBaseChange S X))
    (fun {X Y} h => KDefPlus.cls_bij
      (SemialgebraicEuler.setBaseChange_equiv hQE X.semialgebraic Y.semialgebraic h))
    (fun hX => baseChange_empty_cls hQE R S hX)
    (baseChange_unit_cls hQE R S)
    (fun hA hB hdisj => baseChange_disjointUnion_cls hQE R S hA hB hdisj)
    (fun X Y => baseChange_prod_cls hQE R S X Y)

/-- Base change ring homomorphism `KDef R →+* KDef S` for an extension of real closed fields. -/
def KDef.baseChange (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] : KDef R →+* KDef S :=
  SemiringGroupification.map (KDefPlus.baseChange hQE R S)

@[simp]
theorem KDef.baseChange_cls (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] (X : Semialgebraic.Object R) :
    KDef.baseChange hQE R S (KDef.cls X) =
      KDef.cls (SemialgebraicEuler.objectBaseChange S X) := by
  unfold KDef.baseChange KDef.cls KDef.ofPlus
  rw [SemiringGroupification.map_of, KDefPlus.baseChange, KDefPlus.lift_cls]

/-- On the class of a set defined by a formula `φ` over `R`, `KDef.baseChange` yields the class of
the set defined over `S` by `φ.baseChange S` (independent of the choice of `φ`). -/
@[simp]
theorem KDef.baseChange_formula (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] {n : ℕ} (φ : Semialgebraic.Formula R n) :
    KDef.baseChange hQE R S (KDef.cls (formulaObject φ)) =
      KDef.cls (formulaObject (φ.baseChange S)) := by
  rw [KDef.baseChange_cls]
  exact KDef.cls_eq_of_domain_eq _ _
    (SemialgebraicEuler.setBaseChange_eq_of_formula hQE ⟨φ, rfl⟩ φ rfl)

/-- Base change sends the class of any semialgebraic set defined by a formula `φ` to the class of
the extended formula's truth set, regardless of which defining formula is chosen. -/
theorem KDef.baseChange_clsSet_of_formula (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] {n : ℕ} {A : Set (Fin n → R)}
    (hA : Semialgebraic.IsSemialgebraic A) (φ : Semialgebraic.Formula R n)
    (hφ : A = {x | φ.holds x}) :
    KDef.baseChange hQE R S (KDef.clsSet A hA) =
      KDef.cls (formulaObject (φ.baseChange S)) := by
  rw [KDef.cls_eq_of_domain_eq hA ⟨φ, rfl⟩ hφ]
  exact KDef.baseChange_formula hQE R S φ

/-- The o-minimal Euler characteristic is preserved by base change between real closed fields
(by uniqueness of ring homomorphisms `KDef R →+* ℤ`). -/
theorem ominimalEuler_baseChange (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S]
    (hcell : SemialgebraicCellDecomposition) (heuler : SemialgebraicEulerExistence) :
    (ominimalEuler hcell heuler S).toRingHom.comp (KDef.baseChange hQE R S) =
      (ominimalEuler hcell heuler R).toRingHom :=
  ominimalEuler_unique hcell heuler R _

/-- Pointwise invariance of the o-minimal Euler characteristic for any formula under real closed
field extension. -/
theorem ominimalEuler_baseChange_formula (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S]
    (hcell : SemialgebraicCellDecomposition) (heuler : SemialgebraicEulerExistence)
    {n : ℕ} (φ : Semialgebraic.Formula R n) :
    ominimalEuler hcell heuler S (KDef.cls (formulaObject (φ.baseChange S))) =
      ominimalEuler hcell heuler R (KDef.cls (formulaObject φ)) := by
  have h := DFunLike.congr_fun (ominimalEuler_baseChange hQE R S hcell heuler)
    (KDef.cls (formulaObject φ))
  simpa only [RingHom.comp_apply, KDef.baseChange_formula, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe] using h

end BaseChange

/-! #### Instantiation for `ℝ → RealPuiseux` -/

section RealToPuiseux

/-- The existing `Algebra ℝ RealPuiseux` structure (`ConstantPuiseuxPoints.constAlgebra`) has
`algebraMap ℝ RealPuiseux = realToRealPuiseux`. -/
theorem algebraMap_real_realPuiseux_eq :
    algebraMap ℝ RealPuiseux = realToRealPuiseux := by
  apply RingHom.ext
  intro r
  have hcomp : algebraMap ℝ RealPuiseux r = realLaurentToRealPuiseux (HahnSeries.C r) := by
    change realLaurentToRealPuiseux ((algebraMap ℝ RealLaurent) r) = _
    congr 1
    rw [HahnSeries.algebraMap_apply']
    exact HahnSeries.ofPowerSeries_C r
  rw [hcomp]
  apply Subtype.ext
  ext q
  rw [realToRealPuiseux_coe]
  simp [realLaurentToRealPuiseux, DiamondIntegral.Section5.laurentToPuiseux,
    DiamondIntegral.Section5.laurentToRational, HahnSeries.C_apply]

/-- Base change of semialgebraic Grothendieck classes from `ℝ` to `RealPuiseux`, along
`realToRealPuiseux`. -/
def realToRealPuiseuxBaseChange (hQE : RealClosedQuantifierElimination) :
    KDef ℝ →+* KDef RealPuiseux :=
  KDef.baseChange hQE ℝ RealPuiseux

/-- Extending a semialgebraic formula over `ℝ` to `RealPuiseux` maps every polynomial's
coefficients by `realToRealPuiseux`. -/
theorem formula_baseChange_realPuiseux_map {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.map (algebraMap ℝ RealPuiseux) p = MvPolynomial.map realToRealPuiseux p := by
  rw [algebraMap_real_realPuiseux_eq]

/-- Extending a semialgebraic formula over `ℝ` to `RealPuiseux` via `realToRealPuiseux` agrees
with `Semialgebraic.Formula.baseChange RealPuiseux`. -/
theorem realToRealPuiseuxBaseChange_formula (hQE : RealClosedQuantifierElimination)
    {n : ℕ} (φ : Semialgebraic.Formula ℝ n) :
    realToRealPuiseuxBaseChange hQE (KDef.cls (formulaObject φ)) =
      KDef.cls (formulaObject (φ.baseChange RealPuiseux)) :=
  KDef.baseChange_formula hQE ℝ RealPuiseux φ

/-- The o-minimal Euler characteristic of a semialgebraic set defined over `ℝ` does not change
when the set is interpreted in `RealPuiseux` (used in the proof of Lemma 4.14). -/
theorem ominimalEuler_realToRealPuiseuxBaseChange
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition) (heuler : SemialgebraicEulerExistence) :
    (ominimalEuler hcell heuler RealPuiseux).toRingHom.comp (realToRealPuiseuxBaseChange hQE) =
      (ominimalEuler hcell heuler ℝ).toRingHom :=
  ominimalEuler_baseChange hQE ℝ RealPuiseux hcell heuler

/-- Pointwise form for a formula over `ℝ`: its o-minimal Euler characteristic in `RealPuiseux`
equals its o-minimal Euler characteristic in `ℝ`. -/
theorem ominimalEuler_realToRealPuiseux_formula
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition) (heuler : SemialgebraicEulerExistence)
    {n : ℕ} (φ : Semialgebraic.Formula ℝ n) :
    ominimalEuler hcell heuler RealPuiseux (KDef.cls (formulaObject (φ.baseChange RealPuiseux))) =
      ominimalEuler hcell heuler ℝ (KDef.cls (formulaObject φ)) :=
  ominimalEuler_baseChange_formula hQE ℝ RealPuiseux hcell heuler φ

end RealToPuiseux

end MotivicMilnor.Section4
