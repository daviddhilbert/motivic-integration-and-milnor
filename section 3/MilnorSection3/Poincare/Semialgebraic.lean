import MilnorSection3.Variety.RealAlgebraicSets
import Section4.MultivariateLocal

/-!
# Section 3.5 · Semialgebraic sets and continuous maps

The semialgebraic homology used in Theorem 3.23 starts with sets defined by finite Boolean
combinations of polynomial equations and strict polynomial inequalities. A map between these sets
is continuous semialgebraic if it is continuous for the subspace topologies of the finite products
of the ordered field and its graph is semialgebraic. These definitions work over any ordered field,
with the order topology on the field. The paper applies them over real closed fields.

Polynomial preimages and precomposition by polynomial maps work over any ordered field.
Composition of arbitrary semialgebraic maps uses the Tarski–Seidenberg projection theorem
([BCR, §2.2]), treated here as a named hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3.Semialgebraic

open Variety.RealAlgebraicSets

/-- Quantifier-free syntax for the semialgebraic subsets used in Section 3.5 of the paper.
The atomic predicates are polynomial vanishing and strict positivity, and conjunction and
negation generate all finite Boolean combinations. -/
inductive Formula (R : Type) [Field R] (n : ℕ) : Type
  /-- The equation `p(x) = 0`. -/
  | zero (p : MvPolynomial (Fin n) R)
  /-- The strict inequality `p(x) > 0`. -/
  | pos (p : MvPolynomial (Fin n) R)
  /-- Conjunction. -/
  | and (φ ψ : Formula R n)
  /-- Negation. -/
  | neg (φ : Formula R n)

namespace Formula

variable {R : Type} [Field R] [LinearOrder R] {n m : ℕ}

/-- Evaluate a formula at a tuple over the ordered coefficient field. -/
@[simp]
def holds : Formula R n → (Fin n → R) → Prop
  | .zero p, x => MvPolynomial.eval x p = 0
  | .pos p, x => 0 < MvPolynomial.eval x p
  | .and φ ψ, x => φ.holds x ∧ ψ.holds x
  | .neg φ, x => ¬ φ.holds x

/-- Pull back a formula by a tuple of polynomials. -/
def subst (p : Fin m → MvPolynomial (Fin n) R) : Formula R m → Formula R n
  | .zero q => .zero (MvPolynomial.bind₁ p q)
  | .pos q => .pos (MvPolynomial.bind₁ p q)
  | .and φ ψ => .and (φ.subst p) (ψ.subst p)
  | .neg φ => .neg (φ.subst p)

@[simp]
theorem holds_subst (p : Fin m → MvPolynomial (Fin n) R)
    (φ : Formula R m) (x : Fin n → R) :
    (φ.subst p).holds x ↔ φ.holds (fun i => MvPolynomial.eval x (p i)) := by
  induction φ <;> simp [subst, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁, *]

/-- Regard an algebraically constructible formula as a semialgebraic formula. -/
def ofAlgFormula : RealConstructible.AlgFormula R n → Formula R n
  | .zero p => .zero p
  | .and φ ψ => .and (ofAlgFormula φ) (ofAlgFormula ψ)
  | .neg φ => .neg (ofAlgFormula φ)

@[simp]
theorem holds_ofAlgFormula (φ : RealConstructible.AlgFormula R n) (x : Fin n → R) :
    (ofAlgFormula φ).holds x ↔ φ.holds x := by
  induction φ <;> simp [ofAlgFormula, *]

end Formula

variable {R : Type} [Field R] [LinearOrder R] {n m : ℕ}

/-- A semialgebraic subset of `R^n` in Section 3.5 of the paper is the truth set of a finite Boolean
combination of polynomial equations and strict polynomial inequalities. Here the field need only
be ordered. -/
def IsSemialgebraic (s : Set (Fin n → R)) : Prop :=
  ∃ φ : Formula R n, s = {x | φ.holds x}

theorem isSemialgebraic_eq_zero (p : MvPolynomial (Fin n) R) :
    IsSemialgebraic {x | MvPolynomial.eval x p = 0} :=
  ⟨.zero p, rfl⟩

theorem isSemialgebraic_pos (p : MvPolynomial (Fin n) R) :
    IsSemialgebraic {x | 0 < MvPolynomial.eval x p} :=
  ⟨.pos p, rfl⟩

theorem isSemialgebraic_nonneg [IsStrictOrderedRing R] (p : MvPolynomial (Fin n) R) :
    IsSemialgebraic {x | 0 ≤ MvPolynomial.eval x p} :=
  ⟨.neg (.pos (-p)), by ext x; simp⟩

theorem isSemialgebraic_univ : IsSemialgebraic (Set.univ : Set (Fin n → R)) :=
  ⟨.zero 0, by ext x; simp⟩

theorem IsSemialgebraic.compl {s : Set (Fin n → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic sᶜ := by
  obtain ⟨φ, rfl⟩ := hs
  exact ⟨.neg φ, rfl⟩

theorem IsSemialgebraic.inter {s t : Set (Fin n → R)}
    (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    IsSemialgebraic (s ∩ t) := by
  obtain ⟨φ, rfl⟩ := hs
  obtain ⟨ψ, rfl⟩ := ht
  exact ⟨.and φ ψ, rfl⟩

theorem IsSemialgebraic.union {s t : Set (Fin n → R)}
    (hs : IsSemialgebraic s) (ht : IsSemialgebraic t) :
    IsSemialgebraic (s ∪ t) := by
  simpa only [Set.compl_inter, compl_compl] using (hs.compl.inter ht.compl).compl

theorem isSemialgebraic_biInter {ι : Type*} (I : Finset ι) (s : ι → Set (Fin n → R))
    (hs : ∀ i ∈ I, IsSemialgebraic (s i)) :
    IsSemialgebraic (⋂ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (isSemialgebraic_univ (R := R) (n := n))
  | insert i I hi ih =>
    have heq : (⋂ j ∈ insert i I, s j) = s i ∩ ⋂ j ∈ I, s j := by
      ext x
      simp
    rw [heq]
    exact (hs i (Finset.mem_insert_self i I)).inter
      (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))

theorem isSemialgebraic_iInter {ι : Type*} [Fintype ι] {s : ι → Set (Fin n → R)}
    (hs : ∀ i, IsSemialgebraic (s i)) :
    IsSemialgebraic (⋂ i, s i) := by
  simpa using isSemialgebraic_biInter Finset.univ s (fun i _ => hs i)

theorem IsSemialgebraic.of_isAlgConstructible {s : Set (Fin n → R)}
    (hs : RealConstructible.IsAlgConstructible s) : IsSemialgebraic s := by
  obtain ⟨φ, rfl⟩ := hs
  exact ⟨Formula.ofAlgFormula φ, by ext x; simp⟩

theorem IsSemialgebraic.preimage_polynomial {s : Set (Fin m → R)}
    (hs : IsSemialgebraic s) (p : Fin m → MvPolynomial (Fin n) R) :
    IsSemialgebraic ((fun x i => MvPolynomial.eval x (p i)) ⁻¹' s) := by
  obtain ⟨φ, rfl⟩ := hs
  exact ⟨φ.subst p, by ext x; simp⟩

theorem IsSemialgebraic.preimage_coordinates {s : Set (Fin m → R)}
    (hs : IsSemialgebraic s) (i : Fin m → Fin n) :
    IsSemialgebraic ((fun x => x ∘ i) ⁻¹' s) := by
  simpa [Function.comp_def] using hs.preimage_polynomial (fun j => MvPolynomial.X (i j))

/-- Tarski–Seidenberg ([BCR, §2.2]) in coordinates. This named hypothesis asserts that
projection along a finite block of coordinates preserves the semialgebraic subsets defined by
`Formula`. It is used for arbitrary graph composition. -/
class TarskiSeidenberg (R : Type) [Field R] [LinearOrder R] : Prop where
  /-- The subset of the first block of coordinates obtained by existentially quantifying over
  the second is semialgebraic. -/
  project {n m : ℕ} {s : Set (Fin (n + m) → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic {x : Fin n → R | ∃ y : Fin m → R, Fin.append x y ∈ s}

/-- A semialgebraic subset of a finite-dimensional affine space, with its ambient arity. -/
structure Object (R : Type) [Field R] [LinearOrder R] where
  /-- The ambient number of coordinates. -/
  arity : ℕ
  /-- The underlying subset of affine space. -/
  domain : Set (Fin arity → R)
  /-- The underlying subset is semialgebraic. -/
  semialgebraic : IsSemialgebraic domain

instance : CoeSort (Object R) Type := ⟨fun X => X.domain⟩

/-- The graph of a map of semialgebraic sets, with source coordinates first. -/
def graph {X Y : Object R} (f : X → Y) : Set (Fin (X.arity + Y.arity) → R) :=
  {z | ∃ hx : z ∘ Fin.castAdd Y.arity ∈ X.domain,
    (f ⟨_, hx⟩).val = z ∘ Fin.natAdd X.arity}

@[simp]
theorem append_mem_graph {X Y : Object R} (f : X → Y)
    (x : Fin X.arity → R) (y : Fin Y.arity → R) :
    Fin.append x y ∈ graph f ↔ ∃ hx : x ∈ X.domain, (f ⟨x, hx⟩).val = y := by
  have hx : Fin.append x y ∘ Fin.castAdd Y.arity = x :=
    funext (Fin.append_left x y)
  have hy : Fin.append x y ∘ Fin.natAdd X.arity = y :=
    funext (Fin.append_right x y)
  simp only [graph, Set.mem_ofPred_eq, hx, hy]

section Continuity

variable [TopologicalSpace R]

/-- The maps used to define semialgebraic singular simplices in Section 3.5 of the paper.
Continuity uses the subspace topologies of the finite products of `R`; the order topology on
`R` is imposed when applying these definitions to an ordered field. -/
structure ContinuousMap (X Y : Object R) where
  /-- The underlying map of subsets. -/
  toFun : X → Y
  /-- Continuity in the subspace topologies. -/
  continuous_toFun : Continuous toFun
  /-- The graph is semialgebraic. -/
  semialgebraic_graph : IsSemialgebraic (graph toFun)

namespace ContinuousMap

variable {X Y Z : Object R}

instance : FunLike (ContinuousMap X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    cases h
    rfl

@[ext]
theorem ext {f g : ContinuousMap X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

section PolynomialMaps

variable [IsStrictOrderedRing R] [OrderTopology R]

/-- A tuple of polynomials which maps one semialgebraic set into another restricts to a
continuous semialgebraic map. -/
def ofPolynomial (X Y : Object R) (p : Fin Y.arity → MvPolynomial (Fin X.arity) R)
    (hp : ∀ x : X, (fun j => MvPolynomial.eval x.val (p j)) ∈ Y.domain) :
    ContinuousMap X Y where
  toFun x := ⟨_, hp x⟩
  continuous_toFun :=
    ((continuous_pi fun j => (p j).continuous_eval).comp
      continuous_subtype_val).subtype_mk hp
  semialgebraic_graph := by
    let equation (j : Fin Y.arity) : Set (Fin (X.arity + Y.arity) → R) :=
      {z | MvPolynomial.eval z
        (MvPolynomial.rename (Fin.castAdd Y.arity) (p j) -
          MvPolynomial.X (Fin.natAdd X.arity j)) = 0}
    have heq : graph (fun x : X => (⟨_, hp x⟩ : Y)) =
        ((fun z => z ∘ Fin.castAdd Y.arity) ⁻¹' X.domain) ∩ ⋂ j, equation j := by
      ext z
      simp only [graph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        equation, map_sub, MvPolynomial.eval_rename, MvPolynomial.eval_X, sub_eq_zero]
      rw [← funext_iff]
      exact exists_prop
    rw [heq]
    exact (X.semialgebraic.preimage_coordinates _).inter
      (isSemialgebraic_iInter fun j => isSemialgebraic_eq_zero _)

@[simp]
theorem ofPolynomial_apply (p : Fin Y.arity → MvPolynomial (Fin X.arity) R)
    (hp : ∀ x : X, (fun j => MvPolynomial.eval x.val (p j)) ∈ Y.domain) (x : X) :
    (ofPolynomial X Y p hp x).val = fun j => MvPolynomial.eval x.val (p j) := rfl

/-- The identity continuous semialgebraic map. -/
def id (X : Object R) : ContinuousMap X X :=
  ofPolynomial X X MvPolynomial.X (fun x => by simp [x.property])

@[simp]
theorem id_apply (x : X) : id X x = x := by
  apply Subtype.ext
  ext j
  simp [id]

/-- Precompose a continuous semialgebraic map by a polynomial map. The graph is a polynomial
preimage intersected with the condition that the source coordinates lie in the source subset. -/
def compPolynomial (g : ContinuousMap Y Z) (p : Fin Y.arity → MvPolynomial (Fin X.arity) R)
    (hp : ∀ x : X, (fun j => MvPolynomial.eval x.val (p j)) ∈ Y.domain) :
    ContinuousMap X Z where
  toFun x := g (ofPolynomial X Y p hp x)
  continuous_toFun := g.continuous_toFun.comp (ofPolynomial X Y p hp).continuous_toFun
  semialgebraic_graph := by
    let q : Fin (Y.arity + Z.arity) → MvPolynomial (Fin (X.arity + Z.arity)) R :=
      Fin.addCases (fun j => MvPolynomial.rename (Fin.castAdd Z.arity) (p j))
        (fun j => MvPolynomial.X (Fin.natAdd X.arity j))
    have heval (x : Fin X.arity → R) (z : Fin Z.arity → R) :
        (fun j => MvPolynomial.eval (Fin.append x z) (q j)) =
          Fin.append (fun j => MvPolynomial.eval x (p j)) z := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [q, MvPolynomial.eval_rename, Function.comp_def, Fin.append_left]
      · simp [q, Fin.append_right]
    have heq : graph (fun x : X => g (ofPolynomial X Y p hp x)) =
        ((fun z => z ∘ Fin.castAdd Z.arity) ⁻¹' X.domain) ∩
          ((fun z j => MvPolynomial.eval z (q j)) ⁻¹' graph g.toFun) := by
      ext z
      obtain ⟨⟨x, z⟩, rfl⟩ := (tupleProdEquiv X.arity Z.arity R).surjective z
      change Fin.append x z ∈ _ ↔ Fin.append x z ∈ _
      simp only [append_mem_graph, Set.mem_inter_iff, Set.mem_preimage, heval]
      have hproj : Fin.append x z ∘ Fin.castAdd Z.arity = x :=
        funext (Fin.append_left x z)
      rw [hproj]
      constructor
      · rintro ⟨hx, hg⟩
        exact ⟨hx, hp ⟨x, hx⟩, hg⟩
      · rintro ⟨hx, _, hg⟩
        exact ⟨hx, hg⟩
    rw [heq]
    exact (X.semialgebraic.preimage_coordinates _).inter
      (g.semialgebraic_graph.preimage_polynomial q)

@[simp]
theorem compPolynomial_apply (g : ContinuousMap Y Z)
    (p : Fin Y.arity → MvPolynomial (Fin X.arity) R)
    (hp : ∀ x : X, (fun j => MvPolynomial.eval x.val (p j)) ∈ Y.domain) (x : X) :
    g.compPolynomial p hp x = g (ofPolynomial X Y p hp x) := rfl

end PolynomialMaps

/-- Compose continuous semialgebraic maps using projection of the intersection of the two
pulled-back graphs. -/
def comp [TarskiSeidenberg R] (g : ContinuousMap Y Z) (f : ContinuousMap X Y) :
    ContinuousMap X Z where
  toFun := g.toFun ∘ f.toFun
  continuous_toFun := g.continuous_toFun.comp f.continuous_toFun
  semialgebraic_graph := by
    let a := X.arity + Z.arity
    let left : Fin (X.arity + Y.arity) → Fin (a + Y.arity) :=
      Fin.addCases (fun i => Fin.castAdd Y.arity (Fin.castAdd Z.arity i)) (Fin.natAdd a)
    let right : Fin (Y.arity + Z.arity) → Fin (a + Y.arity) :=
      Fin.addCases (Fin.natAdd a) (fun i => Fin.castAdd Y.arity (Fin.natAdd X.arity i))
    let S : Set (Fin (a + Y.arity) → R) :=
      ((fun z => z ∘ left) ⁻¹' graph f.toFun) ∩ ((fun z => z ∘ right) ⁻¹' graph g.toFun)
    have hS : IsSemialgebraic S :=
      (f.semialgebraic_graph.preimage_coordinates left).inter
        (g.semialgebraic_graph.preimage_coordinates right)
    have heq : graph (g.toFun ∘ f.toFun) =
        {w | ∃ y : Fin Y.arity → R, Fin.append w y ∈ S} := by
      ext w
      obtain ⟨⟨x, z⟩, rfl⟩ := (tupleProdEquiv X.arity Z.arity R).surjective w
      change Fin.append x z ∈ _ ↔ ∃ y : Fin Y.arity → R, Fin.append (Fin.append x z) y ∈ S
      have hl (y : Fin Y.arity → R) :
          Fin.append (Fin.append x z) y ∘ left = Fin.append x y := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
          simp [left, a, Fin.append_left, Fin.append_right]
      have hr (y : Fin Y.arity → R) :
          Fin.append (Fin.append x z) y ∘ right = Fin.append y z := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
          simp [right, a, Fin.append_left, Fin.append_right]
      simp only [S, Set.mem_inter_iff, Set.mem_preimage, hl, hr, append_mem_graph]
      constructor
      · rintro ⟨hx, hz⟩
        exact ⟨(f ⟨x, hx⟩).val, ⟨hx, rfl⟩, (f ⟨x, hx⟩).property, hz⟩
      · rintro ⟨y, ⟨hx, rfl⟩, _, hz⟩
        exact ⟨hx, hz⟩
    rw [heq]
    exact TarskiSeidenberg.project hS

@[simp]
theorem comp_apply [TarskiSeidenberg R] (g : ContinuousMap Y Z) (f : ContinuousMap X Y)
    (x : X) : g.comp f x = g (f x) := rfl

end ContinuousMap

variable [IsStrictOrderedRing R] [OrderTopology R]

/-- Semialgebraic sets over an ordered field with semialgebraic projection form a category
with continuous semialgebraic maps as the morphisms. -/
instance Object.category [TarskiSeidenberg R] : CategoryTheory.Category (Object R) where
  Hom X Y := ContinuousMap X Y
  id := ContinuousMap.id
  comp f g := g.comp f
  id_comp f := ContinuousMap.ext fun x => by simp
  comp_id f := ContinuousMap.ext fun x => by simp
  assoc _ _ _ := rfl

/-- A homeomorphism given by a continuous semialgebraic map with a continuous semialgebraic
inverse. -/
structure Homeomorph (X Y : Object R) where
  /-- The forward continuous semialgebraic map. -/
  hom : ContinuousMap X Y
  /-- The inverse continuous semialgebraic map. -/
  inv : ContinuousMap Y X
  /-- The inverse cancels the forward map on the source. -/
  left_inv : Function.LeftInverse inv hom
  /-- The forward map cancels the inverse on the target. -/
  right_inv : Function.RightInverse inv hom

/-- A semialgebraic homeomorphism gives an isomorphism of semialgebraic sets. -/
def Homeomorph.toIso [TarskiSeidenberg R] {X Y : Object R} (e : Homeomorph X Y) :
    CategoryTheory.Iso X Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := ContinuousMap.ext fun x => by
    change e.inv.comp e.hom x = ContinuousMap.id X x
    simpa using e.left_inv x
  inv_hom_id := ContinuousMap.ext fun y => by
    change e.hom.comp e.inv y = ContinuousMap.id Y y
    simpa using e.right_inv y

end Continuity

end MotivicMilnor.Section3.Semialgebraic
