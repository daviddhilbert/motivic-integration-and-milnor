import MilnorSection3.Poincare.Semialgebraic
import MilnorSection3.Variety.VirtualPoincare

/-!
# Section 3.5 · Semialgebraic singular homology

The Poincaré polynomial in Theorem 3.23 uses homology with coefficients in `𝔽₂`. A singular
simplex over an ordered field is a continuous semialgebraic map from the standard simplex of
that field. Its face and degeneracy maps come from the affine maps that send vertices to
vertices. The standard simplex uses barycentric coordinates, and continuity uses the order
topology on the field and the induced topology on subsets of its finite powers.

The construction gives a simplicial set, the free simplicial `𝔽₂`-module on it, the alternating
face map chain complex, and its homology. Polynomial substitution suffices for precomposition
by affine simplex maps. Functoriality under arbitrary continuous semialgebraic maps uses the
projection property for semialgebraic sets.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite
open scoped BigOperators Simplicial

namespace MotivicMilnor.Section3.SemialgebraicHomology

open Semialgebraic

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The standard `n`-simplex over `R`, in its `n + 1` barycentric coordinates. -/
abbrev simplex (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) : Object R where
  arity := n + 1
  domain := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}
  semialgebraic := by
    have hcoord := isSemialgebraic_iInter
      (fun j : Fin (n + 1) => isSemialgebraic_nonneg (MvPolynomial.X (R := R) j))
    have hsum := isSemialgebraic_eq_zero
      ((∑ j : Fin (n + 1), MvPolynomial.X (R := R) j) - 1)
    convert hcoord.inter hsum using 1
    ext x
    simp [sub_eq_zero]

/-- The coordinate polynomials for the affine extension of a map of vertices. -/
def simplexPolynomial {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    MvPolynomial (Fin (m + 1)) R :=
  ∑ k ∈ Finset.univ.filter (fun k => f k = j), MvPolynomial.X k

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem eval_simplexPolynomial {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : Fin (m + 1) → R) (j : Fin (n + 1)) :
    MvPolynomial.eval x (simplexPolynomial f j) = FunOnFinite.linearMap R R f x j := by
  rw [FunOnFinite.linearMap_apply_apply]
  simp [simplexPolynomial]

theorem simplexPolynomial_mem {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : simplex R m) :
    (fun j => MvPolynomial.eval x.val (simplexPolynomial f j)) ∈ (simplex R n).domain := by
  change (∀ j, 0 ≤ MvPolynomial.eval x.val (simplexPolynomial f j)) ∧
    ∑ j, MvPolynomial.eval x.val (simplexPolynomial f j) = 1
  simp only [eval_simplexPolynomial, FunOnFinite.linearMap_apply_apply]
  exact ⟨fun _ => Finset.sum_nonneg (fun k _ => x.property.1 k),
    (Finset.sum_fiberwise Finset.univ f x.val).trans x.property.2⟩

variable [TopologicalSpace R] [OrderTopology R]

/-- The affine simplex map extending a vertex map by linearity in barycentric coordinates. -/
def simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    Semialgebraic.ContinuousMap (simplex R m) (simplex R n) :=
  Semialgebraic.ContinuousMap.ofPolynomial _ _ (simplexPolynomial f) (simplexPolynomial_mem f)

@[simp]
theorem simplexMap_apply_val {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : simplex R m) (j : Fin (n + 1)) :
    (simplexMap f x).val j = FunOnFinite.linearMap R R f x.val j :=
  eval_simplexPolynomial f x.val j

/-- A semialgebraic singular `n`-simplex in `X`, as used for the homology in Theorem 3.23. -/
abbrev SingularSimplex (X : Object R) (n : ℕ) : Type :=
  Semialgebraic.ContinuousMap (simplex R n) X

/-- Precomposition of a singular simplex by the affine extension of a vertex map. -/
def precompose {X : Object R} {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (s : SingularSimplex X n) : SingularSimplex X m :=
  s.compPolynomial (simplexPolynomial f) (simplexPolynomial_mem f)

@[simp]
theorem precompose_apply {X : Object R} {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (s : SingularSimplex X n) (x : simplex R m) : precompose f s x = s (simplexMap f x) := rfl

/-- The singular simplicial set entering the semialgebraic homology of Theorem 3.23.
Cofaces and codegeneracies act by precomposition with the affine simplex maps. -/
def singularSet (X : Object R) : SSet.{0} where
  obj n := SingularSimplex X n.unop.len
  map f := ↾(precompose f.unop.toOrderHom)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Semialgebraic.ContinuousMap.ext
    intro x
    apply congrArg s
    apply Subtype.ext
    funext j
    change (simplexMap (𝟙 n.unop : n.unop ⟶ n.unop).toOrderHom x).val j = x.val j
    calc
      _ = FunOnFinite.linearMap R R id x.val j := simplexMap_apply_val _ _ _
      _ = x.val j := by rw [FunOnFinite.linearMap_id, LinearMap.id_apply]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Semialgebraic.ContinuousMap.ext
    intro x
    apply congrArg s
    apply Subtype.ext
    funext j
    change (simplexMap ((f ≫ g).unop.toOrderHom) x).val j =
      (simplexMap f.unop.toOrderHom (simplexMap g.unop.toOrderHom x)).val j
    calc
      _ = FunOnFinite.linearMap R R (f.unop.toOrderHom ∘ g.unop.toOrderHom) x.val j :=
        simplexMap_apply_val _ _ _
      _ = FunOnFinite.linearMap R R f.unop.toOrderHom
          (FunOnFinite.linearMap R R g.unop.toOrderHom x.val) j := by
        rw [FunOnFinite.linearMap_comp, LinearMap.comp_apply]
      _ = _ := by
        refine Eq.trans ?_ (simplexMap_apply_val _ _ _).symm
        exact congrArg (fun v => FunOnFinite.linearMap R R f.unop.toOrderHom v j)
          (funext (simplexMap_apply_val (R := R) g.unop.toOrderHom x)).symm

/-- A face restricts to the affine inclusion that omits the corresponding vertex. -/
theorem face_eq_precompose {X : Object R} {n : ℕ} (j : Fin (n + 2))
    (s : SingularSimplex X (n + 1)) :
    (singularSet X).δ j s = precompose j.succAbove s := rfl

/-- A degeneracy precomposes with the affine map that identifies two adjacent vertices. -/
theorem degeneracy_eq_precompose {X : Object R} {n : ℕ} (j : Fin (n + 1))
    (s : SingularSimplex X n) :
    (singularSet X).σ j s = precompose j.predAbove s := rfl

/-- The free `𝔽₂`-module functor, realized as the direct sum of a copy of `𝔽₂` per basis element. -/
abbrev freeF2 : Type ⥤ ModuleCat.{0} (ZMod 2) :=
  CategoryTheory.Limits.sigmaConst.obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The free simplicial `𝔽₂`-module on the semialgebraic singular simplicial set. -/
abbrev simplicialModule (X : Object R) : SimplicialObject (ModuleCat.{0} (ZMod 2)) :=
  (singularSet X) ⋙ freeF2

/-- The alternating face map chain complex of the free simplicial `𝔽₂`-module. -/
abbrev chainComplex (X : Object R) : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (simplicialModule X)

/-- The semialgebraic homology module `Hᵢˢᵃ(X; 𝔽₂)` in Theorem 3.23. -/
abbrev homologyF2 (X : Object R) (i : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (chainComplex X).homology i

/-- The dimension of `Hᵢˢᵃ(X; 𝔽₂)` used for the coefficients in Theorem 3.23. -/
def bettiF2 (X : Object R) (i : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (homologyF2 X i)

section Functoriality

variable [TarskiSeidenberg R]

/-- Postcomposition of singular simplices defines the semialgebraic singular-set functor. -/
def singularSetFunctor : Object R ⥤ SSet.{0} where
  obj := singularSet
  map f := {
    app _ := ↾(fun s => f.comp s)
    naturality _ _ _ := by
      apply ConcreteCategory.hom_ext
      intro s
      apply Semialgebraic.ContinuousMap.ext
      intro x
      rfl }
  map_id X := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro s
    change SingularSimplex X n.unop.len at s
    apply Semialgebraic.ContinuousMap.ext
    intro x
    change Semialgebraic.ContinuousMap.id X (s x) = s x
    exact Semialgebraic.ContinuousMap.id_apply (s x)
  map_comp f g := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro s
    apply Semialgebraic.ContinuousMap.ext
    intro x
    rfl

/-- The semialgebraic homology of Theorem 3.23 as a functor in the semialgebraic set. -/
abbrev homologyFunctor (i : ℕ) : Object R ⥤ ModuleCat.{0} (ZMod 2) :=
  singularSetFunctor ⋙ (SimplicialObject.whiskering _ _).obj freeF2 ⋙
    AlgebraicTopology.alternatingFaceMapComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ i

/-- A semialgebraic homeomorphism induces an isomorphism on semialgebraic homology. -/
def homologyIso {X Y : Object R} (e : Semialgebraic.Homeomorph X Y) (i : ℕ) :
    homologyF2 X i ≅ homologyF2 Y i :=
  (homologyFunctor i).mapIso e.toIso

/-- Semialgebraic homeomorphisms preserve the Betti numbers of Theorem 3.23. -/
theorem bettiF2_eq_of_homeomorph {X Y : Object R} (e : Semialgebraic.Homeomorph X Y)
    (i : ℕ) :
    bettiF2 X i = bettiF2 Y i :=
  (homologyIso e i).toLinearEquiv.finrank_eq

end Functoriality

section RealComparison

open Convexity

/-- The barycentric coordinates of a point of Mathlib's real standard simplex. -/
def realSimplexCoordinates {n : ℕ} (t : StdSimplex ℝ (Fin (n + 1))) : simplex ℝ n :=
  ⟨t.weights, t.weights_nonneg, t.total_of_fintype⟩

theorem continuous_realSimplexCoordinates (n : ℕ) :
    Continuous (realSimplexCoordinates (n := n)) :=
  (continuous_pi (StdSimplex.continuous_weights_apply ℝ)).subtype_mk _

theorem simplexMap_realSimplexCoordinates {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (t : StdSimplex ℝ (Fin (m + 1))) :
    simplexMap f (realSimplexCoordinates t) = realSimplexCoordinates (t.map f) := by
  apply Subtype.ext
  funext j
  refine (simplexMap_apply_val f (realSimplexCoordinates t) j).trans ?_
  change FunOnFinite.linearMap ℝ ℝ f (t.weights : Fin (m + 1) → ℝ) j =
    (t.weights.mapDomain f) j
  change FunOnFinite.map f (t.weights : Fin (m + 1) → ℝ) j = (t.weights.mapDomain f) j
  simp [FunOnFinite.map]

/-- Regard a semialgebraic real simplex as a continuous simplex in Mathlib's coordinates. -/
def realSimplexContinuousMap {X : Object ℝ} {n : ℕ} (s : SingularSimplex X n) :
    C(StdSimplex ℝ (Fin (n + 1)), X.domain) :=
  ⟨s ∘ realSimplexCoordinates, s.continuous_toFun.comp (continuous_realSimplexCoordinates _)⟩

private theorem toSSetObjEquiv_symm_map {Y : TopCat.{0}} {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (g : C(StdSimplex ℝ (Fin (n.unop.len + 1)), Y)) :
    (TopCat.toSSet.obj Y).map f ((Y.toSSetObjEquiv n).symm g) =
      (Y.toSSetObjEquiv m).symm
        (g.comp ⟨StdSimplex.map f.unop, StdSimplex.continuous_map ℝ f.unop⟩) := rfl

/-- Forgetting semialgebraicity gives a map into the ordinary real singular simplicial set. -/
def comparisonSingularSet (X : Object ℝ) :
    singularSet X ⟶ TopCat.toSSet.obj (TopCat.of X.domain) where
  app n := ↾fun s => (TopCat.toSSetObjEquiv (TopCat.of X.domain) n).symm
    (realSimplexContinuousMap s)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro s
    change SingularSimplex X n.unop.len at s
    change (TopCat.toSSetObjEquiv (TopCat.of X.domain) m).symm
        (realSimplexContinuousMap (precompose f.unop.toOrderHom s)) =
      (TopCat.toSSet.obj (TopCat.of X.domain)).map f
        ((TopCat.toSSetObjEquiv (TopCat.of X.domain) n).symm (realSimplexContinuousMap s))
    rw [toSSetObjEquiv_symm_map]
    congr 1
    apply DFunLike.ext
    intro t
    change s (simplexMap f.unop.toOrderHom (realSimplexCoordinates t)) =
      s (realSimplexCoordinates (t.map f.unop.toOrderHom))
    rw [simplexMap_realSimplexCoordinates]

/-- The comparison map in Theorem 3.23's real specialization, induced by viewing a continuous
semialgebraic simplex as a continuous simplex. The map is defined here, and the literature
comparison asserts that it is an isomorphism on closed bounded semialgebraic sets. -/
def comparisonF2 (X : Object ℝ) (i : ℕ) :
    homologyF2 X i ⟶ VirtualPoincare.homologyF2 X.domain i :=
  (HomologicalComplex.homologyFunctor _ _ i).map
    (SSet.chainComplexMap (comparisonSingularSet X) (ModuleCat.of (ZMod 2) (ZMod 2)))

end RealComparison

end MotivicMilnor.Section3.SemialgebraicHomology
