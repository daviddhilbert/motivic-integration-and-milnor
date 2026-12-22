import MilnorSection3.RealGround
import MilnorSection3.Variety.RealPointComparison

/-!
# Section 3.5 · Puiseux varieties defined over the Laurent field

The paragraph before Remark 3.25 uses the category of real Puiseux varieties and
biregular isomorphisms defined over the real Laurent series field. We use a
constructible affine presentation, with equations and local rational charts over
the coefficient field. Evaluating these formulas over the point field gives the
underlying constructible sets. The presentation also gives the forgetful
homomorphism to the real-point Grothendieck ring.
-/

set_option autoImplicit false

noncomputable section

open Classical CategoryTheory
open SpecialTransformations.Section4
open MotivicMilnor.Section3.RealConstructible (AlgFormula)

namespace MotivicMilnor.Section3

namespace PuiseuxVarieties

variable {S K : Type} [Field S] [Field K] [Algebra S K]

open MvPolynomial

theorem eval_map_coefficients {n : ℕ} (x : Fin n → K) (p : MvPolynomial (Fin n) S) :
    eval x (map (algebraMap S K) p) = aeval x p := by
  rw [MvPolynomial.eval_map, aeval_def]

theorem holdsIn_rename {n m : ℕ} (f : Fin m → Fin n) (φ : AlgFormula S m) (x : Fin n → K) :
    (φ.rename f).holdsIn x ↔ φ.holdsIn (x ∘ f) := by
  induction φ with
  | zero p => simp [AlgFormula.rename, aeval_rename]
  | and φ ψ hφ hψ => simp [AlgFormula.rename, hφ, hψ]
  | neg φ hφ => simp [AlgFormula.rename, hφ]

theorem holdsIn_prod {n m : ℕ} (φ : AlgFormula S n) (ψ : AlgFormula S m)
    (z : Fin (n + m) → K) :
    (φ.prod ψ).holdsIn z ↔ φ.holdsIn (z ∘ Fin.castAdd m) ∧
      ψ.holdsIn (z ∘ Fin.natAdd n) := by
  simp [AlgFormula.prod, holdsIn_rename]

/-- The same Boolean polynomial formula after extending its coefficients to the point field. -/
def mapFormula {n : ℕ} : AlgFormula S n → AlgFormula K n
  | .zero p => .zero (map (algebraMap S K) p)
  | .and φ ψ => .and (mapFormula φ) (mapFormula ψ)
  | .neg φ => .neg (mapFormula φ)

theorem holds_mapFormula {n : ℕ} (φ : AlgFormula S n) (x : Fin n → K) :
    (mapFormula φ).holds x ↔ φ.holdsIn x := by
  induction φ with
  | zero p => simp only [mapFormula, AlgFormula.holds_zero, eval_map_coefficients,
      AlgFormula.holdsIn_zero]
  | and φ ψ hφ hψ => simp [mapFormula, hφ, hψ]
  | neg φ hφ => simp [mapFormula, hφ]

open Variety.RealAlgebraicSets in
theorem aeval_clearDenom {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) S)
    (Q : MvPolynomial (Fin n) S) (N : ℕ) (h : MvPolynomial (Fin m) S)
    (hN : h.totalDegree ≤ N) (y : Fin n → K) (hQ : aeval y Q ≠ 0) :
    aeval y (clearDenom P Q N h) =
      aeval (fun j => aeval y (P j) / aeval y Q) h * aeval y Q ^ N := by
  let ι := algebraMap S K
  have hs : (map ι h).support = h.support := h.support_map_of_injective ι.injective
  have hdeg : (map ι h).totalDegree ≤ N := by
    simpa only [totalDegree, hs] using hN
  have hmap : map ι (clearDenom P Q N h) =
      clearDenom (fun j => map ι (P j)) (map ι Q) N (map ι h) := by
    simp [clearDenom, hs, coeff_map]
  simpa only [← hmap, ι, eval_map_coefficients] using
    eval_clearDenom (fun j => map ι (P j)) (map ι Q) N (map ι h) hdeg y
      (by
        change eval y (map (algebraMap S K) Q) ≠ 0
        rwa [eval_map_coefficients])

/-- Regularity with specified coefficients. A finite tuple of local quotients can be
put over a common denominator by multiplying its denominators. -/
def RegularOver {n m : ℕ} (D : Set (Fin n → K)) (f : D → Fin m → K) : Prop :=
  ∀ x : D, ∃ d q : MvPolynomial (Fin n) S,
    ∃ p : Fin m → MvPolynomial (Fin n) S,
      aeval x.val d ≠ 0 ∧
        ∀ y : D, aeval y.val d ≠ 0 →
          aeval y.val q ≠ 0 ∧ f y = fun j => aeval y.val (p j) / aeval y.val q

theorem regularOver_poly {n m : ℕ} (D : Set (Fin n → K))
    (p : Fin m → MvPolynomial (Fin n) S) :
    RegularOver (S := S) D (fun y j => aeval y.val (p j)) := by
  intro x
  exact ⟨1, 1, p, by simp, fun y _ => by simp⟩

theorem RegularOver.forget {n m : ℕ} {D : Set (Fin n → K)} {f : D → Fin m → K}
    (hf : RegularOver (S := S) D f) : RealConstructible.Regular D f := by
  intro x
  obtain ⟨d, q, p, hx, h⟩ := hf x
  refine ⟨map (algebraMap S K) d, by rwa [eval_map_coefficients],
    fun j => map (algebraMap S K) (p j), fun _ => map (algebraMap S K) q, ?_⟩
  intro y hy j
  rw [eval_map_coefficients] at hy
  obtain ⟨hq, heq⟩ := h y hy
  simpa only [eval_map_coefficients] using And.intro hq (congrFun heq j)

open Variety.RealAlgebraicSets in
theorem RegularOver.comp {n m l : ℕ} {D : Set (Fin n → K)} {E : Set (Fin m → K)}
    {f : D → E} {g : E → Fin l → K}
    (hf : RegularOver (S := S) D (fun x => (f x).val))
    (hg : RegularOver (S := S) E g) : RegularOver (S := S) D (fun x => g (f x)) := by
  intro x
  obtain ⟨a, b, p, hax, hf⟩ := hf x
  obtain ⟨d, q, r, hdx, hg⟩ := hg (f x)
  let N := max q.totalDegree (Finset.univ.sup fun j : Fin l => (r j).totalDegree)
  let A := clearDenom p b d.totalDegree d
  let Q := clearDenom p b N q
  let R := fun j => clearDenom p b N (r j)
  have hclear (y : D) (hy : aeval y.val a ≠ 0)
      (c : MvPolynomial (Fin m) S) (M : ℕ) (hc : c.totalDegree ≤ M) :
      aeval y.val (clearDenom p b M c) = aeval (f y).val c * aeval y.val b ^ M := by
    obtain ⟨hb, hfy⟩ := hf y hy
    change (f y).val = _ at hfy
    rw [hfy]
    exact aeval_clearDenom p b M c hc y.val hb
  refine ⟨a * A, Q, R, ?_, ?_⟩
  · rw [map_mul, hclear x hax d _ le_rfl]
    exact mul_ne_zero hax (mul_ne_zero hdx (pow_ne_zero _ (hf x hax).1))
  · intro y hy
    rw [map_mul] at hy
    have hay := left_ne_zero_of_mul hy
    have hAy := right_ne_zero_of_mul hy
    rw [hclear y hay d _ le_rfl] at hAy
    obtain ⟨hq, heq⟩ := hg (f y) (left_ne_zero_of_mul hAy)
    have hby := pow_ne_zero N (hf y hay).1
    have hQ : aeval y.val Q = aeval (f y).val q * aeval y.val b ^ N :=
      hclear y hay q _ (le_max_left _ _)
    refine ⟨by rw [hQ]; exact mul_ne_zero hq hby, funext fun j => ?_⟩
    have hr : (r j).totalDegree ≤ N :=
      (Finset.le_sup (f := fun i : Fin l => (r i).totalDegree) (Finset.mem_univ j)).trans
        (le_max_right _ _)
    change g (f y) j = aeval y.val (R j) / aeval y.val Q
    rw [hclear y hay (r j) _ hr, hQ, mul_div_mul_right _ _ hby, heq]

end PuiseuxVarieties

namespace PuiseuxVariety

open PuiseuxVarieties
open MvPolynomial (aeval)

/-- The objects of the category in Section 3.5 before Remark 3.25. An object is
presented by a Boolean polynomial formula over the coefficient field `S`,
evaluated in the point field `K`. The Puiseux case uses the real Laurent
series field for `S` and the real Puiseux field for `K`. -/
structure Object (S K : Type) [Field S] [Field K] [Algebra S K] where
  /-- The number of ambient affine coordinates. -/
  arity : ℕ
  /-- A constructible formula with coefficients in `S`. -/
  formula : AlgFormula S arity

variable {S K : Type} [Field S] [Field K] [Algebra S K]

namespace Object

/-- The `K)-points of the specified constructible formula. -/
def domain (X : Object S K) : Set (Fin X.arity → K) :=
  {x | X.formula.holdsIn x}

/-- Cut an object by an additional constructible condition over `S`. -/
def inter (X : Object S K) (A : AlgFormula S X.arity) : Object S K :=
  ⟨X.arity, X.formula.and A⟩

/-- The complement of a constructible cut inside an object. -/
def sdiff (X : Object S K) (A : AlgFormula S X.arity) : Object S K :=
  ⟨X.arity, X.formula.sdiff A⟩

/-- The constructible point set after forgetting the coefficient restriction. -/
def forget (X : Object S K) : RealConstructible.Object K :=
  ⟨X.arity, X.domain, ⟨mapFormula X.formula, Set.ext fun x => (holds_mapFormula _ x).symm⟩⟩

end Object

/-- The empty variety over the coefficient field. -/
def emptyObject (S K : Type) [Field S] [Field K] [Algebra S K] : Object S K :=
  ⟨0, AlgFormula.bot⟩

/-- The point over the coefficient field. -/
def pointObject (S K : Type) [Field S] [Field K] [Algebra S K] : Object S K :=
  ⟨0, AlgFormula.top⟩

/-- Cartesian product, with coordinates concatenated. -/
def product (X Y : Object S K) : Object S K :=
  ⟨X.arity + Y.arity, X.formula.prod Y.formula⟩

/-- The morphisms in the category of Section 3.5 before Remark 3.25. The
underlying bijection on the point sets and its inverse both admit local
rational expressions with coefficients in `S`. In this presentation
isomorphisms are identified by their action on those points. -/
structure Iso (X Y : Object S K) where
  /-- The bijection of point sets. -/
  toEquiv : X.domain ≃ Y.domain
  /-- Regularity of the forward map with coefficients in `S`. -/
  regular : RegularOver (S := S) X.domain (fun x => (toEquiv x).val)
  /-- Regularity of the inverse map with coefficients in `S`. -/
  invRegular : RegularOver (S := S) Y.domain (fun y => (toEquiv.symm y).val)

namespace Iso

variable {X Y Z : Object S K}

@[ext]
theorem ext {e e' : Iso X Y} (h : e.toEquiv = e'.toEquiv) : e = e' := by
  cases e
  cases e'
  cases h
  rfl

/-- Identity isomorphism over the coefficient field. -/
def refl (X : Object S K) : Iso X X where
  toEquiv := Equiv.refl X.domain
  regular := by
    simpa using regularOver_poly (S := S) X.domain MvPolynomial.X
  invRegular := by
    simpa using regularOver_poly (S := S) X.domain MvPolynomial.X

/-- Inverse isomorphism over the coefficient field. -/
def symm (e : Iso X Y) : Iso Y X :=
  ⟨e.toEquiv.symm, e.invRegular, e.regular⟩

/-- Compose isomorphisms over the coefficient field. -/
def trans (e : Iso X Y) (f : Iso Y Z) : Iso X Z :=
  ⟨e.toEquiv.trans f.toEquiv, e.regular.comp f.regular, f.invRegular.comp e.invRegular⟩

/-- Forget that all coefficients of the isomorphism lie in `S`. -/
def forget (e : Iso X Y) : RealConstructible.BiregularIso X.forget Y.forget :=
  ⟨e.toEquiv, e.regular.forget, e.invRegular.forget⟩

end Iso

/-- Section 3.5 before Remark 3.25 presents these varieties with isomorphisms
as morphisms. In the affine constructible presentation they form a groupoid. -/
instance : Groupoid (Object S K) where
  Hom := Iso
  id := Iso.refl
  comp := Iso.trans
  inv := Iso.symm
  id_comp e := Iso.ext (Equiv.refl_trans e.toEquiv)
  comp_id e := Iso.ext (Equiv.trans_refl e.toEquiv)
  assoc e f g := Iso.ext (Equiv.trans_assoc e.toEquiv f.toEquiv g.toEquiv)
  inv_comp e := Iso.ext (Equiv.symm_trans_self e.toEquiv)
  comp_inv e := Iso.ext (Equiv.self_trans_symm e.toEquiv)

/-- The constructible cuts defined over the coefficient field. -/
def ConstructibleCut (X Y Z : Object S K) : Prop :=
  ∃ A : AlgFormula S X.arity, Y = X.inter A ∧ Z = X.sdiff A

/-- The scissor presentation for the Grothendieck ring in Section 3.5 before
Remark 3.25. It imposes isomorphism over the coefficient field, constructible
cuts, and Cartesian multiplication. -/
def presentation (S K : Type) [Field S] [Field K] [Algebra S K] :
    PositiveGrothendieck.Presentation (Object S K) where
  iso X Y := Nonempty (Iso X Y)
  empty := emptyObject S K
  unit := pointObject S K
  product := product
  scissor Y Z X E := ConstructibleCut X Y Z ∧ E = emptyObject S K

/-- The Grothendieck ring of the category in Section 3.5 before Remark 3.25,
using the constructible presentation over `S`. -/
abbrev KRing (S K : Type) [Field S] [Field K] [Algebra S K] :=
  PositiveGrothendieck.KRing (presentation S K)

/-- The Grothendieck class of a constructible variety over the coefficient field. -/
def cls (X : Object S K) : KRing S K :=
  PositiveGrothendieck.ringOf (presentation S K) X

end PuiseuxVariety

namespace PuiseuxVarieties

variable {S K : Type} [Field S] [Field K] [Algebra S K]

open MvPolynomial

/-- The numerator tuple and the common denominator of a local rational map
on a principal open. -/
structure Chart (S : Type) [Field S] (n m : ℕ) where
  guard : MvPolynomial (Fin n) S
  denom : MvPolynomial (Fin n) S
  numer : Fin m → MvPolynomial (Fin n) S

namespace Chart

variable {n m : ℕ}

def active (c : Chart S n m) (x : Fin n → K) : Prop :=
  aeval x c.guard ≠ 0 ∧ aeval x c.denom ≠ 0

def value (c : Chart S n m) (x : Fin n → K) : Fin m → K :=
  fun j => aeval x (c.numer j) / aeval x c.denom

def openFormula (c : Chart S n m) : AlgFormula S (n + m) :=
  ((AlgFormula.nonzero c.guard).and (AlgFormula.nonzero c.denom)).rename (Fin.castAdd m)

theorem holdsIn_openFormula (c : Chart S n m) (x : Fin n → K) (y : Fin m → K) :
    c.openFormula.holdsIn (Fin.append x y) ↔ c.active x := by
  simp [openFormula, active, holdsIn_rename, AlgFormula.nonzero, Function.comp_def,
    Fin.append_left]

theorem holdsIn_conjList {l : ℕ} (formulas : List (AlgFormula S l)) (x : Fin l → K) :
    (AlgFormula.conjList formulas).holdsIn x ↔ ∀ φ ∈ formulas, φ.holdsIn x := by
  induction formulas with
  | nil => simp [AlgFormula.conjList, AlgFormula.top]
  | cons φ l ih => simp [AlgFormula.conjList, ih]

theorem holdsIn_or {l : ℕ} (φ ψ : AlgFormula S l) (x : Fin l → K) :
    (φ.or ψ).holdsIn x ↔ φ.holdsIn x ∨ ψ.holdsIn x := by
  change ¬ (¬ φ.holdsIn x ∧ ¬ ψ.holdsIn x) ↔ _
  tauto

def equations (c : Chart S n m) : AlgFormula S (n + m) :=
  AlgFormula.conjList (List.ofFn fun j : Fin m =>
    .zero (MvPolynomial.X (Fin.natAdd n j) * MvPolynomial.rename (Fin.castAdd m) c.denom -
      MvPolynomial.rename (Fin.castAdd m) (c.numer j)))

theorem holdsIn_equations (c : Chart S n m) (x : Fin n → K) (y : Fin m → K)
    (h : c.active x) :
    c.equations.holdsIn (Fin.append x y) ↔ y = c.value x := by
  rw [equations, holdsIn_conjList, funext_iff]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    AlgFormula.holdsIn_zero, map_sub, map_mul, aeval_X, aeval_rename,
    Fin.append_right, Function.comp_def, Fin.append_left, sub_eq_zero]
  exact forall_congr' fun j => (eq_div_iff h.2).symm

/-- The graph uses the first chart whose open condition holds. Extending the
coefficients can change the agreement of chart expressions, so this order
makes the graph single-valued over every extension of the coefficient field. -/
def graphList : List (Chart S n m) → AlgFormula S (n + m)
  | [] => AlgFormula.bot
  | c :: l => (c.openFormula.and c.equations).or (c.openFormula.neg.and (graphList l))

theorem graphList_functional (l : List (Chart S n m)) {x : Fin n → K} {y z : Fin m → K}
    (hy : (graphList l).holdsIn (Fin.append x y))
    (hz : (graphList l).holdsIn (Fin.append x z)) : y = z := by
  induction l with
  | nil => simp [graphList, AlgFormula.bot] at hy
  | cons c l ih =>
    simp only [graphList, holdsIn_or, AlgFormula.holdsIn_and, AlgFormula.holdsIn_neg,
      holdsIn_openFormula] at hy hz
    by_cases h : c.active x
    · exact ((holdsIn_equations c x y h).mp (hy.resolve_right fun h' => h'.1 h).2).trans
        ((holdsIn_equations c x z h).mp (hz.resolve_right fun h' => h'.1 h).2).symm
    · exact ih (hy.resolve_left fun h' => h h'.1).2 (hz.resolve_left fun h' => h h'.1).2

theorem graphList_correct (l : List (Chart S n m)) (x : Fin n → K) (y z : Fin m → K)
    (hval : ∀ c ∈ l, c.active x → c.value x = z)
    (hcovers : ∃ c ∈ l, c.active x) :
    (graphList l).holdsIn (Fin.append x y) ↔ y = z := by
  induction l with
  | nil => simp at hcovers
  | cons c l ih =>
    simp only [graphList, holdsIn_or, AlgFormula.holdsIn_and, AlgFormula.holdsIn_neg,
      holdsIn_openFormula]
    by_cases h : c.active x
    · simp [h, holdsIn_equations c x y h, hval c (List.mem_cons_self) h]
    · have hl : ∃ c ∈ l, c.active x := by
        obtain ⟨b, hb, hbact⟩ := hcovers
        exact ⟨b, (List.mem_cons.mp hb).resolve_left fun hbc => h (hbc ▸ hbact), hbact⟩
      simp only [h, false_and, not_false_eq_true, true_and, false_or]
      exact ih (fun b hb => hval b (List.mem_cons_of_mem _ hb)) hl

end Chart

open Variety.RealAlgebraicSets in
theorem RegularOver.exists_charts {n m : ℕ} {D : Set (Fin n → K)} {f : D → Fin m → K}
    (hf : RegularOver (S := S) D f) :
    ∃ l : List (Chart S n m),
      (∀ x : D, ∃ c ∈ l, c.active x.val) ∧
      (∀ x : D, ∀ c ∈ l, c.active x.val → c.value x.val = f x) := by
  choose d q p hd hf using hf
  let toChart (x : D) : Chart S n m := ⟨d x, q x, p x⟩
  obtain ⟨F, hF⟩ := finite_principal_subcover
    (fun x : D => map (algebraMap S K) (d x))
    (fun x => by rw [eval_map_coefficients]; exact hd x)
  refine ⟨F.toList.map toChart, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hval⟩ := hF x
    rw [eval_map_coefficients] at hval
    exact ⟨toChart y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩,
      hval, (hf y x hval).1⟩
  · intro x c hc ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
    exact (hf y x ha.1).2.symm

end PuiseuxVarieties

namespace PuiseuxVariety.Iso

open PuiseuxVarieties

variable {S K : Type} [Field S] [Field K] [Algebra S K]
variable {X Y : Object S K}

/-- A constructible graph over the Laurent field for the forward map of an
isomorphism in the paragraph before Remark 3.25. The charts are chosen on the
real point set. On extension the formula defines a partial map, and its
domain is restricted when the inverse and target conditions are imposed. -/
def forwardFormula (e : Iso X Y) : AlgFormula S (X.arity + Y.arity) :=
  (X.formula.rename (Fin.castAdd Y.arity)).and
    (Chart.graphList e.regular.exists_charts.choose)

/-- A constructible graph over the Laurent field for the inverse map in the
paragraph before Remark 3.25. -/
def inverseFormula (e : Iso X Y) : AlgFormula S (Y.arity + X.arity) :=
  e.symm.forwardFormula

/-- The graph formula recovers the forward map on all of its real points,
as required for the restriction in Section 3.5 before Remark 3.25. -/
theorem holdsIn_forwardFormula (e : Iso X Y) {x : Fin X.arity → K} {y : Fin Y.arity → K} :
    e.forwardFormula.holdsIn (Fin.append x y) ↔
      ∃ hx : x ∈ X.domain, (e.toEquiv ⟨x, hx⟩).val = y := by
  simp only [forwardFormula, AlgFormula.holdsIn_and, holdsIn_rename, Function.comp_def,
    Fin.append_left]
  by_cases hx : x ∈ X.domain
  · have h := e.regular.exists_charts.choose_spec
    rw [Chart.graphList_correct _ x y _ (h.2 ⟨x, hx⟩) (h.1 ⟨x, hx⟩)]
    exact ⟨fun h' => ⟨hx, h'.2.symm⟩, fun h' => ⟨hx, h'.choose_spec.symm⟩⟩
  · exact ⟨fun h => False.elim (hx h.1), fun h => False.elim (hx h.choose)⟩

/-- The inverse graph recovers the inverse isomorphism on all its real points
in the restriction of Section 3.5 before Remark 3.25. -/
theorem holdsIn_inverseFormula (e : Iso X Y) {y : Fin Y.arity → K} {x : Fin X.arity → K} :
    e.inverseFormula.holdsIn (Fin.append y x) ↔
      ∃ hy : y ∈ Y.domain, (e.toEquiv.symm ⟨y, hy⟩).val = x :=
  e.symm.holdsIn_forwardFormula

/-- The graph used in Section 3.5 before Remark 3.25 stays single-valued over
any field extension, because chart applicability depends on the input alone. -/
theorem forwardFormula_functional (e : Iso X Y) {E : Type} [Field E] [Algebra S E]
    {x : Fin X.arity → E} {y y' : Fin Y.arity → E}
    (h : e.forwardFormula.holdsIn (Fin.append x y))
    (h' : e.forwardFormula.holdsIn (Fin.append x y')) : y = y' :=
  Chart.graphList_functional _ h.2 h'.2

/-- The inverse graph used in Section 3.5 before Remark 3.25 also stays
single-valued over any field extension. -/
theorem inverseFormula_functional (e : Iso X Y) {E : Type} [Field E] [Algebra S E]
    {y : Fin Y.arity → E} {x x' : Fin X.arity → E}
    (h : e.inverseFormula.holdsIn (Fin.append y x))
    (h' : e.inverseFormula.holdsIn (Fin.append y x')) : x = x' :=
  e.symm.forwardFormula_functional h h'

end PuiseuxVariety.Iso

namespace PuiseuxVarieties

open PuiseuxVariety

variable {S K : Type} [Field S] [Field K] [Algebra S K]

private theorem forget_emptyObject :
    (emptyObject S K).forget = RealConstructible.emptyObject K := by
  change RealConstructible.Object.mk 0 _ _ = RealConstructible.Object.mk 0 _ _
  congr 1
  ext x
  simp [Object.domain, emptyObject, AlgFormula.bot]

private theorem forget_pointObject :
    (pointObject S K).forget = RealConstructible.pointObject K := by
  change RealConstructible.Object.mk 0 _ _ = RealConstructible.Object.mk 0 _ _
  congr 1
  ext x
  simp [Object.domain, pointObject, AlgFormula.top]

private theorem forget_product (X Y : Object S K) :
    (product X Y).forget = RealConstructible.product X.forget Y.forget := by
  change RealConstructible.Object.mk (X.arity + Y.arity) _ _ =
    RealConstructible.Object.mk (X.arity + Y.arity) _ _
  congr 1
  ext x
  exact holdsIn_prod X.formula Y.formula x

private theorem forget_cut {X Y Z : Object S K} (h : ConstructibleCut X Y Z) :
    RealConstructible.ConstructibleCut X.forget Y.forget Z.forget := by
  obtain ⟨A, rfl, rfl⟩ := h
  refine ⟨{x | A.holdsIn x}, ⟨mapFormula A, Set.ext fun x => (holds_mapFormula A x).symm⟩,
    rfl, rfl⟩

end PuiseuxVarieties

namespace PuiseuxVariety

open PuiseuxVarieties

variable {S K : Type} [Field S] [Field K] [Algebra S K]

/-- The forgetful homomorphism of Section 3.5 before Remark 3.25 in the
constructible presentation of the real Grothendieck ring. It keeps each
point set and allows coefficients from the point field in its defining
formulas and regular isomorphisms. -/
def forgetConstructible : KRing S K →+* RealConstructible.K K :=
  PositiveGrothendieck.ringUniversalEquiv (presentation S K)
    { toFun := fun X => RealConstructible.cls X.forget
      iso := fun h => h.elim fun e => RealConstructible.cls_biregular e.forget
      empty := forget_emptyObject (S := S) (K := K) ▸ RealConstructible.cls_emptyObject K
      unit := forget_pointObject (S := S) (K := K) ▸ RealConstructible.cls_pointObject K
      product := fun X Y => by
        change RealConstructible.cls (product X Y).forget = _
        rw [forget_product, RealConstructible.cls_product]
      scissor := fun ⟨h, hE⟩ => by
        rw [hE, forget_emptyObject, RealConstructible.cls_emptyObject, add_zero]
        exact (RealConstructible.cls_scissor (forget_cut h)).symm }

@[simp]
theorem forgetConstructible_cls (X : Object S K) :
    forgetConstructible (cls X) = RealConstructible.cls X.forget :=
  PositiveGrothendieck.ringUniversalEquiv_of _ _ _

/-- The comparison of the two presentations of the real Grothendieck ring
used in Section 3.5. This is the injectivity part of the real-point
comparison over the chosen point field; over a real closed field it holds by the argument that
Section 3.2 gives over `ℝ`. Surjectivity of the canonical comparison is already available. -/
structure RealPointComparison (K : Type) [Field K] : Prop where
  /-- The canonical homomorphism to the constructible presentation is injective. -/
  injective : Function.Injective (RealVariety.pointsBCRQuotGen K)

/-- The forgetful homomorphism of Section 3.5 before Remark 3.25, with
target written in the real-point quotient presentation used by Theorem
3.23. The comparison hypothesis identifies this with the constructible
presentation of the target. -/
def forget (h : RealPointComparison K) : KRing S K →+* RealVariety.K K :=
  (RingEquiv.ofBijective (RealVariety.pointsBCRQuotGen K)
    ⟨h.injective, RealVariety.pointsBCRQuotGen_surjective K⟩).symm.toRingHom.comp
    forgetConstructible

/-- The forgetful map of Section 3.5 sends each generator to its original
point set, after comparing the quotient and constructible presentations. -/
@[simp]
theorem pointsBCRQuotGen_forget_cls (h : RealPointComparison K) (X : Object S K) :
    RealVariety.pointsBCRQuotGen K (forget h (cls X)) = RealConstructible.cls X.forget := by
  let e := RingEquiv.ofBijective (RealVariety.pointsBCRQuotGen K)
    ⟨h.injective, RealVariety.pointsBCRQuotGen_surjective K⟩
  change e (e.symm (forgetConstructible (cls X))) = _
  rw [e.apply_symm_apply, forgetConstructible_cls]

/-- The canonical Laurent coefficient embedding in the real Puiseux field. -/
instance realLaurentAlgebra : Algebra RealLaurent RealPuiseux :=
  realLaurentToRealPuiseux.toAlgebra

/-- The category `tRVar_S` of Section 3.5 before Remark 3.25, in the
constructible affine presentation over `S = ℝ((t))`. -/
abbrev PuiseuxObject := Object RealLaurent RealPuiseux

/-- The Grothendieck ring of `tRVar_S` appearing in Section 3.5 before
Remark 3.25. -/
abbrev KPuiseux := KRing RealLaurent RealPuiseux

end PuiseuxVariety

end MotivicMilnor.Section3
