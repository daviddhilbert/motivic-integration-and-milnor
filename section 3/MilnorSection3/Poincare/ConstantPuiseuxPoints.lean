import MilnorSection3.Poincare.PuiseuxVarieties
import MilnorSection3.Poincare.RealClosedQE
import MilnorSection3.Poincare.RealPuiseuxClosed

/-!
# Constant varieties in the Puiseux Grothendieck ring

A real constructible model gives a Laurent-defined Puiseux variety by interpreting its
polynomial tests with constant coefficients. Real closed field transfer extends the
finite rational charts of a biregular isomorphism and preserves the constructible cuts.
This constructs the scalar extension of real-point classes used in Corollary 3.27.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language SpecialTransformations.Section4
open MotivicMilnor.Section3.RealConstructible (AlgFormula)

namespace MotivicMilnor.Section3.ConstantPuiseuxPoints

private def AlgFormula.toSemialgebraic {R : Type} [Field R] {n : ℕ} :
    AlgFormula R n → Semialgebraic.Formula R n
  | .zero p => .zero p
  | .and φ ψ => .and (toSemialgebraic φ) (toSemialgebraic ψ)
  | .neg φ => .neg (toSemialgebraic φ)

private abbrev toFO {R : Type} [Field R] {n : ℕ} (φ : AlgFormula R n) :=
  RealClosedQESemialgebraic.toFirstOrder (AlgFormula.toSemialgebraic φ)

section Transfer

variable {R K : Type} [Field R] [Field K] [LinearOrder R] [LinearOrder K]
  [IsStrictOrderedRing R] [IsStrictOrderedRing K] [IsRealClosed R] [IsRealClosed K]
  [Algebra R K]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsStrictOrderedRing K] [IsRealClosed R] [IsRealClosed K] in
private theorem realize_toFO {n : ℕ} (φ : AlgFormula R n) (x : Fin n → K) :
    (toFO φ).Realize (Sum.elim (algebraMap R K) x) ↔ φ.holdsIn x := by
  rw [RealClosedQESemialgebraic.realize_toFirstOrder]
  induction φ <;> simp [AlgFormula.toSemialgebraic, Semialgebraic.Formula.baseChange,
    MvPolynomial.aeval_def, MvPolynomial.eval_map, *]

omit [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem realize_toFO_self {n : ℕ} (φ : AlgFormula R n) (x : Fin n → R) :
    (toFO φ).Realize (Sum.elim id x) ↔ φ.holds x := by
  rw [RealClosedQESemialgebraic.realize_toFirstOrder_self]
  induction φ <;> simp [AlgFormula.toSemialgebraic, *]

variable (hQE : RealClosedQuantifierElimination)
include hQE

private theorem forall_holdsIn {n : ℕ} (φ : AlgFormula R n) :
    (∀ x : Fin n → K, φ.holdsIn x) ↔ ∀ x : Fin n → R, φ.holds x := by
  simpa only [Formula.realize_iAlls, Function.comp_id, realize_toFO, realize_toFO_self]
    using hQE.realize_algebraMap (S := K) ((toFO φ).iAlls (Fin n)) id

private theorem implies_holdsIn {n : ℕ} (φ ψ : AlgFormula R n)
    (h : ∀ x : Fin n → R, φ.holds x → ψ.holds x) :
    ∀ x : Fin n → K, φ.holdsIn x → ψ.holdsIn x := by
  have ht := (forall_holdsIn (K := K) hQE (φ.and ψ.neg).neg).mpr (by simpa using h)
  simpa using ht

private theorem iff_holdsIn {n : ℕ} (φ ψ : AlgFormula R n)
    (h : ∀ x : Fin n → R, φ.holds x ↔ ψ.holds x) :
    ∀ x : Fin n → K, φ.holdsIn x ↔ ψ.holdsIn x :=
  fun x => ⟨implies_holdsIn hQE φ ψ (fun z => (h z).mp) x,
    implies_holdsIn hQE ψ φ (fun z => (h z).mpr) x⟩

private theorem forall_exists_holdsIn {n m : ℕ} (φ : AlgFormula R n)
    (ψ : AlgFormula R (n + m))
    (h : ∀ x : Fin n → R, φ.holds x → ∃ y : Fin m → R, ψ.holds (Fin.append x y)) :
    ∀ x : Fin n → K, φ.holdsIn x → ∃ y : Fin m → K, ψ.holdsIn (Fin.append x y) := by
  let σ := (toFO φ).imp ((DiamondIntegral.Section5.splitTupleFormula (toFO ψ)).iExs (Fin m))
  simpa only [σ, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Function.comp_id, DiamondIntegral.Section5.splitTupleFormula_realize,
    realize_toFO, realize_toFO_self] using
    (hQE.realize_algebraMap (S := K) (σ.iAlls (Fin n)) id).mpr
      (by simpa only [σ, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
        DiamondIntegral.Section5.splitTupleFormula_realize, realize_toFO_self] using h)

end Transfer

section Formulas

variable {R L K : Type} [Field R] [Field L] [Field K] [Algebra R L] [Algebra L K]
  [Algebra R K] [IsScalarTower R L K]

private theorem aeval_map {n : ℕ} (p : MvPolynomial (Fin n) R) (x : Fin n → K) :
    MvPolynomial.aeval x (MvPolynomial.map (algebraMap R L) p) = MvPolynomial.aeval x p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    ← IsScalarTower.algebraMap_eq R L K]

/-- Evaluate a Boolean polynomial presentation after mapping its coefficients. -/
abbrev formulaObject {n : ℕ} (φ : AlgFormula R n) : PuiseuxVariety.Object L K :=
  ⟨n, PuiseuxVarieties.mapFormula φ⟩

theorem holdsIn_mapFormula {n : ℕ} (φ : AlgFormula R n) (x : Fin n → K) :
    (PuiseuxVarieties.mapFormula (K := L) φ).holdsIn x ↔ φ.holdsIn x := by
  induction φ <;> simp [PuiseuxVarieties.mapFormula, aeval_map, *]

private theorem formulaObject_mem_iff {n : ℕ} (φ : AlgFormula R n) (x : Fin n → K) :
    x ∈ (formulaObject (L := L) (K := K) φ).domain ↔ φ.holdsIn x :=
  holdsIn_mapFormula φ x

private theorem regularOver_tower {n m : ℕ} {D : Set (Fin n → K)} {f : D → Fin m → K}
    (hf : PuiseuxVarieties.RegularOver (S := R) D f) :
    PuiseuxVarieties.RegularOver (S := L) D f := by
  intro x
  obtain ⟨d, q, p, hd, h⟩ := hf x
  refine ⟨MvPolynomial.map (algebraMap R L) d, MvPolynomial.map (algebraMap R L) q,
    fun j => MvPolynomial.map (algebraMap R L) (p j), ?_, ?_⟩
  · simpa only [aeval_map] using hd
  · simpa only [aeval_map] using h

end Formulas

section Biregular

open PuiseuxVarieties

variable {R K : Type} [Field R] [Field K] [LinearOrder R] [LinearOrder K]
  [IsStrictOrderedRing R] [IsStrictOrderedRing K] [IsRealClosed R] [IsRealClosed K]
  [Algebra R K]
variable (hQE : RealClosedQuantifierElimination)

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem self_holdsIn {n : ℕ} (φ : AlgFormula R n) (x : Fin n → R) :
    φ.holdsIn x ↔ φ.holds x := by
  induction φ <;> simp [MvPolynomial.aeval_eq_eval, *]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem regularOver_self {n m : ℕ} {D : Set (Fin n → R)} {f : D → Fin m → R}
    (h : RealConstructible.Regular D f) : RegularOver (S := R) D f := by
  intro x
  obtain ⟨d, hd, p, q, hq⟩ := h x
  refine ⟨d, Variety.RealAlgebraicSets.commonDenom q,
    Variety.RealAlgebraicSets.scaledNum p q, ?_, ?_⟩
  · simpa only [MvPolynomial.aeval_eq_eval] using hd
  · intro y hy
    rw [MvPolynomial.aeval_eq_eval] at hy
    have hq' := fun j => (hq y hy j).1
    refine ⟨?_, funext fun j => ?_⟩
    · rw [MvPolynomial.aeval_eq_eval]
      exact Variety.RealAlgebraicSets.eval_commonDenom_ne_zero q y.val hq'
    · simp only [MvPolynomial.aeval_eq_eval,
        Variety.RealAlgebraicSets.eval_scaledNum_div_commonDenom p q y.val hq']
      exact (hq y hy j).2

private def inverseFormulaPair {n m : ℕ} (F : AlgFormula R (n + m))
    (G : AlgFormula R (m + n)) : AlgFormula R (n + m) :=
  F.and (G.rename (Fin.addCases (Fin.natAdd n) (Fin.castAdd m)))

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem holdsIn_inverseFormulaPair {L : Type} [Field L] [Algebra R L] {n m : ℕ}
    (F : AlgFormula R (n + m)) (G : AlgFormula R (m + n))
    (x : Fin n → L) (y : Fin m → L) :
    (inverseFormulaPair F G).holdsIn (Fin.append x y) ↔
      F.holdsIn (Fin.append x y) ∧ G.holdsIn (Fin.append y x) := by
  have hswap : Fin.append x y ∘ Fin.addCases (Fin.natAdd n) (Fin.castAdd m) =
      Fin.append y x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp only [inverseFormulaPair, AlgFormula.holdsIn_and, holdsIn_rename, hswap]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem exists_active_of_graphList {L : Type} [Field L] [Algebra R L] {n m : ℕ}
    (l : List (Chart R n m)) (x : Fin n → L) (y : Fin m → L)
    (h : (Chart.graphList l).holdsIn (Fin.append x y)) :
    ∃ c ∈ l, c.active x := by
  induction l with
  | nil => simp [Chart.graphList, AlgFormula.bot] at h
  | cons c l ih =>
    simp only [Chart.graphList, Chart.holdsIn_or, AlgFormula.holdsIn_and,
      AlgFormula.holdsIn_neg, Chart.holdsIn_openFormula] at h
    rcases h with h | h
    · exact ⟨c, List.mem_cons_self, h.1⟩
    · obtain ⟨b, hb, hb'⟩ := ih h.2
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

include hQE in
private theorem forward_regular_of_graph {n m : ℕ} {φ : AlgFormula R n} {ψ : AlgFormula R m}
    (e : PuiseuxVariety.Iso (⟨n, φ⟩ : PuiseuxVariety.Object R R) ⟨m, ψ⟩)
    {D : Set (Fin n → K)} {f : D → Fin m → K}
    (hf : ∀ x : D, e.forwardFormula.holdsIn (Fin.append x.val (f x))) :
    RegularOver (S := R) D f := by
  let F := e.forwardFormula
  let l := e.regular.exists_charts.choose
  intro x
  obtain ⟨c, hc, ha⟩ := exists_active_of_graphList l x.val (f x) (hf x).2
  refine ⟨c.guard * c.denom, c.denom, c.numer, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero ha.1 ha.2
  · intro y hy
    rw [map_mul] at hy
    have hay : c.active y.val := ⟨left_ne_zero_of_mul hy, right_ne_zero_of_mul hy⟩
    refine ⟨hay.2, ?_⟩
    apply (Chart.holdsIn_equations c y.val (f y) hay).mp
    have ht := implies_holdsIn (K := K) hQE (F.and c.openFormula) c.equations (by
      intro z hz
      let a := z ∘ Fin.castAdd m
      let b := z ∘ Fin.natAdd n
      have hab : Fin.append a b = z := Fin.append_castAdd_natAdd
      rw [← hab] at hz ⊢
      rw [← self_holdsIn] at hz ⊢
      obtain ⟨hx, he⟩ := e.holdsIn_forwardFormula.mp hz.1
      have hac := (Chart.holdsIn_openFormula c a b).mp hz.2
      apply (Chart.holdsIn_equations c a b hac).mpr
      exact he.symm.trans (e.regular.exists_charts.choose_spec.2 ⟨a, hx⟩ c hc hac).symm)
    exact ht _ ⟨hf y, (Chart.holdsIn_openFormula c y.val (f y)).mpr hay⟩

variable {L : Type} [Field L] [Algebra R L] [Algebra L K] [IsScalarTower R L K]

private def extendIso {n m : ℕ} {φ : AlgFormula R n} {ψ : AlgFormula R m}
    (e : PuiseuxVariety.Iso (⟨n, φ⟩ : PuiseuxVariety.Object R R) ⟨m, ψ⟩) :
    PuiseuxVariety.Iso (formulaObject (L := L) (K := K) φ) (formulaObject ψ) := by
  let F := e.forwardFormula
  let G := e.inverseFormula
  let X := formulaObject (L := L) (K := K) φ
  let Y := formulaObject (L := L) (K := K) ψ
  let r (x : X.domain) (y : Y.domain) :=
    F.holdsIn (Fin.append x.val y.val) ∧ G.holdsIn (Fin.append y.val x.val)
  have hExists {a b : ℕ} {α : AlgFormula R a} {γ : AlgFormula R b}
      (g : PuiseuxVariety.Iso (⟨a, α⟩ : PuiseuxVariety.Object R R) ⟨b, γ⟩)
      (x : (formulaObject (L := L) (K := K) α).domain) :
      ∃ y : (formulaObject (L := L) (K := K) γ).domain,
        g.forwardFormula.holdsIn (Fin.append x.val y.val) ∧
          g.inverseFormula.holdsIn (Fin.append y.val x.val) := by
    let ρ := (α.prod γ).and (inverseFormulaPair g.forwardFormula g.inverseFormula)
    have hρ {E : Type} [Field E] [Algebra R E] (s : Fin a → E) (t : Fin b → E) :
        ρ.holdsIn (Fin.append s t) ↔ (α.holdsIn s ∧ γ.holdsIn t) ∧
          (g.forwardFormula.holdsIn (Fin.append s t) ∧
            g.inverseFormula.holdsIn (Fin.append t s)) := by
      change ((α.prod γ).holdsIn (Fin.append s t) ∧
        (inverseFormulaPair g.forwardFormula g.inverseFormula).holdsIn (Fin.append s t)) ↔ _
      rw [holdsIn_inverseFormulaPair (n := a) (m := b), holdsIn_prod]
      simp only [Function.comp_def, Fin.append_left, Fin.append_right]
    obtain ⟨y, hy⟩ := forall_exists_holdsIn (K := K) hQE α ρ (by
      intro s hs
      let p : (⟨a, α⟩ : PuiseuxVariety.Object R R).domain := ⟨s, (self_holdsIn α s).mpr hs⟩
      refine ⟨(g.toEquiv p).val, (self_holdsIn ρ _).mp ((hρ _ _).mpr ⟨⟨p.property,
        (g.toEquiv p).property⟩, ?_, ?_⟩)⟩
      · exact g.holdsIn_forwardFormula.mpr ⟨p.property, rfl⟩
      · exact g.holdsIn_inverseFormula.mpr ⟨(g.toEquiv p).property,
          congrArg Subtype.val (g.toEquiv.symm_apply_apply p)⟩)
      x.val ((formulaObject_mem_iff _ _).mp x.property)
    obtain ⟨⟨_, hy⟩, hr⟩ := (hρ _ _).mp hy
    exact ⟨⟨y, (formulaObject_mem_iff _ _).mpr hy⟩, hr⟩
  have hf (x : X.domain) : ∃! y : Y.domain, r x y :=
    let ⟨y, hy⟩ := hExists e x
    ⟨y, hy, fun z hz => Subtype.ext (e.forwardFormula_functional hz.1 hy.1)⟩
  have hg (y : Y.domain) : ∃! x : X.domain, r x y :=
    let ⟨x, hx⟩ := hExists e.symm y
    ⟨x, ⟨hx.2, hx.1⟩, fun z hz => Subtype.ext (e.inverseFormula_functional hz.2 hx.1)⟩
  let equiv : X.domain ≃ Y.domain :=
    { toFun := fun x => (hf x).exists.choose
      invFun := fun y => (hg y).exists.choose
      left_inv := fun x => (hg ((hf x).exists.choose)).unique
        (hg ((hf x).exists.choose)).exists.choose_spec (hf x).exists.choose_spec
      right_inv := fun y => (hf ((hg y).exists.choose)).unique
        (hf ((hg y).exists.choose)).exists.choose_spec (hg y).exists.choose_spec }
  exact ⟨equiv,
    regularOver_tower (forward_regular_of_graph hQE e fun x => (hf x).exists.choose_spec.1),
    regularOver_tower (forward_regular_of_graph hQE e.symm fun y => (hg y).exists.choose_spec.2)⟩

end Biregular

open RealConstructible

section Invariant

variable {R L K : Type} [Field R] [Field L] [Field K] [LinearOrder R] [LinearOrder K]
  [IsStrictOrderedRing R] [IsStrictOrderedRing K] [IsRealClosed R] [IsRealClosed K]
  [Algebra R K] [Algebra R L] [Algebra L K] [IsScalarTower R L K]
variable (hQE : RealClosedQuantifierElimination)

/-- The real point set presented by a Boolean polynomial formula. -/
def realObject {n : ℕ} (φ : AlgFormula R n) : RealConstructible.Object R :=
  ⟨n, {x | φ.holds x}, isAlgConstructible_of_formula φ⟩

private def presentationFormula (X : RealConstructible.Object R) : AlgFormula R X.arity :=
  X.constructible.choose

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
private theorem presentationFormula_holds (X : RealConstructible.Object R) (x : Fin X.arity → R) :
    (presentationFormula X).holds x ↔ x ∈ X.domain :=
  Iff.of_eq (congrArg (fun s : Set (Fin X.arity → R) => x ∈ s) X.constructible.choose_spec).symm

private abbrev extendedObject (X : RealConstructible.Object R) : PuiseuxVariety.Object L K :=
  formulaObject (presentationFormula X)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem cls_iso {A B : PuiseuxVariety.Object L K} (e : PuiseuxVariety.Iso A B) :
    PuiseuxVariety.cls A = PuiseuxVariety.cls B :=
  congrArg (PositiveGrothendieck.completionHom _)
    (PositiveGrothendieck.of_iso _ ⟨e⟩)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem cls_same_domain {n : ℕ} {φ ψ : AlgFormula L n}
    (h : ∀ x : Fin n → K, φ.holdsIn x ↔ ψ.holdsIn x) :
    PuiseuxVariety.cls (⟨n, φ⟩ : PuiseuxVariety.Object L K) =
      PuiseuxVariety.cls (⟨n, ψ⟩ : PuiseuxVariety.Object L K) := by
  let e : (⟨n, φ⟩ : PuiseuxVariety.Object L K).domain ≃
      (⟨n, ψ⟩ : PuiseuxVariety.Object L K).domain :=
    Equiv.subtypeEquivRight h
  apply cls_iso
  refine ⟨e, ?_, ?_⟩
  · change PuiseuxVarieties.RegularOver (S := L) {x | φ.holdsIn x}
      (fun x => x.val)
    simpa only [MvPolynomial.aeval_X] using
      PuiseuxVarieties.regularOver_poly (S := L) {x | φ.holdsIn x} MvPolynomial.X
  · change PuiseuxVarieties.RegularOver (S := L) {x | ψ.holdsIn x}
      (fun x => x.val)
    simpa only [MvPolynomial.aeval_X] using
      PuiseuxVarieties.regularOver_poly (S := L) {x | ψ.holdsIn x} MvPolynomial.X

include hQE in
private theorem extendedObject_cls_formula (X : RealConstructible.Object R)
    (φ : AlgFormula R X.arity) (hφ : ∀ x, φ.holds x ↔ x ∈ X.domain) :
    PuiseuxVariety.cls (extendedObject (L := L) (K := K) X) =
      PuiseuxVariety.cls (formulaObject (L := L) (K := K) φ) :=
  cls_same_domain fun x => (holdsIn_mapFormula (presentationFormula X) x).trans
    ((iff_holdsIn hQE (presentationFormula X) φ
      (fun y => (presentationFormula_holds X y).trans (hφ y).symm) x).trans
      (holdsIn_mapFormula φ x).symm)

include hQE in
private theorem extendedObject_cls_biregular {X Y : RealConstructible.Object R}
    (e : RealConstructible.BiregularIso X Y) :
    PuiseuxVariety.cls (extendedObject (L := L) (K := K) X) =
      PuiseuxVariety.cls (extendedObject (L := L) (K := K) Y) := by
  let E (A : RealConstructible.Object R) :
      (⟨A.arity, presentationFormula A⟩ : PuiseuxVariety.Object R R).domain ≃ A.domain :=
    Equiv.subtypeEquivRight fun x => (self_holdsIn _ x).trans (presentationFormula_holds A x)
  have extendRegular {A B : RealConstructible.Object R}
      (f : A.domain → B.domain) (hf : RealConstructible.Regular A.domain (fun x => (f x).val)) :
      RealConstructible.Regular (⟨A.arity, presentationFormula A⟩ : PuiseuxVariety.Object R R).domain
        (fun x => ((E B).symm (f (E A x))).val) := by
    intro x
    obtain ⟨d, hd, p, q, hg⟩ := hf (E A x)
    exact ⟨d, hd, p, q, fun y hy j => hg (E A y) hy j⟩
  let e' := (E X).trans (e.equiv.trans (E Y).symm)
  let ei : PuiseuxVariety.Iso (⟨X.arity, presentationFormula X⟩ : PuiseuxVariety.Object R R)
      ⟨Y.arity, presentationFormula Y⟩ :=
    ⟨e', regularOver_self (extendRegular _ e.regular_toFun),
      regularOver_self (extendRegular _ e.regular_invFun)⟩
  exact cls_iso (extendIso hQE ei)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem cls_empty :
    PuiseuxVariety.cls (PuiseuxVariety.emptyObject L K) = 0 := by
  change PositiveGrothendieck.completionHom (PuiseuxVariety.presentation L K) _ = _
  exact (congrArg (PositiveGrothendieck.completionHom _) (PositiveGrothendieck.of_empty
    (PuiseuxVariety.presentation L K))).trans (map_zero _)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem cls_point :
    PuiseuxVariety.cls (PuiseuxVariety.pointObject L K) = 1 := by
  change PositiveGrothendieck.completionHom (PuiseuxVariety.presentation L K) _ = _
  exact (congrArg (PositiveGrothendieck.completionHom _) (PositiveGrothendieck.of_unit
    (PuiseuxVariety.presentation L K))).trans (map_one _)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem cls_product (X Y : PuiseuxVariety.Object L K) :
    PuiseuxVariety.cls (PuiseuxVariety.product X Y) = PuiseuxVariety.cls X * PuiseuxVariety.cls Y := by
  change PositiveGrothendieck.completionHom (PuiseuxVariety.presentation L K) _ = _
  exact (congrArg (PositiveGrothendieck.completionHom _)
    (PositiveGrothendieck.of_product (PuiseuxVariety.presentation L K) X Y)).trans (map_mul _ _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem cls_cut (X : PuiseuxVariety.Object L K) (a : AlgFormula L X.arity) :
    PuiseuxVariety.cls X = PuiseuxVariety.cls (X.inter a) + PuiseuxVariety.cls (X.sdiff a) := by
  let P := PuiseuxVariety.presentation L K
  have h := PositiveGrothendieck.of_scissor P (a := X.inter a) (b := X.sdiff a)
    (c := X) (d := PuiseuxVariety.emptyObject L K) ⟨⟨a, rfl, rfl⟩, rfl⟩
  let J := (PositiveGrothendieck.completionHom P).toAddMonoidHom
  have h' :
      PuiseuxVariety.cls (X.inter a) + PuiseuxVariety.cls (X.sdiff a) =
        PuiseuxVariety.cls X + PuiseuxVariety.cls (PuiseuxVariety.emptyObject L K) :=
    (J.map_add (PositiveGrothendieck.of P (X.inter a))
      (PositiveGrothendieck.of P (X.sdiff a))).symm.trans
        ((congrArg J h).trans (J.map_add (PositiveGrothendieck.of P X)
          (PositiveGrothendieck.of P (PuiseuxVariety.emptyObject L K))))
  calc
    PuiseuxVariety.cls X =
        PuiseuxVariety.cls X + PuiseuxVariety.cls (PuiseuxVariety.emptyObject L K) :=
      (add_zero _).symm.trans
        (congrArg (fun t : PuiseuxVariety.KRing L K => PuiseuxVariety.cls X + t)
          (cls_empty (L := L) (K := K)).symm)
    _ = PuiseuxVariety.cls (X.inter a) + PuiseuxVariety.cls (X.sdiff a) := h'.symm

private def extensionInvariant : RealConstructible.Invariant R (PuiseuxVariety.KRing L K) :=
  RealConstructible.Invariant.ofBiregular
    (fun X => PuiseuxVariety.cls (extendedObject X))
    (fun e => extendedObject_cls_biregular hQE e)
    (by
      rw [extendedObject_cls_formula hQE (emptyObject R) AlgFormula.bot
        (by intro x; exact iff_false_intro (AlgFormula.holds_bot x))]
      have he : formulaObject (L := L) (K := K) (AlgFormula.bot : AlgFormula R 0) =
          PuiseuxVariety.emptyObject L K := by
        simp [formulaObject, AlgFormula.bot, PuiseuxVarieties.mapFormula, PuiseuxVariety.emptyObject]
      exact (congrArg PuiseuxVariety.cls he).trans cls_empty)
    (by
      rw [extendedObject_cls_formula hQE (pointObject R) AlgFormula.top
        (by intro x; exact iff_true_intro (AlgFormula.holds_top x))]
      have he : formulaObject (L := L) (K := K) (AlgFormula.top : AlgFormula R 0) =
          PuiseuxVariety.pointObject L K := by
        simp [formulaObject, AlgFormula.top, PuiseuxVarieties.mapFormula, PuiseuxVariety.pointObject]
      exact (congrArg PuiseuxVariety.cls he).trans cls_point)
    (by
      intro X Y
      rw [extendedObject_cls_formula hQE (RealConstructible.product X Y)
        ((presentationFormula X).prod (presentationFormula Y)) (by
          intro (z : Fin (X.arity + Y.arity) → R)
          change _ ↔ (fun i => z (Fin.castAdd Y.arity i)) ∈ X.domain ∧
            (fun j => z (Fin.natAdd X.arity j)) ∈ Y.domain
          rw [AlgFormula.holds_prod, presentationFormula_holds, presentationFormula_holds])]
      rw [← cls_product]
      apply cls_same_domain
      intro (z : Fin (X.arity + Y.arity) → K)
      calc
        _ ↔ ((presentationFormula X).prod (presentationFormula Y)).holdsIn z :=
          holdsIn_mapFormula _ _
        _ ↔ _ := by
          rw [PuiseuxVarieties.holdsIn_prod, PuiseuxVarieties.holdsIn_prod,
            holdsIn_mapFormula, holdsIn_mapFormula])
    (by
      rintro X Y Z ⟨A, hA, rfl, rfl⟩
      let a := hA.choose
      have ha (x : Fin X.arity → R) : x ∈ A ↔ a.holds x :=
        Iff.of_eq (congrArg (fun s : Set (Fin X.arity → R) => x ∈ s) hA.choose_spec)
      rw [extendedObject_cls_formula hQE (X.inter A hA) ((presentationFormula X).and a) (by
        intro (x : Fin X.arity → R)
        change _ ↔ x ∈ X.domain ∧ x ∈ A
        rw [AlgFormula.holds_and, presentationFormula_holds, ha]),
        extendedObject_cls_formula hQE (X.sdiff A hA) ((presentationFormula X).sdiff a) (by
          intro (x : Fin X.arity → R)
          change _ ↔ x ∈ X.domain ∧ x ∉ A
          rw [AlgFormula.holds_sdiff, presentationFormula_holds, ha])]
      exact cls_cut (extendedObject X) (PuiseuxVarieties.mapFormula a))

/-- The homomorphism induced by interpreting the same polynomial tests over an extension
real closed field, while admitting coefficients in an intermediate field. -/
def extendHom : RealConstructible.K R →+* PuiseuxVariety.KRing L K :=
  RealConstructible.lift (extensionInvariant hQE)

set_option maxHeartbeats 1000000 in
include hQE in
theorem extendHom_cls_formula {n : ℕ} (φ : AlgFormula R n) :
    extendHom (L := L) (K := K) hQE (RealConstructible.cls (realObject φ)) =
      PuiseuxVariety.cls (formulaObject (L := L) (K := K) φ) := by
  let X := realObject φ
  change RealConstructible.lift (extensionInvariant hQE) (RealConstructible.cls X) = _
  rw [RealConstructible.lift_cls]
  change PuiseuxVariety.cls (extendedObject (L := L) (K := K) X) = _
  exact extendedObject_cls_formula hQE X φ (fun _ => Iff.rfl)

end Invariant

open RealPuiseuxClosed

/-- Interpret a real polynomial formula over the Puiseux field with Laurent coefficients. -/
abbrev constantObject {n : ℕ} (φ : AlgFormula ℝ n) : PuiseuxVariety.PuiseuxObject :=
  formulaObject φ

/-- The constant series embedding equips the real Puiseux field with its real algebra structure. -/
instance constAlgebra : Algebra ℝ RealPuiseux :=
  ((algebraMap RealLaurent RealPuiseux).comp (algebraMap ℝ RealLaurent)).toAlgebra

local instance constTower : @IsScalarTower ℝ RealLaurent RealPuiseux
    (inferInstance : Algebra ℝ RealLaurent).toSMul
    (inferInstance : Algebra RealLaurent RealPuiseux).toSMul constAlgebra.toSMul :=
  @IsScalarTower.of_algebraMap_eq ℝ RealLaurent RealPuiseux _ _ _ _ _ constAlgebra fun _ => rfl

/-- The constant Laurent polynomial tests agree with evaluation over the real Puiseux field. -/
theorem constantObject_mem_iff {n : ℕ} (φ : AlgFormula ℝ n) (x : Fin n → RealPuiseux) :
    x ∈ (constantObject φ).domain ↔ φ.holdsIn x :=
  @holdsIn_mapFormula ℝ RealLaurent RealPuiseux _ _ _ _ _ _ constTower n φ x

/-- The constant-variety map on the constructible presentation of the real Grothendieck ring. -/
def constantHom (hQE : RealClosedQuantifierElimination) :
    RealConstructible.K ℝ →+* PuiseuxVariety.KPuiseux :=
  @extendHom ℝ RealLaurent RealPuiseux _ _ _ _ _ _ _ _ _ _ _ _ constTower hQE

theorem constantHom_formula (hQE : RealClosedQuantifierElimination) {n : ℕ} (φ : AlgFormula ℝ n) :
    constantHom hQE (RealConstructible.cls (realObject φ)) = PuiseuxVariety.cls (constantObject φ) :=
  @extendHom_cls_formula ℝ RealLaurent RealPuiseux _ _ _ _ _ _ _ _ _ _ _ _ constTower hQE n φ

end MotivicMilnor.Section3.ConstantPuiseuxPoints
