import MilnorSection3.Milnor.EtaleChart
import MilnorSection3.Poincare.PuiseuxVarieties

/-!
# Section 3.5 · Polynomial coordinates on affine pieces

The finite equations presenting the coordinate ring of an affine variety
describe its points over every coefficient extension. The same formulas
therefore give the valued-field and residue-field coordinates needed for
the affine presentations in Lemma 3.26.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory
open MotivicMilnor.Section3.RealConstructible (AlgFormula)

namespace MotivicMilnor.Section3.AffineChartPoints

open Variety.RealPointComparison

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- The conjunction of the equations in the affine presentation. -/
def formula (P : FiniteAffinePresentation k A) : AlgFormula k P.arity :=
  AlgFormula.conjList (P.equations.toList.map AlgFormula.zero)

private theorem holdsIn_conjList {B : Type} [CommRing B] [Algebra k B]
    {n : ℕ} (l : List (AlgFormula k n)) (x : Fin n → B) :
    (AlgFormula.conjList l).holdsIn x ↔ ∀ ψ ∈ l, ψ.holdsIn x := by
  induction l with
  | nil => simp [AlgFormula.conjList, AlgFormula.top]
  | cons ψ l ih => simp [AlgFormula.conjList, ih]

/-- The equations vanish precisely when evaluation factors through the
coordinate ring. -/
theorem holdsIn_formula_iff {B : Type} [CommRing B] [Algebra k B]
    (P : FiniteAffinePresentation k A) (x : Fin P.arity → B) :
    (formula P).holdsIn x ↔ RingHom.ker P.quotient.toRingHom ≤
      RingHom.ker (MvPolynomial.aeval x).toRingHom := by
  rw [P.kernel, Ideal.span_le]
  simp [formula, holdsIn_conjList, Set.subset_def]

/-- The affine coordinates of an algebra homomorphism over the base field. -/
def coords {B : Type} [CommRing B] [Algebra k B]
    (P : FiniteAffinePresentation k A) (g : A →ₐ[k] B) : Fin P.arity → B :=
  fun j => g (P.quotient (MvPolynomial.X j))

theorem aeval_coords {B : Type} [CommRing B] [Algebra k B]
    (P : FiniteAffinePresentation k A) (g : A →ₐ[k] B) :
    MvPolynomial.aeval (coords P g) = g.comp P.quotient := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [coords]

/-- A ring-valued point of the polynomial presentation is an algebra
homomorphism from its coordinate ring. -/
def algPointEquiv (P : FiniteAffinePresentation k A) (B : Type) [CommRing B] [Algebra k B] :
    (A →ₐ[k] B) ≃ {x : Fin P.arity → B // (formula P).holdsIn x} where
  toFun g := ⟨coords P g, (holdsIn_formula_iff P _).mpr <| by
    rw [aeval_coords]
    intro p hp
    change g (P.quotient p) = 0
    rw [show P.quotient p = 0 from hp, map_zero]⟩
  invFun x := AlgHom.liftOfSurjective P.quotient P.surjective (MvPolynomial.aeval x.val)
    ((holdsIn_formula_iff P _).mp x.property)
  left_inv g := by
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := P.surjective a
    rw [AlgHom.liftOfSurjective_apply, aeval_coords]
    rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    change AlgHom.liftOfSurjective P.quotient P.surjective (MvPolynomial.aeval x.val) _
      (P.quotient (MvPolynomial.X i)) = x.val i
    rw [AlgHom.liftOfSurjective_apply, MvPolynomial.aeval_X]

@[simp]
theorem algPointEquiv_apply {B : Type} [CommRing B] [Algebra k B]
    (P : FiniteAffinePresentation k A) (g : A →ₐ[k] B) :
    (algPointEquiv P B g).val = coords P g := rfl

attribute [local instance] coordinateAlgebra

/-- The affine-coordinate presentation of ring-valued scheme points used
in Lemma 3.26. Taking the point ring to be a field gives the corresponding
field-valued points of the affine chart. -/
def schemePointEquiv {X : Variety.AffineObject ℝ} (P : AffineCoordPresentation X)
    (B : Type) [CommRing B] [Algebra ℝ B] :
    {x : Spec (.of B) ⟶ X.val.scheme //
      x ≫ X.val.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℝ B))} ≃
    {x : Fin P.arity → B // (formula P).holdsIn x} :=
  let _ := X.property
  (affineRingPointEquiv X.val B).trans (algPointEquiv P B)

/-- Interpret the formula at real tuples. -/
def realFormulaObject {n : ℕ} (φ : AlgFormula ℝ n) : RealConstructible.Object ℝ :=
  ⟨n, {x | φ.holds x}, RealConstructible.isAlgConstructible_of_formula φ⟩

private theorem holdsIn_real_iff {n : ℕ} (φ : AlgFormula ℝ n) (x : Fin n → ℝ) :
    φ.holdsIn x ↔ φ.holds x := by
  induction φ <;> simp [*, MvPolynomial.aeval_eq_eval]

private theorem realFormulaObject_eq {A : Type} [CommRing A] [Algebra ℝ A]
    (P : FiniteAffinePresentation ℝ A) : realFormulaObject (formula P) = P.object := by
  change RealConstructible.Object.mk P.arity _ _ = RealConstructible.Object.mk P.arity _ _
  congr 1
  ext x
  simp [formula, FiniteAffinePresentation.locus]

section TaggedFormulas

variable {count arity : ℕ} {dim : Fin count → ℕ} (bound : ∀ i, dim i ≤ arity)
  (piece : ∀ i, AlgFormula ℝ (dim i))

private def pieceFormula (i : Fin count) : AlgFormula ℝ (arity + 1) :=
  ((AlgFormula.zero (MvPolynomial.X 0 - MvPolynomial.C (i.val : ℝ))).and
    ((piece i).rename (fun j => (Fin.castLE (bound i) j).succ))).and
    (AlgFormula.conjList (List.ofFn fun j : Fin arity =>
      if dim i ≤ j.val then AlgFormula.zero (MvPolynomial.X j.succ) else AlgFormula.top))

/-- A finite disjoint union of affine formulas, encoded by a real tag and
padded by zeros to the common arity. -/
def taggedFormula : AlgFormula ℝ (arity + 1) :=
  AlgFormula.disjList (List.ofFn (pieceFormula bound piece))

variable {B : Type} [Field B] [Algebra ℝ B]

private theorem holdsIn_pieceFormula (i : Fin count) (z : Fin (arity + 1) → B) :
    (pieceFormula bound piece i).holdsIn z ↔
      (z 0 = algebraMap ℝ B (i.val : ℝ) ∧
        (piece i).holdsIn (fun j => z ((Fin.castLE (bound i) j).succ))) ∧
      ∀ j : Fin arity, dim i ≤ j.val → z j.succ = 0 := by
  simp only [pieceFormula, AlgFormula.holdsIn_and, AlgFormula.holdsIn_zero,
    map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero,
    PuiseuxVarieties.holdsIn_rename, Function.comp_def, holdsIn_conjList, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff]
  apply and_congr_right'
  apply forall_congr'
  intro j
  by_cases h : dim i ≤ j.val <;> simp [h, AlgFormula.top]

theorem holdsIn_taggedFormula (z : Fin (arity + 1) → B) :
    (taggedFormula bound piece).holdsIn z ↔ ∃ i, (pieceFormula bound piece i).holdsIn z := by
  suffices ∀ l : List (AlgFormula ℝ (arity + 1)),
      (AlgFormula.disjList l).holdsIn z ↔ ∃ φ ∈ l, φ.holdsIn z by
    simp [taggedFormula, this]
  intro l
  induction l with
  | nil => simp [AlgFormula.disjList, AlgFormula.bot]
  | cons φ l ih => simp [AlgFormula.disjList, PuiseuxVarieties.Chart.holdsIn_or, ih]

private def tag (i : Fin count) (x : Fin (dim i) → B) : Fin (arity + 1) → B :=
  Fin.cons (algebraMap ℝ B (i.val : ℝ)) fun j =>
    if h : j.val < dim i then x ⟨j.val, h⟩ else 0

@[simp]
private theorem tag_zero (i : Fin count) (x : Fin (dim i) → B) :
    tag (arity := arity) i x 0 = algebraMap ℝ B (i.val : ℝ) := rfl

@[simp]
private theorem tag_succ (i : Fin count) (x : Fin (dim i) → B) (j : Fin arity) :
    tag i x j.succ = if h : j.val < dim i then x ⟨j.val, h⟩ else 0 := by
  simp [tag]

/-- The common affine formula represents exactly the disjoint union over
every extension of the coefficient field. -/
def taggedPointEquiv :
    (Σ i, {x : Fin (dim i) → B // (piece i).holdsIn x}) ≃
      {z : Fin (arity + 1) → B // (taggedFormula bound piece).holdsIn z} := by
  let F : (Σ i, {x : Fin (dim i) → B // (piece i).holdsIn x}) →
      {z : Fin (arity + 1) → B // (taggedFormula bound piece).holdsIn z} := by
    rintro ⟨i, x⟩
    refine ⟨tag i x.val, (holdsIn_taggedFormula bound piece _).mpr ⟨i, ?_⟩⟩
    refine (holdsIn_pieceFormula bound piece _ _).mpr ⟨⟨rfl, ?_⟩, ?_⟩
    · have hy : (fun j => tag i x.val (Fin.castLE (bound i) j).succ) = x.val := by
        funext j
        simp [j.isLt]
      simpa only [hy] using x.property
    · intro j hj
      rw [tag_succ, dite_eq_right hj.not_gt]
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨i', x'⟩ h
    have htags : algebraMap ℝ B (i.val : ℝ) = algebraMap ℝ B (i'.val : ℝ) :=
      congrArg (fun z => z.val 0) h
    have hi : i = i' := Fin.ext (Nat.cast_injective ((algebraMap ℝ B).injective htags))
    subst i'
    congr 1
    apply Subtype.ext
    funext j
    have hj := congrArg (fun z => z.val ((Fin.castLE (bound i) j).succ)) h
    change tag i x.val (Fin.castLE (bound i) j).succ = tag i x'.val (Fin.castLE (bound i) j).succ at hj
    simpa [j.isLt] using hj
  · intro z
    obtain ⟨i, hi⟩ := (holdsIn_taggedFormula bound piece _).mp z.property
    obtain ⟨⟨htag, hx⟩, hpad⟩ := (holdsIn_pieceFormula bound piece _ _).mp hi
    let x : {x : Fin (dim i) → B // (piece i).holdsIn x} :=
      ⟨fun j => z.val (Fin.castLE (bound i) j).succ, hx⟩
    refine ⟨⟨i, x⟩, Subtype.ext (funext fun j => ?_)⟩
    refine Fin.cases ?_ (fun l => ?_) j
    · exact htag.symm
    · change tag i x.val l.succ = z.val l.succ
      rw [tag_succ]
      by_cases hl : l.val < dim i
      · rw [dite_eq_left hl]
        rfl
      · rw [dite_eq_right hl, hpad l (Nat.le_of_not_gt hl)]

private def realTaggedPartition :
    RealConstructible.ConstructiblePartition (realFormulaObject (taggedFormula bound piece)) where
  index := Fin count
  finite := inferInstance
  piece i := {z | (pieceFormula bound piece i).holds z}
  constructible i := RealConstructible.isAlgConstructible_of_formula (pieceFormula bound piece i)
  subset i z hz :=
    (holdsIn_real_iff _ _).mp <| (holdsIn_taggedFormula bound piece z).mpr
      ⟨i, (holdsIn_real_iff _ _).mpr hz⟩
  disjoint i j hij := Set.disjoint_left.mpr <| fun z hi hj => by
    have hi' := (holdsIn_pieceFormula bound piece i z).mp ((holdsIn_real_iff _ _).mpr hi)
    have hj' := (holdsIn_pieceFormula bound piece j z).mp ((holdsIn_real_iff _ _).mpr hj)
    exact hij (Fin.ext (Nat.cast_injective (hi'.1.1.symm.trans hj'.1.1)))
  cover z hz := by
    obtain ⟨i, hi⟩ := (holdsIn_taggedFormula bound piece z).mp ((holdsIn_real_iff _ _).mpr hz)
    exact ⟨i, (holdsIn_real_iff _ _).mp hi⟩

private def realTagIso (i : Fin count) :
    RealConstructible.BiregularIso (realFormulaObject (piece i))
      ((realTaggedPartition bound piece).pieceObj i) := by
  let X := realFormulaObject (piece i)
  let Y := (realTaggedPartition bound piece).pieceObj i
  let decode (z : Fin (arity + 1) → ℝ) := fun j : Fin (dim i) => z (Fin.castLE (bound i) j).succ
  let E : X.domain ≃ Y.domain := {
    toFun := fun x => ⟨tag i x.val, (holdsIn_real_iff _ _).mp <|
      (holdsIn_pieceFormula bound piece _ _).mpr ⟨⟨rfl, by
        have h : decode (tag i x.val) = x.val := by ext j; simp [decode, j.isLt]
        change (piece i).holdsIn (decode (tag i x.val))
        rw [h]
        exact (holdsIn_real_iff _ _).mpr x.property⟩, fun j hj => by
          rw [tag_succ, dite_eq_right hj.not_gt]⟩⟩
    invFun := fun z => ⟨decode z.val, (holdsIn_real_iff _ _).mp
      ((holdsIn_pieceFormula bound piece _ _).mp ((holdsIn_real_iff _ _).mpr z.property)).1.2⟩
    left_inv := fun x => Subtype.ext <| funext fun j => by
      change decode (tag i x.val) j = x.val j
      simp [decode]
    right_inv := fun z => by
      have hz := (holdsIn_pieceFormula bound piece _ _).mp ((holdsIn_real_iff _ _).mpr z.property)
      apply Subtype.ext
      funext j
      refine Fin.cases hz.1.1.symm (fun l => ?_) j
      change tag i (decode z.val) l.succ = z.val l.succ
      rw [tag_succ]
      by_cases hl : l.val < dim i
      · rw [dite_eq_left hl]
        rfl
      · rw [dite_eq_right hl, hz.2 l (Nat.le_of_not_gt hl)] }
  refine ⟨E, ?_, ?_⟩
  · let polynomials : Fin (arity + 1) → MvPolynomial (Fin (dim i)) ℝ :=
      Fin.cons (MvPolynomial.C (i.val : ℝ)) fun j =>
        if h : j.val < dim i then MvPolynomial.X ⟨j.val, h⟩ else 0
    apply RealConstructible.regular_of_poly X.domain polynomials
    intro y j
    change tag i y.val j = MvPolynomial.eval y.val (polynomials j)
    refine Fin.cases (by simp [polynomials]) (fun l => ?_) j
    by_cases hl : l.val < dim i <;> simp [polynomials, hl]
  · exact RealConstructible.regular_of_poly Y.domain
      (fun j => MvPolynomial.X (Fin.castLE (bound i) j).succ) _ (fun y j => by simp [E, decode])

private theorem realTagged_class :
    RealConstructible.cls (realFormulaObject (taggedFormula bound piece)) =
      ∑ i, RealConstructible.cls (realFormulaObject (piece i)) := by
  rw [RealConstructible.cls_partition _ (realTaggedPartition bound piece)]
  exact Finset.sum_congr rfl fun i _ => RealConstructible.cls_biregular (realTagIso bound piece i).symm

end TaggedFormulas


/-- Field-valued points of an immersed partition are the disjoint union
of the field-valued points of its pieces. -/
def fieldPointEquivSigma {X : Variety.Object k}
    (c : Variety.ImmersedPresentation X Set.univ) (B : Type) [Field B] [Algebra k B] :
    (Σ i, Variety.FieldPoint (c.piece i) B) ≃ Variety.FieldPoint X B := by
  let e (i : c.index) :=
    let _ := c.immersion i
    Variety.fieldPointImmersionEquiv (c.inclusion i) B
  let F : (Σ i, Variety.FieldPoint (c.piece i) B) → Variety.FieldPoint X B :=
    fun x => (e x.1 x.2).val
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨i', x'⟩ h
    let z := (e i x).val.val (default : PrimeSpectrum B)
    have hi : z ∈ Set.range (c.inclusion i).hom := (e i x).property
    have hi' : z ∈ Set.range (c.inclusion i').hom := by
      change (e i x).val = (e i' x').val at h
      simpa only [z, h] using (e i' x').property
    have hu := (c.partition z).mp (Set.mem_univ z)
    obtain rfl := hu.unique hi hi'
    exact congrArg (Sigma.mk i) ((e i).injective (Subtype.ext h))
  · intro z
    obtain ⟨i, hi, _⟩ :=
      (c.partition (z.val (default : PrimeSpectrum B))).mp (Set.mem_univ _)
    exact ⟨⟨i, (e i).symm ⟨z, hi⟩⟩, congrArg Subtype.val ((e i).apply_symm_apply _)⟩

/-- A finite affine presentation and polynomial coordinates on each piece. -/
structure PolynomialModel (X : Variety.Object ℝ) where
  partition : Variety.AffinePresentation X
  coord : ∀ i, AffineCoordPresentation ⟨partition.presentation.piece i, partition.affine i⟩

/-- Choose polynomial coordinates on a finite affine stratification. -/
def defaultModel (X : Variety.Object ℝ) : PolynomialModel X where
  partition := Variety.defaultAffinePresentation X
  coord i := defaultAffineCoordPresentation ⟨_, (Variety.defaultAffinePresentation X).affine i⟩

namespace PolynomialModel

variable {X : Variety.Object ℝ} (p : PolynomialModel X)

private abbrev indexType := p.partition.presentation.index

private def count : ℕ :=
  let _ := p.partition.presentation.finite
  Fintype.card p.indexType

private def indexEquiv : Fin p.count ≃ p.indexType :=
  let _ := p.partition.presentation.finite
  (Fintype.equivFin p.indexType).symm

private def maxDim : ℕ :=
  let _ := p.partition.presentation.finite
  Finset.univ.sup fun i => (p.coord i).arity

/-- Arity of the uniform point formula, including the tag coordinate. -/
def arity : ℕ := p.maxDim + 1

private theorem dim_le (i : p.indexType) : (p.coord i).arity ≤ p.maxDim := by
  let := p.partition.presentation.finite
  exact Finset.le_sup (f := fun j => (p.coord j).arity) (Finset.mem_univ i)

/-- A single Boolean polynomial formula for the points of a real variety
in any field extension, using the indicated affine stratification. -/
def pointFormula : AlgFormula ℝ p.arity :=
  let _ := p.partition.presentation.finite
  taggedFormula (fun i => p.dim_le (p.indexEquiv i)) (fun i => formula (p.coord (p.indexEquiv i)))

/-- The point formula interprets as the scheme-theoretic field-valued points. -/
def pointEquiv (B : Type) [Field B] [Algebra ℝ B] :
    {x : Fin p.arity → B // p.pointFormula.holdsIn x} ≃ Variety.FieldPoint X B :=
  let _ := p.partition.presentation.finite
  let e := p.indexEquiv
  (taggedPointEquiv (fun i => p.dim_le (e i)) (fun i => formula (p.coord (e i)))).symm.trans
    ((Equiv.sigmaCongrRight fun i => (schemePointEquiv (p.coord (e i)) B).symm).trans
      ((Equiv.sigmaCongrLeft e).trans (fieldPointEquivSigma p.partition.presentation B)))

/-- The formula's real constructible class is the real-point class of
the variety used in Lemma 3.26 and Corollary 3.27. -/
theorem real_points_class :
    RealVariety.pointsBCRQuotGen ℝ (RealVariety.cls X) =
      RealConstructible.cls (realFormulaObject p.pointFormula) := by
  let := p.partition.presentation.finite
  rw [RealVariety.pointsBCRQuotGen_cls, ← p.partition.value_eq_cls, pointFormula, realTagged_class]
  change RealVariety.pointsBCRGen ℝ (∑ i, Variety.cls (p.partition.presentation.piece i)) = _
  rw [map_sum]
  apply Fintype.sum_equiv p.indexEquiv.symm
  intro i
  calc
    _ = RealConstructible.cls (realFormulaObject (formula (p.coord i))) := by
      rw [realFormulaObject_eq]
      exact RealVariety.pointsBCRGen_cls_affine ⟨_, p.partition.affine i⟩ (p.coord i)
    _ = _ := congrArg (fun j : p.indexType =>
      RealConstructible.cls (realFormulaObject (formula (p.coord j))))
      (p.indexEquiv.apply_symm_apply i).symm

end PolynomialModel

/-- A finite Boolean formula over the real constants presents any real
variety's field-valued points uniformly, as required for the Puiseux sets in
Lemma 3.26 and Corollary 3.27. -/
theorem exists_pointFormula (X : Variety.Object ℝ) :
    ∃ n : ℕ, ∃ φ : AlgFormula ℝ n, ∀ (B : Type) [Field B] [Algebra ℝ B],
      Nonempty ({x : Fin n → B // φ.holdsIn x} ≃ Variety.FieldPoint X B) :=
  ⟨(defaultModel X).arity, (defaultModel X).pointFormula,
    fun B _ _ => ⟨(defaultModel X).pointEquiv B⟩⟩

end MotivicMilnor.Section3.AffineChartPoints
