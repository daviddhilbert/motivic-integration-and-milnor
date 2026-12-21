import MilnorSection3.Milnor.EtaleChart
import «section 6».ApertureCore

/-!
# Section 3.5 · Proper points and étale coordinates

The geometric steps in Lemma 3.26 are extension of field-valued points to
valuation-ring points and the identification of reduction fibers by étale
coordinates. The first follows from the valuative criterion on schemes. For
the second, a nonzero residue coordinate determines a multiplicative
leading-term fiber.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language
open DiamondIntegral.Section2 DiamondIntegral.Section5 DiamondIntegral.Section6
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.PuiseuxValues
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3

namespace MotivicMilnor.Section3

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SmoothProjectiveGeometry

/-- Homogeneous coordinate grading for real projective space. -/
abbrev projectiveGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℝ

private abbrev projectiveZeroSubring (n : ℕ) :=
  SetLike.GradeZero.subring (projectiveGrading n)

private theorem projectiveZero_eq_C (n : ℕ) (p : projectiveZeroSubring n) :
    p.val = MvPolynomial.C (MvPolynomial.constantCoeff p.val) :=
  MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).mpr p.property)

/-- Degree-zero homogeneous polynomials are real constants. -/
def projectiveDegreeZero (n : ℕ) : projectiveZeroSubring n ≃+* ℝ :=
  RingEquiv.ofBijective
    ((MvPolynomial.constantCoeff : MvPolynomial (Fin (n + 1)) ℝ →+* ℝ).comp
      ((projectiveZeroSubring n).subtype))
    ⟨fun p q h => Subtype.ext (calc
      p.val = MvPolynomial.C (MvPolynomial.constantCoeff p.val) := projectiveZero_eq_C n p
      _ = MvPolynomial.C (MvPolynomial.constantCoeff q.val) := congrArg MvPolynomial.C h
      _ = q.val := (projectiveZero_eq_C n q).symm),
    fun r => ⟨⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩,
      MvPolynomial.constantCoeff_C _ _⟩⟩

/-- The structure morphism of projective space over the reals. -/
def projectiveToBase (n : ℕ) : Proj (projectiveGrading n) ⟶ Spec (.of ℝ) :=
  Proj.toSpecZero (projectiveGrading n) ≫
    Spec.map (CommRingCat.ofHom (projectiveDegreeZero n).symm.toRingHom)

private theorem projectiveToBase_proper (n : ℕ) : IsProper (projectiveToBase n) := by
  classical
  let D := ↥(projectiveGrading n 0)
  let A := MvPolynomial (Fin (n + 1)) ℝ
  let s : Finset A := Finset.univ.image MvPolynomial.X
  let : Algebra.FiniteType D A := by
    refine ⟨⟨s, eq_top_iff.mpr ?_⟩⟩
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r =>
      let c : D := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
      exact (Algebra.adjoin D (s : Set A)).algebraMap_mem c
    | add p q hp hq => exact (Algebra.adjoin D (s : Set A)).add_mem hp hq
    | mul_X p j hp =>
      exact (Algebra.adjoin D (s : Set A)).mul_mem hp
        (Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let : IsIso (CommRingCat.ofHom (projectiveDegreeZero n).symm.toRingHom) :=
    (projectiveDegreeZero n).symm.toCommRingCatIso.isIso_hom
  unfold projectiveToBase
  infer_instance

end SmoothProjectiveGeometry

/-- The smooth projective varieties in Lemma 3.26. Projectivity is given by a
closed immersion into projective space over the real field. The smoothness field
permits components of different dimensions. -/
structure SmoothProjectiveRealVariety where
  X : Variety.Object ℝ
  smooth : Smooth X.toBase
  projective : ∃ n, ∃ i : X.scheme ⟶ Proj (SmoothProjectiveGeometry.projectiveGrading n),
    IsClosedImmersion i ∧ i ≫ SmoothProjectiveGeometry.projectiveToBase n = X.toBase

/-- Projectivity implies properness for the variety appearing in Lemma 3.26. -/
theorem SmoothProjectiveRealVariety.isProper (X : SmoothProjectiveRealVariety) :
    IsProper X.X.toBase := by
  obtain ⟨n, i, hi, he⟩ := X.projective
  let := hi
  let := SmoothProjectiveGeometry.projectiveToBase_proper n
  rw [← he]
  infer_instance

namespace SmoothProjectiveGeometry

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Points over a fixed ring morphism from the real field. -/
abbrev PointOver (X : Variety.Object ℝ) (φ : ℝ →+* R) : Type :=
  {x : Spec (.of R) ⟶ X.scheme // x ≫ X.toBase = Spec.map (CommRingCat.ofHom φ)}

/-- Restrict a valuation-ring point to its generic point. -/
def genericPoint {X : Variety.Object ℝ} (φ : ℝ →+* R) :
    PointOver X φ → PointOver X ((algebraMap R K).comp φ) :=
  fun x => ⟨Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ x.val, by
    rw [Category.assoc, x.property, ← Spec.map_comp]
    rfl⟩

private def valuativeSquare {X : Variety.Object ℝ} (φ : ℝ →+* R)
    (x : PointOver X ((algebraMap R K).comp φ)) : ValuativeCommSq X.toBase where
  R := R
  K := K
  i₁ := x.val
  i₂ := Spec.map (CommRingCat.ofHom φ)
  commSq := ⟨by rw [x.property, ← Spec.map_comp]; rfl⟩

/-- The valuative criterion provides precisely one valuation-ring extension. -/
theorem genericPoint_bijective {X : Variety.Object ℝ} (hX : IsProper X.toBase)
    (φ : ℝ →+* R) : Function.Bijective (genericPoint (K := K) (X := X) φ) := by
  have hp : ValuativeCriterion X.toBase := by
    have h := hX
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  constructor
  · intro x y h
    let S := valuativeSquare φ (genericPoint (K := K) φ x)
    let L : S.commSq.LiftStruct := ⟨x.val, rfl, x.property⟩
    let L' : S.commSq.LiftStruct := ⟨y.val, (congrArg Subtype.val h).symm, y.property⟩
    let := hp.uniqueness S
    exact Subtype.ext (congrArg CommSq.LiftStruct.l (Subsingleton.elim L L'))
  · intro x
    let S := valuativeSquare φ x
    let := hp.existence S
    exact ⟨⟨S.commSq.lift, S.commSq.fac_right⟩, Subtype.ext S.commSq.fac_left⟩

end SmoothProjectiveGeometry

/-- The properness step of Lemma 3.26. The generic-point map identifies the
valued-field points of a smooth projective real variety with its valuation-ring
points. This applies both to the complex Puiseux field and to the ambient
valued field by choosing its ring, fraction field, and real structural map. -/
def SmoothProjectiveRealVariety.valuationPointEquiv (X : SmoothProjectiveRealVariety)
    {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (φ : ℝ →+* R) :
    SmoothProjectiveGeometry.PointOver X.X φ ≃
      SmoothProjectiveGeometry.PointOver X.X ((algebraMap R K).comp φ) :=
  Equiv.ofBijective _ (SmoothProjectiveGeometry.genericPoint_bijective X.isProper φ)

/-- Étale lifting over the ambient Henselian valuation ring in the proof of
Lemma 3.26. This is the section-lifting form of Hensel's lemma for étale
morphisms over a Henselian local ring (Stacks Project, Lemma 10.153.3).
This property is proved in `etaleValuationRingLifting` by affine localization
and the étale algebra version of Hensel's lemma. -/
def EtaleValuationRingLifting (P : PuiseuxAmbient) : Prop :=
  ∀ {Y Z : Scheme} (q : Y ⟶ Z), Etale q →
    ∀ (a : Spec (.of (ambientResidueField P)) ⟶ Y)
      (b : Spec (.of (ambientValuationRing P)) ⟶ Z),
    ∀ sq : CommSq a
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ambientValuationRing P)))) q b,
    Nonempty (Unique sq.LiftStruct)

attribute [local instance] ambientValuationRingAlgebra ambientResidueFieldAlgebra
attribute [local instance] Variety.RealPointComparison.coordinateAlgebra
attribute [local instance] Variety.RealPointComparison.affineSpace_isAffine

namespace SmoothProjectiveGeometry

open Variety.RealPointComparison

variable (P : PuiseuxAmbient)

/-- Pushforward of ambient residue-field points along a morphism over the reals. -/
def residuePointMap {W Y : Variety.Object ℝ} (q : Variety.Morphism W Y)
    (α : ResidueFieldPoint P W) : ResidueFieldPoint P Y :=
  ⟨α.val ≫ q.hom, by rw [Category.assoc, q.overBase, α.property]⟩

@[simp]
theorem reductionMap_map {W Y : Variety.Object ℝ} (q : Variety.Morphism W Y)
    (x : ValuationRingPoint P W) :
    reductionMap P Y (valuationRingPointMap P q x) =
      residuePointMap P q (reductionMap P W x) :=
  Subtype.ext (Category.assoc _ _ _).symm

/-- Taking étale coordinates on points over a ring. -/
def affineCoordinates {A : Type} [CommRing A] [Algebra ℝ A] (n : ℕ) :
    PointOver (affineSpace ℝ n) (algebraMap ℝ A) ≃ (Fin n → A) :=
  (affineRingPointEquiv (affineSpace ℝ n) A).trans
    { toFun := fun f j => f (affineSpaceCoordEquiv ℝ n (MvPolynomial.X j))
      invFun := fun y => (MvPolynomial.aeval y).comp (affineSpaceCoordEquiv ℝ n).symm.toAlgHom
      left_inv := fun f => by
        let e := affineSpaceCoordEquiv ℝ n
        have h : MvPolynomial.aeval (fun j => f (e (MvPolynomial.X j))) = f.comp e.toAlgHom := by
          apply MvPolynomial.algHom_ext
          intro j
          simp
        apply AlgHom.ext
        intro x
        change ((MvPolynomial.aeval (fun j => f (e (MvPolynomial.X j)))).comp e.symm.toAlgHom) x = f x
        rw [h]
        simp
      right_inv := fun y => by ext j; simp }

/-- Coordinates of a residue-field point after applying the chart. -/
def residueChartCoordinates {W : Variety.Object ℝ} {n : ℕ}
    (q : Variety.Morphism W (affineSpace ℝ n)) (α : ResidueFieldPoint P W) :
    Fin n → ambientResidueField P :=
  affineCoordinates n (residuePointMap P q α)

/-- Coordinates of a valuation-ring point after applying the chart. -/
def valuationChartCoordinates {W : Variety.Object ℝ} {n : ℕ}
    (q : Variety.Morphism W (affineSpace ℝ n)) (x : ValuationRingPoint P W) :
    Fin n → ambientValuationRing P :=
  affineCoordinates n (valuationRingPointMap P q x)

theorem affineCoordinates_reduction {n : ℕ} (x : ValuationRingPoint P (affineSpace ℝ n)) :
    affineCoordinates n (reductionMap P (affineSpace ℝ n) x) =
      fun j => IsLocalRing.residue (ambientValuationRing P) (affineCoordinates n x j) := by
  let ρ : ambientValuationRing P →ₐ[ℝ] ambientResidueField P :=
    { toRingHom := IsLocalRing.residue _
      commutes' := fun _ => rfl }
  have h := affineRingPointEquiv_baseChange (affineSpace ℝ n) ρ x
  funext j
  exact congrArg (fun f => f (affineSpaceCoordEquiv ℝ n (MvPolynomial.X j))) h

/-- The map on an étale chart identifies the fibers of its reduction maps. -/
def etaleReductionFiberEquiv (hP : EtaleValuationRingLifting P)
    {W Y : Variety.Object ℝ} (q : Variety.Morphism W Y) (hq : Etale q.hom)
    (α : ResidueFieldPoint P W) :
    {x : ValuationRingPoint P W // reductionMap P W x = α} ≃
      {x : ValuationRingPoint P Y // reductionMap P Y x = residuePointMap P q α} := by
  let mapPoint : {x : ValuationRingPoint P W // reductionMap P W x = α} →
      {x : ValuationRingPoint P Y // reductionMap P Y x = residuePointMap P q α} :=
    fun x => ⟨valuationRingPointMap P q x.val, by rw [reductionMap_map, x.property]⟩
  let closedMap := Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ambientValuationRing P)))
  let square (y : {x : ValuationRingPoint P Y // reductionMap P Y x = residuePointMap P q α}) :
      CommSq α.val closedMap q.hom y.val.val :=
    ⟨(congrArg Subtype.val y.property).symm⟩
  refine Equiv.ofBijective mapPoint ⟨?_, ?_⟩
  · intro x x' h
    let s := square (mapPoint x)
    obtain ⟨u⟩ := hP _ hq _ _ s
    let L : s.LiftStruct := ⟨x.val.val, congrArg Subtype.val x.property, rfl⟩
    let L' : s.LiftStruct := ⟨x'.val.val, congrArg Subtype.val x'.property,
      (congrArg (fun z => z.val.val) h).symm⟩
    exact Subtype.ext (Subtype.ext (congrArg CommSq.LiftStruct.l ((u.uniq L).trans (u.uniq L').symm)))
  · intro y
    let s := square y
    obtain ⟨u⟩ := hP _ hq _ _ s
    let x : ValuationRingPoint P W :=
      ⟨u.default.l, calc
        u.default.l ≫ W.toBase = u.default.l ≫ (q.hom ≫ Y.toBase) :=
          congrArg (fun f => u.default.l ≫ f) q.overBase.symm
        _ = y.val.val ≫ Y.toBase := by rw [← Category.assoc, u.default.fac_right]
        _ = _ := y.val.property⟩
    exact ⟨⟨x, Subtype.ext u.default.fac_left⟩, Subtype.ext (Subtype.ext u.default.fac_right)⟩

@[simp]
theorem etaleReductionFiberEquiv_apply (hP : EtaleValuationRingLifting P)
    {W Y : Variety.Object ℝ} (q : Variety.Morphism W Y) (hq : Etale q.hom)
    (α : ResidueFieldPoint P W)
    (x : {x : ValuationRingPoint P W // reductionMap P W x = α}) :
    (etaleReductionFiberEquiv P hP q hq α x).val = valuationRingPointMap P q x.val := rfl

/-- A nonzero residue-class representative has multiplicative value one. -/
theorem value_eq_one_of_residue_ne_zero (a : ambientValuationRing P)
    (ha : IsLocalRing.residue (ambientValuationRing P) a ≠ 0) :
    Values.vfValueHom a.val = 1 :=
  le_antisymm (le_of_not_gt fun h => ha ((residue_eq_zero_iff P a).mpr h))
    ((presentationValuation_le_one_iff P a.val).mp a.property)

/-- On a nonzero residue class, reduction agrees with the leading term. -/
theorem residue_eq_iff_rv_eq (x a : ambientValuationRing P)
    (ha : IsLocalRing.residue (ambientValuationRing P) a ≠ 0) :
    IsLocalRing.residue (ambientValuationRing P) x = IsLocalRing.residue (ambientValuationRing P) a
      ↔ rv P.N x.val = rv P.N a.val := by
  have ha' : a.val ≠ 0 := by
    intro h
    exact ha (by rw [show a = 0 from Subtype.ext h, map_zero])
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, rv_eq_iff_value_close ha']
  change (1 < Values.vfValueHom (x.val - a.val)) ↔
    Values.vfValueHom a.val < Values.vfValueHom (x.val - a.val)
  rw [value_eq_one_of_residue_ne_zero P a ha]

/-- The leading-term fiber of a nonzero residue class consists of integral elements. -/
theorem mem_valuationRing_of_rv_eq (a : ambientValuationRing P)
    {x : VFType (M := P.N)} (hx : rv P.N x = rv P.N a.val) :
    x ∈ (Values.presentationValuation (M := P.N)).valuationSubring := by
  have h : Values.vfValueHom x = Values.vfValueHom a.val :=
    congrArg Values.vrv hx
  exact (presentationValuation_le_one_iff P x).mpr
    (h.symm ▸ (presentationValuation_le_one_iff P a.val).mp a.property)

end SmoothProjectiveGeometry

open SmoothProjectiveGeometry Variety.RealPointComparison

/-- The chart-bijection step of Lemma 3.26. Above an arbitrary residue point of
an étale chart, its valuation-ring points map bijectively to the product of the
leading-term fibers of the chart coordinates. The chart already incorporates
the translation used in the paper. The general étale lifting input applies
also to residue points which are not rational over the reals. -/
def etale_reductionFiberEquivRV (P : PuiseuxAmbient) (hP : EtaleValuationRingLifting P)
    {W : Variety.Object ℝ} {n : ℕ} (q : Variety.Morphism W (affineSpace ℝ n)) (hq : Etale q.hom)
    (α : ResidueFieldPoint P W) (a : Fin n → ambientValuationRing P)
    (ha : (fun j => IsLocalRing.residue (ambientValuationRing P) (a j)) =
      residueChartCoordinates P q α)
    (hne : ∀ j, IsLocalRing.residue (ambientValuationRing P) (a j) ≠ 0) :
    {x : ValuationRingPoint P W // reductionMap P W x = α} ≃
      {z : Fin n → VFType (M := P.N) // ∀ j, rv P.N (z j) = rv P.N (a j).val} :=
  (etaleReductionFiberEquiv P hP q hq α).trans <| by
    let e := affineCoordinates (A := ambientValuationRing P) n
    have htarget (x : ValuationRingPoint P (affineSpace ℝ n)) :
        reductionMap P (affineSpace ℝ n) x = residuePointMap P q α ↔
          ∀ j, rv P.N (e x j).val = rv P.N (a j).val := by
      rw [← (affineCoordinates (A := ambientResidueField P) n).injective.eq_iff,
        affineCoordinates_reduction]
      change (fun j => IsLocalRing.residue (ambientValuationRing P) (e x j)) =
        residueChartCoordinates P q α ↔ _
      rw [← ha]
      exact ⟨fun h j => (residue_eq_iff_rv_eq P _ _ (hne j)).mp (congrFun h j),
        fun h => funext fun j => (residue_eq_iff_rv_eq P _ _ (hne j)).mpr (h j)⟩
    exact
      { toFun := fun x => ⟨fun j => (e x.val j).val, (htarget x.val).mp x.property⟩
        invFun := fun z =>
          let z' : Fin n → ambientValuationRing P :=
            fun j => ⟨z.val j, mem_valuationRing_of_rv_eq P (a j) (z.property j)⟩
          ⟨e.symm z', (htarget _).mpr (by rw [e.apply_symm_apply]; exact z.property)⟩
        left_inv := fun x => by
          apply Subtype.ext
          apply e.injective
          rw [e.apply_symm_apply]
        right_inv := fun z => by
          apply Subtype.ext
          funext j
          change (e (e.symm _) j).val = z.val j
          rw [e.apply_symm_apply] }

@[simp]
theorem etale_reductionFiberEquivRV_apply (P : PuiseuxAmbient) (hP : EtaleValuationRingLifting P)
    {W : Variety.Object ℝ} {n : ℕ} (q : Variety.Morphism W (affineSpace ℝ n)) (hq : Etale q.hom)
    (α : ResidueFieldPoint P W) (a : Fin n → ambientValuationRing P)
    (ha : (fun j => IsLocalRing.residue (ambientValuationRing P) (a j)) =
      residueChartCoordinates P q α)
    (hne : ∀ j, IsLocalRing.residue (ambientValuationRing P) (a j) ≠ 0)
    (x : {x : ValuationRingPoint P W // reductionMap P W x = α}) :
    (etale_reductionFiberEquivRV P hP q hq α a ha hne x).val =
      fun j => (valuationChartCoordinates P q x.val j).val := rfl

/-- Lemma 3.26's identification of complex Puiseux points with valuation-ring
points, obtained from properness over the real constant field. -/
def SmoothProjectiveRealVariety.puiseuxPointEquiv (X : SmoothProjectiveRealVariety) :
    PointOver X.X (constantInteger.comp (algebraMap ℝ ℂ)) ≃
      PointOver X.X (puiseuxConstant.comp (algebraMap ℝ ℂ)) :=
  X.valuationPointEquiv (constantInteger.comp (algebraMap ℝ ℂ))

namespace SmoothProjectiveGeometry

/-- The generic-point map for the ambient valued-field extension of the real constants. -/
def ambientPointEquiv (X : SmoothProjectiveRealVariety) (P : PuiseuxAmbient) :
    ValuationRingPoint P X.X ≃ PointOver X.X (EtaleChart.ambientRealFieldHom P) :=
  X.valuationPointEquiv (ambientRealToValuationRing P)

end SmoothProjectiveGeometry

/-- A reduction fiber above a point of an open chart can be calculated inside
that chart, as used in Lemma 3.26. Any valuation-ring point in the fiber
factors through the chart because its closed specialization lies there. -/
def reductionFiberEquivOfOpenImmersion (P : PuiseuxAmbient) {W X : Variety.Object ℝ}
    (i : Variety.Morphism W X) (hi : IsOpenImmersion i.hom) (α : ResidueFieldPoint P W) :
    {x : ValuationRingPoint P W // reductionMap P W x = α} ≃
      {x : ValuationRingPoint P X // reductionMap P X x = residuePointMap P i α} := by
  let F : {x : ValuationRingPoint P W // reductionMap P W x = α} →
      {x : ValuationRingPoint P X // reductionMap P X x = residuePointMap P i α} :=
    fun x => ⟨valuationRingPointMap P i x.val, by rw [reductionMap_map, x.property]⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x x' h
    exact Subtype.ext (Subtype.ext ((cancel_mono i.hom).mp (congrArg (fun z => z.val.val) h)))
  · intro x
    let O := ambientValuationRing P
    let κ := ambientResidueField P
    let ρ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))
    have hρ : ρ ≫ x.val.val = α.val ≫ i.hom := congrArg Subtype.val x.property
    have hclosed : x.val.val.base (IsLocalRing.closedPoint O) ∈ Set.range i.hom := by
      let a := IsLocalRing.closedPoint κ
      have ha : ρ.base a = IsLocalRing.closedPoint O := IsLocalRing.PrimeSpectrum.comap_residue O a
      rw [← ha]
      exact ⟨α.val.base a, (congrArg (fun f : Spec (.of κ) ⟶ X.scheme => f.base a) hρ).symm⟩
    have hsub : Set.range x.val.val.base ⊆ Set.range i.hom := by
      rintro _ ⟨p, rfl⟩
      exact (IsLocalRing.specializes_closedPoint p).mem_open
        (hi.base_open.isOpen_range.preimage x.val.val.base.hom.continuous) hclosed
    let lift := IsOpenImmersion.lift i.hom x.val.val hsub
    have hl : lift ≫ i.hom = x.val.val := IsOpenImmersion.lift_fac i.hom x.val.val hsub
    let y : ValuationRingPoint P W := ⟨lift, calc
      lift ≫ W.toBase = lift ≫ (i.hom ≫ X.toBase) := congrArg (lift ≫ ·) i.overBase.symm
      _ = x.val.val ≫ X.toBase := by rw [← Category.assoc, hl]
      _ = _ := x.val.property⟩
    have hy : reductionMap P W y = α := Subtype.ext (by
      apply (cancel_mono i.hom).mp
      change (ρ ≫ lift) ≫ i.hom = α.val ≫ i.hom
      rw [Category.assoc, hl, hρ])
    exact ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext hl)⟩

@[simp]
theorem reductionFiberEquivOfOpenImmersion_apply (P : PuiseuxAmbient) {W X : Variety.Object ℝ}
    (i : Variety.Morphism W X) (hi : IsOpenImmersion i.hom) (α : ResidueFieldPoint P W)
    (x : {x : ValuationRingPoint P W // reductionMap P W x = α}) :
    (reductionFiberEquivOfOpenImmersion P i hi α x).val = valuationRingPointMap P i x.val := rfl

namespace SmoothProjectiveGeometry

/-- The standard-smooth neighborhood used to construct an étale chart. -/
private theorem etale_of_standardSmoothOpen {X : Variety.Object ℝ} {d : ℕ}
    {U : (Spec (.of ℝ)).Opens} {V : X.scheme.Opens} (hV : IsAffineOpen V)
    (e : V ≤ X.toBase ⁻¹ᵁ U) (hU : U = ⊤)
    (h : (X.toBase.appLE U V e).hom.IsStandardSmoothOfRelativeDimension d) :
    ∃ q : Variety.Morphism (Variety.openObject X V) (affineSpace ℝ d), Etale q.hom := by
  let W := Variety.openObject X V
  let := Variety.openObject_isAffine X V hV
  let : Algebra.IsStandardSmoothOfRelativeDimension d ℝ Γ(W.scheme, ⊤) :=
    Germ.standardSmooth_openObject e hU h
  obtain ⟨f, hf⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial
    d ℝ Γ(W.scheme, ⊤)
  exact ⟨Germ.morphismToAffineSpace f, Germ.etale_morphismToAffineSpace f hf⟩

/-- Finite affine open covers equipped with étale affine-space charts. -/
structure EtaleOpenCover (X : Variety.Object ℝ) where
  size : ℕ
  U : Fin size → X.scheme.Opens
  isAffine : ∀ i, IsAffineOpen (U i)
  covers : ∀ x : X.scheme, ∃ i, x ∈ U i
  dim : Fin size → ℕ
  chart : ∀ i, Variety.Morphism (Variety.openObject X (U i)) (affineSpace ℝ (dim i))
  etale : ∀ i, Etale (chart i).hom

private theorem exists_etale_at_point (X : Variety.Object ℝ) (hX : Smooth X.toBase)
    (x : X.scheme) :
    ∃ (V : X.scheme.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (d : ℕ)
      (q : Variety.Morphism (Variety.openObject X V) (affineSpace ℝ d)), Etale q.hom := by
  let := hX
  obtain ⟨U, _, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth X.toBase x
  let f := (X.toBase.appLE U V e).hom
  let := f.toAlgebra
  obtain ⟨ι, σ, hσ, hι, ⟨Q⟩⟩ := h.out
  have hd : f.IsStandardSmoothOfRelativeDimension Q.dimension :=
    ⟨ι, σ, hσ, hι, Q, rfl⟩
  obtain ⟨q, hq⟩ := etale_of_standardSmoothOpen hV e (Germ.opens_spec_field_eq_top U (e hx)) hd
  exact ⟨V, hV, hx, _, q, hq⟩

end SmoothProjectiveGeometry

/-- The finite affine étale cover used in Lemma 3.26 exists for any smooth real
variety. The charts have their own dimensions, since smooth varieties can
have components of different dimensions. -/
theorem exists_etaleOpenCover (X : Variety.Object ℝ) (hX : Smooth X.toBase) :
    Nonempty (EtaleOpenCover X) := by
  classical
  choose V hV hmem d q hq using SmoothProjectiveGeometry.exists_etale_at_point X hX
  let := X.compact
  have hcov : (Set.univ : Set X.scheme) ⊆ ⋃ x : X.scheme, (V x : Set X.scheme) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X.scheme => (V x : Set X.scheme))
    (fun x => (V x).isOpen) hcov
  let e := (Fintype.equivFin s).symm
  refine ⟨⟨_, fun i => V (e i).val, fun i => hV (e i).val, ?_,
    fun i => d (e i).val, fun i => q (e i).val, fun i => hq (e i).val⟩⟩
  intro z
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ z))
  obtain ⟨hxs, hzx⟩ := Set.mem_iUnion.mp hx
  refine ⟨e.symm ⟨x, hxs⟩, ?_⟩
  rw [e.apply_symm_apply]
  exact hzx

end MotivicMilnor.Section3
