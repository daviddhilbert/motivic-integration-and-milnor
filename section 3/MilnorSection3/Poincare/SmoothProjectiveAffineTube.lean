import MilnorSection3.Poincare.Lemma326
import MilnorSection3.Poincare.SmoothProjectiveReduction

/-!
# Affine tubes in Lemma 3.26

Polynomial coordinates on an affine chart commute with passage to the
fraction field and reduction to the residue field. In these coordinates
a residue stratum pulls back to a definable subset of the valuation-ring
points, and the étale map is evaluated by polynomials.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.SmoothProjectiveAffineTube

open RealConstructible (AlgFormula)
open Variety.RealPointComparison AffineChartPoints SmoothProjectiveGeometry

attribute [local instance] coordinateAlgebra affineSpace_isAffine
attribute [local instance] ambientValuationRingAlgebra ambientResidueFieldAlgebra

local notation "A" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "O" => ambientValuationRing A
local notation "κ" => ambientResidueField A
private abbrev FieldSort := VF (A).N

local instance ambientRealAlgebra : Algebra ℝ FieldSort := (EtaleChart.ambientRealFieldHom A).toAlgebra

local instance ambientLaurentAlgebra : Algebra RealLaurent FieldSort := (ambientRealLaurentHom A).toAlgebra

local instance ambientScalarTower : @IsScalarTower ℝ RealLaurent FieldSort
    (inferInstance : Algebra ℝ RealLaurent).toSMul ambientLaurentAlgebra.toSMul
    ambientRealAlgebra.toSMul :=
  @IsScalarTower.of_algebraMap_eq ℝ RealLaurent FieldSort _ _ _ _ ambientLaurentAlgebra
    ambientRealAlgebra fun r => by
    change EtaleChart.ambientRealFieldHom A r = ambientRealLaurentHom A (algebraMap ℝ RealLaurent r)
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, HahnSeries.ofPowerSeries_C]
    rfl

/-- The affine coordinates obtained by changing the point algebra along a homomorphism. -/
theorem schemePointEquiv_baseChange {W : Variety.AffineObject ℝ} (p : AffineCoordPresentation W)
    {B C : Type} [CommRing B] [CommRing C] [Algebra ℝ B] [Algebra ℝ C]
    (f : B →ₐ[ℝ] C) (x : PointOver W.val (algebraMap ℝ B)) :
    (schemePointEquiv p C ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ x.val, by
      rw [Category.assoc, x.property, ← Spec.map_comp]
      congr 1
      ext c
      exact f.commutes c⟩).val = f ∘ (schemePointEquiv p B x).val := by
  let := W.property
  change coords p (affineRingPointEquiv W.val C _) = f ∘ coords p (affineRingPointEquiv W.val B x)
  rw [affineRingPointEquiv_baseChange]
  rfl

private def residueAlgHom : O →ₐ[ℝ] κ where
  toRingHom := IsLocalRing.residue O
  commutes' _ := rfl

/-- Real constants in scheme-theoretic reduction agree with the real coefficients of the
zero-exponent residue frame used in Lemma 3.26. -/
theorem ambientResidue_algebraMap : algebraMap ℝ κ = ambientRealResidueHom A := by
  ext r
  by_cases hr : r = 0
  · rw [hr, map_zero, map_zero]
  · change IsLocalRing.residue O (ambientRealToValuationRing A r) = ambientRealResidueHom A r
    have hn : IsLocalRing.residue O (ambientRealToValuationRing A r) ≠ 0 := by
      rw [ne_eq, residue_eq_zero_iff]
      change ¬ 1 < Values.vfValueHom (EtaleChart.ambientRealFieldHom A r)
      rw [EtaleChart.real_value_eq_one A hr]
      exact lt_irrefl 1
    apply residueRV_injective
    rw [SmoothProjectiveCharts.residueRV_reduction _ hn, residueRV_ambientRealResidueHom]
    rfl

/-- A polynomial residue condition in the real coefficient frame is the same condition
on the coordinates of a scheme-theoretic residue point. -/
theorem liftRingFormula_eq {m : ℕ} (φ : AlgFormula ℝ m) :
    KummerReal.liftRealFormulaSet (SmoothProjectiveResidue.ringFormula φ) =
      {x : Fin m → κ | φ.holdsIn x} := by
  ext x
  rw [SmoothProjectiveResidue.liftRingFormula_eq]
  change @AlgFormula.holdsIn ℝ _ m κ _ (ambientRealResidueHom A).toAlgebra φ x ↔ φ.holdsIn x
  induction φ with
  | zero p =>
    simp only [AlgFormula.holdsIn_zero, MvPolynomial.aeval_def]
    change MvPolynomial.eval₂ (ambientRealResidueHom A) x p = 0 ↔
      MvPolynomial.eval₂ (algebraMap ℝ κ) x p = 0
    rw [ambientResidue_algebraMap]
  | and φ ψ hφ hψ => simp only [AlgFormula.holdsIn_and, hφ, hψ]
  | neg φ hφ => simp only [AlgFormula.holdsIn_neg, hφ]

private def inclusionAlgHom : O →ₐ[ℝ] FieldSort where
  toRingHom := algebraMap O FieldSort
  commutes' _ := rfl

private theorem eval₂_inclusion {m : ℕ} (x : Fin m → O) (g : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.eval₂ (algebraMap ℝ FieldSort) (inclusionAlgHom ∘ x) g =
      inclusionAlgHom (MvPolynomial.eval₂ (algebraMap ℝ O) x g) :=
  (MvPolynomial.eval₂_comp_left inclusionAlgHom.toRingHom (algebraMap ℝ O) x g).symm

/-- In the affine coordinates, reduction of a valuation-ring point is coordinatewise. -/
theorem schemePointEquiv_reduction {W : Variety.AffineObject ℝ} (p : AffineCoordPresentation W)
    (x : ValuationRingPoint A W.val) :
    (schemePointEquiv p κ (reductionMap A W.val x)).val =
      IsLocalRing.residue O ∘ (schemePointEquiv p O x).val :=
  schemePointEquiv_baseChange p residueAlgHom x

/-- In the affine coordinates, the generic point of a valuation-ring point has the same
entries viewed in the fraction field. -/
theorem schemePointEquiv_generic {W : Variety.AffineObject ℝ} (p : AffineCoordPresentation W)
    (x : ValuationRingPoint A W.val) :
    (schemePointEquiv p FieldSort (genericPoint (K := FieldSort) (ambientRealToValuationRing A) x)).val =
      fun i => ((schemePointEquiv p O x).val i).val :=
  schemePointEquiv_baseChange p inclusionAlgHom x

/-- The generic point of a valuation-ring point commutes with maps of real varieties. -/
theorem genericPoint_map {W X : Variety.Object ℝ} (i : Variety.Morphism W X)
    (x : ValuationRingPoint A W) :
    genericPoint (K := FieldSort) (ambientRealToValuationRing A) (valuationRingPointMap A i x) =
      Variety.fieldPointMap i (genericPoint (K := FieldSort) (ambientRealToValuationRing A) x) :=
  Subtype.ext (Category.assoc _ _ _).symm

/-- The real polynomial formula of an affine chart as an ambient definable domain. -/
def affineDomain {n : ℕ} (φ : AlgFormula ℝ n) :
    GammaGroundDefSet (P).hc (P).B_Γ (rawMixedSpace (M := (A).N) n 0) :=
  PuiseuxVarietyTrace.formulaDomain (ConstantPuiseuxPoints.constantObject φ).formula

@[simp] theorem mem_affineDomain {n : ℕ} (φ : AlgFormula ℝ n)
    (x : Mixed (A).N n 0) :
    x ∈ (affineDomain φ).carrier ↔ φ.holdsIn x.1 :=
  ConstantPuiseuxPoints.holdsIn_mapFormula φ x.1

private theorem holdsIn_inclusion {n : ℕ} (φ : AlgFormula ℝ n) (x : Fin n → O) :
    φ.holdsIn (inclusionAlgHom ∘ x) ↔ φ.holdsIn x := by
  induction φ with
  | zero p =>
    simp only [AlgFormula.holdsIn_zero, MvPolynomial.aeval_def]
    rw [eval₂_inclusion]
    exact map_eq_zero_iff _ Subtype.val_injective
  | and φ ψ hφ hψ => simp only [AlgFormula.holdsIn_and, hφ, hψ]
  | neg φ hφ => simp only [AlgFormula.holdsIn_neg, hφ]

variable {W : Variety.AffineObject ℝ} {n : ℕ} (p : AffineCoordPresentation W)
  (D : SmoothProjectiveResidue.Data p.arity n)

/-- The definable domain of integral affine points above the chosen residue stratum. -/
def tube : GammaGroundFiniteVFObject (P).hc (P).B_Γ :=
  SmoothProjectiveReduction.affineTube (affineDomain (formula p)) D.object.obj.domain

private theorem mem_reductionPreimage (x : Fin p.arity → O) :
    (fun i => (x i).val) ∈ (SmoothProjectiveReduction.reductionPreimage D.object.obj.domain).carrier ↔
      (IsLocalRing.residue O ∘ x) ∈ D.domain := by
  constructor
  · rintro ⟨y, hy, u, hu, h⟩
    have hxy : ∀ i, (⟨y.val i, y.property i⟩ : O) = x i :=
      fun i => Subtype.ext (congrFun hy i)
    have he : SmoothProjectiveResidue.encode u =
        SmoothProjectiveResidue.encode (IsLocalRing.residue O ∘ x) := by
      funext i
      exact (congrFun h i).trans (congrArg (residueRV ∘ IsLocalRing.residue O) (hxy i))
    simpa only [← SmoothProjectiveResidue.encode_injective he] using hu
  · intro hx
    exact ⟨⟨fun i => (x i).val, fun i => (x i).property⟩, rfl,
      IsLocalRing.residue O ∘ x, hx, rfl⟩

private def integralTuple (z : (tube p D).domain) : Fin p.arity → O :=
  fun i => ⟨z.val.1 i, (SmoothProjectiveReduction.reduceTuple (P).hc (P).B_Γ p.arity).preimage_subset
    D.object.obj.domain z.property.2 i⟩

private theorem integralTuple_formula (z : (tube p D).domain) :
    (formula p).holdsIn (integralTuple p D z) :=
  (holdsIn_inclusion _ _).mp ((mem_affineDomain _ _).mp z.property.1)

/-- The affine tube represents exactly the valuation-ring points of the chart whose
reduction coordinates lie in the chosen residue stratum, as used in Lemma 3.26. -/
def tubePoints : (tube p D).domain ≃
    {x : ValuationRingPoint A W.val // (schemePointEquiv p κ (reductionMap A W.val x)).val ∈ D.domain} :=
  let e := schemePointEquiv p O
  { toFun := fun z => ⟨e.symm ⟨integralTuple p D z, integralTuple_formula p D z⟩, by
      rw [schemePointEquiv_reduction, e.apply_symm_apply]
      exact (mem_reductionPreimage p D _).mp z.property.2⟩
    invFun := fun x => ⟨(fun i => ((e x.val).val i).val, Fin.elim0),
      (mem_affineDomain _ _).mpr ((holdsIn_inclusion _ _).mpr (e x.val).property),
      (mem_reductionPreimage p D _).mpr ((schemePointEquiv_reduction p x.val) ▸ x.property)⟩
    left_inv := fun z => Subtype.ext (Prod.ext
      (congrArg (fun z : {x : Fin p.arity → O // (formula p).holdsIn x} => fun i => (z.val i).val)
        (e.apply_symm_apply _)) (funext fun i => Fin.elim0 i))
    right_inv := fun x => by
      apply Subtype.ext
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext (funext (fun _ => Subtype.ext rfl)) }

/-- The fraction-field coordinates of the valuation-ring point of an affine tube
are the original coordinates of the definable point. -/
theorem tubePoints_generic (z : (tube p D).domain) :
    (schemePointEquiv p FieldSort (genericPoint (K := FieldSort) (ambientRealToValuationRing A)
      ((tubePoints p D) z).val)).val = z.val.1 := by
  rw [schemePointEquiv_generic]
  change (fun i => (((schemePointEquiv p O) ((schemePointEquiv p O).symm _)).val i).val) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The residue-field coordinates of a point in the tube before encoding in RV. -/
def tubeResidue (z : (tube p D).domain) : D.domain :=
  ⟨(schemePointEquiv p κ (reductionMap A W.val ((tubePoints p D) z).val)).val,
    ((tubePoints p D) z).property⟩

/-- Definable affine-tuple reduction represents scheme-theoretic reduction on the tube. -/
theorem affineTubeReduction_eq (z : (tube p D).domain) :
    SmoothProjectiveReduction.affineTubeReduction (affineDomain (formula p)) D.object.obj.domain z =
      D.equivDomain (tubeResidue p D z) := by
  apply Subtype.ext
  funext i
  rw [SmoothProjectiveReduction.affineTubeReduction_apply]
  change _ = residueRV ((schemePointEquiv p κ (reductionMap A W.val ((tubePoints p D) z).val)).val i)
  rw [schemePointEquiv_reduction]
  change _ = residueRV (IsLocalRing.residue O
    ((schemePointEquiv p O ((schemePointEquiv p O).symm _)).val i))
  rw [Equiv.apply_symm_apply]
  rfl

/-- Polynomial representatives for the coordinates of a morphism to affine space. -/
def chartPolynomials
    (q : Variety.Morphism W.val (affineSpace ℝ n)) : Fin n → MvPolynomial (Fin p.arity) ℝ :=
  fun i => Classical.choose (p.surjective (affineAlgebraMap q (affineSpaceCoordEquiv ℝ n
    (MvPolynomial.X i))))

/-- Evaluation of the polynomial representatives computes the given affine-space morphism. -/
theorem chartPolynomials_eval (q : Variety.Morphism W.val (affineSpace ℝ n))
    {B : Type} [CommRing B] [Algebra ℝ B] (x : PointOver W.val (algebraMap ℝ B)) (j : Fin n) :
    MvPolynomial.aeval (schemePointEquiv p B x).val (chartPolynomials p q j) =
      affineCoordinates n ⟨x.val ≫ q.hom, by rw [Category.assoc, q.overBase, x.property]⟩ j := by
  let := W.property
  change MvPolynomial.aeval (coords p (affineRingPointEquiv W.val B x)) (chartPolynomials p q j) =
    affineRingPointEquiv (affineSpace ℝ n) B _ (affineSpaceCoordEquiv ℝ n (MvPolynomial.X j))
  rw [aeval_coords, affineRingPointEquiv_map]
  change affineRingPointEquiv W.val B x (p.quotient (chartPolynomials p q j)) =
    affineRingPointEquiv W.val B x (affineAlgebraMap q (affineSpaceCoordEquiv ℝ n (MvPolynomial.X j)))
  unfold chartPolynomials
  rw [Classical.choose_spec (p.surjective _)]

/-- The translated chart map in the valued-field coordinates of an affine tube. -/
def tubeChart (q : Variety.Morphism W.val (affineSpace ℝ n)) :
    GammaGroundMap (tube p D).domain
      (GammaGroundDefSet.univ (P).hc (P).B_Γ (rawVFSpace n)) :=
  SmoothProjectiveReduction.polynomialChart (tube p D).domain
    (fun i => EtaleChart.realPolyN A (chartPolynomials p q i))
    (fun i a => EtaleChart.realPolyN_coeff_mem_S A (chartPolynomials p q i) a)

/-- The definable chart map computes the valuation-ring coordinates of the chart. -/
theorem tubeChart_eq (q : Variety.Morphism W.val (affineSpace ℝ n))
    (z : (tube p D).domain) :
    (tubeChart p D q z).val = fun i => (valuationChartCoordinates A q ((tubePoints p D) z).val i).val := by
  funext i
  change MvPolynomial.eval z.val.1 (EtaleChart.realPolyN A (chartPolynomials p q i)) = _
  rw [← tubePoints_generic p D z, schemePointEquiv_generic, EtaleChart.realPolyN, MvPolynomial.eval_map]
  change MvPolynomial.eval₂ (algebraMap ℝ FieldSort)
    (inclusionAlgHom ∘ (schemePointEquiv p O ((tubePoints p D) z).val).val)
    (chartPolynomials p q i) = _
  rw [eval₂_inclusion]
  exact congrArg inclusionAlgHom (chartPolynomials_eval p q ((tubePoints p D) z).val i)

private def tubeReduction : GammaGroundMap (tube p D).domain D.object.obj.domain :=
  SmoothProjectiveReduction.affineTubeReduction (affineDomain (formula p)) D.object.obj.domain

private def chartFiber (r : D.domain) (hr : (formula p).holdsIn r.val) :
    {z : (tube p D).domain // tubeReduction p D z = D.equivDomain r} ≃
      {y : ValuationRingPoint A W.val //
        reductionMap A W.val y = (schemePointEquiv p κ).symm ⟨r.val, hr⟩} := by
  let e := schemePointEquiv p κ
  refine ((tubePoints p D).subtypeEquiv (q := fun y => reductionMap A W.val y.val = e.symm ⟨r.val, hr⟩)
    (fun z => ?_)).trans ?_
  · have he : tubeReduction p D z = D.equivDomain (tubeResidue p D z) :=
      affineTubeReduction_eq p D z
    rw [he]
    refine ⟨fun h => e.injective ?_, fun h => Subtype.ext ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact Subtype.ext (congrArg (fun r : D.domain => r.val) (D.equivDomain.injective h))
    · exact congrArg (fun y => (SmoothProjectiveResidue.encode (e y).val)) h |>.trans
        (congrArg (fun z => SmoothProjectiveResidue.encode z.val) (e.apply_symm_apply ⟨r.val, hr⟩))
  · exact
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, by
          change (e (reductionMap A W.val x.val)).val ∈ D.domain
          rw [x.property, e.apply_symm_apply]
          exact r.property⟩, x.property⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun x => Subtype.ext rfl }

/-- A real translation of the target affine space, used to obtain torus-valued residue labels. -/
def affineTranslation (s : Fin n → ℝ) : Variety.Morphism (affineSpace ℝ n) (affineSpace ℝ n) :=
  Germ.morphismToAffineSpace (((Germ.translateEquiv s).trans (affineSpaceCoordEquiv ℝ n)).toAlgHom)

/-- Composing with a target translation preserves the étaleness of a chart. -/
theorem translatedChart_etale (q : Variety.Morphism W.val (affineSpace ℝ n))
    (hq : Etale q.hom) (s : Fin n → ℝ) : Etale ((affineTranslation s).comp q).hom := by
  let e := (Germ.translateEquiv s).trans (affineSpaceCoordEquiv ℝ n)
  let : IsIso (CommRingCat.ofHom e.toRingHom) := e.toRingEquiv.toCommRingCatIso.isIso_hom
  let : IsIso (affineTranslation s).hom := by
    change IsIso ((affineSpace ℝ n).scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    infer_instance
  change Etale (q.hom ≫ (affineTranslation s).hom)
  infer_instance

/-- Translation adds the prescribed real constant to every residue coordinate. -/
theorem residueTranslatedChart_eq (q : Variety.Morphism W.val (affineSpace ℝ n))
    (s : Fin n → ℝ) (x : ResidueFieldPoint A W.val) (i : Fin n) :
    residueChartCoordinates A ((affineTranslation s).comp q) x i =
      residueChartCoordinates A q x i + algebraMap ℝ κ (s i) := by
  let y := residuePointMap A q x
  have hy : residuePointMap A ((affineTranslation s).comp q) x =
      residuePointMap A (affineTranslation s) y := Subtype.ext (Category.assoc _ _ _).symm
  change affineCoordinates n (residuePointMap A ((affineTranslation s).comp q) x) i = _
  rw [hy]
  change affineRingPointEquiv (affineSpace ℝ n) κ _ (affineSpaceCoordEquiv ℝ n (MvPolynomial.X i)) = _
  rw [show residuePointMap A (affineTranslation s) y =
    ⟨y.val ≫ (affineTranslation s).hom, _⟩ from rfl, affineRingPointEquiv_map]
  change affineRingPointEquiv (affineSpace ℝ n) κ y
    (affineAlgebraMap (Germ.morphismToAffineSpace _) (affineSpaceCoordEquiv ℝ n (MvPolynomial.X i))) = _
  rw [Germ.affineAlgebraMap_morphismToAffineSpace]
  change affineRingPointEquiv (affineSpace ℝ n) κ y
    (affineSpaceCoordEquiv ℝ n (Germ.translateEquiv s (MvPolynomial.X i))) = _
  rw [Germ.translateEquiv_X, map_add, map_add]
  apply congrArg ((residueChartCoordinates A q x i) + ·)
  exact ((affineRingPointEquiv (affineSpace ℝ n) κ y).comp
    (affineSpaceCoordEquiv ℝ n).toAlgHom).commutes (s i)

variable (q : Variety.Morphism W.val (affineSpace ℝ n)) (hq : Etale q.hom)
  (hD : ∀ r : D.domain, (formula p).holdsIn r.val)
  (hlabel : ∀ r : D.domain, residueChartCoordinates A q ((schemePointEquiv p κ).symm
      ⟨r.val, hD r⟩) = D.value r)

private def fiberEquiv (r : D.domain) :
    {z : (tube p D).domain // tubeReduction p D z = D.equivDomain r} ≃
      {v : Fin n → FieldSort // (D.object.obj.volume (D.equivDomain r)).val = tupleRV (A).N v} := by
  let α := (schemePointEquiv p κ).symm ⟨r.val, hD r⟩
  choose a ha using fun j => IsLocalRing.residue_surjective (R := O) (D.value r j)
  have hn (j : Fin n) : IsLocalRing.residue O (a j) ≠ 0 := by rw [ha]; exact D.nonzero r j
  have hc : (fun j => IsLocalRing.residue O (a j)) = residueChartCoordinates A q α :=
    (funext ha).trans (hlabel r).symm
  refine (chartFiber p D r (hD r)).trans <|
    (etale_reductionFiberEquivRV A (etaleValuationRingLifting A) q hq α a hc hn).trans <|
      (Equiv.subtypeEquiv (Equiv.refl _) (fun v => ?_))
  change (∀ j, rv (A).N (v j) = rv (A).N (a j).val) ↔
    SmoothProjectiveResidue.encode (D.value (D.equivDomain.symm (D.equivDomain r))) = tupleRV (A).N v
  rw [Equiv.symm_apply_apply]
  have hl (j : Fin n) : residueRV (D.value r j) = rv (A).N (a j).val := by
    rw [← ha]
    exact SmoothProjectiveCharts.residueRV_reduction _ (hn j)
  exact ⟨fun hv => funext (fun j => (hl j).trans (hv j).symm),
    fun hv j => (congrFun hv j).symm.trans (hl j)⟩

private theorem fiberEquiv_apply (r : D.domain)
    (z : {z : (tube p D).domain // tubeReduction p D z = D.equivDomain r}) :
    (fiberEquiv p D q hq hD hlabel r z).val = (tubeChart p D q z.val).val := by
  simp only [fiberEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply, Equiv.refl_apply,
    etale_reductionFiberEquivRV_apply, tubeChart_eq]
  rfl

/-- The definable polydisc lift of Lemma 3.26 for one affine chart and one residue stratum.
The residue points satisfy the chart's equations, and their labels are the coordinates of
the chosen étale map. Étale lifting supplies a unique point on every labeled polydisc. -/
def chartLift : SmoothProjectiveIntegral.ChartLift P (tube p D) D.object where
  reduction := tubeReduction p D
  chart := tubeChart p D q
  commutes z := by
    let u := tubeReduction p D z
    let r := D.equivDomain.symm u
    have h : D.equivDomain r = u := D.equivDomain.apply_symm_apply u
    let x : {z : (tube p D).domain // tubeReduction p D z = D.equivDomain r} := ⟨z, h.symm⟩
    let y := fiberEquiv p D q hq hD hlabel r x
    simpa only [y, fiberEquiv_apply, h] using y.property
  fiber u v hv := by
    let r := D.equivDomain.symm u
    have h : D.equivDomain r = u := D.equivDomain.apply_symm_apply u
    let e := fiberEquiv p D q hq hD hlabel r
    let x := e.symm ⟨v, h.symm ▸ hv⟩
    have hx : (tubeChart p D q x.val).val = v :=
      (fiberEquiv_apply p D q hq hD hlabel r x).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply _))
    refine ⟨x.val, ⟨x.property.trans h, hx⟩, fun y hy => ?_⟩
    have he : e ⟨y, hy.1.trans h.symm⟩ = e x :=
      Subtype.ext ((fiberEquiv_apply p D q hq hD hlabel r ⟨y, hy.1.trans h.symm⟩).trans
        (hy.2.trans (hx.symm.trans (fiberEquiv_apply p D q hq hD hlabel r x).symm)))
    exact congrArg Subtype.val (e.injective he)

end MotivicMilnor.Section3.SmoothProjectiveAffineTube
