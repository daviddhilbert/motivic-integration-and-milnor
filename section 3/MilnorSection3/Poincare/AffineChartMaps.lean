import MilnorSection3.Poincare.AffineChartPoints
import MilnorSection3.Poincare.ConstantPuiseuxPoints
import MilnorSection3.Poincare.PuiseuxVarietyTrace
import FubiniTheorems.Fubini.NativeVFPolynomialMaps
import FubiniTheorems.Fubini.NativeVFFiniteAtlasMaps

/-!
# Lemma 3.26 · Polynomial maps between affine charts

Morphisms between affine pieces act on their chosen point coordinates by
polynomials over the real constants. A common refinement expresses each
overlap of affine presentations by two such maps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal

namespace MotivicMilnor.Section3.AffineChartMaps

open AffineChartPoints Variety.RealPointComparison
open RealConstructible (AlgFormula)

attribute [local instance] coordinateAlgebra

/-- Polynomial representatives of the target coordinates pulled back by an
affine morphism. The representatives work over every field extension. -/
theorem exists_coordinate_polynomials {W Y : Variety.AffineObject ℝ}
    (P : AffineCoordPresentation W) (Q : AffineCoordPresentation Y)
    (f : Variety.Morphism W.val Y.val) :
    ∃ p : Fin Q.arity → MvPolynomial (Fin P.arity) ℝ,
      ∀ (B : Type) [Field B] [Algebra ℝ B] (x : Variety.FieldPoint W.val B),
        (schemePointEquiv Q B (Variety.fieldPointMap f x)).val =
            fun j => MvPolynomial.aeval (schemePointEquiv P B x).val (p j) := by
  classical
  let := W.property
  let := Y.property
  choose p hp using fun j : Fin Q.arity =>
    P.surjective (affineAlgebraMap f (Q.quotient (MvPolynomial.X j)))
  refine ⟨p, fun B _ _ x => ?_⟩
  funext j
  change coords Q (affineRingPointEquiv Y.val B ⟨x.val ≫ f.hom, _⟩) j =
    MvPolynomial.aeval (coords P (affineRingPointEquiv W.val B x)) (p j)
  rw [affineRingPointEquiv_map B f x, aeval_coords, coords, AlgHom.comp_apply,
    AlgHom.comp_apply, hp]

local notation "A" => DiamondIntegral.Section8.Closed.ambient
private abbrev K := VF (A).N
local notation "G" => closedRealLaurentKummerGround

local instance laurentAlgebra : Algebra RealLaurent K := (ambientRealLaurentHom A).toAlgebra
local instance realAlgebra : Algebra ℝ K := (EtaleChart.ambientRealFieldHom A).toAlgebra

local instance realScalarTower : @IsScalarTower ℝ RealLaurent K
    (inferInstance : Algebra ℝ RealLaurent).toSMul laurentAlgebra.toSMul realAlgebra.toSMul :=
  @IsScalarTower.of_algebraMap_eq ℝ RealLaurent K _ _ _ _ laurentAlgebra realAlgebra fun r => by
    change EtaleChart.ambientRealFieldHom A r = ambientRealLaurentHom A (algebraMap ℝ RealLaurent r)
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, HahnSeries.ofPowerSeries_C]
    rfl

/-- The ambient valued-field object cut out by a polynomial formula over the
real constants. -/
abbrev nativeObject {n : ℕ} (φ : AlgFormula ℝ n) :=
  PuiseuxVarietyTrace.formulaObject (ConstantPuiseuxPoints.constantObject φ).formula

/-- Removing the empty RV factor recovers the tuples satisfying the original
real polynomial formula. -/
def nativeTupleEquiv {n : ℕ} (φ : AlgFormula ℝ n) :
    (nativeObject φ).domain ≃ {x : Fin n → K // φ.holdsIn x} where
  toFun x := ⟨x.val.1, (ConstantPuiseuxPoints.holdsIn_mapFormula φ x.val.1).mp x.property⟩
  invFun x := ⟨(x.val, Fin.elim0),
    (ConstantPuiseuxPoints.holdsIn_mapFormula φ x.val).mpr x.property⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (funext fun j => (show Fin 0 from j).elim0))
  right_inv _ := rfl

@[simp]
theorem nativeTupleEquiv_coords {n : ℕ} (φ : AlgFormula ℝ n) (x : (nativeObject φ).domain) :
    (nativeTupleEquiv φ x).val = x.val.1 := rfl

@[simp]
theorem nativeTupleEquiv_symm_coords {n : ℕ} (φ : AlgFormula ℝ n)
    (x : {x : Fin n → K // φ.holdsIn x}) :
    ((nativeTupleEquiv φ).symm x).val.1 = x.val := rfl

/-- Scheme points in the ambient field, expressed in finite affine coordinates. -/
def nativePointEquiv {W : Variety.AffineObject ℝ} (P : AffineCoordPresentation W) :
    Variety.FieldPoint W.val K ≃ (nativeObject (formula P)).domain :=
  (schemePointEquiv P K).trans (nativeTupleEquiv (formula P)).symm

private theorem eval_realPoly {n : ℕ} (x : Fin n → K) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (EtaleChart.realPolyN A p) = MvPolynomial.aeval x p := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  rfl

/-- A real polynomial map that sends one formula locus into another gives a
definable ambient valued-field map on their coordinates. -/
def nativeFormulaMap {n m : ℕ} (φ : AlgFormula ℝ n) (ψ : AlgFormula ℝ m)
    (p : Fin m → MvPolynomial (Fin n) ℝ)
    (hp : ∀ x : Fin n → K, φ.holdsIn x → ψ.holdsIn (fun j => MvPolynomial.aeval x (p j))) :
    GammaGroundMap (nativeObject φ).domain (nativeObject ψ).domain := by
  let p' := fun j => EtaleChart.realPolyN A (p j)
  have hcoeff : ∀ j d, ((p' j).coeff d).val ∈ (G).B_Γ.real := by
    intro j d
    rw [MvPolynomial.coeff_map]
    exact EtaleChart.ambientRealFieldHom_mem_S A _
  refine (nativeVFPolynomialMap (nativeObject φ).domain p' hcoeff).corestrict ?_
  intro x
  apply (ConstantPuiseuxPoints.holdsIn_mapFormula ψ _).mpr
  change ψ.holdsIn (fun j => MvPolynomial.eval x.val.1 (p' j))
  simp only [p', eval_realPoly]
  exact hp x.val.1 (nativeTupleEquiv φ x).property

@[simp]
theorem nativeFormulaMap_coords {n m : ℕ} (φ : AlgFormula ℝ n) (ψ : AlgFormula ℝ m)
    (p : Fin m → MvPolynomial (Fin n) ℝ)
    (hp : ∀ x : Fin n → K, φ.holdsIn x → ψ.holdsIn (fun j => MvPolynomial.aeval x (p j)))
    (x : (nativeObject φ).domain) :
    (nativeFormulaMap φ ψ p hp x).val.1 = fun j => MvPolynomial.aeval x.val.1 (p j) := by
  funext j
  change MvPolynomial.eval x.val.1 (EtaleChart.realPolyN A (p j)) = _
  exact eval_realPoly x.val.1 (p j)

/-- An affine morphism acts on the ambient valued-field codes by a definable
map over the real constants. -/
theorem exists_nativeMorphism {W Y : Variety.AffineObject ℝ}
    (P : AffineCoordPresentation W) (Q : AffineCoordPresentation Y)
    (f : Variety.Morphism W.val Y.val) :
    ∃ F : GammaGroundMap (nativeObject (formula P)).domain (nativeObject (formula Q)).domain,
      ∀ x, F (nativePointEquiv P x) = nativePointEquiv Q (Variety.fieldPointMap f x) := by
  obtain ⟨p, hp⟩ := exists_coordinate_polynomials P Q f
  have hpres (x : Fin P.arity → K) (hx : (formula P).holdsIn x) :
      (formula Q).holdsIn (fun j => MvPolynomial.aeval x (p j)) := by
    let y := (schemePointEquiv P K).symm ⟨x, hx⟩
    have he := hp K y
    rw [show schemePointEquiv P K y = ⟨x, hx⟩ from (schemePointEquiv P K).apply_symm_apply _] at he
    rw [← he]
    exact (schemePointEquiv Q K (Variety.fieldPointMap f y)).property
  refine ⟨nativeFormulaMap _ _ p hpres, fun x => ?_⟩
  apply (nativeTupleEquiv (formula Q)).injective
  apply Subtype.ext
  simp only [nativePointEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    nativeTupleEquiv_coords, nativeTupleEquiv_symm_coords, nativeFormulaMap_coords]
  exact (hp K x).symm

section Tags

variable {count arity : ℕ} {dim : Fin count → ℕ}
  (bound : ∀ i, dim i ≤ arity) (piece : ∀ i, AlgFormula ℝ (dim i))

private def tagPolynomials (i : Fin count) :
    Fin (arity + 1) → MvPolynomial (Fin (dim i)) ℝ :=
  Fin.cons (.C (i.val : ℝ)) fun j =>
    if h : j.val < dim i then .X ⟨j.val, h⟩ else 0

private theorem tagPolynomials_aeval (i : Fin count)
    (x : {x : Fin (dim i) → K // (piece i).holdsIn x}) :
    (fun j => MvPolynomial.aeval x.val (tagPolynomials (arity := arity) i j)) =
      (taggedPointEquiv bound piece ⟨i, x⟩).val := by
  funext j
  change MvPolynomial.aeval x.val (tagPolynomials (arity := arity) i j) =
    @Fin.cons arity (fun _ => K) (algebraMap ℝ K (i.val : ℝ))
      (fun k : Fin arity => if h : k.val < dim i then x.val ⟨k.val, h⟩ else 0) j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [tagPolynomials]
  · by_cases hk : k.val < dim i <;> simp [tagPolynomials, hk]

/-- Tagging and zero-padding an affine formula is a polynomial map in the
ambient valued field. -/
def nativeTag (i : Fin count) :
    GammaGroundMap (nativeObject (piece i)).domain (nativeObject (taggedFormula bound piece)).domain :=
  nativeFormulaMap _ _ (tagPolynomials i) fun x hx => by
    rw [tagPolynomials_aeval bound piece i ⟨x, hx⟩]
    exact (taggedPointEquiv bound piece ⟨i, x, hx⟩).property

theorem nativeTag_apply (i : Fin count) (x : (nativeObject (piece i)).domain) :
    nativeTupleEquiv (taggedFormula bound piece) (nativeTag bound piece i x) =
      taggedPointEquiv bound piece ⟨i, nativeTupleEquiv (piece i) x⟩ := by
  apply Subtype.ext
  rw [nativeTupleEquiv_coords, nativeTag, nativeFormulaMap_coords]
  exact tagPolynomials_aeval bound piece i (nativeTupleEquiv (piece i) x)

end Tags

section ModelMaps

variable {X : Variety.Object ℝ} (model : PolynomialModel X)

/-- The coordinates of an ambient point in the common polynomial model. -/
def nativeModelPointEquiv : Variety.FieldPoint X K ≃ (nativeObject model.pointFormula).domain :=
  (model.pointEquiv K).symm.trans (nativeTupleEquiv model.pointFormula).symm

private abbrev indexCount : ℕ :=
  let _ := model.partition.presentation.finite
  Fintype.card model.partition.presentation.index

private abbrev indexEquiv : Fin (indexCount model) ≃ model.partition.presentation.index :=
  let _ := model.partition.presentation.finite
  (Fintype.equivFin model.partition.presentation.index).symm

private abbrev pieceBound (i : Fin (indexCount model)) :
    (model.coord (indexEquiv model i)).arity ≤
      (let _ := model.partition.presentation.finite
       Finset.univ.sup fun j => (model.coord j).arity) :=
  let _ := model.partition.presentation.finite
  Finset.le_sup (f := fun j => (model.coord j).arity) (Finset.mem_univ _)

private def nativeModelTag (i : Fin (indexCount model)) :
    GammaGroundMap (nativeObject (formula (model.coord (indexEquiv model i)))).domain
      (nativeObject model.pointFormula).domain :=
  nativeTag (pieceBound model) (fun i => formula (model.coord (indexEquiv model i))) i

private theorem nativeModelTag_point (i : Fin (indexCount model))
    (x : Variety.FieldPoint (model.partition.presentation.piece (indexEquiv model i)) K) :
    nativeModelTag model i (nativePointEquiv (model.coord (indexEquiv model i)) x) =
      nativeModelPointEquiv model
        (Variety.fieldPointMap (model.partition.presentation.inclusion (indexEquiv model i)) x) := by
  apply (nativeTupleEquiv model.pointFormula).injective
  change (nativeTupleEquiv model.pointFormula) (nativeModelTag model i _) =
    (model.pointEquiv K).symm _
  apply (model.pointEquiv K).injective
  rw [Equiv.apply_symm_apply]
  have h := nativeTag_apply (pieceBound model)
    (fun i => formula (model.coord (indexEquiv model i))) i
    (nativePointEquiv (model.coord (indexEquiv model i)) x)
  rw [show (nativeTupleEquiv model.pointFormula) (nativeModelTag model i _) = _ from h]
  simp only [nativePointEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  let E := taggedPointEquiv (B := K) (pieceBound model)
    (fun i => formula (model.coord (indexEquiv model i)))
  let L := (Equiv.sigmaCongrRight (fun j =>
    (schemePointEquiv (model.coord (indexEquiv model j)) K).symm)).trans
      ((Equiv.sigmaCongrLeft (indexEquiv model)).trans
        (fieldPointEquivSigma model.partition.presentation K))
  change L (E.symm (E ⟨i, schemePointEquiv (model.coord (indexEquiv model i)) K x⟩)) = _
  rw [E.symm_apply_apply]
  change fieldPointEquivSigma _ _ ⟨indexEquiv model i,
    (schemePointEquiv (model.coord (indexEquiv model i)) K).symm
      (schemePointEquiv (model.coord (indexEquiv model i)) K x)⟩ = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The image of an affine chart in the common point model is definably
parametrized. Each overlap is a reduced affine fiber product, whose two
projections are polynomial maps in the corresponding affine coordinates. -/
theorem exists_modelMap {W : Variety.AffineObject ℝ} (P : AffineCoordPresentation W)
    (f : Variety.Morphism W.val X) :
    ∃ F : GammaGroundMap (nativeObject (formula P)).domain (nativeObject model.pointFormula).domain,
      ∀ x, F (nativePointEquiv P x) = nativeModelPointEquiv model (Variety.fieldPointMap f x) := by
  classical
  let c := model.partition.presentation
  let d := c.pullback f
  let e := indexEquiv model
  let := W.property
  let hImmersion (i : c.index) := c.immersion i
  let hAffine (i : c.index) := model.partition.affine i
  let Z (i : Fin (indexCount model)) : Variety.AffineObject ℝ :=
    ⟨d.piece (e i), Variety.commonImmersionObject_isAffine f (c.inclusion (e i))⟩
  let R (i : Fin (indexCount model)) := defaultAffineCoordPresentation (Z i)
  let U (i : Fin (indexCount model)) := nativeObject (formula (R i))
  let q (i : Fin (indexCount model)) : Variety.Morphism (Z i).val W.val := d.inclusion (e i)
  let r (i : Fin (indexCount model)) : Variety.Morphism (Z i).val (c.piece (e i)) :=
    Variety.commonImmersionRight f (c.inclusion (e i))
  choose S hS using fun i => exists_nativeMorphism (R i) P (q i)
  choose T hT using fun i => exists_nativeMorphism (R i) (model.coord (e i)) (r i)
  obtain ⟨S', hS'⟩ := nativeVFFiniteSum_map U (nativeObject (formula P)).domain S
  obtain ⟨T', hT'⟩ := nativeVFFiniteSum_map U (nativeObject model.pointFormula).domain
    (fun i => (nativeModelTag model i).comp (T i))
  let E : (Σ i, Variety.FieldPoint (Z i).val K) ≃ _ :=
    (Equiv.sigmaCongrRight (fun i => nativePointEquiv (R i))).trans
      (nativeVFFiniteSumEquiv (indexCount model) U)
  let D : (Σ i, Variety.FieldPoint (Z i).val K) ≃ (nativeObject (formula P)).domain :=
    (Equiv.sigmaCongrLeft e).trans ((d.fieldPointEquiv K).trans (nativePointEquiv P))
  have hE (i) (x : Variety.FieldPoint (Z i).val K) :
      E ⟨i, x⟩ = nativeVFFiniteSumInclusion _ U i (nativePointEquiv (R i) x) :=
    (nativeVFFiniteSumInclusion_value _ U i _).symm
  have hD (i) (x : Variety.FieldPoint (Z i).val K) :
      D ⟨i, x⟩ = nativePointEquiv P (Variety.fieldPointMap (q i) x) := rfl
  have hSD (x) : S' x = D (E.symm x) := by
    obtain ⟨⟨i, y⟩, rfl⟩ := E.surjective x
    rw [Equiv.symm_apply_apply, hD, hE, hS', hS]
  have hBij : Function.Bijective S' :=
    (funext hSD).symm ▸ D.bijective.comp E.symm.bijective
  refine ⟨T'.comp (S'.inverse hBij), fun x => ?_⟩
  obtain ⟨⟨i, z⟩, h⟩ := D.surjective (nativePointEquiv P x)
  have hx : Variety.fieldPointMap (q i) z = x := (nativePointEquiv P).injective ((hD i z).symm.trans h)
  have hbase : Variety.fieldPointMap (c.inclusion (e i)) (Variety.fieldPointMap (r i) z) =
      Variety.fieldPointMap f x := by
    rw [← hx]
    apply Subtype.ext
    change (z.val ≫ reducedPullbackSnd f.hom (c.inclusion (e i)).hom) ≫ (c.inclusion (e i)).hom =
      (z.val ≫ reducedPullbackFst f.hom (c.inclusion (e i)).hom) ≫ f.hom
    rw [Category.assoc, Category.assoc, reducedPullback_condition]
  have hs : S' (E ⟨i, z⟩) = nativePointEquiv P x := by
    rw [hSD, Equiv.symm_apply_apply, h]
  change T' ((S'.inverse hBij) (nativePointEquiv P x)) = _
  rw [← hs, S'.inverse_apply hBij, hE, hT']
  change nativeModelTag model i (T i (nativePointEquiv (R i) z)) = _
  rw [hT, nativeModelTag_point, hbase]

end ModelMaps

end MotivicMilnor.Section3.AffineChartMaps
