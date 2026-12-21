import MilnorSection3.Poincare.SmoothProjectiveGeometry
import MilnorSection3.Poincare.SmoothProjectiveIntegral
import MilnorSection3.Poincare.SmoothProjectiveResidue

/-!
# Lemma 3.26 · From affine chart codes to a definable lift

A chart presentation relates the ambient definable coordinates to scheme
points. Properness provides the valuation-ring point behind each generic
point. The open-immersion and étale lifting equivalences then compute the
fibers of the definable reduction map.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

open Classical AlgebraicGeometry
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.SmoothProjectiveCharts

open SmoothProjectiveGeometry

local notation "A" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "κ" => ambientResidueField A
local notation "O" => ambientValuationRing A

/-- An open chart with its translated étale map over the real field. -/
structure Chart (X : Variety.Object ℝ) (n : ℕ) where
  W : Variety.Object ℝ
  inclusion : Variety.Morphism W X
  openImmersion : IsOpenImmersion inclusion.hom
  coordinate : Variety.Morphism W (Variety.RealPointComparison.affineSpace ℝ n)
  etale : Etale coordinate.hom

/-- Affine chart data for the single-degree construction in **Lemma 3.26**.
The residue partition chooses one of a finite family of translated étale maps.
The definable representatives specify coordinates for the field and residue
points and give the graphs of reduction and chart evaluation in those
coordinates. The fiber bijection is deduced from étale lifting. -/
structure Presentation (X : SmoothProjectiveRealVariety) where
  n : ℕ
  m : ℕ
  valuedField : GammaGroundFiniteVFObject (P).hc (P).B_Γ
  residue : SmoothProjectiveResidue.Data m n
  genericPoints : valuedField.domain ≃ PointOver X.X (EtaleChart.ambientRealFieldHom A)
  residuePoints : residue.domain ≃ ResidueFieldPoint A X.X
  chartCount : ℕ
  charts : Fin chartCount → Chart X.X n
  index : residue.domain → Fin chartCount
  inChart : ∀ u, ResidueFieldPoint A (charts (index u)).W
  residue_agrees : ∀ u,
    residuePointMap A (charts (index u)).inclusion (inChart u) = residuePoints u
  label_agrees : ∀ u,
    residueChartCoordinates A (charts (index u)).coordinate (inChart u) = residue.value u
  reduction : GammaGroundMap valuedField.domain residue.object.obj.domain
  chartMap : GammaGroundMap valuedField.domain
    (GammaGroundDefSet.univ (P).hc (P).B_Γ (rawVFSpace n))
  reduction_agrees : ∀ x,
    reductionMap A X.X ((ambientPointEquiv X A).symm (genericPoints x)) =
      residuePoints (residue.equivDomain.symm (reduction x))
  chart_agrees : ∀ u (x : ValuationRingPoint A (charts (index u)).W),
    reductionMap A (charts (index u)).W x = inChart u →
    (chartMap (genericPoints.symm
      (ambientPointEquiv X A (valuationRingPointMap A (charts (index u)).inclusion x)))).val =
      fun j => (valuationChartCoordinates A (charts (index u)).coordinate x j).val

variable {X : SmoothProjectiveRealVariety}

/-- Change from definable coordinates to the scheme points of the open chart
on the indicated reduction fiber. -/
def Presentation.chartFiber (d : Presentation X) (u : d.residue.object.obj.domain) :
    {x : d.valuedField.domain // d.reduction x = u} ≃
      {x : ValuationRingPoint A (d.charts (d.index (d.residue.equivDomain.symm u))).W //
        reductionMap A _ x = d.inChart (d.residue.equivDomain.symm u)} := by
  let r := d.residue.equivDomain.symm u
  let e := d.genericPoints.trans (ambientPointEquiv X A).symm
  refine (Equiv.subtypeEquiv e (fun x => ?_)).trans
    (reductionFiberEquivOfOpenImmersion A (d.charts (d.index r)).inclusion
      (d.charts (d.index r)).openImmersion (d.inChart r)).symm
  rw [d.residue_agrees, show reductionMap A X.X (e x) = _ from d.reduction_agrees x]
  exact (d.residue.equivDomain.symm.injective.eq_iff).symm.trans
    (d.residuePoints.injective.eq_iff).symm

/-- The representative of a nonzero residue has that residue as its leading term. -/
theorem residueRV_reduction (a : O) (h : IsLocalRing.residue O a ≠ 0) :
    residueRV (IsLocalRing.residue O a) = rv (A).N a.val := by
  rw [residueRV, CanonicalResidue.toRV_residue, CanonicalResidue.reduction,
    ite_eq_left ((CanonicalResidue.residue_nonzero_iff _ a).mp h)]
  rfl

/-- The polydisc bijection of **Lemma 3.26** for the affine chart presentation.
The forward direction is the definable translated chart map on the corresponding
reduction fiber. -/
def Presentation.fiberEquiv (d : Presentation X) (h : EtaleValuationRingLifting A)
    (u : d.residue.object.obj.domain) :
    {x : d.valuedField.domain // d.reduction x = u} ≃
      {v : Fin d.n → DiamondIntegral.Section2.VF (A).N //
        (d.residue.object.obj.volume u).val = DiamondIntegral.Section2.tupleRV (A).N v} := by
  let r := d.residue.equivDomain.symm u
  let c := d.charts (d.index r)
  let a (j : Fin d.n) : O :=
    Classical.choose (IsLocalRing.residue_surjective (R := O) (d.residue.value r j))
  have ha (j : Fin d.n) : IsLocalRing.residue O (a j) = d.residue.value r j :=
    Classical.choose_spec (IsLocalRing.residue_surjective (R := O) (d.residue.value r j))
  have hn (j : Fin d.n) : IsLocalRing.residue O (a j) ≠ 0 := by
    rw [ha]
    exact d.residue.nonzero r j
  have hc : (fun j => IsLocalRing.residue O (a j)) = residueChartCoordinates A c.coordinate
      (d.inChart r) := (funext ha).trans (d.label_agrees r).symm
  refine (d.chartFiber u).trans
    ((etale_reductionFiberEquivRV A h c.coordinate c.etale (d.inChart r) a hc hn).trans
      (Equiv.subtypeEquiv (Equiv.refl _) (fun v => ?_)))
  change (∀ j, rv (A).N (v j) = rv (A).N (a j).val) ↔
    SmoothProjectiveResidue.encode (d.residue.value r) = DiamondIntegral.Section2.tupleRV (A).N v
  have hlabel (j : Fin d.n) :
      residueRV (d.residue.value r j) = rv (A).N (a j).val := by
    rw [← ha]
    exact residueRV_reduction (a j) (hn j)
  constructor
  · intro hv
    funext j
    exact (hlabel j).trans (hv j).symm
  · intro hv j
    exact (congrFun hv j).symm.trans (hlabel j)

/-- On each reduction fiber the polydisc bijection evaluates the chosen chart. -/
theorem Presentation.fiberEquiv_apply (d : Presentation X) (h : EtaleValuationRingLifting A)
    (u : d.residue.object.obj.domain) (x : {x : d.valuedField.domain // d.reduction x = u}) :
    (d.fiberEquiv h u x).val = (d.chartMap x.val).val := by
  let y := d.chartFiber u x
  have hy := d.chart_agrees (d.residue.equivDomain.symm u) y.val y.property
  have he := congrArg Subtype.val ((d.chartFiber u).symm_apply_apply x)
  change d.genericPoints.symm (ambientPointEquiv X A
    (valuationRingPointMap A _ y.val)) = x.val at he
  rw [he] at hy
  simpa only [Presentation.fiberEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.refl_apply, etale_reductionFiberEquivRV_apply] using hy.symm

/-- The geometric chart computation supplies the definable lift used by the
motivic integral in **Lemma 3.26**. -/
def Presentation.chartLift (d : Presentation X) (h : EtaleValuationRingLifting A) :
    SmoothProjectiveIntegral.ChartLift P d.valuedField d.residue.object where
  reduction := d.reduction
  chart := d.chartMap
  commutes x := by
    let y := d.fiberEquiv h (d.reduction x) ⟨x, rfl⟩
    change (d.residue.object.obj.volume (d.reduction x)).val =
      DiamondIntegral.Section2.tupleRV (A).N (d.chartMap x).val
    simpa only [y, d.fiberEquiv_apply] using y.property
  fiber u v hv := by
    let e := d.fiberEquiv h u
    let x := e.symm ⟨v, hv⟩
    have hx : (d.chartMap x.val).val = v :=
      (d.fiberEquiv_apply h u x).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩))
    refine ⟨x.val, ⟨x.property, hx⟩, fun y hy => ?_⟩
    have he : e ⟨y, hy.1⟩ = e x := by
      apply Subtype.ext
      exact (d.fiberEquiv_apply h u ⟨y, hy.1⟩).trans
        (hy.2.trans (hx.symm.trans (d.fiberEquiv_apply h u x).symm))
    exact congrArg Subtype.val (e.injective he)

end MotivicMilnor.Section3.SmoothProjectiveCharts
