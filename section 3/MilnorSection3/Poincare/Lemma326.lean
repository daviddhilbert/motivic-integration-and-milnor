import MilnorSection3.Poincare.PuiseuxVarietyTrace
import MilnorSection3.Poincare.ConstantPuiseuxPoints
import MilnorSection3.Poincare.AffineChartPoints
import MilnorSection3.Poincare.SmoothProjectiveCharts
import MilnorSection3.Poincare.SmoothProjectiveHenselian
import FubiniTheorems.Fubini.NativeVFFiniteAtlas

/-!
# Lemma 3.26 · Motivic volume of constant smooth projective varieties

The residue class is computed at weight zero, so the complexification retains
its real structure and has trivial rotation. A finite affine presentation
identifies the constructible class with the geometric variety class.
The value group is written multiplicatively, and the target uses varieties
with affine neighbourhoods of orbits.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

open Classical CategoryTheory AlgebraicGeometry
open Algebra.GrothendieckAddGroup
open DiamondIntegral.Section5.PuiseuxOriginal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

open RealConstructible (AlgFormula)
open PuiseuxVarietyTrace (formulaObject)
open ConstantPuiseuxPoints (constantObject)
open SmoothProjectiveGeometry (PointOver)

local notation "G" => closedRealLaurentKummerGround
local notation "A" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "Tr" => closedRealPuiseuxHenselianSubstructure

namespace Lemma326

/-- The translation step of Lemma 3.26. For each chosen chart, separate the
zero and nonzero loci of each coordinate. These finitely many further pieces
use translations by zero or one and keep the resulting map finite-to-one. -/
theorem finite_to_one_translated_charts {K : Type*} [Field K] {Y I : Type*} [Finite I]
    {n : ℕ} (index : Y → I) (chart : I → Y → Fin n → K)
    (finite : ∀ i y, {x | index x = i ∧ chart i x = y}.Finite) :
    ∃ shift : Y → Fin n → Bool,
      (∀ x j, chart (index x) x j + (if shift x j then 1 else 0) ≠ 0) ∧
      ∀ y, {x | (fun j => chart (index x) x j + (if shift x j then 1 else 0)) = y}.Finite := by
  let shift (x : Y) (j : Fin n) : Bool := decide (chart (index x) x j = 0)
  refine ⟨shift, fun x j => ?_, fun y => ?_⟩
  · by_cases h : chart (index x) x j = 0 <;> simp [shift, h]
  · let correction (s : Fin n → Bool) : Fin n → K := fun j => if s j then 1 else 0
    refine (Set.finite_iUnion (fun a : I × (Fin n → Bool) =>
      finite a.1 (y - correction a.2))).subset ?_
    intro x hx
    exact Set.mem_iUnion.mpr ⟨(index x, shift x), rfl, eq_sub_of_add_eq hx⟩

/-- A presentation of the residue locus by the same pieces that partition the
complexification, with its trivial rotation and its induced real structure. -/
structure ResiduePresentation (X : Variety.Object ℝ) {n : ℕ}
    (U : GammaGroundRESObject (G).hc (G).B_Γ n) where
  supported : U.obj.domain.carrier ⊆ valueLineProductSet G 1 (fun _ => 0)
  variety : DihedralVariety.ImmersedPresentation
    (DihedralVariety.trivialAction (complexify X)) Set.univ
  coordinates : DihedralVariety.ImmersedPresentation
    (DihedralVariety.diagonalObject (fun _ : Fin U.obj.arity => ((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ)))
    (complexSpectrumExtension (kummerCoordComplexImage 1 (fun _ => 0) U.obj.domain.carrier)
      (kummerCoordComplexImage_definable 1 (fun _ => 0) U.obj.domain))
  indexEquiv : variety.index ≃ coordinates.index
  pieceIso : ∀ i, DihedralVariety.Iso (variety.piece i) (coordinates.piece (indexEquiv i))

/-- Both presentations give the same sum in the raw ring. -/
theorem ResiduePresentation.value_eq {X : Variety.Object ℝ} {n : ℕ}
    {U : GammaGroundRESObject (G).hc (G).B_Γ n} (p : ResiduePresentation X U) :
    p.coordinates.value = p.variety.value := by
  let := p.coordinates.finite
  let := p.variety.finite
  change (∑ j, DihedralVariety.cls (p.coordinates.piece j)) =
    ∑ i, DihedralVariety.cls (p.variety.piece i)
  rw [← p.indexEquiv.sum_comp]
  exact Finset.sum_congr rfl fun i _ => (DihedralVariety.cls_iso (p.pieceIso i)).symm

/-- The class of the definable tagged union of a finite list of objects. -/
theorem nativeVFClass_finite_sum (N : ℕ)
    (V : Fin N → GammaGroundFiniteVFObject (P).hc (P).B_Γ) :
    nativeVFClass (nativeVFFiniteSum N V) = ∑ i, nativeVFClass (V i) := by
  induction N with
  | zero => simp [nativeVFFiniteSum, nativeVFClass]
  | succ N ih =>
    rw [nativeVFFiniteSum, Fin.sum_univ_succ, ← ih]
    simp only [nativeVFClass, ← gammaGroundFiniteVFKPlusToSemiring_class,
      gammaGroundFiniteVFClass_coprod, map_add]

end Lemma326

/-- **Lemma 3.26**, residue realization. Applying the bounded retraction and
`Θ` to the class of the residue object gives the complexification with trivial
rotation. The retraction first identifies the degree-forgetting and value-fibre
reductions. The finite immersed presentations compare the zero-weight coordinates
with the complexification and its real structure. -/
theorem lemma_3_26_theta (X : Variety.Object ℝ) {n : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ n) (p : Lemma326.ResiduePresentation X U) :
    Theta (retractionBOnQuotient P
        (Ideal.Quotient.mk (ispIdeal P) (of (gammaGroundRVSemiringClass U.obj)))) =
      DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X)) := by
  rw [SmoothProjectiveIntegral.retraction_res, Theta_frame U 1 (fun _ => 0) p.supported]
  rw [DihedralVariety.constructibleClass_eq_presentation _ _ _ _ p.coordinates,
    p.value_eq, p.variety.value_eq_cls, qDelta_cls]

/-- The two volume identities of **Lemma 3.26**, once the affine-chart lift has
been identified. The equivariant class is the complexification with trivial
rotation. The real identity uses the trace square and the real-point quotient. -/
theorem lemma_3_26_of_chart_lift (X : Variety.Object ℝ)
    (V : GammaGroundFiniteVFObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ) {n : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ n)
    (p : Lemma326.ResiduePresentation X U)
    (lift : SmoothProjectiveIntegral.ChartLift closedRealLaurentKummerGround.toPaperGround V U) :
    VolDelta (nativeVFClass V) =
        DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X)) ∧
      VolPuR (vfTraceRingHom closedRealPuiseuxHenselianSubstructure (nativeVFClass V)) =
        RealVariety.cls X := by
  have hcomplex : VolDelta (nativeVFClass V) =
      DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X)) := by
    change Theta (retractionBOnQuotient closedRealLaurentKummerGround.toPaperGround
      (theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround (nativeVFClass V))) = _
    rw [lift.integral]
    exact lemma_3_26_theta X U p
  refine ⟨hcomplex, ?_⟩
  change (VolPuR.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure))
    (nativeVFClass V) = _
  rw [volume_trace_square, VolReal_eq_Xi_comp_VolDelta, RingHom.comp_apply, hcomplex,
    ← trivialRotation_cls, Xi, RingHom.comp_apply]
  have h := DFunLike.congr_fun Phi_trivialRotation (Variety.cls X)
  change Phi (trivialRotation (Variety.cls X)) = Variety.cls X at h
  rw [h]
  rfl

/-- Affine-coordinate comparison data for **Lemma 3.26**. The common polynomial
formula is interpreted in the ambient field, the complex Puiseux field, and
the real Puiseux field. Each open and closed smooth projective piece has its
own chart dimension. The tagged comparison identifies the common formula with
the union of the valued-field chart presentations. -/
structure SmoothProjectiveChartPresentation (X : SmoothProjectiveRealVariety) where
  model : AffineChartPoints.PolynomialModel X.X
  count : ℕ
  piece : Fin count → SmoothProjectiveRealVariety
  inclusion : ∀ i, Variety.Morphism (piece i).X X.X
  openImmersion : ∀ i, IsOpenImmersion (inclusion i).hom
  closedImmersion : ∀ i, IsClosedImmersion (inclusion i).hom
  partition : ∀ x : X.X.scheme, ∃! i, x ∈ Set.range (inclusion i).hom
  charts : ∀ i, SmoothProjectiveCharts.Presentation (piece i)
  residuePresentation : ∀ i, Lemma326.ResiduePresentation (piece i).X (charts i).residue.object
  tagged : GammaGroundBijection (formulaObject (constantObject model.pointFormula).formula).domain
    (nativeVFFiniteSum count (fun i => (charts i).valuedField)).domain

/-- The simultaneous affine-coordinate comparison used in the proof of
**Lemma 3.26** (cf. Hrushovski–Kazhdan, Lemma 13.3(2)). This named hypothesis
supplies the finite coordinate presentations and their compatibility with
scheme points, reduction, and the zero-weight realization. It also supplies
the open and closed partition by chart dimension when needed. The chart
bijection, integral, and volume identities are proved separately. -/
def SmoothProjectiveChartPresentations : Prop :=
  ∀ X : SmoothProjectiveRealVariety, Nonempty (SmoothProjectiveChartPresentation X)

namespace Lemma326

/-- The class of the smooth projective variety as the sum of the classes of
the open and closed pieces in the finite chart presentation. -/
theorem SmoothProjectiveChartPresentation.scheme_class {X : SmoothProjectiveRealVariety}
    (p : SmoothProjectiveChartPresentation X) :
    (∑ i, Variety.cls (p.piece i).X) = Variety.cls X.X :=
  (show Variety.ImmersedPresentation X.X Set.univ from {
    index := Fin p.count
    finite := inferInstance
    piece := fun i => (p.piece i).X
    inclusion := p.inclusion
    immersion := fun i => by
      let := p.openImmersion i
      infer_instance
    contained := fun _ => Set.subset_univ _
    partition := fun x => iff_of_true (Set.mem_univ _) (p.partition x)
  }).value_eq_cls

end Lemma326

namespace SmoothProjectiveChartPresentation

variable {X : SmoothProjectiveRealVariety}

/-- The Boolean polynomial formula in the common affine coordinate system. -/
abbrev formula (p : SmoothProjectiveChartPresentation X) : AlgFormula ℝ p.model.arity :=
  p.model.pointFormula

/-- The ambient definable interpretation of the affine formula for
`X(puC)` in **Lemma 3.26**. -/
def complexObject (p : SmoothProjectiveChartPresentation X) :
    GammaGroundFiniteVFObject (P).hc (P).B_Γ :=
  formulaObject (constantObject p.formula).formula

/-- The real Puiseux trace in **Lemma 3.26**, using the same affine formula
as for the complex Puiseux points. -/
def realTrace (p : SmoothProjectiveChartPresentation X) : TraceVFObj Tr :=
  PuiseuxVariety.traceVFObject (constantObject p.formula)

/-- The affine real Puiseux points are identified with the trace of the
ambient definable set. -/
def realTraceEquiv (p : SmoothProjectiveChartPresentation X) :
    (constantObject p.formula).domain ≃ p.realTrace.carrier :=
  PuiseuxVariety.traceVFPoints (constantObject p.formula)

local instance ambientLaurentAlgebra : Algebra RealLaurent (VF (A).N) :=
  (ambientRealLaurentHom A).toAlgebra

local instance ambientRealAlgebra : Algebra ℝ (VF (A).N) :=
  (EtaleChart.ambientRealFieldHom A).toAlgebra

private theorem laurentRealConstant (r : ℝ) : (algebraMap ℝ RealLaurent) r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

local instance ambientScalarTower : @IsScalarTower ℝ RealLaurent (VF (A).N)
    (inferInstance : Algebra ℝ RealLaurent).toSMul
    ambientLaurentAlgebra.toSMul ambientRealAlgebra.toSMul :=
  @IsScalarTower.of_algebraMap_eq ℝ RealLaurent (VF (A).N) _ _ _ _
    ambientLaurentAlgebra ambientRealAlgebra fun r => by
      change EtaleChart.ambientRealFieldHom A r = ambientRealLaurentHom A (algebraMap ℝ RealLaurent r)
      rw [laurentRealConstant]
      rfl

local instance complexRealAlgebra : Algebra ℝ ComplexPuiseux :=
  (puiseuxConstant.comp (algebraMap ℝ ℂ)).toAlgebra

local instance complexScalarTower : @IsScalarTower ℝ RealLaurent ComplexPuiseux
    (inferInstance : Algebra ℝ RealLaurent).toSMul
    PuiseuxVarietyTrace.complexLaurentAlgebra.toSMul complexRealAlgebra.toSMul :=
  @IsScalarTower.of_algebraMap_eq ℝ RealLaurent ComplexPuiseux _ _ _ _
    PuiseuxVarietyTrace.complexLaurentAlgebra complexRealAlgebra fun r => by
    apply (ambientComplexPuiseuxHom A).injective
    change (ambientComplexFieldHom (A).e) (algebraMap ℝ ℂ r) =
      ambientRealLaurentHom A (algebraMap ℝ RealLaurent r)
    rw [laurentRealConstant]
    exact (EtaleChart.ambientRealFieldHom_eq_complex A r).symm

/-- The scheme-theoretic ambient points are represented by the polynomial
formula of the finite affine stratification. -/
def ambientPoints (p : SmoothProjectiveChartPresentation X) :
    p.complexObject.domain ≃ PointOver X.X (EtaleChart.ambientRealFieldHom A) := by
  let e : p.complexObject.domain ≃ {x : Fin p.model.arity → VF (A).N // p.formula.holdsIn x} :=
    { toFun := fun x => ⟨x.val.1, (ConstantPuiseuxPoints.holdsIn_mapFormula p.formula x.val.1).mp
        x.property⟩
      invFun := fun x => ⟨(x.val, Fin.elim0),
        (ConstantPuiseuxPoints.holdsIn_mapFormula p.formula x.val).mpr x.property⟩
      left_inv := fun x => by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext i
        change Fin 0 at i
        exact i.elim0
      right_inv := fun x => Subtype.ext rfl }
  exact e.trans (p.model.pointEquiv _)

/-- The ambient definable points in **Lemma 3.26** identify with points
of the ambient valuation ring via properness. -/
def ambientValuationPoints (p : SmoothProjectiveChartPresentation X) :
    p.complexObject.domain ≃ ValuationRingPoint A X.X :=
  p.ambientPoints.trans (SmoothProjectiveGeometry.ambientPointEquiv X A).symm

/-- The same polynomial presentation gives the scheme-theoretic
complex Puiseux points of the variety. -/
def complexPoints (p : SmoothProjectiveChartPresentation X) :
    {x : Fin p.model.arity → ComplexPuiseux | (constantObject p.formula).formula.holdsIn x} ≃
      PointOver X.X (puiseuxConstant.comp (algebraMap ℝ ℂ)) :=
  (Equiv.subtypeEquiv (Equiv.refl _) (ConstantPuiseuxPoints.holdsIn_mapFormula p.formula)).trans
    (p.model.pointEquiv _)

/-- The embedding of the complex Puiseux field sends the affine point formula
to the same formula defining the ambient object of **Lemma 3.26**. -/
theorem complex_tuple_mem (p : SmoothProjectiveChartPresentation X)
    (x : Fin p.model.arity → ComplexPuiseux) :
    (ambientComplexPuiseuxHom A ∘ x, Fin.elim0) ∈ p.complexObject.domain.carrier ↔
      (constantObject p.formula).formula.holdsIn x :=
  PuiseuxVarietyTrace.holdsIn_map (ambientComplexPuiseuxHom A) rfl _ x

/-- The affine formula in **Lemma 3.26** also presents `X(𝒪)` for the complex
Puiseux valuation ring, by the valuative criterion. -/
def valuationPoints (p : SmoothProjectiveChartPresentation X) :=
  p.complexPoints.trans X.puiseuxPointEquiv.symm

/-- The Laurent-defined object in **Lemma 3.26** presents the real
Puiseux field-valued points of the same variety. -/
def realPoints (p : SmoothProjectiveChartPresentation X) :
    (constantObject p.formula).domain ≃ Variety.FieldPoint X.X RealPuiseux :=
  (Equiv.subtypeEquiv (Equiv.refl _) (ConstantPuiseuxPoints.constantObject_mem_iff p.formula)).trans
    (p.model.pointEquiv _)

/-- The real affine coordinates represent the real-point class used in
**Lemma 3.26** and **Corollary 3.27**. -/
theorem real_points_class (p : SmoothProjectiveChartPresentation X) :
    RealVariety.pointsBCRQuotGen ℝ (RealVariety.cls X.X) =
      RealConstructible.cls (ConstantPuiseuxPoints.realObject p.formula) :=
  p.model.real_points_class

end SmoothProjectiveChartPresentation

/-- The integral computation in **Lemma 3.26** in a single chart dimension.
The labeled residue object is in degree `d.n` and its class is taken in the
quotient by the principal relation. -/
theorem lemma_3_26_integral_in_degree (X : SmoothProjectiveRealVariety)
    (d : SmoothProjectiveCharts.Presentation X) :
    theorem_2_4_vfIntegral P (nativeVFClass d.valuedField) =
      Ideal.Quotient.mk (ispIdeal P) (of (gammaGroundRVSemiringClass d.residue.object.obj)) :=
  (d.chartLift (etaleValuationRingLifting A)).integral

/-- The integral computation in **Lemma 3.26**. For components of a common
dimension the paper writes the class of one object of `RES[n]`. The sum
form keeps the degree of each piece, so it also covers smooth projective
varieties whose components have different dimensions. A single common
étale chart dimension cannot cover such a variety. -/
theorem lemma_3_26_integral (X : SmoothProjectiveRealVariety)
    (p : SmoothProjectiveChartPresentation X) :
    theorem_2_4_vfIntegral P (nativeVFClass p.complexObject) =
      ∑ i, Ideal.Quotient.mk (ispIdeal P)
        (of (gammaGroundRVSemiringClass (p.charts i).residue.object.obj)) := by
  rw [nativeVFClass_bijection p.complexObject _ p.tagged, Lemma326.nativeVFClass_finite_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => lemma_3_26_integral_in_degree _ (p.charts i)

/-- **Lemma 3.26**. Bounded motivic volume of the complex Puiseux points is
the class of the complexification with trivial rotation. Bounded real
volume of the real Puiseux trace is the real-point class. Lean uses
finite affine-coordinate comparison data. Hensel's lemma gives the
chart bijection, and the finite partition allows components of different
dimensions. -/
theorem lemma_3_26 (X : SmoothProjectiveRealVariety)
    (p : SmoothProjectiveChartPresentation X) :
    VolDelta (nativeVFClass p.complexObject) =
        DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X.X)) ∧
      VolPuR (vfTraceRingHom Tr (nativeVFClass p.complexObject)) = RealVariety.cls X.X := by
  have hclass := Lemma326.SmoothProjectiveChartPresentation.scheme_class p
  rw [nativeVFClass_bijection p.complexObject _ p.tagged, Lemma326.nativeVFClass_finite_sum]
  constructor
  · rw [map_sum, ← trivialRotation_cls, ← hclass, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [trivialRotation_cls]
      exact (lemma_3_26_of_chart_lift _ _ _ (p.residuePresentation i) ((p.charts i).chartLift (etaleValuationRingLifting A))).1
  · rw [map_sum, map_sum]
    have hreal : (∑ i, RealVariety.cls (p.piece i).X) = RealVariety.cls X.X := by
      simpa only [RealVariety.cls, map_sum] using congrArg (RealVariety.realPoints ℝ) hclass
    rw [← hreal]
    exact Finset.sum_congr rfl fun i _ =>
      (lemma_3_26_of_chart_lift _ _ _ (p.residuePresentation i) ((p.charts i).chartLift (etaleValuationRingLifting A))).2

/-- The real clause of **Lemma 3.26** expressed on the class of the
Laurent-defined real Puiseux point object, as used in **Corollary 3.27**. -/
theorem lemma_3_26_real_points (X : SmoothProjectiveRealVariety)
    (p : SmoothProjectiveChartPresentation X) :
    VolPuR (PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls (constantObject p.formula))) =
      RealVariety.cls X.X := by
  have hr := (lemma_3_26 X p).2
  rw [nativeVFClass, vfTraceRingHom_of, vfTraceHom_class] at hr
  rw [PuiseuxVariety.vfTraceHom_cls]
  exact hr

end MotivicMilnor.Section3
