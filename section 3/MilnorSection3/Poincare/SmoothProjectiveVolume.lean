import MilnorSection3.Poincare.Corollary327
import FubiniTheorems.Fubini.NativeVFFiniteAtlasMaps

/-!
# Lemma 3.26 · Volume over a partition of the residue variety

The tubes over a finite immersed partition may have different chart dimensions.
The lift computes the volume on each tube, and the scissor identity adds the
classes of the residue pieces.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Algebra.GrothendieckAddGroup
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "G" => closedRealLaurentKummerGround
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "Tr" => closedRealPuiseuxHenselianSubstructure

/-- The finite decomposition of the valued-field points used in **Lemma 3.26**.
Each part is the tube over an immersed residue stratum and has its own lift degree.
The strata need only be locally closed. Properness in the chart construction is
used on the original variety to identify its generic and valuation-ring points. -/
structure SmoothProjectiveVolumePresentation (X : SmoothProjectiveRealVariety) where
  model : AffineChartPoints.PolynomialModel X.X
  strata : Variety.ImmersedPresentation X.X Set.univ
  degree : strata.index → ℕ
  tube : strata.index → GammaGroundFiniteVFObject (P).hc (P).B_Γ
  residue : ∀ i, GammaGroundRESObject (G).hc (G).B_Γ (degree i)
  lift : ∀ i, SmoothProjectiveIntegral.ChartLift P (tube i) (residue i)
  residue_class : ∀ i, Theta (retractionBOnQuotient P
      (Ideal.Quotient.mk (ispIdeal P) (of (gammaGroundRVSemiringClass (residue i).obj)))) =
    DihedralVariety.clsK (DihedralVariety.trivialAction (complexify (strata.piece i)))
  tagged :
    letI := strata.finite
    GammaGroundBijection
      (PuiseuxVarietyTrace.formulaObject
        (ConstantPuiseuxPoints.constantObject model.pointFormula).formula).domain
      (nativeVFFiniteSum (Fintype.card strata.index)
        (fun i => tube ((Fintype.equivFin strata.index).symm i))).domain

namespace SmoothProjectiveVolume

/-- Definable embeddings of the tubes give the tagged comparison for a finite
partition of the common valued-field point object. -/
def taggedOfTubeMaps {count : ℕ} {D : GammaGroundFiniteVFObject (P).hc (P).B_Γ}
    {tube : Fin count → GammaGroundFiniteVFObject (P).hc (P).B_Γ}
    (embed : ∀ i, GammaGroundMap (tube i).domain D.domain)
    (hpartition : Function.Bijective (fun x : Σ i, (tube i).domain => embed x.1 x.2)) :
    GammaGroundBijection D.domain (nativeVFFiniteSum count tube).domain := by
  let F := Classical.choose (nativeVFFiniteSum_map tube D.domain embed)
  have hF := Classical.choose_spec (nativeVFFiniteSum_map tube D.domain embed)
  let E := nativeVFFiniteSumEquiv count tube
  have hcomp : (fun x : Σ i, (tube i).domain => F (E x)) =
      fun x : Σ i, (tube i).domain => embed x.1 x.2 := by
    funext x
    rcases x with ⟨i, x⟩
    rw [← nativeVFFiniteSumInclusion_value, hF]
  have h : Function.Bijective F := by
    have hc : Function.Bijective (F ∘ E) := by
      change Function.Bijective (fun x : Σ i, (tube i).domain => F (E x))
      rwa [hcomp]
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨x, rfl⟩ := E.surjective a
      obtain ⟨y, rfl⟩ := E.surjective b
      exact congrArg E (hc.injective hab)
    · intro y
      obtain ⟨x, hx⟩ := hc.surjective y
      exact ⟨E x, hx⟩
  exact (show GammaGroundBijection (nativeVFFiniteSum count tube).domain D.domain from ⟨F, h⟩).symm

variable {X : SmoothProjectiveRealVariety} (p : SmoothProjectiveVolumePresentation X)

/-- The valued-field object given by the common affine point formula. -/
abbrev complexObject : GammaGroundFiniteVFObject (P).hc (P).B_Γ :=
  PuiseuxVarietyTrace.formulaObject
    (ConstantPuiseuxPoints.constantObject p.model.pointFormula).formula

/-- The point formula has the sum of the classes of the tubes. -/
theorem tube_class :
    letI := p.strata.finite
    nativeVFClass (complexObject p) = ∑ i, nativeVFClass (p.tube i) := by
  let := p.strata.finite
  rw [nativeVFClass_bijection (complexObject p) _ p.tagged, Lemma326.nativeVFClass_finite_sum]
  exact (Fintype.equivFin p.strata.index).symm.sum_comp (fun i => nativeVFClass (p.tube i))

end SmoothProjectiveVolume

/-- **Lemma 3.26** from an immersed residue partition. The bounded volume of
the complex Puiseux points has the real structure of the complexification and
trivial rotation. Taking its real trace gives the real-point class. Lean uses
a common point formula and adds the lifts of the individual residue strata. -/
theorem lemma_3_26_of_volumePresentation (X : SmoothProjectiveRealVariety)
    (p : SmoothProjectiveVolumePresentation X) :
    VolDelta (nativeVFClass (SmoothProjectiveVolume.complexObject p)) =
        DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X.X)) ∧
      VolPuR (vfTraceRingHom Tr (nativeVFClass (SmoothProjectiveVolume.complexObject p))) =
        RealVariety.cls X.X := by
  have hcomplex : VolDelta (nativeVFClass (SmoothProjectiveVolume.complexObject p)) =
      DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X.X)) := by
    let := p.strata.finite
    rw [SmoothProjectiveVolume.tube_class p, map_sum, ← trivialRotation_cls,
      ← p.strata.value_eq_cls]
    change (∑ i, VolDelta (nativeVFClass (p.tube i))) =
      trivialRotation (∑ i, Variety.cls (p.strata.piece i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trivialRotation_cls]
    change Theta (retractionBOnQuotient P
      (theorem_2_4_vfIntegral P (nativeVFClass (p.tube i)))) = _
    rw [(p.lift i).integral]
    exact p.residue_class i
  refine ⟨hcomplex, ?_⟩
  change (VolPuR.comp (vfTraceRingHom Tr))
    (nativeVFClass (SmoothProjectiveVolume.complexObject p)) = _
  rw [volume_trace_square, VolReal_eq_Xi_comp_VolDelta, RingHom.comp_apply, hcomplex,
    ← trivialRotation_cls, Xi, RingHom.comp_apply]
  have h := DFunLike.congr_fun Phi_trivialRotation (Variety.cls X.X)
  change Phi (trivialRotation (Variety.cls X.X)) = Variety.cls X.X at h
  rw [h]
  rfl

/-- The real volume in **Lemma 3.26** on the Laurent-defined point object.
This is the form used on the smooth projective generators in **Corollary 3.27**. -/
theorem lemma_3_26_real_points_of_volumePresentation (X : SmoothProjectiveRealVariety)
    (p : SmoothProjectiveVolumePresentation X) :
    VolPuR (PuiseuxVariety.vfTraceHom
      (PuiseuxVariety.cls (ConstantPuiseuxPoints.constantObject p.model.pointFormula))) =
      RealVariety.cls X.X := by
  have hr := (lemma_3_26_of_volumePresentation X p).2
  rw [SmoothProjectiveVolume.complexObject, nativeVFClass, vfTraceRingHom_of,
    vfTraceHom_class] at hr
  rw [PuiseuxVariety.vfTraceHom_cls]
  exact hr

namespace SmoothProjectiveVolume

/-- The volume comparison in **Corollary 3.27** follows by additive generation
from the computation over immersed strata of smooth projective varieties.
Any common affine point formula gives the constant Puiseux class on a generator. -/
theorem volume_puiseuxPoints (hQE : RealClosedQuantifierElimination)
    (hgen : SmoothProjectiveRealPointGeneration)
    (hcharts : ∀ X, Nonempty (SmoothProjectiveVolumePresentation X)) :
    (VolPuR.comp PuiseuxVariety.vfTraceHom).comp (Corollary327.puiseuxPoints hQE) =
      RingHom.id KRVar := by
  let F : KRVar →+* KRVar :=
    (VolPuR.comp PuiseuxVariety.vfTraceHom).comp (Corollary327.puiseuxPoints hQE)
  change F = RingHom.id KRVar
  apply RingHom.ext
  intro z
  change F z = z
  have hz : z ∈ AddSubgroup.closure Corollary327.smoothProjectiveClasses := by
    change AddSubgroup.closure Corollary327.smoothProjectiveClasses = ⊤ at hgen
    rw [hgen]
    exact AddSubgroup.mem_top z
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨X, rfl⟩ := hz
    obtain ⟨p⟩ := hcharts X
    change VolPuR (PuiseuxVariety.vfTraceHom
      (Corollary327.puiseuxPoints hQE (RealVariety.cls X.X))) = _
    rw [Corollary327.puiseuxPoints, RingHom.comp_apply, p.model.real_points_class]
    change VolPuR (PuiseuxVariety.vfTraceHom (ConstantPuiseuxPoints.constantHom hQE
      (RealConstructible.cls (ConstantPuiseuxPoints.realObject p.model.pointFormula)))) = _
    rw [ConstantPuiseuxPoints.constantHom_formula]
    exact lemma_3_26_real_points_of_volumePresentation X p
  | zero => exact F.map_zero
  | add x y _ _ hx hy => exact (F.map_add x y).trans (congrArg₂ (· + ·) hx hy)
  | neg x _ hx => exact (F.map_neg x).trans (congrArg Neg.neg hx)

end SmoothProjectiveVolume

end MotivicMilnor.Section3
