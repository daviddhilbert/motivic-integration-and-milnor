import MilnorSection3.Theta.Volumes
import FubiniTheorems.Fubini.NativeVFPullbackValues

/-!
# Section 3 · The integral computation for Lemma 3.26

Reduction and translated étale coordinates send a valued-field point to its coordinate tuple
and its residue label. When the chart restricts to a bijection from each reduction fiber onto
the corresponding RV polydisc, this map identifies the valued-field object with the lift of the
labeled residue object. The integral and bounded retraction then evaluate on the residue class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Algebra.GrothendieckAddGroup
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.SmoothProjectiveIntegral

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The defining maps of the lift in the proof of Lemma 3.26, after coding the global points by
affine charts and the residue points by RV labels. The fiber condition describes the unique inverse
of the chart on each polydisc. -/
structure ChartLift (P : PaperGround M) (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    {n : ℕ} (U : GammaGroundRESObject P.hc P.B_Γ n) where
  reduction : GammaGroundMap A.domain U.obj.domain
  chart : GammaGroundMap A.domain (GammaGroundDefSet.univ P.hc P.B_Γ (rawVFSpace n))
  commutes : ∀ a, (U.obj.volume (reduction a)).val = DiamondIntegral.Section2.tupleRV M (chart a).val
  fiber : ∀ (u : U.obj.domain) (v : Fin n → DiamondIntegral.Section2.VF M),
    (U.obj.volume u).val = DiamondIntegral.Section2.tupleRV M v →
      ∃! a : A.domain, reduction a = u ∧ (chart a).val = v

variable {P : PaperGround M} {A : GammaGroundFiniteVFObject P.hc P.B_Γ}
variable {n : ℕ} {U : GammaGroundRESObject P.hc P.B_Γ n}

/-- The map in Lemma 3.26 that pairs the chart coordinates with the reduction label. -/
def ChartLift.liftMap (C : ChartLift P A U) :
    GammaGroundMap A.domain (gammaGroundObjectLift U.obj) :=
  (C.chart.pair C.reduction).corestrict (fun a => ⟨C.reduction a, rfl, C.commutes a⟩)

/-- The identification with the RV lift in Lemma 3.26. Its definable map pairs chart coordinates
with the reduction label, and the inverse is definable by the bijection property. -/
def ChartLift.bijection (C : ChartLift P A U) :
    GammaGroundBijection A.domain (gammaGroundObjectLift U.obj) where
  map := C.liftMap
  bijective := by
    constructor
    · intro a b hab
      have he := congrArg Subtype.val hab
      have hchart : (C.chart a).val = (C.chart b).val := congrArg Prod.fst he
      have hred : C.reduction a = C.reduction b := Subtype.ext (congrArg Prod.snd he)
      obtain ⟨c, _, huniq⟩ :=
        C.fiber (C.reduction b) (C.chart b).val (C.commutes b)
      exact (huniq a ⟨hred, hchart⟩).trans (huniq b ⟨rfl, rfl⟩).symm
    · intro y
      obtain ⟨u, hu, hvol⟩ := (mem_gammaGroundObjectLift U.obj y.val).mp y.property
      obtain ⟨a, ⟨hred, hchart⟩, _⟩ := C.fiber u y.val.1 hvol
      refine ⟨a, Subtype.ext (Prod.ext hchart ?_)⟩
      exact (congrArg Subtype.val hred).trans hu

/-- The bounded retraction in Lemma 3.26 sends a residue class in the integral's quotient to its
dimension-free RES class. -/
theorem retraction_res (P : PaperGround M) {n : ℕ} (U : GammaGroundRESObject P.hc P.B_Γ n) :
    retractionBOnQuotient P
      (Ideal.Quotient.mk (ispIdeal P) (of (gammaGroundRVSemiringClass U.obj))) =
      reducedRESClass P U := by
  rw [retractionBOnQuotient_mk, Retraction.retractionB_eq_linked]
  change Section4LinkedRemarks.boundedRetraction P.hc P.h00 P.context.uncountable.le P.hs
      P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
      (RVOrdinaryPNormalization.quotient P.B_Γ
        ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3RVClassCuts.ordinaryClass U.obj))) =
    RESDimensionFreeReduction.fromOrdinary P.B_Γ
      ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3RESClassCuts.ordinaryClass U))
  rw [Section3RVRingEquivalences.ordinary_symm_class, Section3RESRingEquivalences.ordinary_symm_class]
  simpa only [RVOrdinaryPNormalization.ofRES, RingHom.comp_apply, RVOrdinaryMaps.ofRES_class,
    Section3RVChartBridge.chartRES] using
    Section4LinkedRemarks.boundedRetraction_res P.hc P.h00 P.context.uncountable.le P.hs
      P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
      (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES U))

/-- The integral computation of Lemma 3.26, in the quotient by the principal relation
`P − 1`. The definable source and residue object are given by their affine-chart codes. -/
theorem ChartLift.integral (C : ChartLift P A U) :
    theorem_2_4_vfIntegral P (nativeVFClass A) =
      Ideal.Quotient.mk (ispIdeal P) (of (gammaGroundRVSemiringClass U.obj)) := by
  rw [nativeVFClass_bijection A (gammaGroundObjectLiftFinite U.obj) C.bijection]
  exact theorem_2_4_vfIntegral_lift_class P U.obj

/-- The bounded value used in Lemma 3.26 when the integral is the class of the residue object. -/
theorem ChartLift.bounded (C : ChartLift P A U) :
    retractionBOnQuotient P (theorem_2_4_vfIntegral P (nativeVFClass A)) =
      reducedRESClass P U := by
  rw [C.integral]
  exact retraction_res P U

end MotivicMilnor.Section3.SmoothProjectiveIntegral
