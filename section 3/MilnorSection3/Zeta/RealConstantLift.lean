import MilnorSection3.RealGround
import MilnorSection2.Diamond

/-!
# Section 3 · Constant forms in the diamond integral

Remark 3.14 uses a bounded RV representative with the same constant form as the VF object.
The measured lifting data of Forey–Yin, Lemma 6.21, preserve the form on every point. We retain
that property when passing from the lifted RV object to its bounded chart and then to its class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language Classical
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondLift DiamondIntegral.Section6.DiamondSurjectivity
open DiamondIntegral.Section7 DiamondIntegral.Section7.ChartOfMeasured
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealConstantLift

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The measured lifting data can be taken for the entire object with its given form. -/
private theorem exists_liftData (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k) :
    letI := P.valued
    ∃ ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (P.S : Set M)),
      (∀ p, (ω p).val = (A.form p).val) ∧
        Nonempty (MeasuredRVLiftData (G := P.G) A.carrier ω) := by
  let _ := P.valued
  cases k with
  | zero =>
    obtain ⟨_, _, _, hL⟩ := lemma_6_21_zero_arity (G := P.G) (k := 1) P.h00 A.carrier A.proper
      (fun _ => A.carrier) (fun _ => le_rfl) (fun _ => A.proper) A.form
    obtain ⟨L, _, _⟩ := hL 0 A.finiteRV
    exact ⟨_, fun _ => rfl, ⟨L⟩⟩
  | succ n =>
    let ω := gammaFormExtension A.form
    have hGraph := gammaFormExtension_graph_definable A.form
    let C : Fin 1 → DefSet (rawMixedSpace (M := M) (n + 1) A.labels) (P.S : Set M) :=
      fun _ => A.carrier
    have hLevels : ∀ i γ, ProperInvariantGeometry {p | p ∈ (C i).carrier ∧ ω p = γ} := by
      intro i γ
      have he : {p | p ∈ (C i).carrier ∧ ω p = γ} = A.levelSet γ := by
        ext p
        exact ⟨fun ⟨hp, hγ⟩ => ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).symm.trans hγ⟩,
          fun ⟨hp, hγ⟩ => ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).trans hγ⟩⟩
      exact he.symm ▸ A.levelSet_geometry γ
    obtain ⟨_, hT⟩ := lemma_6_21_vfGenerated (G := P.G) P.h00 P.hc
      (GammaQE.gamma_piecewise_rational_affine (M := M)) P.hκ P.hs P.hv P.S P.B₀ P.hsmall
      P.hΓ P.hntB A.carrier C (fun _ => le_rfl) (fun _ => A.proper) (fun p hp => ⟨0, hp⟩)
      ω hGraph hLevels
    obtain ⟨L, _, _⟩ := hT 0 A.finiteRV
    exact ⟨_, fun p => gammaFormExtension_at A.form p, ⟨L⟩⟩

/-- The lifted label form agrees with the source form at every preimage of that label. -/
private theorem lift_form_constant (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k)
    (l : Values.Gamma (M := M)) (hA : ∀ p, gammaMapValue A.form p = l) :
    letI := P.valued
    ∀ (ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (P.S : Set M))),
      (∀ p, (ω p).val = (A.form p).val) →
      ∀ (L : MeasuredRVLiftData (G := P.G) A.carrier ω) u,
        gammaMapValue (liftDataObject L).form u = l := by
  let _ := P.valued
  intro ω hω L u
  obtain ⟨x, hx⟩ := tupleRV_surjective (L.object.value u)
  let q : rvLift L.object := ⟨(x, u.val), ⟨u, rfl, hx.symm⟩⟩
  obtain ⟨p, hp⟩ := (L.special.bijective P.h00).surjective q
  have hlab : L.labelMap p = u := by
    apply Subtype.ext
    rw [L.label_eq p, hp]
  change gammaMapValue L.rvForm u = l
  rw [← hlab]
  unfold gammaMapValue
  rw [L.form_preserves p, hω p]
  exact hA p

/-- A bounded chart lifting a constant-form diamond object can carry the same constant form. -/
theorem exists_chart_lift_constant (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k)
    (l : Values.Gamma (M := M)) (hA : ∀ p, gammaMapValue A.form p = l) :
    ∃ a : RVBoundedCharts.BoundedChart P.BT k,
      (∀ u ∈ a.toChart.domain, a.toChart.volume u = l) ∧
      muBoundedLiftRing P (RVBoundedRing.objectClass a) = diamondKVFClass P A := by
  let _ := P.valued
  obtain ⟨ω, hω, ⟨L⟩⟩ := exists_liftData P A
  let U := liftDataObject L
  have hU := liftDataObject_doublyBounded L
  let a : RVBoundedCharts.BoundedChart P.BT k := objOf P.hc P.S U hU
  refine ⟨a, ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := hu
    have hv := rawVol_of U ⟨t, ht⟩
    exact hv.trans (lift_form_constant P A l hA ω hω L ⟨t, ht⟩)
  have hlin := GammaQE.gamma_piecewise_rational_affine (M := M)
  have hiso := isomorphic_of_liftData P.h00 P.hc hlin P.hκ P.hs P.hv P.hsmall P.hΓ A hω L
    (measuredRVLift_properInvariant P.h00 P.hc P.hκ P.hs P.hv U hU)
  let U' := LiftClasses.dbObj P.hc P.h00 P.hκ P.hs P.S P.hsmall P.hΓ a
  let e : MeasuredRVIso U U'.1 :=
    (measuredIso_chartOf P.hc U).symm.comp
      (MeasuredRVBridge.measuredIso P.hc (StrictCharts.strictIso P.h00 (chartOf P.hc U)))
  obtain ⟨F, -⟩ := DiamondLiftHomomorphism.lemma_6_33_diamond (G := P.G) P.h00 P.hc hlin
    P.hκ P.hs P.hv P.S P.B₀ P.hsmall P.hΓ P.hntB e hU U'.2 _ _
  have hEquiv := DiamondGroupoid.isomorphic_equivalence (G := P.G) (S := (P.S : Set M)) (n := k)
    P.h00 P.hc P.hκ.le P.hs P.hsmall P.hv
  have hChart : Isomorphic P.G A (Theorem726.liftOf P.G P.h00 P.hc P.hκ P.hs P.hv P.S P.hsmall P.hΓ a) :=
    hEquiv.trans hiso ⟨F⟩
  rw [muBoundedLiftRing, Radius.liftRingHom_objectClass]
  exact (DiamondRing.ringClass_iso P.G P.hc (Radius.diamondUnit P) hChart).symm

end MotivicMilnor.Section3.RealConstantLift

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround

/-- Remark 3.14.

The witness is a bounded chart of the same degree. Its volume equals the multiplicative value
`l` on its entire domain, and its class maps to `∫^◇ [A]` under the quotient map. -/
theorem remark_3_14_constant_lift {k : ℕ} (A : DiamondVFObject P k)
    (l : Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N))
    (hA : ∀ p, gammaMapValue A.form p = l) :
    ∃ a : RVBoundedCharts.BoundedChart (P).BT k,
      (∀ u ∈ a.toChart.domain, a.toChart.volume u = l) ∧
      theorem_2_6_diamondIntegral P (diamondKVFClass P A) =
        Ideal.Quotient.mk (relativeAnnularIdeal P) (RVBoundedRing.objectClass a) := by
  obtain ⟨a, ha, he⟩ := RealConstantLift.exists_chart_lift_constant P A l hA
  exact ⟨a, ha, he ▸ theorem_2_6_diamondIntegral_lift P (RVBoundedRing.objectClass a)⟩

end MotivicMilnor.Section3
