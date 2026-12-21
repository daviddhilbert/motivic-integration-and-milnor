import MilnorSection2.Setting
import MilnorSection2.ValueHull
import MilnorSection2.Tensor
import MilnorSection2.Integral
import MilnorSection2.Retraction
import MilnorSection2.Bounded
import MilnorSection2.Radius
import «section 4».Section4GammaLinearityDischarged
import «section 4».Section4LinkedRemarks
import «section 4».RelativeAnnularGenerators
import «section 6».GammaConstantMaps
import «section 7».Remark728
import «section 7».BaseExtension
import «section 7».Corollary727Rings
import FubiniTheorems.Prerequisites.Euler.RVOrdinaryTensorNormalization
import FubiniTheorems.Prerequisites.Definability.Dimension

/-!
# Section 2 · Remark 2.8, Proposition 2.9, diagram (2.7), and Remark 2.11

Formalization of Remark 2.8 (equation (2.6)), Proposition 2.9 (with [Forey–Yin, Lemma 4.18]),
the diamond Euler retraction `E^◇` and diagram (2.7) ([Forey–Yin, Remark 4.14]), and Remark 2.11
of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin) in the standing setting
`P : PaperGround M` (`MilnorSection2/Setting.lean`).

## Conventions and encodings

* **Objects of `VF_*` and their dimension (Remark 2.8)**:
  Objects of `VF_*` are `GammaGroundFiniteVFObject P.hc P.B_Γ` (the generating objects of
  `K VF_* = GammaGroundVFGrothendieckRing P.hc P.B_Γ` in `MilnorSection2/Integral.lean`), and
  proper invariance is `IsProperInvariant P A.domain.carrier` (`MilnorSection2/Bounded.lean`).
  The VF-dimension is `DiamondIntegral.Section2.vfDimension A.domain.carrier : WithBot ℕ` (with
  `vfDimension ∅ = ⊥`, representing `-∞`), equipped with the valuation topology from `P.valued`.
  Whereas `DiamondIntegral.Section7.Remark728.remark_7_28` indexes a diamond object by its ambient
  VF-arity, we prove (`properInvariant_vfDimension_eq_arity`) that every nonempty proper invariant
  set `A ⊆ VF^k × RV_∞^m` is fibrewise a union of open polydiscs and therefore has
  `vfDimension A = (k : WithBot ℕ)`, while an empty object has class `[∅] = 0` in `K VF_*` so both
  sides of (2.6) vanish for every `n : ℕ` (`remark_2_8_empty`).
* **Parameter bases `P.BT` and `P.B_Γ`**:
  Following `MilnorSection2/Radius.lean`, `K μRV^db[*]`, `(P_Γ)`, and `J_var` live over
  `P.BT = ⟨P.S, ∅⟩` (`MeasuredBoundedRVRing P = RVBoundedRing.Ring P.BT`, `radiusIdeal P`,
  `relativeAnnularIdeal P`), while `K RV[*]`, `K μRES[*]`, `!K RES[*]`, `!K RES`, and `!K RES[[A]^{-1}]`
  in `Tensor.lean`, `Integral.lean`, and `Retraction.lean` live over `P.B_Γ = ⟨P.S, Γ(S)⟩`. Because
  `P.gamma_eq` ensures every element of `Γ(S)` is already `S`-definable (`P.gamma_names`),
  definability over `P.BT` and `P.B_Γ` coincide (`DiamondEuler.definableOverBase_BT_iff_BGamma`),
  giving canonical graded ring isomorphisms between the `P.BT` and `P.B_Γ` chart rings
  (`DiamondEuler.boundedChartBTToBGammaEquiv`, `DiamondEuler.resChartBTToBGammaEquiv`,
  `DiamondEuler.resReducedBTToBGammaEquiv`). Thus `muRetractionDB P : K μRV^db[*] →+*ᵍ !K RES[*]`
  uses the exact `MeasuredBoundedRVRing P`, `radiusIdeal P`, `relativeAnnularIdeal P`, and
  `forgetBoundedToOrdinaryRV P` of `Radius.lean` together with the exact `retractionB P`,
  `retractionG P`, `ReducedRESRing P`, and `ReducedRESAffineLoc P` of `Retraction.lean`.
* **Multiplicative value group `Γ`**:
  As throughout `MilnorSection2`, the Lean libraries write `Values.Gamma` multiplicatively (`1` is
  additive `0`, `γ * δ` is `γ + δ`, `1 ≤ γ` is `γ ∈ Γ^+`).
* **Auxiliary namespace**:
  All auxiliary definitions and bridge lemmas live in `MotivicMilnor.Section2.DiamondEuler`; only
  the paper's definitions and statements live in `MotivicMilnor.Section2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section6 DiamondIntegral.Section7
open Algebra.GrothendieckAddGroup
open scoped BigOperators

namespace MotivicMilnor.Section2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### Auxiliary bridge lemmas (`MotivicMilnor.Section2.DiamondEuler`) -/

namespace DiamondEuler

open RVMeasuredCharts RVBoundedCharts BaseExtension

/-! #### A. Equivalence of `P.BT` and `P.B_Γ` for Section 4 chart rings -/

/-- Forward base transfer `P.BT = (S, ∅) → P.B_Γ = (S, Γ(S))`. -/
theorem transferBTToBGamma (P : PaperGround M) : Transfer P.BT P.B_Γ :=
  Transfer.ofSubset (B := P.BT) (C := P.B_Γ) Set.Subset.rfl (Set.empty_subset _)

/-- Backward base transfer `P.B_Γ = (S, Γ(S)) → P.BT = (S, ∅)`, using `P.gamma_names`. -/
theorem transferBGammaToBT (P : PaperGround M) : Transfer P.B_Γ P.BT := by
  refine Transfer.ofDcl (fun c hc => ?_) P.gamma_names
  rcases TypedModelMap.sort_cover (M := M) c with hVF | hRV
  · exact ⟨.vf, real_definableAtBase P.BT .vf {c} (definableClosureAt_of_mem hc hVF)⟩
  · exact ⟨.rv, real_definableAtBase P.BT .rv {c} (definableClosureAt_of_mem hc hRV)⟩

/-- Over `PaperGround M`, definability over `P.BT` coincides with definability over `P.B_Γ`. -/
theorem definableOverBase_BT_iff_BGamma (P : PaperGround M) {n : ℕ}
    {s : Fin n → SortTag} {U : Set (Fin n → M)} :
    DefinableOverBase P.BT s U ↔ DefinableOverBase P.B_Γ s U :=
  ⟨transferBTToBGamma P, transferBGammaToBT P⟩

/-- Base transfer on `RESChart` along any `Transfer B C`. -/
def resChartExt {B C : Base (M := M)} (ht : Transfer B C) {k : ℕ} (a : RESChart B k) :
    RESChart C k :=
  ⟨chartExt ht a.toChart, a.finite_values⟩

/-- Ring homomorphism `RVBoundedRing.Ring B →+* RVBoundedRing.Ring C` induced by `Transfer B C`. -/
def boundedRingTransfer {B C : Base (M := M)} (ht : Transfer B C) :
    RVBoundedRing.Ring B →+* RVBoundedRing.Ring C :=
  RVBoundedRing.lift B
    { value := fun _ a => RVBoundedRing.objectClass (objExt ht a)
      unit := RVBoundedRing.objectClass_unit C
      product := fun _ _ a b => RVBoundedRing.objectClass_product (objExt ht a) (objExt ht b)
      iso := fun _ _ _ F => RVBoundedRing.objectClass_iso (isoExt ht F)
      empty := fun _ a h => RVBoundedRing.objectClass_empty (objExt ht a) h
      scissor := fun _ a b c d h =>
        RVBoundedRing.objectClass_scissor (objExt ht a) (objExt ht b) (objExt ht c) (objExt ht d) h }

theorem boundedRingTransfer_class {B C : Base (M := M)} (ht : Transfer B C) {k : ℕ}
    (a : BoundedChart B k) :
    boundedRingTransfer ht (RVBoundedRing.objectClass a) = RVBoundedRing.objectClass (objExt ht a) :=
  RVBoundedRing.lift_objectClass B _ a

theorem boundedRingTransfer_coaction {B C : Base (M := M)} (ht : Transfer B C) :
    (Polynomial.mapRingHom (boundedRingTransfer ht)).comp (RVBoundedGrading.coaction B) =
      (RVBoundedGrading.coaction C).comp (boundedRingTransfer ht) := by
  apply RVBoundedGrading.hom_ext B
  intro n a
  change (RVBoundedGrading.coaction B (RVBoundedRing.objectClass a)).map (boundedRingTransfer ht) =
    RVBoundedGrading.coaction C (boundedRingTransfer ht (RVBoundedRing.objectClass a))
  rw [RVBoundedGrading.coaction_class, Polynomial.map_monomial, boundedRingTransfer_class,
    RVBoundedGrading.coaction_class]

theorem boundedRingTransfer_mem {B C : Base (M := M)} (ht : Transfer B C) {n : ℕ}
    {x : RVBoundedRing.Ring B} (hx : x ∈ RVBoundedGrading.gradedPiece B n) :
    boundedRingTransfer ht x ∈ RVBoundedGrading.gradedPiece C n := by
  change RVBoundedGrading.coaction B x = Polynomial.monomial n x at hx
  change RVBoundedGrading.coaction C (boundedRingTransfer ht x) =
    Polynomial.monomial n (boundedRingTransfer ht x)
  have he := (RingHom.congr_fun (boundedRingTransfer_coaction ht) x).symm
  change RVBoundedGrading.coaction C (boundedRingTransfer ht x) =
    (RVBoundedGrading.coaction B x).map (boundedRingTransfer ht) at he
  rw [he, hx, Polynomial.map_monomial]

/-- Canonical ring isomorphism `RVBoundedRing.Ring P.BT ≃+* RVBoundedRing.Ring P.B_Γ`. -/
def boundedChartBTToBGammaEquiv (P : PaperGround M) :
    RVBoundedRing.Ring P.BT ≃+* RVBoundedRing.Ring P.B_Γ :=
  RingEquiv.ofRingHom
    (boundedRingTransfer (transferBTToBGamma P))
    (boundedRingTransfer (transferBGammaToBT P))
    (by
      apply RVBoundedGrading.hom_ext P.B_Γ
      intro k a
      change boundedRingTransfer (transferBTToBGamma P)
          (boundedRingTransfer (transferBGammaToBT P) (RVBoundedRing.objectClass a)) =
        RVBoundedRing.objectClass a
      rw [boundedRingTransfer_class, boundedRingTransfer_class]
      rfl)
    (by
      apply RVBoundedGrading.hom_ext P.BT
      intro k a
      change boundedRingTransfer (transferBGammaToBT P)
          (boundedRingTransfer (transferBTToBGamma P) (RVBoundedRing.objectClass a)) =
        RVBoundedRing.objectClass a
      rw [boundedRingTransfer_class, boundedRingTransfer_class]
      rfl)

/-- Graded base-change homomorphism `K μRV^db[*](P.BT) →+*ᵍ K μRV^db[*](P.B_Γ)`. -/
def boundedChartBTToBGammaGraded (P : PaperGround M) :
    GradedRingHom (RVBoundedGrading.gradedPiece P.BT) (RVBoundedGrading.gradedPiece P.B_Γ) where
  toRingHom := (boundedChartBTToBGammaEquiv P).toRingHom
  map_mem := fun hx => boundedRingTransfer_mem (transferBTToBGamma P) hx

/-- Commutation of base change `P.BT → P.B_Γ` with forgetting volume forms and boundedness. -/
theorem boundedForget_comp_boundedChartBTToBGamma (P : PaperGround M) :
    (RVOrdinaryMaps.boundedForget P.B_Γ).comp (boundedChartBTToBGammaEquiv P).toRingHom =
      (Radius.ordinaryChartBTToBGamma P).comp (RVOrdinaryMaps.boundedForget P.BT) := by
  apply RVBoundedGrading.hom_ext P.BT
  intro k a
  change RVOrdinaryMaps.boundedForget P.B_Γ
      (boundedRingTransfer (transferBTToBGamma P) (RVBoundedRing.objectClass a)) =
    Radius.ordinaryChartBTToBGamma P (RVOrdinaryMaps.boundedForget P.BT (RVBoundedRing.objectClass a))
  rw [boundedRingTransfer_class, RVOrdinaryMaps.boundedForget_class,
    RVOrdinaryMaps.boundedForget_class]
  change RVOrdinaryRing.objectClass (chartExt (transferBTToBGamma P) a.toChart) =
    RVOrdinaryRing.lift P.BT _ (RVOrdinaryRing.objectClass a.toChart)
  rw [RVOrdinaryRing.lift_objectClass]
  rfl

/-- Ring homomorphism `RESChartRing.Ring B →+* RESChartRing.Ring C` induced by `Transfer B C`. -/
def resChartRingTransfer {B C : Base (M := M)} (ht : Transfer B C) :
    RESChartRing.Ring B →+* RESChartRing.Ring C :=
  RESChartRing.lift B
    { value := fun _ a => RESChartRing.objectClass (resChartExt ht a)
      unit := RESChartRing.objectClass_unit C
      product := fun _ _ a b => RESChartRing.objectClass_product (resChartExt ht a) (resChartExt ht b)
      iso := fun _ _ _ F => RESChartRing.objectClass_iso (isoExt ht F)
      empty := fun _ a h => RESChartRing.objectClass_empty (resChartExt ht a) h
      scissor := fun _ a b c d h =>
        RESChartRing.objectClass_scissor (resChartExt ht a) (resChartExt ht b)
          (resChartExt ht c) (resChartExt ht d) h }

theorem resChartRingTransfer_class {B C : Base (M := M)} (ht : Transfer B C) {k : ℕ}
    (a : RESChart B k) :
    resChartRingTransfer ht (RESChartRing.objectClass a) =
      RESChartRing.objectClass (resChartExt ht a) :=
  RESChartRing.lift_objectClass B _ a

/-- Canonical ring isomorphism `RESChartRing.Ring P.BT ≃+* RESChartRing.Ring P.B_Γ`. -/
def resChartBTToBGammaEquiv (P : PaperGround M) :
    RESChartRing.Ring P.BT ≃+* RESChartRing.Ring P.B_Γ :=
  RingEquiv.ofRingHom
    (resChartRingTransfer (transferBTToBGamma P))
    (resChartRingTransfer (transferBGammaToBT P))
    (by
      apply RESRingCoaction.hom_ext P.B_Γ
      intro k a
      change resChartRingTransfer (transferBTToBGamma P)
          (resChartRingTransfer (transferBGammaToBT P) (RESChartRing.objectClass a)) =
        RESChartRing.objectClass a
      rw [resChartRingTransfer_class, resChartRingTransfer_class]
      rfl)
    (by
      apply RESRingCoaction.hom_ext P.BT
      intro k a
      change resChartRingTransfer (transferBGammaToBT P)
          (resChartRingTransfer (transferBTToBGamma P) (RESChartRing.objectClass a)) =
        RESChartRing.objectClass a
      rw [resChartRingTransfer_class, resChartRingTransfer_class]
      rfl)

theorem boundedChartBTToBGamma_ofRES (P : PaperGround M) :
    (boundedChartBTToBGammaEquiv P).toRingHom.comp (RVBoundedMaps.ofRES P.BT) =
      (RVBoundedMaps.ofRES P.B_Γ).comp (resChartBTToBGammaEquiv P).toRingHom := by
  apply RESRingCoaction.hom_ext P.BT
  intro k a
  change boundedRingTransfer (transferBTToBGamma P)
      (RVBoundedMaps.ofRES P.BT (RESChartRing.objectClass a)) =
    RVBoundedMaps.ofRES P.B_Γ
      (resChartRingTransfer (transferBTToBGamma P) (RESChartRing.objectClass a))
  rw [RVBoundedMaps.ofRES_class, boundedRingTransfer_class, resChartRingTransfer_class,
    RVBoundedMaps.ofRES_class]
  rfl

/-- Ring homomorphism `RESOrdinaryRing.Ring B →+* RESOrdinaryRing.Ring C` induced by `Transfer B C`. -/
def resOrdinaryRingTransfer {B C : Base (M := M)} (ht : Transfer B C) :
    RESOrdinaryRing.Ring B →+* RESOrdinaryRing.Ring C :=
  RESOrdinaryRing.lift B
    { value := fun _ a => RESOrdinaryRing.objectClass (resChartExt ht a)
      unit := RESOrdinaryRing.objectClass_unit C
      product := fun _ _ a b => RESOrdinaryRing.objectClass_product (resChartExt ht a) (resChartExt ht b)
      iso := fun _ a b F => RESOrdinaryRing.objectClass_iso
        (a := resChartExt ht a) (b := resChartExt ht b)
        ⟨F.equiv, ht F.graph_definable⟩
      empty := fun _ a h => RESOrdinaryRing.objectClass_empty (resChartExt ht a) h
      scissor := fun _ a b c d h =>
        RESOrdinaryRing.objectClass_scissor (resChartExt ht a) (resChartExt ht b)
          (resChartExt ht c) (resChartExt ht d) h }

theorem resOrdinaryRingTransfer_class {B C : Base (M := M)} (ht : Transfer B C) {k : ℕ}
    (a : RESChart B k) :
    resOrdinaryRingTransfer ht (RESOrdinaryRing.objectClass a) =
      RESOrdinaryRing.objectClass (resChartExt ht a) :=
  RESOrdinaryRing.lift_objectClass B _ a

/-- Ring homomorphism `!K RES[*](P.BT) →+* !K RES[*](P.B_Γ)` induced by `Transfer P.BT P.B_Γ`. -/
def resReducedBTToBGamma (P : PaperGround M) :
    RESOrdinaryReduction.ReducedRing P.BT →+* RESOrdinaryReduction.ReducedRing P.B_Γ :=
  Ideal.Quotient.lift (RESOrdinaryReduction.fibreIdeal P.BT)
    ((RESOrdinaryReduction.quotient P.B_Γ).comp (resOrdinaryRingTransfer (transferBTToBGamma P)))
    (by
      have hle : RESOrdinaryReduction.fibreIdeal P.BT ≤
          RingHom.ker ((RESOrdinaryReduction.quotient P.B_Γ).comp
            (resOrdinaryRingTransfer (transferBTToBGamma P))) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨α, hα, rfl⟩
        change RESOrdinaryReduction.quotient P.B_Γ
            (resOrdinaryRingTransfer (transferBTToBGamma P)
              (RESOrdinaryRing.objectClass
                  (RESFibreObjects.fibre P.BT α 1 hα (GammaGroupNames.one_definable_base P.BT)) -
                RESOrdinaryRing.objectClass (RESFibreObjects.torus P.BT))) = 0
        rw [map_sub, resOrdinaryRingTransfer_class, resOrdinaryRingTransfer_class, map_sub]
        have hα' : GammaDefinableClosureAtBase P.B_Γ α :=
          hα.mono Set.Subset.rfl (Set.empty_subset _)
        have hfib : resChartExt (transferBTToBGamma P)
              (RESFibreObjects.fibre P.BT α 1 hα (GammaGroupNames.one_definable_base P.BT)) =
            RESFibreObjects.fibre P.B_Γ α 1 hα' (GammaGroupNames.one_definable_base P.B_Γ) := rfl
        have htor : resChartExt (transferBTToBGamma P) (RESFibreObjects.torus P.BT) =
            RESFibreObjects.torus P.B_Γ := rfl
        rw [hfib, htor, RESOrdinaryReduction.fibre_class]
        exact sub_self _
      intro x hx
      exact hle hx)

/-- Inverse ring homomorphism `!K RES[*](P.B_Γ) →+* !K RES[*](P.BT)` induced by `Transfer P.B_Γ P.BT`. -/
def resReducedBGammaToBT (P : PaperGround M) :
    RESOrdinaryReduction.ReducedRing P.B_Γ →+* RESOrdinaryReduction.ReducedRing P.BT :=
  Ideal.Quotient.lift (RESOrdinaryReduction.fibreIdeal P.B_Γ)
    ((RESOrdinaryReduction.quotient P.BT).comp (resOrdinaryRingTransfer (transferBGammaToBT P)))
    (by
      have hle : RESOrdinaryReduction.fibreIdeal P.B_Γ ≤
          RingHom.ker ((RESOrdinaryReduction.quotient P.BT).comp
            (resOrdinaryRingTransfer (transferBGammaToBT P))) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨α, hα, rfl⟩
        change RESOrdinaryReduction.quotient P.BT
            (resOrdinaryRingTransfer (transferBGammaToBT P)
              (RESOrdinaryRing.objectClass
                  (RESFibreObjects.fibre P.B_Γ α 1 hα (GammaGroupNames.one_definable_base P.B_Γ)) -
                RESOrdinaryRing.objectClass (RESFibreObjects.torus P.B_Γ))) = 0
        rw [map_sub, resOrdinaryRingTransfer_class, resOrdinaryRingTransfer_class, map_sub]
        have hα' : GammaDefinableClosureAtBase P.BT α :=
          (gammaDefinable_B_Γ_iff_BT P α).mp hα
        have hfib : resChartExt (transferBGammaToBT P)
              (RESFibreObjects.fibre P.B_Γ α 1 hα (GammaGroupNames.one_definable_base P.B_Γ)) =
            RESFibreObjects.fibre P.BT α 1 hα' (GammaGroupNames.one_definable_base P.BT) := rfl
        have htor : resChartExt (transferBGammaToBT P) (RESFibreObjects.torus P.B_Γ) =
            RESFibreObjects.torus P.BT := rfl
        rw [hfib, htor, RESOrdinaryReduction.fibre_class]
        exact sub_self _
      intro x hx
      exact hle hx)

/-- Canonical ring isomorphism `!K RES[*](P.BT) ≃+* !K RES[*](P.B_Γ)`. -/
def resReducedBTToBGammaEquiv (P : PaperGround M) :
    RESOrdinaryReduction.ReducedRing P.BT ≃+* RESOrdinaryReduction.ReducedRing P.B_Γ :=
  RingEquiv.ofRingHom (resReducedBTToBGamma P) (resReducedBGammaToBT P)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply Ideal.Quotient.ringHom_ext
      apply FreeCommRing.hom_ext
      rintro ⟨k, a⟩
      change resReducedBTToBGamma P (resReducedBGammaToBT P
          (RESOrdinaryReduction.quotient P.B_Γ (RESOrdinaryRing.objectClass a))) =
        RESOrdinaryReduction.quotient P.B_Γ (RESOrdinaryRing.objectClass a)
      change resReducedBTToBGamma P (RESOrdinaryReduction.quotient P.BT
          (resOrdinaryRingTransfer (transferBGammaToBT P) (RESOrdinaryRing.objectClass a))) = _
      rw [resOrdinaryRingTransfer_class]
      change RESOrdinaryReduction.quotient P.B_Γ
          (resOrdinaryRingTransfer (transferBTToBGamma P)
            (RESOrdinaryRing.objectClass (resChartExt (transferBGammaToBT P) a))) = _
      rw [resOrdinaryRingTransfer_class]
      rfl)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply Ideal.Quotient.ringHom_ext
      apply FreeCommRing.hom_ext
      rintro ⟨k, a⟩
      change resReducedBGammaToBT P (resReducedBTToBGamma P
          (RESOrdinaryReduction.quotient P.BT (RESOrdinaryRing.objectClass a))) =
        RESOrdinaryReduction.quotient P.BT (RESOrdinaryRing.objectClass a)
      change resReducedBGammaToBT P (RESOrdinaryReduction.quotient P.B_Γ
          (resOrdinaryRingTransfer (transferBTToBGamma P) (RESOrdinaryRing.objectClass a))) = _
      rw [resOrdinaryRingTransfer_class]
      change RESOrdinaryReduction.quotient P.BT
          (resOrdinaryRingTransfer (transferBGammaToBT P)
            (RESOrdinaryRing.objectClass (resChartExt (transferBTToBGamma P) a))) = _
      rw [resOrdinaryRingTransfer_class]
      rfl)

theorem resReducedBTToBGamma_forget (P : PaperGround M) :
    (resReducedBTToBGammaEquiv P).toRingHom.comp (RESOrdinaryReduction.forget P.BT) =
      (RESOrdinaryReduction.forget P.B_Γ).comp (resChartBTToBGammaEquiv P).toRingHom := by
  apply RESRingCoaction.hom_ext P.BT
  intro k a
  change resReducedBTToBGamma P (RESOrdinaryReduction.forget P.BT (RESChartRing.objectClass a)) =
    RESOrdinaryReduction.forget P.B_Γ
      (resChartRingTransfer (transferBTToBGamma P) (RESChartRing.objectClass a))
  rw [RESOrdinaryReduction.forget_objectClass, resChartRingTransfer_class,
    RESOrdinaryReduction.forget_objectClass]
  change RESOrdinaryReduction.quotient P.B_Γ
      (resOrdinaryRingTransfer (transferBTToBGamma P) (RESOrdinaryRing.objectClass a)) = _
  rw [resOrdinaryRingTransfer_class]

/-! #### B. Bridge for `E_g ∘ ∫`, `E_b ∘ ∫`, and `Remark728` -/

/-- `rvPrincipalP P` (from `Integral.lean`) equals `Retraction.rvClassP P` (from `Retraction.lean`). -/
theorem rvPrincipalP_eq_rvClassP (P : PaperGround M) :
    rvPrincipalP P = Retraction.rvClassP P := by
  have h := DiamondIntegral.Section5.nativePrincipal_chart_class P.hc P.B_Γ
  have hsymm :
      (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm (rvPrincipalP P) =
        RVOrdinaryPNormalization.pClass P.B_Γ := h
  calc
    rvPrincipalP P
        = Section3RVRingEquivalences.ordinary P.hc P.B_Γ
            ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm (rvPrincipalP P)) :=
          (RingEquiv.apply_symm_apply _ _).symm
    _ = Section3RVRingEquivalences.ordinary P.hc P.B_Γ (RVOrdinaryPNormalization.pClass P.B_Γ) :=
          congrArg _ hsymm
    _ = Retraction.rvClassP P := Retraction.rvEquiv_pClass P

/-- `ispIdeal P = (P - 1)` lies in the kernel of `retractionG P`. -/
theorem ispIdeal_le_ker_retractionG (P : PaperGround M) :
    ispIdeal P ≤ RingHom.ker (retractionG P) := by
  apply Ideal.span_le.mpr
  intro x hx
  have hx' : x = rvPrincipalP P - 1 := Set.mem_singleton_iff.mp hx
  rw [hx', rvPrincipalP_eq_rvClassP]
  exact retractionG_p_sub_one P

/-- `ispIdeal P = (P - 1)` lies in the kernel of `retractionB P`. -/
theorem ispIdeal_le_ker_retractionB (P : PaperGround M) :
    ispIdeal P ≤ RingHom.ker (retractionB P) := by
  apply Ideal.span_le.mpr
  intro x hx
  have hx' : x = rvPrincipalP P - 1 := Set.mem_singleton_iff.mp hx
  rw [hx', rvPrincipalP_eq_rvClassP]
  exact retractionB_p_sub_one P

/-- Equip any proper invariant `GammaGroundFiniteVFObject` with the constant volume form `1`
(additive `0`) to obtain an object of `μVF^◇[A.vfArity]`. -/
def toDiamondVFObject (P : PaperGround M)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (hA : IsProperInvariant P A.domain.carrier) :
    DiamondVFObject P A.vfArity where
  labels := A.rvArity
  carrier := ⟨A.domain.carrier, hA.definable⟩
  form := gammaOneMap P.hc ⟨A.domain.carrier, hA.definable⟩
  proper := hA
  formCovariant _ := ⟨fun _ => 1,
    fun _ => (gamma_one_named (S := (P.S : Set M)) P.hc).mono Set.subset_union_left,
    fun _ _ _ _ _ => rfl⟩
  finiteRV := A.finite

/-- Forgetting the trivial volume form on `toDiamondVFObject P A hA` recovers `A` literally. -/
theorem forgetVF_toDiamondVFObject (P : PaperGround M)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (hA : IsProperInvariant P A.domain.carrier) :
    Remark728.forgetVF P.hc P.context (toDiamondVFObject P A hA) = A := by
  unfold Remark728.forgetVF toDiamondVFObject
  cases A with
  | mk vfAr rvAr dom fin =>
    have hdom : GammaGroundDefSet.ofReal (hc := P.hc) (ground := P.B_Γ)
        ⟨dom.carrier, hA.definable⟩ = dom :=
      gammaGroundDefSet_eq_of_carrier_eq rfl
    exact Corollary727Rings.finiteVF_ext P.context P.hc hdom fin fin

/-- An empty `GammaGroundFiniteVFObject` has class `0` in `K VF_*`. -/
theorem finiteVFObject_class_of_empty (P : PaperGround M)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (hEmpty : A.domain.carrier = ∅) :
    (of (gammaGroundVFSemiringClass A) : GammaGroundVFGrothendieckRing P.hc P.B_Γ) = 0 := by
  let f : GammaGroundBijection A.domain (GammaGroundFiniteVFObject.empty P.hc P.B_Γ).domain :=
    GammaGroundBijection.ofEmpty hEmpty rfl
  have hcls : gammaGroundVFSemiringClass A = 0 := by
    rw [gammaGroundVFSemiringClass_iso
      (CategoryTheory.asIso (show A ⟶ GammaGroundFiniteVFObject.empty P.hc P.B_Γ from f)),
      gammaGroundVFSemiringClass_empty]
  rw [hcls, map_zero]

/-- Reversal bridge for strict inequality: `vfValue a < vfValue b ↔ P.v b < P.v a`. -/
theorem vfValue_lt_iff_v_gt (P : PaperGround M) (a b : VF M) :
    vfValue a < vfValue b ↔ P.v b < P.v a := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, Bounded.vfValue_le_iff_v_ge, Bounded.vfValue_le_iff_v_ge]

/-- Every point `(a, t)` of a proper invariant set `A ⊆ VF^k × RV_∞^m` is the centre of an open
valued polydisc contained in the fibre `vfFibre A t`. -/
theorem properInvariant_contains_openPolydisc (P : PaperGround M) {k m : ℕ}
    {A : Set (Mixed M k m)} (hA : IsProperInvariant P A)
    {a : Fin k → VF M} {t : Fin m → RVInfinity M} (hat : (a, t) ∈ A) :
    ∃ D : SpecialTransformations.Section4.ValuedPolydisc P.v k,
      D.centre = a ∧ D.carrier ⊆ vfFibre A t := by
  obtain ⟨α, _, hα⟩ := hA.radii t
  choose c hc using fun i : Fin k => vfValue_surjective (α i).val
  have hc_ne : ∀ i : Fin k, c i ≠ 0 := by
    intro i hz
    have h0 : vfValue (c i) = Values.infinity := by
      rw [hz]
      exact (vfValue_eq_infinity_iff (0 : VF M)).mpr rfl
    exact (α i).property ((hc i).symm.trans h0)
  refine ⟨⟨a, c, hc_ne⟩, rfl, ?_⟩
  intro x hx
  have hcong : Congruent α a x := by
    intro i
    have hlt : P.v (x i - a i) < P.v (c i) := hx i
    have hneg : P.v (a i - x i) = P.v (x i - a i) := by
      rw [← neg_sub (x i) (a i), Valuation.map_neg]
    have hlt' : P.v (a i - x i) < P.v (c i) := hneg ▸ hlt
    have hvlt : vfValue (c i) < vfValue (a i - x i) := (vfValue_lt_iff_v_gt P (c i) (a i - x i)).mpr hlt'
    change (α i).val < vfValue (a i - x i)
    rw [← hc i]
    exact hvlt
  exact (hα a x hcong).mp hat

/-- Every `RV`-fibre `vfFibre A t` of a proper invariant set `A ⊆ VF^k × RV_∞^m` is literally a
union of open valued polydiscs of `VF^k`. -/
theorem properInvariant_vfFibre_eq_union_openPolydiscs (P : PaperGround M) {k m : ℕ}
    {A : Set (Mixed M k m)} (hA : IsProperInvariant P A) (t : Fin m → RVInfinity M) :
    vfFibre A t =
      ⋃ (D : SpecialTransformations.Section4.ValuedPolydisc P.v k) (_ : D.carrier ⊆ vfFibre A t),
        D.carrier := by
  ext a
  constructor
  · intro ha
    obtain ⟨D, hcent, hsub⟩ := properInvariant_contains_openPolydisc P hA ha
    refine Set.mem_iUnion₂.mpr ⟨D, hsub, ?_⟩
    intro i
    rw [hcent, sub_self, map_zero]
    exact zero_lt_iff.mpr (P.v.ne_zero_iff.mpr (D.step_ne_zero i))
  · intro ha
    obtain ⟨D, hsub, haD⟩ := Set.mem_iUnion₂.mp ha
    exact hsub haD

/-! #### C. Point classes and affine separation for Remark 2.11 -/

/-- Under `Section3RVRingEquivalences.ordinary.symm`, the native class `[1] = of (rvOneClass P)`
maps to the chart class of `RESFibreObjects.point P.B_Γ`. -/
theorem rvOneClass_symm_eq_point (P : PaperGround M) :
    (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm (of (rvOneClass P)) =
      RVOrdinaryRing.objectClass (RESFibreObjects.point P.B_Γ).toChart := by
  change Section3RVChartRingMaps.ordinary P.hc P.B_Γ (Section3RVClassCuts.ordinaryClass (rvOneObj P)) = _
  rw [Section3RVChartRingMaps.ordinary_class]
  exact RVOrdinaryRing.objectClass_iso (DiamondIntegral.Section5.nativePointChartIso P.hc P.B_Γ)

/-- The native point class `of (rvOneClass P)` (from `Integral.lean`) equals the class of
`Retraction.nativePointRVObject P` (from `Retraction.lean`). -/
theorem rvOneClass_eq_nativePoint (P : PaperGround M) :
    (of (rvOneClass P) : GammaGroundRVGrothendieckRing P.hc P.B_Γ) =
      of (gammaGroundRVSemiringClass (Retraction.nativePointRVObject P)) := by
  apply (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm.injective
  rw [rvOneClass_symm_eq_point]
  have h :
      Section3RVRingEquivalences.ordinary P.hc P.B_Γ
          (RVOrdinaryRing.objectClass (RESFibreObjects.point P.B_Γ).toChart) =
        of (gammaGroundRVSemiringClass (Retraction.nativePointRVObject P)) :=
    Section3RVRingEquivalences.ordinary_class P.hc P.B_Γ (RESFibreObjects.point P.B_Γ).toChart
  rw [← h, RingEquiv.symm_apply_apply]

/-- The point preimage in the ordinary balanced tensor maps to the point chart class. -/
theorem comparison_pointPreimage (P : PaperGround M) :
    RVOrdinaryBalancedTensor.comparison P.B_Γ
        (RVOrdinaryBalancedSpecialClasses.pointPreimage P.B_Γ) =
      RVOrdinaryRing.objectClass (RESFibreObjects.point P.B_Γ).toChart := by
  unfold RVOrdinaryBalancedSpecialClasses.pointPreimage
  rw [RVOrdinaryBalancedTensor.comparison_tmul, map_one, mul_one, RVOrdinaryMaps.ofRES_class]

/-- In `!K RES[[A]^{-1}]`, `[A]^{-1} ≠ 1` (by `RESAffineSeparation.comparison_point_ne_one_acvf00`). -/
theorem reducedRESAffineInv_ne_one (P : PaperGround M) :
    Retraction.reducedRESAffineInv P ≠ 1 := by
  have h := RESAffineSeparation.comparison_point_ne_one_acvf00 P.hc P.B_Γ P.h00
  rwa [RESAffineNormalization.comparison_point] at h

/-- Underlying unmeasured RES object of a `GammaGroundMeasuredRESObject`. -/
def forgetMeasuredRESObj {P : PaperGround M} {k : ℕ}
    (U : GammaGroundMeasuredRESObject P.hc P.B_Γ k) :
    GammaGroundRESObject P.hc P.B_Γ k :=
  ⟨U.obj.underlying, U.property⟩

end DiamondEuler

/-! ### Part 1: Remark 2.8 and equation (2.6) -/

/-- The geometric retraction `E_g` descended to `K RV[*]/(P − 1) →+* !K RES[[A]^{-1}]` via
Proposition 2.7(i) (`retractionG_p_sub_one`). -/
def retractionGOnQuotient (P : PaperGround M) :
    (GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ ispIdeal P) →+* ReducedRESAffineLoc P :=
  Ideal.Quotient.lift (ispIdeal P) (retractionG P) (DiamondEuler.ispIdeal_le_ker_retractionG P)

/-- The bounded retraction `E_b` descended to `K RV[*]/(P − 1) →+* !K RES` via
Proposition 2.7(i) (`retractionB_p_sub_one`). -/
def retractionBOnQuotient (P : PaperGround M) :
    (GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ ispIdeal P) →+* ReducedRESRing P :=
  Ideal.Quotient.lift (ispIdeal P) (retractionB P) (DiamondEuler.ispIdeal_le_ker_retractionB P)

@[simp] theorem retractionGOnQuotient_mk (P : PaperGround M)
    (x : GammaGroundRVGrothendieckRing P.hc P.B_Γ) :
    retractionGOnQuotient P (Ideal.Quotient.mk (ispIdeal P) x) = retractionG P x := rfl

@[simp] theorem retractionBOnQuotient_mk (P : PaperGround M)
    (x : GammaGroundRVGrothendieckRing P.hc P.B_Γ) :
    retractionBOnQuotient P (Ideal.Quotient.mk (ispIdeal P) x) = retractionB P x := rfl

namespace DiamondEuler

/-- Compatibility of `E_g ∘ ∫` (built from `retractionGOnQuotient` and `theorem_2_4_vfIntegral`)
with `Remark728.geometric ∘ nativeVFChartIntegral`. -/
theorem retractionGOnQuotient_comp_vfIntegral_eq_remark728 (P : PaperGround M) :
    (retractionGOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom =
      (Remark728.geometric P.hc P.context).comp
        (nativeVFChartIntegral (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc)) := by
  have hlift :
      ((retractionGOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom).comp (liftMapGroup P) =
        ((Remark728.geometric P.hc P.context).comp
          (nativeVFChartIntegral (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc))).comp
          (liftMapGroup P) := by
    apply Section3RVRingEquivalences.ordinary_hom_ext P.hc P.B_Γ
    intro k U
    change retractionGOnQuotient P
        (theorem_2_4_vfIntegral P (liftMapGroup P (of (gammaGroundRVSemiringClass U)))) =
      Remark728.geometric P.hc P.context
        (nativeVFChartIntegral (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc)
          (liftMapGroup P (of (gammaGroundRVSemiringClass U))))
    rw [liftMapGroup_of, liftMap_class, theorem_2_4_vfIntegral_lift_class,
      retractionGOnQuotient_mk, nativeVFChartIntegral_lift_class, Retraction.retractionG_eq_linked]
    change Section4LinkedRemarks.geometricRetraction P.hc P.h00 P.context.uncountable.le P.hs
        P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
        (RVOrdinaryPNormalization.quotient P.B_Γ
          ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
            (Section3RVClassCuts.ordinaryClass U))) = _
    rw [Section3RVRingEquivalences.ordinary_symm_class]
  apply RingHom.ext
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (theorem_2_4_vfIntegral P y)
  have hy : liftMapGroup P x = y := by
    apply (theorem_2_4_vfIntegral P).injective
    have hcomp := RingHom.congr_fun (theorem_2_4_vfIntegral_comp_liftMapGroup P) x
    exact hcomp.trans hx
  rw [← hy]
  exact RingHom.congr_fun hlift x

/-- Compatibility of `algebraMap ∘ E_b ∘ ∫` (built from `retractionBOnQuotient` and
`theorem_2_4_vfIntegral`) with `Remark728.bounded ∘ nativeVFChartIntegral`. -/
theorem retractionBOnQuotient_comp_vfIntegral_eq_remark728 (P : PaperGround M) :
    ((algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)).comp (retractionBOnQuotient P)).comp
        (theorem_2_4_vfIntegral P).toRingHom =
      (Remark728.bounded P.hc P.context).comp
        (nativeVFChartIntegral (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc)) := by
  have hlift :
      (((algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)).comp (retractionBOnQuotient P)).comp
          (theorem_2_4_vfIntegral P).toRingHom).comp (liftMapGroup P) =
        ((Remark728.bounded P.hc P.context).comp
          (nativeVFChartIntegral (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc))).comp
          (liftMapGroup P) := by
    apply Section3RVRingEquivalences.ordinary_hom_ext P.hc P.B_Γ
    intro k U
    change algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
        (retractionBOnQuotient P
          (theorem_2_4_vfIntegral P (liftMapGroup P (of (gammaGroundRVSemiringClass U))))) =
      Remark728.bounded P.hc P.context
        (nativeVFChartIntegral (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc)
          (liftMapGroup P (of (gammaGroundRVSemiringClass U))))
    rw [liftMapGroup_of, liftMap_class, theorem_2_4_vfIntegral_lift_class,
      retractionBOnQuotient_mk, nativeVFChartIntegral_lift_class, Retraction.retractionB_eq_linked]
    change algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
        (Section4LinkedRemarks.boundedRetraction P.hc P.h00 P.context.uncountable.le P.hs
          P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
          (RVOrdinaryPNormalization.quotient P.B_Γ
            ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
              (Section3RVClassCuts.ordinaryClass U)))) = _
    rw [Section3RVRingEquivalences.ordinary_symm_class]
    rfl
  apply RingHom.ext
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (theorem_2_4_vfIntegral P y)
  have hy : liftMapGroup P x = y := by
    apply (theorem_2_4_vfIntegral P).injective
    have hcomp := RingHom.congr_fun (theorem_2_4_vfIntegral_comp_liftMapGroup P) x
    exact hcomp.trans hx
  rw [← hy]
  exact RingHom.congr_fun hlift x

/-- Raw Remark 7.28 identity for any `DiamondVFObject P k` (handling both `k = 0` and `k = m + 1`). -/
theorem remark_7_28_diamond_raw (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k) :
    let H := DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc
    Remark728.geometric P.hc P.context
        (nativeVFChartIntegral H (of (gammaGroundVFSemiringClass (Remark728.forgetVF P.hc P.context A)))) =
      Remark728.bounded P.hc P.context
        (nativeVFChartIntegral H (of (gammaGroundVFSemiringClass (Remark728.forgetVF P.hc P.context A)))) *
        (Retraction.reducedRESAffineInv P) ^ k := by
  let _ : Valued (VF M) P.G := P.valued
  let H := DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc
  cases k with
  | zero => exact Remark728.remark_7_28_zero P.hc P.context H A
  | succ m => exact Remark728.remark_7_28 (G := P.G) P.hc P.context P.hv P.hntB P.hΓ H A

end DiamondEuler

/-- Every nonempty proper invariant set `A ⊆ VF^k × RV_∞^m` is fibrewise a union of open polydiscs
and therefore has VF-dimension equal to its ambient VF-arity `k`. -/
theorem properInvariant_vfDimension_eq_arity (P : PaperGround M) {k m : ℕ}
    {A : Set (Mixed M k m)} (hA : IsProperInvariant P A) (hne : A.Nonempty) :
    letI := P.valued
    DiamondIntegral.Section2.vfDimension A = (k : WithBot ℕ) := by
  let _ : Valued (VF M) P.G := P.valued
  obtain ⟨⟨a, t⟩, hat⟩ := hne
  obtain ⟨D, _, hD⟩ := DiamondEuler.properInvariant_contains_openPolydisc P hA hat
  exact (DiamondIntegral.Section2.lemma_2_17 A).mpr ⟨t, D, hD⟩

/-- Exact characterization of the VF-dimension of a proper invariant set `A ⊆ VF^k × RV_∞^m`:
`vfDimension A = n` (for `n : ℕ`) if and only if `A` is nonempty and `k = n` (whereas `A = ∅`
has `vfDimension ∅ = ⊥ = -∞`). -/
theorem properInvariant_vfDimension_eq_iff (P : PaperGround M) {k m : ℕ}
    {A : Set (Mixed M k m)} (hA : IsProperInvariant P A) (n : ℕ) :
    (letI := P.valued; DiamondIntegral.Section2.vfDimension A = (n : WithBot ℕ)) ↔
      A.Nonempty ∧ k = n := by
  let _ : Valued (VF M) P.G := P.valued
  constructor
  · intro hdim
    have hne : A.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, DiamondIntegral.Section2.vfDimension_empty] at hdim
      exact WithBot.bot_ne_coe hdim
    have hk := properInvariant_vfDimension_eq_arity P hA hne
    exact ⟨hne, WithBot.coe_eq_coe.mp (hk.symm.trans hdim)⟩
  · rintro ⟨hne, rfl⟩
    exact properInvariant_vfDimension_eq_arity P hA hne

/-- **Remark 2.8, equation (2.6)** (ambient-arity form, covering both nonempty and empty proper
invariant objects of `VF_*`).

For any proper invariant object `A` of `VF_*` (`GammaGroundFiniteVFObject P.hc P.B_Γ`, empty or
nonempty), `E_g(∫ [A]) = E_b(∫ [A]) [A]^{-A.vfArity}` in `!K RES[[A]^{-1}]`. -/
theorem remark_2_8_of_arity (P : PaperGround M)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (hA : IsProperInvariant P A.domain.carrier) :
    retractionGOnQuotient P
        (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A))) =
      algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (retractionBOnQuotient P
            (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A)))) *
        (Retraction.reducedRESAffineInv P) ^ A.vfArity := by
  let H := DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc
  have hG := RingHom.congr_fun (DiamondEuler.retractionGOnQuotient_comp_vfIntegral_eq_remark728 P)
    (of (gammaGroundVFSemiringClass A))
  have hB := RingHom.congr_fun (DiamondEuler.retractionBOnQuotient_comp_vfIntegral_eq_remark728 P)
    (of (gammaGroundVFSemiringClass A))
  change retractionGOnQuotient P (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A))) =
    Remark728.geometric P.hc P.context (nativeVFChartIntegral H (of (gammaGroundVFSemiringClass A))) at hG
  change algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
      (retractionBOnQuotient P (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A)))) =
    Remark728.bounded P.hc P.context (nativeVFChartIntegral H (of (gammaGroundVFSemiringClass A))) at hB
  rw [hG, hB]
  let A' : DiamondVFObject P A.vfArity := DiamondEuler.toDiamondVFObject P A hA
  have hforget : Remark728.forgetVF P.hc P.context A' = A :=
    DiamondEuler.forgetVF_toDiamondVFObject P A hA
  have hraw := DiamondEuler.remark_7_28_diamond_raw P A'
  rwa [hforget] at hraw

/-- **Remark 2.8, equation (2.6)** (paper statement by VF-dimension).

Here `A : GammaGroundFiniteVFObject P.hc P.B_Γ` is an object of `VF_*` with proper invariant
underlying set (`IsProperInvariant P A.domain.carrier`) of VF-dimension `n : ℕ`
(`DiamondIntegral.Section2.vfDimension A.domain.carrier = (n : WithBot ℕ)` under `P.valued`).
Since `A` is nonempty and fibrewise a union of open polydiscs, `A.vfArity = n`
(`properInvariant_vfDimension_eq_iff`), reducing to `remark_2_8_of_arity`. See `remark_2_8_empty`
for the empty case (`vfDimension ∅ = ⊥ = -∞`), where both sides vanish for every `n : ℕ`. -/
theorem remark_2_8 (P : PaperGround M)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (hA : IsProperInvariant P A.domain.carrier)
    (n : ℕ)
    (hdim : letI := P.valued; DiamondIntegral.Section2.vfDimension A.domain.carrier = (n : WithBot ℕ)) :
    retractionGOnQuotient P
        (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A))) =
      algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (retractionBOnQuotient P
            (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A)))) *
        (Retraction.reducedRESAffineInv P) ^ n := by
  have har : A.vfArity = n := ((properInvariant_vfDimension_eq_iff P hA n).mp hdim).2
  rw [← har]
  exact remark_2_8_of_arity P A hA

/-- **Remark 2.8, equation (2.6)** (empty case): for an empty object `A` of `VF_*`
(`A.domain.carrier = ∅`, with `vfDimension A.domain.carrier = ⊥ = -∞`), `[A] = 0` in `K VF_*`,
so `E_g(∫ [A]) = 0`, `E_b(∫ [A]) = 0`, and `E_g(∫ [A]) = E_b(∫ [A]) [A]^{-n}` holds for every
`n : ℕ`. -/
theorem remark_2_8_empty (P : PaperGround M)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (hEmpty : A.domain.carrier = ∅) (n : ℕ) :
    retractionGOnQuotient P
        (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A))) = 0 ∧
      retractionBOnQuotient P
        (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A))) = 0 ∧
      retractionGOnQuotient P
          (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A))) =
        algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
            (retractionBOnQuotient P
              (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A)))) *
          (Retraction.reducedRESAffineInv P) ^ n := by
  have h0 := DiamondEuler.finiteVFObject_class_of_empty P A hEmpty
  rw [h0, map_zero, map_zero, map_zero, map_zero, zero_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- **Remark 2.8, equation (2.6)** for an object `A` of `μVF^◇[k]` (`DiamondVFObject P k`),
forgetting its volume form via `forgetDiamondToVF P`. -/
theorem remark_2_8_diamondVFObject (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k) :
    retractionGOnQuotient P
        (theorem_2_4_vfIntegral P (forgetDiamondToVF P (diamondKVFClass P A))) =
      algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (retractionBOnQuotient P
            (theorem_2_4_vfIntegral P (forgetDiamondToVF P (diamondKVFClass P A)))) *
        (Retraction.reducedRESAffineInv P) ^ k := by
  rw [forgetDiamondToVF_class]
  exact remark_2_8_of_arity P (Remark728.forgetVF P.hc P.context A) A.proper

/-! ### Part 2: Proposition 2.9 (`μE^db`) and [Forey–Yin, Lemma 4.18] (`J_var` vanishes) -/

/-- The graded reduced RES Grothendieck ring `!K RES[*]` (`RESOrdinaryReduction.ReducedRing P.B_Γ`),
i.e., `K RES[*]` modulo the value-fibre relations `[γ^♯] = [G_m]` for definable `γ ∈ Γ`. -/
abbrev GradedReducedRESRing (P : PaperGround M) : Type :=
  RESOrdinaryReduction.ReducedRing P.B_Γ

/-- The degree-`n` homogeneous piece `!K RES[n]` of `!K RES[*]`. -/
abbrev gradedReducedRESPiece (P : PaperGround M) (n : ℕ) :
    AddSubgroup (GradedReducedRESRing P) :=
  RESReductionGradings.ordinaryPiece P.B_Γ n

/-- The canonical inclusion `K μRES[*] →+* K μRV^db[*]` from the native Section 2 measured RES
Grothendieck ring `RingCompletion (GammaGroundMeasuredRESDirectSum P.hc P.B_Γ)` into
`MeasuredBoundedRVRing P = RVBoundedRing.Ring P.BT`. -/
def muRESToMeasuredBoundedRV (P : PaperGround M) :
    RingCompletion (GammaGroundMeasuredRESDirectSum P.hc P.B_Γ) →+* MeasuredBoundedRVRing P :=
  ((DiamondEuler.boundedChartBTToBGammaEquiv P).symm.toRingHom.comp
    (RVBoundedMaps.ofRES P.B_Γ)).comp
    (Section3RESRingEquivalences.measured P.hc P.B_Γ).symm.toRingHom

/-- The forgetful homomorphism `φ : K μRES[*] →+* !K RES[*]` (dropping volume forms
`K μRES[*] → K RES[*]` and quotienting by `[γ^♯] = [G_m]` for definable `γ ∈ Γ`). -/
def forgetMuRESToGradedReducedRES (P : PaperGround M) :
    RingCompletion (GammaGroundMeasuredRESDirectSum P.hc P.B_Γ) →+* GradedReducedRESRing P :=
  (RESOrdinaryReduction.forget P.B_Γ).comp
    (Section3RESRingEquivalences.measured P.hc P.B_Γ).symm.toRingHom

/-- On every native measured RES object `U : GammaGroundMeasuredRESObject P.hc P.B_Γ k`, the
forgetful map `φ = forgetMuRESToGradedReducedRES P` sends `[U]` to the image of its underlying
unmeasured RES object in `!K RES[*]`. -/
theorem forgetMuRESToGradedReducedRES_class (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRESObject P.hc P.B_Γ k) :
    forgetMuRESToGradedReducedRES P (of (gammaGroundMeasuredRESDirectSumClass U)) =
      Retraction.resToGradedReducedRES P
        (of (gammaGroundRESDirectSumClass (DiamondEuler.forgetMeasuredRESObj U))) := by
  change RESOrdinaryReduction.forget P.B_Γ
      ((Section3RESRingEquivalences.measured P.hc P.B_Γ).symm
        (Section3RESClassCuts.measuredClass U)) =
    RESOrdinaryReduction.quotient P.B_Γ
      ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3RESClassCuts.ordinaryClass (DiamondEuler.forgetMeasuredRESObj U)))
  rw [Section3RESRingEquivalences.measured_symm_class,
    Section3RESRingEquivalences.ordinary_symm_class, RESOrdinaryReduction.forget_objectClass]
  congr 1
  apply RESOrdinaryRing.objectClass_iso
  exact RVForgetScissors.ofMap _ _ id
    (RVSharpCharts.identity_graph_definable P.B_Γ _
      (Section3MeasuredRVChartBridge.chartRES U).domain_definable)
    (Set.bijOn_id _)

/-- **Proposition 2.9** (explicit construction of `μE^db`).

Constructed as the composition of the base-change graded isomorphism
`DiamondEuler.boundedChartBTToBGammaGraded P : K μRV^db[*](P.BT) →+*ᵍ K μRV^db[*](P.B_Γ)` with
`RVT001OrdinaryDescent.gradedBoundedEvaluation` at `EulerKind.bounded` (the witness of
`Section3LinkedRetractionStatements.proposition_4_15_discharged`). -/
def muRetractionDB (P : PaperGround M) :
    GradedRingHom (measuredBoundedRVGradedPiece P) (gradedReducedRESPiece P) :=
  (RVT001OrdinaryDescent.gradedBoundedEvaluation P.h00 (Retraction.linearInput (M := M))
      P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
      P.context.nontrivial_definable_gamma (Retraction.ordinaryPresentation P)
      EulerKind.bounded).comp
    (DiamondEuler.boundedChartBTToBGammaGraded P)

/-- **Proposition 2.9** (vanishing on `(P_Γ)`).

The radius ideal `radiusIdeal P = (P_Γ)` of `K μRV^db[*]` lies in `ker(μE^db)`. -/
theorem muRetractionDB_radiusIdeal_zero (P : PaperGround M) :
    radiusIdeal P ≤ RingHom.ker (muRetractionDB P).toRingHom := by
  intro x hx
  change Retraction.chartEval P EulerKind.bounded
      (RVOrdinaryMaps.boundedForget P.B_Γ (DiamondEuler.boundedChartBTToBGammaEquiv P x)) = 0
  have hcomp := RingHom.congr_fun (DiamondEuler.boundedForget_comp_boundedChartBTToBGamma P) x
  change RVOrdinaryMaps.boundedForget P.B_Γ (DiamondEuler.boundedChartBTToBGammaEquiv P x) =
    Radius.ordinaryChartBTToBGamma P (RVOrdinaryMaps.boundedForget P.BT x) at hcomp
  have hker : RVOrdinaryMaps.boundedForget P.BT x = 0 :=
    RingHom.mem_ker.mp (RVOrdinaryRadius.radiusIdeal_le_ker P.BT hx)
  rw [hcomp, hker, map_zero, map_zero]

/-- Pointwise vanishing of `μE^db` on every generator `P_γ` (`γ ∈ Γ^+(S)`). -/
theorem muRetractionDB_pGamma (P : PaperGround M) (γ : Values.Gamma (M := M))
    (hγ : γ ∈ gammaNonneg P) :
    muRetractionDB P (pGamma P γ hγ) = 0 := by
  apply RingHom.mem_ker.mp
  apply muRetractionDB_radiusIdeal_zero P
  rw [radiusIdeal_eq_span]
  exact Ideal.subset_span ⟨γ, hγ, rfl⟩

/-- **Proposition 2.9** (agreement with `φ` on `K μRES[*]`).

States that applying `muRetractionDB P` after `muRESToMeasuredBoundedRV P` equals
`forgetMuRESToGradedReducedRES P` on every element of the measured RES ring. -/
theorem muRetractionDB_on_muRES (P : PaperGround M)
    (x : RingCompletion (GammaGroundMeasuredRESDirectSum P.hc P.B_Γ)) :
    muRetractionDB P (muRESToMeasuredBoundedRV P x) = forgetMuRESToGradedReducedRES P x := by
  change RVT001OrdinaryDescent.boundedEvaluation P.h00 (Retraction.linearInput (M := M))
      P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
      P.context.nontrivial_definable_gamma (Retraction.ordinaryPresentation P) EulerKind.bounded
      (DiamondEuler.boundedChartBTToBGammaEquiv P
        ((DiamondEuler.boundedChartBTToBGammaEquiv P).symm
          (RVBoundedMaps.ofRES P.B_Γ
            ((Section3RESRingEquivalences.measured P.hc P.B_Γ).symm x)))) = _
  rw [RingEquiv.apply_symm_apply, RVT001OrdinaryDescent.boundedEvaluation_res]
  rfl

/-- Chart-ring counterpart of `muRetractionDB_on_muRES` on `RESChartRing.Ring P.BT` with
`RVBoundedMaps.ofRES P.BT`. -/
theorem muRetractionDB_on_muRESChart (P : PaperGround M) (x : RESChartRing.Ring P.BT) :
    muRetractionDB P (RVBoundedMaps.ofRES P.BT x) =
      DiamondEuler.resReducedBTToBGammaEquiv P (RESOrdinaryReduction.forget P.BT x) := by
  have h1 := RingHom.congr_fun (DiamondEuler.boundedChartBTToBGamma_ofRES P) x
  have h2 := RingHom.congr_fun (DiamondEuler.resReducedBTToBGamma_forget P) x
  change RVT001OrdinaryDescent.boundedEvaluation P.h00 (Retraction.linearInput (M := M))
      P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
      P.context.nontrivial_definable_gamma (Retraction.ordinaryPresentation P) EulerKind.bounded
      (DiamondEuler.boundedChartBTToBGammaEquiv P (RVBoundedMaps.ofRES P.BT x)) = _
  change DiamondEuler.boundedChartBTToBGammaEquiv P (RVBoundedMaps.ofRES P.BT x) =
    RVBoundedMaps.ofRES P.B_Γ (DiamondEuler.resChartBTToBGammaEquiv P x) at h1
  rw [h1, RVT001OrdinaryDescent.boundedEvaluation_res]
  exact h2.symm

/-- `μE^db : K μRV^db[*] → !K RES[*]` is surjective (a retraction onto `!K RES[*]`). -/
theorem muRetractionDB_surjective (P : PaperGround M) :
    Function.Surjective (muRetractionDB P) := by
  have h1 := Section4LinkedRemarks.ordinaryBoundedEvaluation_surjective P.hc P.h00
    P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
    P.context.nontrivial_definable_gamma EulerKind.bounded
  exact h1.comp (DiamondEuler.boundedChartBTToBGammaEquiv P).surjective

/-- **Proposition 2.9** (bundled existential statement).

Also includes the vanishing on `J_var` ([Forey–Yin, Lemma 4.18]) proved in
`muRetractionDB_relativeAnnularIdeal_zero` below. -/
theorem proposition_2_9 (P : PaperGround M) :
    ∃ E : GradedRingHom (measuredBoundedRVGradedPiece P) (gradedReducedRESPiece P),
      radiusIdeal P ≤ RingHom.ker E.toRingHom ∧
      ∀ x : RingCompletion (GammaGroundMeasuredRESDirectSum P.hc P.B_Γ),
        E (muRESToMeasuredBoundedRV P x) = forgetMuRESToGradedReducedRES P x :=
  ⟨muRetractionDB P, muRetractionDB_radiusIdeal_zero P, muRetractionDB_on_muRES P⟩

/-- **[Forey–Yin, Lemma 4.18]** (vanishing of `μE^db` on `J_var`).

The relative annular ideal `relativeAnnularIdeal P = J_var` lies in `ker(μE^db)` (using
`RelativeAnnularGenerators.manuscriptIdeal_le_forget_kernel` and equivalently
`Section4LinkedRemarks.manuscript_section4_compatibility_discharged`). -/
theorem muRetractionDB_relativeAnnularIdeal_zero (P : PaperGround M) :
    relativeAnnularIdeal P ≤ RingHom.ker (muRetractionDB P).toRingHom := by
  intro x hx
  change Retraction.chartEval P EulerKind.bounded
      (RVOrdinaryMaps.boundedForget P.B_Γ (DiamondEuler.boundedChartBTToBGammaEquiv P x)) = 0
  have hcomp := RingHom.congr_fun (DiamondEuler.boundedForget_comp_boundedChartBTToBGamma P) x
  change RVOrdinaryMaps.boundedForget P.B_Γ (DiamondEuler.boundedChartBTToBGammaEquiv P x) =
    Radius.ordinaryChartBTToBGamma P (RVOrdinaryMaps.boundedForget P.BT x) at hcomp
  have hker : RVOrdinaryMaps.boundedForget P.BT x = 0 :=
    RingHom.mem_ker.mp (RelativeAnnularGenerators.manuscriptIdeal_le_forget_kernel hx)
  rw [hcomp, hker, map_zero, map_zero]

/-- Pointwise vanishing of `μE^db` on every relative annular generator `[U^{τ, j}] − [U]`. -/
theorem muRetractionDB_relativeAnnularGenerator (P : PaperGround M) {k : ℕ}
    (D : RelativeAnnularDatum P k) :
    muRetractionDB P (relativeAnnularGenerator D) = 0 := by
  apply RingHom.mem_ker.mp
  apply muRetractionDB_relativeAnnularIdeal_zero P
  exact Ideal.subset_span ⟨k, D, rfl⟩

/-! ### Part 3: `E^◇` and Diagram (2.7) ([Forey–Yin, Remark 4.14]) -/

/-- The forgetful ring homomorphism `!K RES[*] →+* !K RES` (forgetting degrees, i.e., quotienting
by `[1] - 1`). -/
def forgetGradedReducedRES (P : PaperGround M) :
    GradedReducedRESRing P →+* ReducedRESRing P :=
  RESDimensionFreeReduction.fromGradedReduced P.B_Γ

/-- Defines the ring homomorphism `E^◇ : K μRV^db[*] →+* !K RES` by composing `muRetractionDB P`
(`μE^db`) with `forgetGradedReducedRES P` (the forgetful homomorphism `!K RES[*] →+* !K RES`). -/
def diamondRetraction (P : PaperGround M) :
    MeasuredBoundedRVRing P →+* ReducedRESRing P :=
  (forgetGradedReducedRES P).comp (muRetractionDB P).toRingHom

/-- **Diagram (2.7) ([Forey–Yin, Remark 4.14])**.

Exact equality of ring homomorphisms `E^◇ = E_b ∘ (forget K μRV^db[*] → K RV[*])`, using
`retractionB P` (`MilnorSection2/Retraction.lean`) and `forgetBoundedToOrdinaryRV P`
(`MilnorSection2/Radius.lean`). -/
theorem diagram_2_7 (P : PaperGround M) :
    diamondRetraction P = (retractionB P).comp (forgetBoundedToOrdinaryRV P) := by
  apply RingHom.ext
  intro x
  change RESDimensionFreeReduction.fromGradedReduced P.B_Γ
      (Retraction.chartEval P EulerKind.bounded
        (RVOrdinaryMaps.boundedForget P.B_Γ (DiamondEuler.boundedChartBTToBGammaEquiv P x))) =
    Retraction.chartBoundedRaw P
      ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3RVRingEquivalences.ordinary P.hc P.B_Γ
          (Radius.ordinaryChartBTToBGamma P (RVOrdinaryMaps.boundedForget P.BT x))))
  rw [RingEquiv.symm_apply_apply]
  have hcomp := RingHom.congr_fun (DiamondEuler.boundedForget_comp_boundedChartBTToBGamma P) x
  change RVOrdinaryMaps.boundedForget P.B_Γ (DiamondEuler.boundedChartBTToBGammaEquiv P x) =
    Radius.ordinaryChartBTToBGamma P (RVOrdinaryMaps.boundedForget P.BT x) at hcomp
  rw [hcomp]
  rfl

/-- Elementwise form of diagram (2.7): `E^◇(x) = E_b(forget(x))` for all `x ∈ K μRV^db[*]`. -/
theorem diagram_2_7_apply (P : PaperGround M) (x : MeasuredBoundedRVRing P) :
    diamondRetraction P x = retractionB P (forgetBoundedToOrdinaryRV P x) :=
  RingHom.congr_fun (diagram_2_7 P) x

/-- `E^◇` vanishes on `(P_Γ) = radiusIdeal P`. -/
theorem diamondRetraction_radiusIdeal_zero (P : PaperGround M) :
    radiusIdeal P ≤ RingHom.ker (diamondRetraction P) := by
  intro x hx
  have h0 : (muRetractionDB P).toRingHom x = 0 :=
    RingHom.mem_ker.mp (muRetractionDB_radiusIdeal_zero P hx)
  exact (congrArg (forgetGradedReducedRES P) h0).trans (map_zero _)

/-- Vanishing of `E^◇` on `J_var = relativeAnnularIdeal P` ([Forey–Yin, Lemma 4.18]).

States that `relativeAnnularIdeal P` lies in the kernel of the ring homomorphism
`diamondRetraction P`. -/
theorem diamondRetraction_relativeAnnularIdeal_zero (P : PaperGround M) :
    relativeAnnularIdeal P ≤ RingHom.ker (diamondRetraction P) := by
  intro x hx
  have h0 : (muRetractionDB P).toRingHom x = 0 :=
    RingHom.mem_ker.mp (muRetractionDB_relativeAnnularIdeal_zero P hx)
  exact (congrArg (forgetGradedReducedRES P) h0).trans (map_zero _)

/-- Compatibility of `E^◇` with `Section4LinkedRemarks.diagram_edb_eb_com`: on `K μRV^db[*]/(P_Γ)`,
the descended `E^◇` agrees with `Section4LinkedRemarks.boundedRetraction` after forgetting volume
forms into `K RV[*]/(P - 1)`. -/
theorem diagram_2_7_quotient (P : PaperGround M) :
    Ideal.Quotient.lift (radiusIdeal P) (diamondRetraction P) (diamondRetraction_radiusIdeal_zero P) =
      (retractionBOnQuotient P).comp
        (Ideal.Quotient.lift (radiusIdeal P)
          ((Ideal.Quotient.mk (ispIdeal P)).comp (forgetBoundedToOrdinaryRV P))
          (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
            (radiusIdeal_map_le_ispIdeal P (Ideal.mem_map_of_mem _ hx)))) := by
  apply Ideal.Quotient.ringHom_ext
  exact diagram_2_7 P

/-! ### Part 4: Remark 2.11 (`E_g([1]) = [A]^{-1}`, `E^◇([1]) = E_b([1]) = 1`, `E_g ≠ E^◇`) -/

/-- The forgetful homomorphism `K μRV^db[*] → K RV[*]` maps the degree-`1` point class `[1]`
(`measuredBoundedOneClass P` of `Radius.lean`) to the degree-`1` point class `[1]`
(`of (rvOneClass P)` of `Integral.lean`). -/
theorem forgetBoundedToOrdinaryRV_one (P : PaperGround M) :
    forgetBoundedToOrdinaryRV P (measuredBoundedOneClass P) = of (rvOneClass P) := by
  apply (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm.injective
  rw [DiamondEuler.rvOneClass_symm_eq_point]
  change (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
      (Section3RVRingEquivalences.ordinary P.hc P.B_Γ
        (Radius.ordinaryChartBTToBGamma P
          (RVOrdinaryMaps.boundedForget P.BT (measuredBoundedOneClass P)))) = _
  rw [RingEquiv.symm_apply_apply]
  unfold measuredBoundedOneClass measuredBoundedPointClass
  rw [RVOrdinaryMaps.boundedForget_class]
  change RVOrdinaryRing.lift P.BT _ (RVOrdinaryRing.objectClass _) = _
  rw [RVOrdinaryRing.lift_objectClass]
  rfl

/-- **Remark 2.11** (geometric retraction on `[1]`).

States that `retractionG P` sends the degree-`1` point class `of (rvOneClass P)` to
`Retraction.reducedRESAffineInv P` (`[A]^{-1}`) in `ReducedRESAffineLoc P`. -/
theorem remark_2_11_retractionG_one (P : PaperGround M) :
    retractionG P (of (rvOneClass P)) = Retraction.reducedRESAffineInv P := by
  change Retraction.chartGeometricRaw P
      ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm (of (rvOneClass P))) = _
  rw [DiamondEuler.rvOneClass_symm_eq_point, ← DiamondEuler.comparison_pointPreimage P]
  change RESAffineLocalization.comparison P.B_Γ
      (Retraction.chartHomogeneousRaw P
        (RVOrdinaryBalancedTensor.comparison P.B_Γ
          (RVOrdinaryBalancedSpecialClasses.pointPreimage P.B_Γ))) = _
  unfold Retraction.chartHomogeneousRaw
  rw [RVT001OrdinaryNormalization.homogeneousRaw_comparison]
  exact RVOrdinaryTensorNormalization.geometric_point P.h00 (Retraction.linearInput (M := M))
    P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
    P.context.nontrivial_definable_gamma

/-- **Remark 2.11** (bounded retraction on `[1]`).

States that `retractionB P` sends the degree-`1` point class `of (rvOneClass P)` to `1` in
`ReducedRESRing P` (`!K RES`). -/
theorem remark_2_11_retractionB_one (P : PaperGround M) :
    retractionB P (of (rvOneClass P)) = 1 := by
  change Retraction.chartBoundedRaw P
      ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm (of (rvOneClass P))) = 1
  rw [DiamondEuler.rvOneClass_symm_eq_point, ← DiamondEuler.comparison_pointPreimage P]
  unfold Retraction.chartBoundedRaw
  rw [RVT001OrdinaryNormalization.boundedRaw_comparison]
  exact RVOrdinaryTensorNormalization.bounded_point P.h00 (Retraction.linearInput (M := M))
    P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
    P.context.nontrivial_definable_gamma

/-- **Remark 2.11** (diamond retraction on `[1]`).

States that `diamondRetraction P` sends the degree-`1` point class `measuredBoundedOneClass P` to
`1` in `ReducedRESRing P` (`!K RES`). -/
theorem remark_2_11_diamondRetraction_one (P : PaperGround M) :
    diamondRetraction P (measuredBoundedOneClass P) = 1 := by
  rw [diagram_2_7_apply, forgetBoundedToOrdinaryRV_one, remark_2_11_retractionB_one]

/-- **Remark 2.11** (non-commutativity of `E_g` with `E^◇`).

Comparing both homomorphisms in `!K RES[[A]^{-1}]` via `algebraMap : !K RES →+* !K RES[[A]^{-1}]`,
`E_g ∘ forget ≠ algebraMap ∘ E^◇` as ring homomorphisms `K μRV^db[*] →+* !K RES[[A]^{-1}]`
(witnessed on `[1]`, where the left-hand side is `[A]^{-1}` and the right-hand side is `1`, and
`[A]^{-1} ≠ 1` in `!K RES[[A]^{-1}]`). -/
theorem remark_2_11_retractionG_ne_diamondRetraction (P : PaperGround M) :
    (retractionG P).comp (forgetBoundedToOrdinaryRV P) ≠
      (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)).comp (diamondRetraction P) := by
  intro heq
  have h1 := RingHom.congr_fun heq (measuredBoundedOneClass P)
  change retractionG P (forgetBoundedToOrdinaryRV P (measuredBoundedOneClass P)) =
    algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
      (diamondRetraction P (measuredBoundedOneClass P)) at h1
  rw [forgetBoundedToOrdinaryRV_one, remark_2_11_retractionG_one,
    remark_2_11_diamondRetraction_one, map_one] at h1
  exact DiamondEuler.reducedRESAffineInv_ne_one P h1

/-- **Remark 2.11** (bundled statement).

Collects the evaluations `E_g([1]) = [A]^{-1}`, `E^◇([1]) = E_b([1]) = 1`, the separation
`[A]^{-1} ≠ 1` in `!K RES[[A]^{-1}]`, and the consequent failure of `E_g` to commute with `E^◇`
(as homomorphisms `K μRV^db[*] →+* !K RES[[A]^{-1}]`). -/
theorem remark_2_11 (P : PaperGround M) :
    retractionG P (of (rvOneClass P)) = Retraction.reducedRESAffineInv P ∧
      diamondRetraction P (measuredBoundedOneClass P) = retractionB P (of (rvOneClass P)) ∧
      retractionB P (of (rvOneClass P)) = 1 ∧
      Retraction.reducedRESAffineInv P ≠ 1 ∧
      (retractionG P).comp (forgetBoundedToOrdinaryRV P) ≠
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)).comp (diamondRetraction P) :=
  ⟨remark_2_11_retractionG_one P,
    (remark_2_11_diamondRetraction_one P).trans (remark_2_11_retractionB_one P).symm,
    remark_2_11_retractionB_one P,
    DiamondEuler.reducedRESAffineInv_ne_one P,
    remark_2_11_retractionG_ne_diamondRetraction P⟩

end MotivicMilnor.Section2
