import MilnorSection4.Remark49Maps

/-!
# Section 4 · Remark 4.9: diagram (4.1), tensor compatibility, and extension of diagram (3.1)

Compares the Section 3 real-Puiseux trace integral `∫_M` and retractions `E_{b,M}`, `E_{g,M}`
(with `M = ℝ⟨⟨t⟩⟩` over `S = ℝ((t))`) with the Section 4 `T`-convex motivic integral `∫^T` and
retractions `E^T_b`, `E^T_g` on `ℝ⟨⟨t⟩⟩` via the vertical maps constructed in
`MilnorSection4.Remark49Maps`:

1. **Left square of diagram (4.1)** (`remark_4_9_left_square`):
   `∫^T ∘ traceVFToTVF = traceRVQuotToTRVQuot ∘ ∫_M`, proved by showing that reading the real trace
   of a lift `𝕃U` yields the `T`-convex lift of the real trace of `U`.
2. **Tensor compatibility** (`traceRVToTRV_psiMTensorGroup`):
   `traceRVToTRV (Ψ_M (x ⊗ y)) = Ψ^T (traceRESToTRES x ⊗ gammaTraceToTGamma y)` for every
   `T : RealPuiseuxTGammaAndPsiData`.
3. **Right squares of diagram (4.1)** (`remark_4_9_right_square_bounded`,
   `remark_4_9_right_square_geometric`):
   conditional on the value-group double-cover identities `χ_b(I_T) = 2^l χ_b(I)` and
   `χ_g(I_T) = 2^l χ_g(I)` in each degree `l`, we deduce
   `E^T_b ∘ traceRVQuotToTRVQuot = reducedRESTraceToTRES ∘ E_{b,M}` and
   `E^T_g ∘ traceRVQuotToTRVQuot = reducedRESTraceAffineLocToTRES ∘ E_{g,M}`.
4. **Pasting with diagram (3.1)** (`remark_4_9_extends_diagram_3_1_bounded`,
   `remark_4_9_extends_diagram_3_1_geometric`):
   composes diagram (4.1) below diagram (3.1) from Section 3's `K VF_*` over `ℝ((t))`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-! ### Part 1: Lifting compatibility and the left square of diagram (4.1) -/

namespace Remark49

/-- The real trace of the lifted VF-object `𝕃U` has the exact same mixed carrier over `puR` as the
`T`-convex object lift of the real trace of `U`. -/
theorem traceVFObj_gammaGroundObjectLift_carrier_eq {k : ℕ}
    (V : GammaGroundRVObject remark49Ground.hc remark49Ground.B_Γ k) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    (traceVFObjToTVF (M₀.vfTraceObj (gammaGroundObjectLiftFinite V))).obj.2.carrier =
      ObjectLift.carrier (traceRVObjToTRV (M₀.rvTraceObj V)).obj := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  let U := (traceRVObjToTRV (M₀.rvTraceObj V)).obj
  apply Set.ext
  intro (a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (ObjectLift.Vars U))
  change (realMixedToAmbient (a .vf) (a .rv) ∈ (gammaGroundObjectLift V).carrier ∧
      realMixedToAmbient (a .vf) (a .rv) ∈ M₀.toTraceSubstructure.mixedPoints k V.arity) ↔
    ∃ s : U.carrier, s.val = a .rv ∧ U.label s = realPuiseuxTCVFStructure.rvMap ∘ a .vf
  constructor
  · rintro ⟨⟨u, hu, hvol⟩, _⟩
    have hu' : u.val = realRVToAmbient ∘ a .rv := hu
    have hs_mem : a .rv ∈ U.carrier :=
      ⟨hu' ▸ u.property, (mem_realPuiseuxRVPoints_iff _).mpr ⟨a .rv, rfl⟩⟩
    refine ⟨⟨a .rv, hs_mem⟩, rfl, ?_⟩
    funext i
    apply realRVToAmbient_injective
    have hlab := congrFun (traceRVObjToTRV_label_ambient (M₀.rvTraceObj V) ⟨a .rv, hs_mem⟩) i
    change realRVToAmbient (U.label ⟨a .rv, hs_mem⟩ i) =
      (V.volume ⟨realRVToAmbient ∘ a .rv, hs_mem.1⟩).val i at hlab
    have hu_eq : (⟨realRVToAmbient ∘ a .rv, hs_mem.1⟩ : V.domain) = u :=
      Subtype.ext hu.symm
    rw [hlab, hu_eq]
    have hvi := congrFun hvol i
    change (V.volume u).val i = DiamondIntegral.Section2.rv remark49Ambient.N (realVFToAmbient (a .vf i)) at hvi
    rw [hvi, ← realRVToAmbient_rv]
    rfl
  · rintro ⟨s, hs, hlab⟩
    have hdom : realRVToAmbient ∘ a .rv ∈ V.domain.carrier := hs ▸ s.property.1
    refine ⟨⟨⟨realRVToAmbient ∘ a .rv, hdom⟩, rfl, ?_⟩,
      (mem_realPuiseuxMixedPoints_iff _).mpr ⟨a .vf, a .rv, rfl⟩⟩
    funext i
    have hlab_amb := congrFun (traceRVObjToTRV_label_ambient (M₀.rvTraceObj V) s) i
    change realRVToAmbient (U.label s i) = (V.volume ⟨realRVToAmbient ∘ s.val, s.property.1⟩).val i at hlab_amb
    have hdom_eq : (⟨realRVToAmbient ∘ a .rv, hdom⟩ : V.domain) =
        ⟨realRVToAmbient ∘ s.val, s.property.1⟩ :=
      Subtype.ext (congrArg (realRVToAmbient ∘ ·) hs.symm)
    rw [hdom_eq, ← hlab_amb]
    have hli := congrFun hlab i
    change U.label s i = rv realPuiseuxValuationRing (a .vf i) at hli
    rw [hli, realRVToAmbient_rv]
    rfl

end Remark49

/-- Compatibility of the vertical trace maps with the lifting maps `𝕃_M` and `𝕃^T` on positive
Grothendieck semirings. -/
theorem traceVFToTVFPlus_comp_liftMapM (I : RealPuiseuxIntegrationAndEulerData) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    traceVFToTVFPlus.comp (liftMapM M₀) =
      (liftClassHom I.liftsRV).comp traceRVToTRVPlus := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  apply positivePresentationHom_ext (traceRVSemiringPresentation M₀)
  rintro ⟨k, T⟩
  obtain ⟨V, rfl⟩ := T.exists_lift
  change traceVFToTVFPlus (liftMapM M₀ (traceRVSemiringClass (M₀.rvTraceObj V))) =
    liftClassHom I.liftsRV (traceRVToTRVPlus (traceRVSemiringClass (M₀.rvTraceObj V)))
  rw [liftMapM_class M₀ V, traceVFToTVFPlus_class, traceRVToTRVPlus_class]
  change fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (traceVFObjToTVF (M₀.vfTraceObj (gammaGroundObjectLiftFinite V))).obj =
    descendWeights realPuiseuxTCVFStructure realPuiseuxOrdFullBase liftObjectClass _
      (objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        ⟨k, (traceRVObjToTRV (M₀.rvTraceObj V)).obj⟩)
  rw [descendWeights_class]
  apply fieldClass_of_iso realPuiseuxTCVFStructure realPuiseuxOrdFullBase
  have hCar := Remark49.traceVFObj_gammaGroundObjectLift_carrier_eq V
  change MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (traceVFObjToTVF (M₀.vfTraceObj (gammaGroundObjectLiftFinite V))).obj.2.carrier
    (ObjectLift.carrier (traceRVObjToTRV (M₀.rvTraceObj V)).obj)
  rw [hCar]
  exact MixedDefinablyEquivalent.refl
    (ObjectLift.definable (traceRVObjToTRV (M₀.rvTraceObj V)).obj)

/-- **Left square of diagram (4.1) (Remark 4.9)**:
the `T`-convex motivic integral `∫^T` commutes with the real-Puiseux trace integral `∫_M`
along the vertical maps `traceVFToTVF` and `traceRVQuotToTRVQuot`. -/
theorem remark_4_9_left_square (I : RealPuiseuxIntegrationAndEulerData) :
    (ringIntegralT I).toRingHom.comp traceVFToTVF =
      traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  have hof (x : TraceVFPositiveSemiring M₀) :
      ((ringIntegralT I).toRingHom.comp traceVFToTVF) (Algebra.GrothendieckAddGroup.of x) =
        (traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom)
          (Algebra.GrothendieckAddGroup.of x) := by
    obtain ⟨u, rfl⟩ := liftMapM_surjective M₀ x
    rw [RingHom.comp_apply, RingHom.comp_apply, traceVFToTVF_of]
    change ringIntegralT I
        (SemiringGroupification.of KPlusTVFStar (traceVFToTVFPlus (liftMapM M₀ u))) =
      traceRVQuotToTRVQuot
        (traceVFIntegral M₀ (Algebra.GrothendieckAddGroup.of (liftMapM M₀ u)))
    rw [traceVFIntegral_liftMapM M₀ u, traceRVQuotToTRVQuot_mk, traceRVToTRV_of]
    have hL := RingHom.congr_fun (traceVFToTVFPlus_comp_liftMapM I) u
    change traceVFToTVFPlus (liftMapM M₀ u) = liftClassHom I.liftsRV (traceRVToTRVPlus u) at hL
    rw [hL]
    exact ringIntegralT_lift I (traceRVToTRVPlus u)
  apply RingHom.ext
  intro z
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  have h1 := ((ringIntegralT I).toRingHom.comp traceVFToTVF).toAddMonoidHom.map_sub
    (Algebra.GrothendieckAddGroup.of a) (Algebra.GrothendieckAddGroup.of b)
  have h2 := (traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom).toAddMonoidHom.map_sub
    (Algebra.GrothendieckAddGroup.of a) (Algebra.GrothendieckAddGroup.of b)
  change ((ringIntegralT I).toRingHom.comp traceVFToTVF).toAddMonoidHom
      (Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b) =
    (traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom).toAddMonoidHom
      (Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b)
  rw [h1, h2]
  exact congrArg₂ (· - ·) (hof a) (hof b)

/-! ### Part 2: Compatibility of the vertical maps with `Ψ_M` and `Ψ^T` -/

namespace Remark49

/-- Every object `U : TGamma k` decomposes in `K₊ TΓ[*]` as the finite sum of the classes of its
tagged pieces. -/
theorem tGammaClass_eq_sum_pieces {k : ℕ} (U : TGamma k) :
    letI : Fintype U.Tag := Fintype.ofFinite U.Tag
    tGammaClass U = ∑ i : U.Tag, tGammaPieceClass (U.piece i) (U.isDefinable i) := by
  letI : Fintype U.Tag := Fintype.ofFinite U.Tag
  let subObj (s : Finset U.Tag) : TGamma k :=
    { Tag := {i : U.Tag // i ∈ s}
      piece := fun i => U.piece i.1
      isDefinable := fun i => U.isDefinable i.1 }
  have hsub : ∀ s : Finset U.Tag,
      tGammaClass (subObj s) = ∑ i ∈ s, tGammaPieceClass (U.piece i) (U.isDefinable i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.empty (subObj ∅)
        ⟨fun p => Finset.notMem_empty p.1.1 p.1.2⟩))
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih]
      let e : (subObj (insert a s)).Points ≃
          ((tGammaSingle (U.piece a) (U.isDefinable a)).sum (subObj s)).Points :=
        { toFun := fun ⟨⟨i, hi⟩, x⟩ =>
            if hia : i = a then ⟨.inl PUnit.unit, ⟨x.1, hia ▸ x.2⟩⟩
            else ⟨.inr ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩, x⟩
          invFun := fun
            | ⟨.inl _, x⟩ => ⟨⟨a, Finset.mem_insert_self a s⟩, x⟩
            | ⟨.inr ⟨i, hi⟩, x⟩ => ⟨⟨i, Finset.mem_insert_of_mem hi⟩, x⟩
          left_inv := fun ⟨⟨i, hi⟩, x⟩ => by
            dsimp only
            split_ifs with hia
            · subst hia; rfl
            · rfl
          right_inv := fun p => by
            rcases p with ⟨t, x⟩
            cases t with
            | inl u =>
              rcases u with ⟨⟩
              dsimp only
              exact dite_eq_left rfl
            | inr i =>
              rcases i with ⟨i, hi⟩
              dsimp only
              have hne : i ≠ a := fun h => ha (h ▸ hi)
              exact dite_eq_right hne }
      have he_eq (i : U.Tag) (hi : i ∈ insert a s) (x : U.piece i) :
          e ⟨⟨i, hi⟩, x⟩ =
            if hia : i = a then ⟨.inl PUnit.unit, ⟨x.1, hia ▸ x.2⟩⟩
            else ⟨.inr ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩, x⟩ := rfl
      have hdef : ∀ (i : (subObj (insert a s)).Tag)
          (j : ((tGammaSingle (U.piece a) (U.isDefinable a)).sum (subObj s)).Tag),
          TGammaDefinable {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
            ∃ (x : (subObj (insert a s)).piece i) (y : _),
              x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ e ⟨i, x⟩ = ⟨j, y⟩} := by
        rintro ⟨i, hi⟩ j
        cases j with
        | inl u =>
          rcases u with ⟨⟩
          by_cases hia : i = a
          · subst hia
            have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
                  ∃ (x : (subObj (insert i s)).piece ⟨i, hi⟩)
                    (y : ((tGammaSingle (U.piece i) (U.isDefinable i)).sum (subObj s)).piece (.inl PUnit.unit)),
                    x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                    e ⟨⟨i, hi⟩, x⟩ = ⟨.inl PUnit.unit, y⟩} =
                {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
                  w ∘ Sum.inl ∈ U.piece i ∧ w ∘ Sum.inl = w ∘ Sum.inr} := by
              ext w
              simp only [Set.mem_ofPred_eq]
              constructor
              · rintro ⟨x, y, hx, hy, hxy⟩
                rw [he_eq, dite_eq_left rfl] at hxy
                have hxy' : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
                exact ⟨hx ▸ x.property, hx.symm.trans (hxy'.trans hy)⟩
              · rintro ⟨hw, heq⟩
                refine ⟨⟨w ∘ Sum.inl, hw⟩, ⟨w ∘ Sum.inl, hw⟩, rfl, heq, ?_⟩
                rw [he_eq, dite_eq_left rfl]
            rw [hEq]
            exact Remark49Maps.tGammaDefinable_diag_on (U.isDefinable i)
          · have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
                  ∃ (x : (subObj (insert a s)).piece ⟨i, hi⟩)
                    (y : ((tGammaSingle (U.piece a) (U.isDefinable a)).sum (subObj s)).piece (.inl PUnit.unit)),
                    x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                    e ⟨⟨i, hi⟩, x⟩ = ⟨.inl PUnit.unit, y⟩} = ∅ := by
              ext w
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨x, y, _, _, hxy⟩
              rw [he_eq, dite_eq_right hia] at hxy
              cases hxy
            rw [hEq]
            exact Remark49Maps.tGammaDefinable_empty_sum k
        | inr j' =>
          rcases j' with ⟨j', hj'⟩
          by_cases hij : i = j'
          · subst hij
            have hne : i ≠ a := fun h => ha (h ▸ hj')
            have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
                  ∃ (x : (subObj (insert a s)).piece ⟨i, hi⟩)
                    (y : ((tGammaSingle (U.piece a) (U.isDefinable a)).sum (subObj s)).piece (.inr ⟨i, hj'⟩)),
                    x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                    e ⟨⟨i, hi⟩, x⟩ = ⟨.inr ⟨i, hj'⟩, y⟩} =
                {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
                  w ∘ Sum.inl ∈ U.piece i ∧ w ∘ Sum.inl = w ∘ Sum.inr} := by
              ext w
              simp only [Set.mem_ofPred_eq]
              constructor
              · rintro ⟨x, y, hx, hy, hxy⟩
                rw [he_eq, dite_eq_right hne] at hxy
                have hxy' : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
                exact ⟨hx ▸ x.property, hx.symm.trans (hxy'.trans hy)⟩
              · rintro ⟨hw, heq⟩
                refine ⟨⟨w ∘ Sum.inl, hw⟩, ⟨w ∘ Sum.inl, hw⟩, rfl, heq, ?_⟩
                rw [he_eq, dite_eq_right hne]
            rw [hEq]
            exact Remark49Maps.tGammaDefinable_diag_on (U.isDefinable i)
          · have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
                  ∃ (x : (subObj (insert a s)).piece ⟨i, hi⟩)
                    (y : ((tGammaSingle (U.piece a) (U.isDefinable a)).sum (subObj s)).piece (.inr ⟨j', hj'⟩)),
                    x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                    e ⟨⟨i, hi⟩, x⟩ = ⟨.inr ⟨j', hj'⟩, y⟩} = ∅ := by
              ext w
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨x, y, _, _, hxy⟩
              rw [he_eq] at hxy
              by_cases hia : i = a
              · rw [dite_eq_left hia] at hxy; cases hxy
              · rw [dite_eq_right hia] at hxy; cases hxy; exact hij rfl
            rw [hEq]
            exact Remark49Maps.tGammaDefinable_empty_sum k
      exact Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.cut _ _ _ ⟨⟨e, hdef⟩⟩))
  have huniv : tGammaClass U = tGammaClass (subObj Finset.univ) := by
    let e : U.Points ≃ (subObj Finset.univ).Points :=
      { toFun := fun ⟨i, x⟩ => ⟨⟨i, Finset.mem_univ i⟩, x⟩
        invFun := fun ⟨i, x⟩ => ⟨i.1, x⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hdef : ∀ (i : U.Tag) (j : (subObj Finset.univ).Tag),
        TGammaDefinable {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
          ∃ (x : U.piece i) (y : (subObj Finset.univ).piece j),
            x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ e ⟨i, x⟩ = ⟨j, y⟩} := by
      rintro i ⟨j, hj⟩
      by_cases hij : i = j
      · subst hij
        have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              ∃ (x : U.piece i) (y : (subObj Finset.univ).piece ⟨i, hj⟩),
                x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ e ⟨i, x⟩ = ⟨⟨i, hj⟩, y⟩} =
            {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              w ∘ Sum.inl ∈ U.piece i ∧ w ∘ Sum.inl = w ∘ Sum.inr} := by
          ext w
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, y, hx, hy, hxy⟩
            have hxy' : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
            exact ⟨hx ▸ x.property, hx.symm.trans (hxy'.trans hy)⟩
          · rintro ⟨hw, heq⟩
            exact ⟨⟨w ∘ Sum.inl, hw⟩, ⟨w ∘ Sum.inl, hw⟩, rfl, heq, rfl⟩
        rw [hEq]
        exact Remark49Maps.tGammaDefinable_diag_on (U.isDefinable i)
      · have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              ∃ (x : U.piece i) (y : (subObj Finset.univ).piece ⟨j, hj⟩),
                x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ e ⟨i, x⟩ = ⟨⟨j, hj⟩, y⟩} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, _, _, _, hxy⟩
          exact hij (congrArg Subtype.val (congrArg Sigma.fst hxy))
        rw [hEq]
        exact Remark49Maps.tGammaDefinable_empty_sum k
    exact Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.iso U (subObj Finset.univ) ⟨⟨e, hdef⟩⟩))
  exact huniv.trans (hsub Finset.univ)

/-- The real-Puiseux counterpart of `rvFamilyTag`: indicator tuple in `RV₀(puR)^N` with `1` at
coordinate `i` and `0` elsewhere. -/
def realFamilyTag {N : ℕ} (i : Fin N) : Fin N → RealPuiseuxRV0 :=
  fun j => if j = i then 1 else 0

theorem realRVToAmbient_realFamilyTag {N : ℕ} (i : Fin N) :
    realRVToAmbient ∘ realFamilyTag i = rvFamilyTag (M := remark49Ambient.N) i := by
  funext j
  apply Subtype.ext
  change (realRVToAmbient (if j = i then 1 else 0)).val =
    (if j = i then ⟨iRVOne, _⟩ else ⟨iRVZero, _⟩ : CanonicalRV.RVSort remark49Ambient.N).val
  by_cases hji : j = i
  · rw [ite_eq_left hji, ite_eq_left hji]
    exact realRVToAmbient_one
  · rw [ite_eq_right hji, ite_eq_right hji]
    exact realRVToAmbient_zero

theorem realFamilyTag_injective {N : ℕ} : Function.Injective (realFamilyTag (N := N)) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  change (if i = i then (1 : RealPuiseuxRV0) else 0) = (if i = j then 1 else 0) at hi
  rw [ite_eq_left rfl, ite_eq_right hij] at hi
  exact (show (1 : RealPuiseuxRV0) ≠ 0 from Option.some_ne_none _) hi

/-- For a single `ℝ((t))`-definable value-group piece `D ⊆ Γ(U)^l`, the real trace of its RV-code
lift `gammaGroundGammaRVCodeLift D` equals `tGammaSharp (realTraceGammaSet D.carrier)`. -/
theorem realTraceRVSet_gammaGroundGammaRVCodeLift {l : ℕ}
    (D : GammaGroundGammaPiece remark49Ground.hc remark49Ground.B_Γ l) :
    realTraceRVSet (gammaGroundGammaRVCodeLift D).domain.carrier =
      tGammaSharp (realTraceGammaSet D.carrier) := by
  rw [tGammaSharp_realTraceGammaSet]
  have heq : {t : Fin l → CanonicalRV.RVSort remark49Ambient.N |
      ∃ hnz : ∀ i, (t i).val ≠ iRVZero, (fun i => Values.gammaOf (t i) (hnz i)) ∈ D.carrier} =
      (gammaGroundGammaRVCodeLift D).domain.carrier := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnz, hD⟩
      let raw : (Fin l × Fin 1) → remark49Ambient.N := fun ij => (t ij.1).val
      have hdom : raw ∈ ((volumeGammaSpace remark49Ground.hc).power (Fin l)).domain := fun i =>
        ⟨(t i).property, hnz i⟩
      have hdec : ((volumeGammaSpace remark49Ground.hc).power (Fin l)).decode ⟨raw, hdom⟩ =
          fun i => Values.gammaOf (t i) (hnz i) := by
        funext i
        apply Subtype.ext
        rfl
      have hmem : (⟨raw, hdom⟩ : ((volumeGammaSpace remark49Ground.hc).power (Fin l)).domain) ∈
          (gammaGroundCodePreimage D).carrier := by
        change ((volumeGammaSpace remark49Ground.hc).power (Fin l)).decode ⟨raw, hdom⟩ ∈ D.carrier
        rw [hdec]
        exact hD
      exact ⟨⟨⟨raw, hdom⟩, hmem⟩, rfl⟩
    · rintro ⟨c, hc⟩
      have hnz : ∀ i, (t i).val ≠ iRVZero := fun i => by
        rw [← hc]
        exact (c.val.property i).2
      refine ⟨hnz, ?_⟩
      have hdec : (fun i => Values.gammaOf (t i) (hnz i)) =
          ((volumeGammaSpace remark49Ground.hc).power (Fin l)).decode c.val := by
        funext i
        apply Subtype.ext
        change Values.vrv (t i) = Values.vrv ⟨c.val.val (i, (0 : Fin 1)), (c.val.property i).1⟩
        congr 1
        apply Subtype.ext
        rw [← hc]
        rfl
      rw [hdec]
      exact c.property
  rw [heq]

/-- Helper: definability of a finite intersection of RV sets. -/
theorem isRVSet_iInter {I J : Type} [Finite J] {D : J → Set (I → RealPuiseuxRV0)}
    (hD : ∀ j, isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase (D j)) :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase (⋂ j, D j) := by
  unfold isRVSet
  have h := SortedDefinableOver.iInter hD
  have hEq : {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (RVVariables I) |
        a .rv ∈ ⋂ j, D j} =
      ⋂ j, {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (RVVariables I) |
        a .rv ∈ D j} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hEq]
  exact h

/-- Helper: definability of a single RV coordinate equality with a constant parameter. -/
theorem isRVSet_coord_eq_const {I : Type} (i : I) (c : RealPuiseuxRV0) :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      {w : I → RealPuiseuxRV0 | w i = c} := by
  let xi : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ RVVariables I s) .rv := .var (.inr i)
  let pc : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ RVVariables I s) .rv :=
    .var (.inl ⟨c, Set.mem_univ _⟩)
  exact ⟨SortedFormula.equal xi pc, fun _ => Iff.rfl⟩

/-- Helper: definability of the fixed-tag subset `{w | w ∘ Fin.castAdd l = t}`. -/
theorem isRVSet_prefix_eq {N l : ℕ} (t : Fin N → RealPuiseuxRV0) :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      {w : Fin (N + l) → RealPuiseuxRV0 | w ∘ Fin.castAdd l = t} := by
  have hEq : {w : Fin (N + l) → RealPuiseuxRV0 | w ∘ Fin.castAdd l = t} =
      ⋂ j : Fin N, {w : Fin (N + l) → RealPuiseuxRV0 | w (Fin.castAdd l j) = t j} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [hEq]
  exact isRVSet_iInter fun j => isRVSet_coord_eq_const (Fin.castAdd l j) (t j)

/-- Helper: definability of equality of two RV coordinates. -/
theorem isRVSet_coord_eq {I : Type} (i j : I) :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      {w : I → RealPuiseuxRV0 | w i = w j} := by
  let xi : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ RVVariables I s) .rv := .var (.inr i)
  let xj : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ RVVariables I s) .rv := .var (.inr j)
  exact ⟨SortedFormula.equal xi xj, fun _ => Iff.rfl⟩

/-- For any `ℝ((t))`-definable value-group object `A ∈ Γ[l]`, the class of the real trace of
`A.rvLift` in `K₊ TRV[*]` equals the sum of the classes `[((A.piece i)_T)^♯]`. -/
theorem traceRVToTRVPlus_gammaObject_rvLift {l : ℕ}
    (A : GammaGroundGammaObject remark49Ground.hc remark49Ground.B_Γ l) :
    traceRVToTRVPlus (traceRVSemiringClass (M₀.rvTraceObj A.rvLift)) =
      ∑ i : Fin A.tags,
        objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          ⟨l, tGammaSharpObject (realTraceGammaSet (A.piece i).carrier)
            (realTraceGammaSet_definable (A.piece i))⟩ := by
  rw [traceRVToTRVPlus_class]
  let U := (traceRVObjToTRV (M₀.rvTraceObj A.rvLift)).obj
  let pieceSet (i : Fin A.tags) : Set (Fin (A.tags + l) → RealPuiseuxRV0) :=
    {w | w ∘ Fin.castAdd l = realFamilyTag i ∧
      w ∘ Fin.natAdd A.tags ∈ tGammaSharp (realTraceGammaSet (A.piece i).carrier)}
  have hdef (i : Fin A.tags) : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase (pieceSet i) :=
    isRVSet_inter (isRVSet_prefix_eq (realFamilyTag i))
      (isRVSet_precomp (Fin.natAdd A.tags) (realTraceGammaSet_definable (A.piece i)))
  have hdisj : Pairwise fun i j : Fin A.tags => Disjoint (pieceSet i) (pieceSet j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    exact hij (realFamilyTag_injective (hwi.1.symm.trans hwj.1))
  have hcov : (⋃ i : Fin A.tags, pieceSet i) = U.carrier := by
    apply Set.ext
    intro (w : Fin (A.tags + l) → RealPuiseuxRV0)
    simp only [Set.mem_iUnion, pieceSet, Set.mem_ofPred_eq]
    change (∃ i : Fin A.tags, w ∘ Fin.castAdd l = realFamilyTag i ∧
        w ∘ Fin.natAdd A.tags ∈ tGammaSharp (realTraceGammaSet (A.piece i).carrier)) ↔
      realRVToAmbient ∘ w ∈ A.rvPieces.rvRealization.carrier ∧
        realRVToAmbient ∘ w ∈ M₀.toTraceSubstructure.rvPoints (A.tags + l)
    constructor
    · rintro ⟨i, hpre, htail⟩
      rw [← realTraceRVSet_gammaGroundGammaRVCodeLift (A.piece i)] at htail
      refine ⟨⟨i, ⟨realRVToAmbient ∘ (w ∘ Fin.natAdd A.tags), htail⟩, ?_⟩,
        (mem_realPuiseuxRVPoints_iff _).mpr ⟨w, rfl⟩⟩
      funext (idx : Fin (A.tags + l))
      refine Fin.addCases (fun (a : Fin A.tags) => ?_) (fun (b : Fin l) => ?_) idx
      · change rvAppend (rvFamilyTag i) (realRVToAmbient ∘ w ∘ Fin.natAdd A.tags) (Fin.castAdd l a) =
          realRVToAmbient (w (Fin.castAdd l a))
        simp only [rvAppend, Fin.append_left]
        rw [← congrFun (realRVToAmbient_realFamilyTag i) a]
        exact congrArg realRVToAmbient (congrFun hpre a).symm
      · change rvAppend (rvFamilyTag i) (realRVToAmbient ∘ w ∘ Fin.natAdd A.tags) (Fin.natAdd A.tags b) =
          realRVToAmbient (w (Fin.natAdd A.tags b))
        simp only [rvAppend, Fin.append_right]
        rfl
    · rintro ⟨⟨(i : Fin A.tags), u, hu⟩, _⟩
      have hu_val : Fin.append (rvFamilyTag i) u.val = realRVToAmbient ∘ w := hu
      refine ⟨i, ?_, ?_⟩
      · funext a
        apply realRVToAmbient_injective
        have ha := congrFun hu_val (Fin.castAdd l a)
        rw [Fin.append_left] at ha
        exact ha.symm.trans (congrFun (realRVToAmbient_realFamilyTag i) a).symm
      · rw [← realTraceRVSet_gammaGroundGammaRVCodeLift (A.piece i)]
        have htail_eq : realRVToAmbient ∘ (w ∘ Fin.natAdd A.tags) = u.val := by
          funext b
          have hb := congrFun hu_val (Fin.natAdd A.tags b)
          rw [Fin.append_right] at hb
          exact hb.symm
        change realRVToAmbient ∘ (w ∘ Fin.natAdd A.tags) ∈ (gammaGroundGammaRVCodeLift (A.piece i)).domain.carrier
        rw [htail_eq]
        exact u.property
  have hpart := objectClass_partition U pieceSet hdef hdisj hcov
  rw [show objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      ⟨l, (traceRVObjToTRV (M₀.rvTraceObj A.rvLift)).obj⟩ =
      objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase ⟨l, U⟩ from rfl, hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
  apply RVRelation.iso
  let D := tGammaSharp (realTraceGammaSet (A.piece i).carrier)
  change RVDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
    (pieceSet i) D
  let e : pieceSet i ≃ D :=
    { toFun := fun w => ⟨w.val ∘ Fin.natAdd A.tags, w.property.2⟩
      invFun := fun s => ⟨Fin.append (realFamilyTag i) s.val, by
        refine ⟨?_, ?_⟩
        · funext a; exact Fin.append_left (realFamilyTag i) s.val a
        · have heq : Fin.append (realFamilyTag i) s.val ∘ Fin.natAdd A.tags = s.val :=
            funext fun b => Fin.append_right (realFamilyTag i) s.val b
          rw [heq]; exact s.property⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext idx
        refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
        · change Fin.append (realFamilyTag i) (w.val ∘ Fin.natAdd A.tags) (Fin.castAdd l a) =
            w.val (Fin.castAdd l a)
          rw [Fin.append_left]
          exact (congrFun w.property.1 a).symm
        · change Fin.append (realFamilyTag i) (w.val ∘ Fin.natAdd A.tags) (Fin.natAdd A.tags b) =
            w.val (Fin.natAdd A.tags b)
          rw [Fin.append_right]
          rfl
      right_inv := fun s => by
        apply Subtype.ext
        funext b
        exact Fin.append_right (realFamilyTag i) s.val b }
  refine ⟨e, ?_⟩
  have hDom : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      {z : Fin (A.tags + l) ⊕ Fin l → RealPuiseuxRV0 | z ∘ Sum.inl ∈ pieceSet i} :=
    isRVSet_precomp Sum.inl (hdef i)
  have hTail : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (⋂ b : Fin l, {z : Fin (A.tags + l) ⊕ Fin l → RealPuiseuxRV0 |
        z (.inl (Fin.natAdd A.tags b)) = z (.inr b)}) :=
    isRVSet_iInter fun b =>
      isRVSet_coord_eq (I := Fin (A.tags + l) ⊕ Fin l) (.inl (Fin.natAdd A.tags b)) (.inr b)
  have hEq : rvGraph (X := CanonicalSort realPuiseuxValuationRing) (fun w : pieceSet i => (e w).val) =
      {a : ∀ s, RVVariables (Fin (A.tags + l) ⊕ Fin l) s → CanonicalSort realPuiseuxValuationRing s |
        a .rv ∈ ({z | z ∘ Sum.inl ∈ pieceSet i} ∩
          ⋂ b : Fin l, {z | z (.inl (Fin.natAdd A.tags b)) = z (.inr b)})} := by
    ext a
    simp only [rvGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨w, hw1, hw2⟩
      refine ⟨show a .rv ∘ Sum.inl ∈ pieceSet i from hw1 ▸ w.property, fun b => ?_⟩
      have h1 := congrFun hw1 (Fin.natAdd A.tags b)
      have h2 := congrFun hw2 b
      exact h1.symm.trans h2
    · rintro ⟨hmem, hcoord⟩
      refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, funext fun b => hcoord b⟩
  rw [hEq]
  exact isRVSet_inter hDom hTail

end Remark49

/-- Compatibility of `gammaTraceToTGammaPlus` with `T.valueFactorPlus` and `gammaTraceToRV M₀`
on positive Grothendieck semirings. -/
theorem valueFactorPlus_comp_gammaTraceToTGammaPlus (T : RealPuiseuxTGammaAndPsiData) :
    T.valueFactorPlus.comp gammaTraceToTGammaPlus =
      traceRVToTRVPlus.comp (gammaTraceToRV M₀) := by
  apply positivePresentationHom_ext (traceGammaSemiringPresentation M₀)
  rintro ⟨l, G⟩
  obtain ⟨A, rfl⟩ := G.exists_lift
  change T.valueFactorPlus (gammaTraceToTGammaPlus (traceGammaSemiringClass (M₀.gammaTraceObj A))) =
    traceRVToTRVPlus (gammaTraceToRV M₀ (traceGammaSemiringClass (M₀.gammaTraceObj A)))
  rw [gammaTraceToTGammaPlus_class, gammaTraceToRV_class M₀ A,
    Remark49.traceRVToTRVPlus_gammaObject_rvLift A]
  have hpiece_eq (i : Fin A.tags) :
      (traceGammaObjToTGamma (M₀.gammaTraceObj A)).piece i =
        realTraceGammaSet (A.piece i).carrier := by
    ext g
    change (signedGammaToAmbient ∘ g ∈ (A.piece i).carrier ∧
        ∀ j, signedGammaToAmbient (g j) ∈ M₀.toTraceSubstructure.gamma) ↔
      signedGammaToAmbient ∘ g ∈ (A.piece i).carrier
    exact ⟨fun h => h.1, fun h => ⟨h, fun j =>
      show signedGammaToAmbient (g j) ∈ (M₀.toTraceSubstructure.gamma : Set _) from
        signedGammaToAmbient_range ▸ ⟨g j, rfl⟩⟩⟩
  have hsum := Remark49.tGammaClass_eq_sum_pieces (traceGammaObjToTGamma (M₀.gammaTraceObj A))
  rw [hsum, Trace.ringHom_map_sum T.valueFactorPlus]
  refine @Fintype.sum_equiv (traceGammaObjToTGamma (M₀.gammaTraceObj A)).Tag (Fin A.tags)
    KPlusTRVStar (Fintype.ofFinite _) (Fin.fintype A.tags) _ (Equiv.refl (Fin A.tags))
    (fun i => T.valueFactorPlus (tGammaPieceClass
      ((traceGammaObjToTGamma (M₀.gammaTraceObj A)).piece i)
      ((traceGammaObjToTGamma (M₀.gammaTraceObj A)).isDefinable i)))
    (fun i => objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      ⟨l, tGammaSharpObject (realTraceGammaSet (A.piece i).carrier)
        (realTraceGammaSet_definable (A.piece i))⟩)
    fun i => ?_
  rw [T.valueFactorPlus_piece]
  apply scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
  apply RVRelation.iso
  exact Remark49Maps.rvDefinablyEquivalent_of_carrier_eq
    ((traceGammaObjToTGamma (M₀.gammaTraceObj A)).isDefinable i)
    (congrArg tGammaSharp (hpiece_eq i))

/-- **Tensor compatibility (Remark 4.9)**:
reading the real trace of `Ψ_M(x ⊗ y)` in `K TRV[*]` agrees with
`Ψ^T(traceRESToTRES x ⊗ gammaTraceToTGamma y)` for all `x ∈ K RES_{M₀}[*]`, `y ∈ K Γ_{M₀}[*]`,
and every `T : RealPuiseuxTGammaAndPsiData`. -/
theorem traceRVToTRV_psiMTensorGroup (T : RealPuiseuxTGammaAndPsiData)
    (x : TraceRESGrothendieckRing M₀) (y : TraceGammaGrothendieckRing M₀) :
    traceRVToTRV (psiMTensorGroup M₀ (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀] y)) =
      T.psiT (traceRESToTRES x ⊗ₜ[KTGammaFinStar] gammaTraceToTGamma y) := by
  rw [T.psiT_tmul]
  have hpure (a : TraceRESPositiveSemiring M₀) (b : TraceGammaPositiveSemiring M₀) :
      traceRVToTRV (psiMTensorGroup M₀
          (Algebra.GrothendieckAddGroup.of a ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
            Algebra.GrothendieckAddGroup.of b)) =
        includeResidueRingHom (traceRESToTRES (Algebra.GrothendieckAddGroup.of a)) *
          T.valueFactor (gammaTraceToTGamma (Algebra.GrothendieckAddGroup.of b)) := by
    rw [psiMTensorGroup_tmul_of, psiMTensor_tmul, traceRVToTRV_of,
      RingHom.map_mul traceRVToTRVPlus,
      RingHom.map_mul (SemiringGroupification.of KPlusTRVStar),
      traceRESToTRES_of, gammaTraceToTGamma_of,
      T.valueFactor_of, includeResidueRingHom, SemiringGroupification.map_of]
    have hL := RingHom.congr_fun includeResidue_comp_traceRESToTRESPlus a
    have hR := RingHom.congr_fun (valueFactorPlus_comp_gammaTraceToTGammaPlus T) b
    change includeResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel
        (traceRESToTRESPlus a) = traceRVToTRVPlus (resTraceToRV M₀ a) at hL
    change T.valueFactorPlus (gammaTraceToTGammaPlus b) =
      traceRVToTRVPlus (gammaTraceToRV M₀ b) at hR
    rw [hL, hR]
  obtain ⟨a₁, a₂, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  obtain ⟨b₁, b₂, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of y
  rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
    RingHom.map_sub (psiMTensorGroup M₀), RingHom.map_sub (psiMTensorGroup M₀),
    RingHom.map_sub (psiMTensorGroup M₀),
    RingHom.map_sub traceRVToTRV, RingHom.map_sub traceRVToTRV, RingHom.map_sub traceRVToTRV,
    hpure a₁ b₁, hpure a₁ b₂, hpure a₂ b₁, hpure a₂ b₂,
    RingHom.map_sub traceRESToTRES, RingHom.map_sub gammaTraceToTGamma,
    RingHom.map_sub includeResidueRingHom]
  have hvf : T.valueFactor (gammaTraceToTGamma (Algebra.GrothendieckAddGroup.of b₁) -
      gammaTraceToTGamma (Algebra.GrothendieckAddGroup.of b₂)) =
      T.valueFactor (gammaTraceToTGamma (Algebra.GrothendieckAddGroup.of b₁)) -
      T.valueFactor (gammaTraceToTGamma (Algebra.GrothendieckAddGroup.of b₂)) :=
    map_sub T.valueFactor _ _
  rw [hvf]
  ring

/-! ### Part 3: Right squares of diagram (4.1) (bounded and geometric) -/

namespace Remark49

/-- Every element of `K₊ Γ_{M₀}[*]` lies in the additive submonoid generated by the classes of
individual `TraceGammaObj M₀ l` objects. -/
theorem mem_addSubmonoid_closure_traceGamma (a : TraceGammaPositiveSemiring M₀) :
    a ∈ AddSubmonoid.closure
      (Set.range fun p : Σ l : ℕ, TraceGammaObj M₀ l => traceGammaSemiringClass p.2) := by
  let S := AddSubmonoid.closure
    (Set.range fun p : Σ l : ℕ, TraceGammaObj M₀ l => traceGammaSemiringClass p.2)
  have h1 : (1 : TraceGammaPositiveSemiring M₀) ∈ S := by
    rw [← traceGammaSemiringClass_unit M₀]
    exact AddSubmonoid.subset_closure ⟨⟨0, TraceGammaObj.unit M₀⟩, rfl⟩
  have hmul_gen : ∀ b ∈ S, ∀ p : Σ l : ℕ, TraceGammaObj M₀ l,
      b * traceGammaSemiringClass p.2 ∈ S := by
    intro b hb p
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hb
    · rintro _ ⟨q, rfl⟩
      rw [← traceGammaSemiringClass_product q.2 p.2]
      exact AddSubmonoid.subset_closure ⟨⟨q.1 + p.1, q.2.product p.2⟩, rfl⟩
    · rw [zero_mul]
      exact S.zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]
      exact S.add_mem hx hy
  have hmul : ∀ {b c : TraceGammaPositiveSemiring M₀}, b ∈ S → c ∈ S → b * c ∈ S := by
    intro b c hb hc
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hc
    · rintro _ ⟨p, rfl⟩
      exact hmul_gen b hb p
    · rw [mul_zero]
      exact S.zero_mem
    · intro x y _ _ hx hy
      rw [mul_add]
      exact S.add_mem hx hy
  let Ssub : Subsemiring (TraceGammaPositiveSemiring M₀) :=
    { carrier := S
      zero_mem' := S.zero_mem
      one_mem' := h1
      add_mem' := fun hx hy => S.add_mem hx hy
      mul_mem' := fun hx hy => hmul hx hy }
  have hsurj : Function.Surjective Ssub.subtype :=
    positivePresentation_surjective_of_generators (traceGammaSemiringPresentation M₀)
      Ssub.subtype (fun p => ⟨⟨traceGammaSemiringClass p.2,
        AddSubmonoid.subset_closure ⟨p, rfl⟩⟩, rfl⟩)
  obtain ⟨⟨b, hb⟩, rfl⟩ := hsurj a
  exact hb

/-- General additive reduction for checking equality of two ring homomorphisms out of
`K RV_{M₀}[*] / (P - 1)` on homogeneous pure tensors `Ψ_M(x ⊗ y)` with `x ∈ K RES_{M₀}[k]` and
`y ∈ K Γ_{M₀}[l]`. -/
theorem rvQuot_ringHom_ext_of_psiM_homogeneous {R : Type*} [CommRing R]
    (f g : (TraceRVGrothendieckRing M₀ ⧸ ispIdealM M₀) →+* R)
    (hgen : ∀ {k l : ℕ} {x : TraceRESGrothendieckRing M₀} {y : TraceGammaGrothendieckRing M₀},
      x ∈ traceRESDegreeSubgroup M₀ k → y ∈ traceGammaDegreeSubgroup M₀ l →
      f (Ideal.Quotient.mk (ispIdealM M₀)
          (psiMTensorGroup M₀ (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀] y))) =
        g (Ideal.Quotient.mk (ispIdealM M₀)
          (psiMTensorGroup M₀ (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀] y)))) :
    f = g := by
  let F : TraceRVGrothendieckRing M₀ →+* R := f.comp (Ideal.Quotient.mk (ispIdealM M₀))
  let G : TraceRVGrothendieckRing M₀ →+* R := g.comp (Ideal.Quotient.mk (ispIdealM M₀))
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro z
  change F z = G z
  obtain ⟨w, rfl⟩ := psiMTensorGroup_surjective M₀ z
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ ih₁ ih₂ =>
    rw [RingHom.map_add (psiMTensorGroup M₀), RingHom.map_add F, RingHom.map_add G, ih₁, ih₂]
  | tmul x y =>
    have hxy_of (a : TraceRESPositiveSemiring M₀) (b : TraceGammaPositiveSemiring M₀) :
        F (psiMTensorGroup M₀
            (Algebra.GrothendieckAddGroup.of a ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
              Algebra.GrothendieckAddGroup.of b)) =
          G (psiMTensorGroup M₀
            (Algebra.GrothendieckAddGroup.of a ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
              Algebra.GrothendieckAddGroup.of b)) := by
      obtain ⟨s, T, rfl⟩ := exists_finset_sum_traceRES M₀ a
      have hsum_x (k : ℕ) (Tk : TraceRESObj M₀ k) :
          F (psiMTensorGroup M₀
              (Algebra.GrothendieckAddGroup.of (traceRESSemiringClass Tk)
                ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
                Algebra.GrothendieckAddGroup.of b)) =
            G (psiMTensorGroup M₀
              (Algebra.GrothendieckAddGroup.of (traceRESSemiringClass Tk)
                ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀]
                Algebra.GrothendieckAddGroup.of b)) := by
        refine AddSubmonoid.closure_induction ?_ ?_ ?_
          (mem_addSubmonoid_closure_traceGamma b)
        · rintro _ ⟨⟨l, I⟩, rfl⟩
          exact hgen (mem_traceRESDegreeSubgroup_of_obj M₀ Tk)
            (mem_traceGammaDegreeSubgroup_of_obj M₀ I)
        · rw [AddMonoidHom.map_zero Algebra.GrothendieckAddGroup.of, TensorProduct.tmul_zero,
            RingHom.map_zero (psiMTensorGroup M₀), RingHom.map_zero F, RingHom.map_zero G]
        · intro b₁ b₂ _ _ ih₁ ih₂
          rw [AddMonoidHom.map_add Algebra.GrothendieckAddGroup.of, TensorProduct.tmul_add,
            RingHom.map_add (psiMTensorGroup M₀), RingHom.map_add F, RingHom.map_add G, ih₁, ih₂]
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, AddMonoidHom.map_zero Algebra.GrothendieckAddGroup.of,
          TensorProduct.zero_tmul,
          RingHom.map_zero (psiMTensorGroup M₀), RingHom.map_zero F, RingHom.map_zero G]
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, AddMonoidHom.map_add Algebra.GrothendieckAddGroup.of,
          TensorProduct.add_tmul,
          RingHom.map_add (psiMTensorGroup M₀), RingHom.map_add F, RingHom.map_add G,
          hsum_x k (T k), ih]
    obtain ⟨a₁, a₂, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
    obtain ⟨b₁, b₂, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of y
    rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
      RingHom.map_sub (psiMTensorGroup M₀), RingHom.map_sub (psiMTensorGroup M₀),
      RingHom.map_sub (psiMTensorGroup M₀),
      RingHom.map_sub F, RingHom.map_sub F, RingHom.map_sub F,
      RingHom.map_sub G, RingHom.map_sub G, RingHom.map_sub G,
      hxy_of a₁ b₁, hxy_of a₁ b₂, hxy_of a₂ b₁, hxy_of a₂ b₂]

end Remark49

/-- **Bounded right square of diagram (4.1) (Remark 4.9)**:
conditional on the value-group double-cover identity `χ_b(I_T) = 2^l χ_b(I)` in each degree `l`,
the bounded `T`-convex retraction `E^T_b` commutes with `E_{b,M₀}` along `traceRVQuotToTRVQuot`
and `reducedRESTraceToTRES`. -/
theorem remark_4_9_right_square_bounded (T : RealPuiseuxTGammaAndPsiData)
    (hχb : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y) :
    T.ETbQuot.comp traceRVQuotToTRVQuot =
      reducedRESTraceToTRES.comp (retractionBM M₀ hdiv₀) := by
  apply Remark49.rvQuot_ringHom_ext_of_psiM_homogeneous
  intro k l x y hx hy
  rw [RingHom.comp_apply, RingHom.comp_apply, traceRVQuotToTRVQuot_mk, T.ETbQuot_mk,
    traceRVToTRV_psiMTensorGroup T x y,
    T.ETb_psiT (traceRESToTRES_mem_graded hx) (gammaTraceToTGamma_mem_graded hy),
    hχb l y hy, retractionBM_psiMTensorGroup M₀ hdiv₀ hx hy,
    RingHom.map_mul reducedRESTraceToTRES, RingHom.map_mul reducedRESTraceToTRES,
    map_intCast reducedRESTraceToTRES, RingHom.map_pow reducedRESTraceToTRES,
    reducedRESTraceToTRES_torus]
  have hres := RingHom.congr_fun reducedRESTraceToTRES_comp_resTraceToReducedRESTrace x
  change reducedRESTraceToTRES (resTraceToReducedRESTrace M₀ x) =
    forgetDegreeRingHom (traceRESToTRES x) at hres
  rw [← hres, zsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  have hpow : (-1 : KTRES) ^ l * (2 : KTRES) ^ l = (-2 : KTRES) ^ l := by
    rw [← mul_pow]
    congr 1
    ring
  calc (-1 : KTRES) ^ l * ((2 : KTRES) ^ l * (chiBM M₀ hdiv₀ y : KTRES)) *
        reducedRESTraceToTRES (resTraceToReducedRESTrace M₀ x)
      = ((-1 : KTRES) ^ l * (2 : KTRES) ^ l) * (chiBM M₀ hdiv₀ y : KTRES) *
        reducedRESTraceToTRES (resTraceToReducedRESTrace M₀ x) := by ring
    _ = (-2 : KTRES) ^ l * (chiBM M₀ hdiv₀ y : KTRES) *
        reducedRESTraceToTRES (resTraceToReducedRESTrace M₀ x) := by rw [hpow]
    _ = (chiBM M₀ hdiv₀ y : KTRES) *
        reducedRESTraceToTRES (resTraceToReducedRESTrace M₀ x) * (-2 : KTRES) ^ l := by ring

/-- **Geometric right square of diagram (4.1) (Remark 4.9)**:
conditional on the value-group double-cover identity `χ_g(I_T) = 2^l χ_g(I)` in each degree `l`,
the geometric `T`-convex retraction `E^T_g` commutes with `E_{g,M₀}` along `traceRVQuotToTRVQuot`
and `reducedRESTraceAffineLocToTRES`. -/
theorem remark_4_9_right_square_geometric (T : RealPuiseuxTGammaAndPsiData)
    (hχg : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y) :
    T.ETgQuot.comp traceRVQuotToTRVQuot =
      reducedRESTraceAffineLocToTRES.comp (retractionGM M₀ hdiv₀) := by
  apply Remark49.rvQuot_ringHom_ext_of_psiM_homogeneous
  intro k l x y hx hy
  rw [RingHom.comp_apply, RingHom.comp_apply, traceRVQuotToTRVQuot_mk, T.ETgQuot_mk,
    traceRVToTRV_psiMTensorGroup T x y,
    T.ETg_psiT (traceRESToTRES_mem_graded hx) (gammaTraceToTGamma_mem_graded hy),
    hχg l y hy, retractionGM_psiMTensorGroup M₀ hdiv₀ hx hy,
    RingHom.map_mul reducedRESTraceAffineLocToTRES,
    RingHom.map_mul reducedRESTraceAffineLocToTRES,
    RingHom.map_mul reducedRESTraceAffineLocToTRES,
    map_intCast reducedRESTraceAffineLocToTRES,
    RingHom.map_pow reducedRESTraceAffineLocToTRES,
    RingHom.map_pow reducedRESTraceAffineLocToTRES,
    reducedRESTraceAffineLocToTRES_algebraMap, reducedRESTraceToTRES_torus,
    reducedRESTraceAffineLocToTRES_inv]
  have hres_loc : reducedRESTraceAffineLocToTRES (resTraceToReducedRESTraceAffineLoc M₀ x) =
      forgetDegreeRingHom (traceRESToTRES x) := by
    change reducedRESTraceAffineLocToTRES
      (algebraMap (ReducedRESTraceRing M₀) (ReducedRESTraceAffineLoc M₀)
        (resTraceToReducedRESTrace M₀ x)) = _
    rw [reducedRESTraceAffineLocToTRES_algebraMap]
    exact RingHom.congr_fun reducedRESTraceToTRES_comp_resTraceToReducedRESTrace x
  rw [← hres_loc, zsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  have hpow : (-2 : KTRES) ^ l * (-1 : KTRES) ^ (k + l) =
      (-1 : KTRES) ^ k * (2 : KTRES) ^ l := by
    rw [pow_add, show (-2 : KTRES) = (-1 : KTRES) * 2 by ring, mul_pow]
    have hsq : (-1 : KTRES) ^ l * (-1 : KTRES) ^ l = 1 := by
      rw [← mul_pow]
      have h1 : (-1 : KTRES) * (-1 : KTRES) = 1 := by ring
      rw [h1, one_pow]
    calc (-1 : KTRES) ^ l * (2 : KTRES) ^ l * ((-1 : KTRES) ^ k * (-1 : KTRES) ^ l)
        = ((-1 : KTRES) ^ l * (-1 : KTRES) ^ l) * ((-1 : KTRES) ^ k * (2 : KTRES) ^ l) := by ring
      _ = 1 * ((-1 : KTRES) ^ k * (2 : KTRES) ^ l) := by rw [hsq]
      _ = (-1 : KTRES) ^ k * (2 : KTRES) ^ l := one_mul _
  calc (-1 : KTRES) ^ k * ((2 : KTRES) ^ l * (chiGM M₀ hdiv₀ y : KTRES)) *
        reducedRESTraceAffineLocToTRES (resTraceToReducedRESTraceAffineLoc M₀ x)
      = (chiGM M₀ hdiv₀ y : KTRES) *
          reducedRESTraceAffineLocToTRES (resTraceToReducedRESTraceAffineLoc M₀ x) *
          ((-1 : KTRES) ^ k * (2 : KTRES) ^ l) := by ring
    _ = (chiGM M₀ hdiv₀ y : KTRES) *
          reducedRESTraceAffineLocToTRES (resTraceToReducedRESTraceAffineLoc M₀ x) *
          ((-2 : KTRES) ^ l * (-1 : KTRES) ^ (k + l)) := by rw [← hpow]
    _ = (chiGM M₀ hdiv₀ y : KTRES) *
          reducedRESTraceAffineLocToTRES (resTraceToReducedRESTraceAffineLoc M₀ x) *
          (-2 : KTRES) ^ l * (-1 : KTRES) ^ (k + l) := by ring

/-! ### Part 4: Full diagram (4.1) and pasting with diagram (3.1) -/

/-- **Full diagram (4.1), bounded version**:
left square, right square, and outer composite
`χ^T_b ∘ traceVFToTVF = reducedRESTraceToTRES ∘ E_{b,M₀} ∘ ∫_{M₀}`. -/
theorem remark_4_9_diagram_bounded (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (hχb : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y) :
    (ringIntegralT I).toRingHom.comp traceVFToTVF =
        traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom ∧
      T.ETbQuot.comp traceRVQuotToTRVQuot =
        reducedRESTraceToTRES.comp (retractionBM M₀ hdiv₀) ∧
      (chiTb I T).comp traceVFToTVF =
        reducedRESTraceToTRES.comp ((retractionBM M₀ hdiv₀).comp (traceVFIntegral M₀).toRingHom) := by
  have hL := remark_4_9_left_square I
  have hR := remark_4_9_right_square_bounded T hχb
  refine ⟨hL, hR, ?_⟩
  unfold chiTb
  rw [RingHom.comp_assoc, hL, ← RingHom.comp_assoc, hR, RingHom.comp_assoc]

/-- **Full diagram (4.1), geometric version**:
left square, right square, and outer composite
`χ^T_g ∘ traceVFToTVF = reducedRESTraceAffineLocToTRES ∘ E_{g,M₀} ∘ ∫_{M₀}`. -/
theorem remark_4_9_diagram_geometric (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (hχg : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y) :
    (ringIntegralT I).toRingHom.comp traceVFToTVF =
        traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom ∧
      T.ETgQuot.comp traceRVQuotToTRVQuot =
        reducedRESTraceAffineLocToTRES.comp (retractionGM M₀ hdiv₀) ∧
      (chiTg I T).comp traceVFToTVF =
        reducedRESTraceAffineLocToTRES.comp
          ((retractionGM M₀ hdiv₀).comp (traceVFIntegral M₀).toRingHom) := by
  have hL := remark_4_9_left_square I
  have hR := remark_4_9_right_square_geometric T hχg
  refine ⟨hL, hR, ?_⟩
  unfold chiTg
  rw [RingHom.comp_assoc, hL, ← RingHom.comp_assoc, hR, RingHom.comp_assoc]

/-- **Diagram (4.1) extending diagram (3.1), bounded version**:
pasting diagram (4.1) below diagram (3.1) from Section 3's `K VF_*` over `ℝ((t))` through
`vfTraceRingHom M₀`, `rvQuotientTraceRingHom M₀`, and `reducedRESTraceQuotient M₀` gives a
commutative pasted rectangle (left pasted square, right pasted square, and full outer composite). -/
theorem remark_4_9_extends_diagram_3_1_bounded (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (hχb : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y) :
    (ringIntegralT I).toRingHom.comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
        (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)).comp
          (theorem_2_4_vfIntegral remark49Ground).toRingHom ∧
      T.ETbQuot.comp (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)) =
        (reducedRESTraceToTRES.comp (reducedRESTraceQuotient M₀)).comp
          (retractionBOnQuotient remark49Ground) ∧
      (chiTb I T).comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
        (reducedRESTraceToTRES.comp (reducedRESTraceQuotient M₀)).comp
          ((retractionBOnQuotient remark49Ground).comp
            (theorem_2_4_vfIntegral remark49Ground).toRingHom) := by
  obtain ⟨h31L, h31R, h31O⟩ := diagram_3_1_bounded M₀ hdiv₀
  obtain ⟨h41L, h41R, h41O⟩ := remark_4_9_diagram_bounded I T hχb
  refine ⟨?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, h41L, RingHom.comp_assoc, h31L, ← RingHom.comp_assoc]
  · rw [← RingHom.comp_assoc, h41R, RingHom.comp_assoc, h31R, ← RingHom.comp_assoc]
  · rw [← RingHom.comp_assoc, h41O, RingHom.comp_assoc, h31O, ← RingHom.comp_assoc]

/-- **Diagram (4.1) extending diagram (3.1), geometric version**:
pasting the `[𝔸]`-inverted diagram (4.1) below the geometric diagram (3.1) from Section 3's
`K VF_*` over `ℝ((t))` gives a commutative pasted rectangle (left pasted square, right pasted
square, and full outer composite). -/
theorem remark_4_9_extends_diagram_3_1_geometric (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (hχg : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y) :
    (ringIntegralT I).toRingHom.comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
        (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)).comp
          (theorem_2_4_vfIntegral remark49Ground).toRingHom ∧
      T.ETgQuot.comp (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)) =
        (reducedRESTraceAffineLocToTRES.comp (reducedRESAffineLocTraceHom M₀)).comp
          (retractionGOnQuotient remark49Ground) ∧
      (chiTg I T).comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
        (reducedRESTraceAffineLocToTRES.comp (reducedRESAffineLocTraceHom M₀)).comp
          ((retractionGOnQuotient remark49Ground).comp
            (theorem_2_4_vfIntegral remark49Ground).toRingHom) := by
  obtain ⟨h31L, h31R, h31O⟩ := diagram_3_1_geometric M₀ hdiv₀
  obtain ⟨h41L, h41R, h41O⟩ := remark_4_9_diagram_geometric I T hχg
  refine ⟨?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, h41L, RingHom.comp_assoc, h31L, ← RingHom.comp_assoc]
  · rw [← RingHom.comp_assoc, h41R, RingHom.comp_assoc, h31R, ← RingHom.comp_assoc]
  · rw [← RingHom.comp_assoc, h41O, RingHom.comp_assoc, h31O, ← RingHom.comp_assoc]

end MotivicMilnor.Section4
