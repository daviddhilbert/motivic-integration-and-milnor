import MilnorSection4.ComplexPairs
import MilnorSection4.TConvexIntegral
import MilnorSection3.Examples.Example322Partition
import FubiniTheorems.Prerequisites.Grothendieck.RESGammaWeightFiniteness

/-! The real coordinates and the finite value support of complex residue lifts. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

noncomputable section

open Classical FirstOrder FirstOrder.Language HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4.Lemma422

private abbrev P := closedPuiseuxPaperGround
private abbrev ambient := DiamondIntegral.Section8.Closed.ambient
private abbrev O := realPuiseuxValuationRing

/-- The values of the label of a residue object form a finite set in each coordinate. -/
theorem residue_label_values_finite {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k)
    (i : Fin k) : (Set.range fun a : A.obj.domain => Values.vrv ((A.obj.volume a).val i)).Finite := by
  let C := gammaGroundRESUnitChart P.h00 A
  let w : GammaGroundVolumeForm P.hc P.B_Γ A.obj.domain :=
    (fullGammaFunctionMap (fun γ : Fin k → Values.Gamma (M := ambient.N) => γ i)
      (FullGammaFunction.proj _ i)).comp A.obj.labelValueMap
  let w' := w.comp C.bijection.symm.map
  have hf := (gammaGroundRESUnit_gamma_weight_finite_named (B := P.B_Γ)
    P.context.uncountable.le P.hs P.h00 P.context.small_real P.context.small_gamma
    C.native C.finite_values w').1.image Subtype.val
  apply hf.subset
  rintro _ ⟨a, rfl⟩
  have hmap := C.bijection.map.inverse_apply C.bijection.bijective a
  refine ⟨(w' (C.bijection.map a)).val, ⟨_, rfl⟩, ?_⟩
  change ((w (C.bijection.symm.map (C.bijection.map a))).val).val = _
  rw [show C.bijection.symm.map (C.bijection.map a) = a from hmap]
  exact congrArg Subtype.val (A.obj.labelValueMap_value a i)

/-- Taking the leading term commutes with the embedding of the Puiseux model. -/
theorem ambientRVOfNormal_rvOfField (c : ComplexPuiseux) :
    ComplexPairs.ambientRVOfNormal ambient (rvOfField c) =
      CanonicalRV.encodedRv (ambientComplexPuiseuxHom ambient c) :=
  RealGround.ambientComplexPuiseuxRVEquiv_rvOfField ambient c

/-- A nonzero pair of leading terms determines the full complex RV fibre.
A vanishing coordinate imposes a strict valuation bound given by the other coordinate. -/
theorem pair_rv_fibre (a b : RealPuiseux) (p q : RealPuiseuxRV0)
    (hne : p ≠ 0 ∨ q ≠ 0)
    (hval : p ≠ 0 → q ≠ 0 → unsignedValue O p = unsignedValue O q) :
    rvComplexToRealPair (rvOfField (pairToComplexPuiseux (a, b))) = (p, q) ↔
      (if p = 0 then O.valuation a < unsignedValue O q else rv O a = p) ∧
      (if q = 0 then O.valuation b < unsignedValue O p else rv O b = q) := by
  have hv (x y : RealPuiseux) :
      (x : HahnSeries ℚ ℝ).orderTop < (y : HahnSeries ℚ ℝ).orderTop ↔
        O.valuation y < O.valuation x := by
    simpa only [not_le] using not_congr (ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le y x)
  simp only [rvComplexToRealPair_rv_eq, hv]
  by_cases hp : p = 0
  · subst p
    have hq : q ≠ 0 := hne.resolve_left (not_not_intro rfl)
    rw [ite_eq_left rfl, ite_eq_right hq]
    by_cases hab : O.valuation a < O.valuation b
    · simp only [ite_eq_right hab.not_gt, ite_eq_left hab, Prod.mk.injEq, true_and]
      constructor
      · intro h
        exact ⟨by simpa only [← h, unsignedValue_rv] using hab, h⟩
      · exact And.right
    · by_cases hba : O.valuation b < O.valuation a
      · simp only [ite_eq_left hba, Prod.mk.injEq]
        constructor
        · exact fun h => (hq h.2.symm).elim
        · rintro ⟨ha, h⟩
          exact (hab (by simpa only [← h, unsignedValue_rv] using ha)).elim
      · rw [ite_eq_right hba, ite_eq_right hab]
        constructor
        · intro h
          have ha : rv O a = _ := congrArg Prod.fst h
          have hb : rv O b = _ := congrArg Prod.snd h
          have hzero := (rv_eq_zero_iff O).mp ha
          have he := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
          rw [hzero, map_zero, ← unsignedValue_rv O b, hb] at he
          exact (hq (by simpa only [map_eq_zero] using he.symm)).elim
        · rintro ⟨ha, h⟩
          exact (hab (by simpa only [← h, unsignedValue_rv] using ha)).elim
  · by_cases hq : q = 0
    · subst q
      rw [ite_eq_right hp, ite_eq_left rfl]
      by_cases hba : O.valuation b < O.valuation a
      · simp only [ite_eq_left hba, Prod.mk.injEq, and_true]
        constructor
        · intro h
          exact ⟨h, by simpa only [← h, unsignedValue_rv] using hba⟩
        · exact And.left
      · by_cases hab : O.valuation a < O.valuation b
        · simp only [ite_eq_right hba, ite_eq_left hab, Prod.mk.injEq]
          constructor
          · exact fun h => (hp h.1.symm).elim
          · rintro ⟨h, hb⟩
            exact (hba (by simpa only [← h, unsignedValue_rv] using hb)).elim
        · rw [ite_eq_right hba, ite_eq_right hab]
          constructor
          · intro h
            have ha : rv O a = _ := congrArg Prod.fst h
            have hb : rv O b = _ := congrArg Prod.snd h
            have hzero := (rv_eq_zero_iff O).mp hb
            have he := le_antisymm (le_of_not_gt hab) (le_of_not_gt hba)
            rw [hzero, map_zero, ← unsignedValue_rv O a, ha] at he
            exact (hp (by simpa only [map_eq_zero] using he.symm)).elim
          · rintro ⟨h, hb⟩
            exact (hba (by simpa only [← h, unsignedValue_rv] using hb)).elim
    · rw [ite_eq_right hp, ite_eq_right hq]
      by_cases hba : O.valuation b < O.valuation a
      · rw [ite_eq_left hba, Prod.mk.injEq]
        constructor
        · exact fun h => (hq h.2.symm).elim
        · rintro ⟨ha, hb⟩
          apply False.elim
          apply hba.ne
          rw [← unsignedValue_rv O a, ← unsignedValue_rv O b, ha, hb, hval hp hq]
      · by_cases hab : O.valuation a < O.valuation b
        · rw [ite_eq_right hba, ite_eq_left hab, Prod.mk.injEq]
          constructor
          · exact fun h => (hp h.1.symm).elim
          · rintro ⟨ha, hb⟩
            apply False.elim
            apply hab.ne
            rw [← unsignedValue_rv O a, ← unsignedValue_rv O b, ha, hb, hval hp hq]
        · rw [ite_eq_right hba, ite_eq_right hab, Prod.mk.injEq]


/-- The common radius value of the nonzero entries of an interpreted complex leading term. -/
def leadingPairValue (r : PuiseuxOriginal.RV) : O.ValueGroup :=
  max (unsignedValue O (rvComplexToRealPair r).1) (unsignedValue O (rvComplexToRealPair r).2)

private def dominant (a b : RealPuiseux) : RealPuiseux :=
  if O.valuation a < O.valuation b then b else a

private theorem leadingPairValue_rv (a b : RealPuiseux) :
    leadingPairValue (rvOfField (pairToComplexPuiseux (a, b))) = O.valuation (dominant a b) := by
  have hv (x y : RealPuiseux) :
      (x : HahnSeries ℚ ℝ).orderTop < (y : HahnSeries ℚ ℝ).orderTop ↔
        O.valuation y < O.valuation x := by
    simpa only [not_le] using not_congr (ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le y x)
  simp only [leadingPairValue, dominant, rvComplexToRealPair_rv_eq, hv]
  by_cases hba : O.valuation b < O.valuation a
  · simp [hba, hba.not_gt]
  · by_cases hab : O.valuation a < O.valuation b
    · simp [hba, hab]
    · simpa [hba, hab] using le_of_not_gt hab

private theorem orderTop_dominant (a b : RealPuiseux) :
    ((dominant a b : RealPuiseux) : HahnSeries ℚ ℝ).orderTop =
      (pairToComplexPuiseux (a, b) : HahnSeries ℚ ℂ).orderTop := by
  rw [complexPuiseux_orderTop_pair]
  unfold dominant
  split_ifs with h
  · exact (min_eq_right ((ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le b a).mpr h.le)).symm
  · exact (min_eq_left ((ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le a b).mpr
      (le_of_not_gt h))).symm

/-- The radius value is a function of the ambient complex value alone. -/
theorem leadingPairValue_eq_of_vrv_eq {r s : PuiseuxOriginal.RV}
    (h : Values.vrv (ComplexPairs.ambientRVOfNormal ambient r) =
      Values.vrv (ComplexPairs.ambientRVOfNormal ambient s)) :
    leadingPairValue r = leadingPairValue s := by
  obtain ⟨c, rfl⟩ := RealGround.rvOfField_surjective r
  obtain ⟨d, rfl⟩ := RealGround.rvOfField_surjective s
  rw [ambientRVOfNormal_rvOfField, ambientRVOfNormal_rvOfField] at h
  change Values.vfValueHom (ambientComplexPuiseuxHom ambient c) =
    Values.vfValueHom (ambientComplexPuiseuxHom ambient d) at h
  have hv := Examples.Example322Partition.ambientComplexPuiseuxHom_vfValueHom_le_iff ambient
  have he := le_antisymm ((hv c d).mp h.le) ((hv d c).mp h.ge)
  obtain ⟨⟨a, b⟩, rfl⟩ := complexPuiseuxEquivPair.symm.surjective c
  obtain ⟨⟨a', b'⟩, rfl⟩ := complexPuiseuxEquivPair.symm.surjective d
  change (pairToComplexPuiseux (a, b) : HahnSeries ℚ ℂ).orderTop =
    (pairToComplexPuiseux (a', b') : HahnSeries ℚ ℂ).orderTop at he
  rw [← orderTop_dominant, ← orderTop_dominant] at he
  change leadingPairValue (rvOfField (pairToComplexPuiseux (a, b))) =
    leadingPairValue (rvOfField (pairToComplexPuiseux (a', b')))
  rw [leadingPairValue_rv, leadingPairValue_rv]
  exact le_antisymm
    ((ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le _ _).mp he.ge)
    ((ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le _ _).mp he.le)

end MotivicMilnor.Section4.Lemma422
