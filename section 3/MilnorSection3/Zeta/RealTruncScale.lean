import MilnorSection3.Zeta.RealTruncGraph
import MilnorSection3.Zeta.RealTruncBounds
import MilnorSection3.Zeta.RealLemma85

/-!
# Section 3 · Changing the scale of a real truncation

Multiplication by a power of the real uniformizer shifts the coefficient indices,
leaves the labels unchanged, and introduces zeros in the low positions.
The corresponding change of RV coordinates is definable over the real ground.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

noncomputable section

open Classical FirstOrder FirstOrder.Language HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section8 DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealTruncScale

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

local notation "C" => DiamondIntegral.Section8.Closed.ambient
private abbrev names := RealParameterDescent.realNames C
private abbrev ground : Set (C).N := closedRealLaurentKummerGround.S

variable {n l : ℕ} (m : ℕ+) (b : Fin n → ℕ) (L : ℕ)

private def index : Fin (Kt b l) → Fin (Kt (bL m b L) l) :=
  εt (bL m b L) l ∘ shiftIdx m b L ∘ (εt b l).symm

private def shiftCode (i : Fin (Kt b l)) (u : Carrier) : Carrier :=
  match (εt b l).symm i with
  | .inl _ => iRVMul u (Sum.inr (rvOfField (tPow L)))
  | .inr _ => u

private theorem rv_tPow_coeff (L : ℕ) : rvOfField (tPow L) = coeffRV (L : ℚ) 1 := by
  have h (z : ℚ) : cf (tPow L) z = if z = (L : ℚ) then 1 else 0 := by
    rw [cf, tPow_coe]
    by_cases hz : z = (L : ℚ)
    · subst z
      rw [coeff_single_same, ite_eq_left rfl]
    · rw [coeff_single_of_ne hz, ite_eq_right hz]
  have hrat : IsRational 1 (tPow L) := by
    intro z hz
    refine ⟨L, ?_⟩
    have he : z = (L : ℚ) := by by_contra hn; exact hz (by rw [h, ite_eq_right hn])
    simpa [zlev] using he
  have hcast (r : ℤ) : zlev 1 r = (r : ℚ) := by simp [zlev]
  have hstart : cf (tPow L) (zlev 1 (L : ℤ)) = 1 := by rw [hcast, h]; simp
  rw [rvOfField_eq_linePoint hrat (L : ℤ) (by rw [hstart]; exact one_ne_zero)
    (fun r hr => by
      rw [hcast, h, ite_eq_right]
      exact (show (r : ℚ) < L by exact_mod_cast hr).ne), hstart, hcast]
  rfl

private theorem coeff_shiftCode (q : ℚ) (z : ℂ) :
    iRVMul (Sum.inr (coeffRV q z) : Carrier) (Sum.inr (rvOfField (tPow L))) =
      Sum.inr (coeffRV (q + L) z) := by
  rw [rv_tPow_coeff]
  have h := congrArg Subtype.val (rvTag_mul (coeffRV q z) (coeffRV (L : ℚ) 1)).symm
  rw [RVOperations.mul_val] at h
  change iRVMul (Sum.inr (coeffRV q z) : Carrier) (Sum.inr (coeffRV (L : ℚ) 1)) =
    Sum.inr (rvMul (coeffRV q z) (coeffRV (L : ℚ) 1)) at h
  rw [h]
  by_cases hz : z = 0
  · subst z
    simp [coeffRV, rvMul]
  · have hn : (1 : ℂ) ≠ 0 := one_ne_zero
    simp only [coeffRV, dite_eq_right hz, dite_eq_right hn]
    change Sum.inr (some ((Multiplicative.ofAdd q, Units.mk0 z hz) *
      (Multiplicative.ofAdd (L : ℚ), Units.mk0 1 hn))) =
      Sum.inr (some (Multiplicative.ofAdd (q + L), Units.mk0 z hz))
    congr 2
    exact Prod.ext rfl (Units.ext (mul_one z))

private theorem shift_apply (p : (Fin n → Ser) × (Fin l → RV)) (i : Fin (Kt b l)) :
    (truncOf m (bL m b L) (scaleP L p) (index m b L i)).val =
      shiftCode b L i (truncOf m b p i).val := by
  unfold index truncOf shiftCode
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases (εt b l).symm i with k | j
  · change Sum.inr (coeffRV (lev m (shiftK m b L k).2)
      (cf (tPow L * p.1 k.1) (lev m (shiftK m b L k).2))) =
      iRVMul (Sum.inr (coeffRV (lev m k.2) (cf (p.1 k.1) (lev m k.2))))
        (Sum.inr (rvOfField (tPow L)))
    have he : lev m (shiftK m b L k).2 = lev m k.2 + L := by
      simp only [shiftK, lev]
      push_cast
      have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
      field_simp
    rw [he, cf_tPow_mul, add_sub_cancel_right, coeff_shiftCode]
  · rfl

private theorem shift_zero (p : (Fin n → Ser) × (Fin l → RV)) (hp : RI m p)
    (i : Fin (Kt (bL m b L) l)) (hi : i ∉ Set.range (index m b L)) :
    (truncOf m (bL m b L) (scaleP L p) i).val = iRVZero := by
  have h : ∀ a : Idx b ⊕ Fin l, shiftIdx m b L a ≠ (εt (bL m b L) l).symm i := by
    intro a ha
    apply hi
    refine ⟨εt b l a, ?_⟩
    simp [index, ha]
  obtain ⟨j, k, hk, hkj⟩ := off_shiftIdx m b L h
  unfold truncOf
  rw [hkj]
  change Sum.inr (coeffRV (lev m k) (cf (tPow L * p.1 j) (lev m k))) = iRVZero
  have he : lev m (k : ℕ) - L < 0 := by
    have hm : (0 : ℚ) < (m : ℕ) := by exact_mod_cast m.pos
    rw [sub_neg, lev, div_lt_iff₀ hm, mul_comm]
    exact_mod_cast hk
  rw [cf_tPow_mul, (hp.1 j).2 _ he]
  simp only [coeffRV]
  rfl

private def shiftRel
    (u : Fin (Kt b l) → CanonicalRV.RVSort Carrier)
    (v : Fin (Kt (bL m b L) l) → CanonicalRV.RVSort Carrier) : Prop :=
  (∀ j, (v (index m b L j)).val = shiftCode b L j (u j).val) ∧
    ∀ i, i ∉ Set.range (index m b L) → (v i).val = iRVZero

private theorem shiftRel_definable :
    (rawRVSpace (M := Carrier) (Kt b l)).RelationDefinable
      (rawRVSpace (M := Carrier) (Kt (bL m b L) l)) names (shiftRel (l := l) m b L) := by
  let P := rawRVSpace (M := Carrier) (Kt b l)
  let Q := rawRVSpace (M := Carrier) (Kt (bL m b L) l)
  let I := Fin (Kt b l) ⊕ Fin (Kt (bL m b L) l)
  have hs (j : Fin (Kt b l)) :
      names.DefinableFun LRV (fun z : I → Carrier => shiftCode b L j (z (.inl j))) := by
    unfold shiftCode
    rcases (εt b l).symm j with k | i
    · exact scalarRVMulCode_definable (Set.DefinableFun.proj LRV)
        (LRV.definableFun_const _ (RealTruncBounds.rv_tPow_realName C L))
    · exact Set.DefinableFun.proj LRV
  have hshift : names.Definable LRV {z : I → Carrier |
      ∀ j, z (.inr (index m b L j)) = shiftCode b L j (z (.inl j))} := by
    convert Set.definable_iInter_of_finite
      (fun j => (Set.DefinableFun.proj (L := LRV) (i := Sum.inr (index m b L j))).ofPred_eq (hs j))
      using 1
    ext z
    simp only [Set.mem_iInter]
    rfl
  have hzero : names.Definable LRV {z : I → Carrier |
      ∀ i, i ∉ Set.range (index (l := l) m b L) → z (.inr i) = iRVZero} := by
    have hz (i : {i : Fin (Kt (bL m b L) l) // i ∉ Set.range (index (l := l) m b L)}) :=
      (Set.DefinableFun.proj (L := LRV) (A := names) (i := (Sum.inr i.val : I))).ofPred_eq
        rawRVZero_constant_definable
    convert Set.definable_iInter_of_finite hz using 1
    ext z
    simp only [Set.mem_iInter]
    exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩
  have h := ((P.definable_domain names).preimage_comp Sum.inl).inter
    (((Q.definable_domain names).preimage_comp Sum.inr).inter (hshift.inter hzero))
  change names.Definable LRV (P.relation Q (shiftRel m b L))
  convert h using 1
  ext z
  change z ∈ (rawRVSpace (M := Carrier) _).relation (rawRVSpace (M := Carrier) _) _ ↔ _
  rw [rawRV_relation_iff]
  change _ ↔ (∃ u, rvValues u = z ∘ Sum.inl) ∧ (∃ v, rvValues v = z ∘ Sum.inr) ∧
    ((∀ j, z (.inr (index m b L j)) = shiftCode b L j (z (.inl j))) ∧
      ∀ i, i ∉ Set.range (index (l := l) m b L) → z (.inr i) = iRVZero)
  constructor
  · rintro ⟨u, v, hv, hu, h⟩
    exact ⟨⟨u, hu⟩, ⟨v, h⟩, fun j => ((congrFun h (index m b L j)).symm.trans (hv.1 j)).trans
      (congrArg (shiftCode b L j) (congrFun hu j)), fun i hi => (congrFun h i).symm.trans (hv.2 i hi)⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, hshift', hzero'⟩
    exact ⟨u, v, ⟨fun j => ((congrFun hv (index m b L j)).trans (hshift' j)).trans
      (congrArg (shiftCode b L j) (congrFun hu j).symm), fun i hi => (congrFun hv i).trans (hzero' i hi)⟩,
      hu, hv⟩

private theorem shiftRel_target_unique {u : Fin (Kt b l) → CanonicalRV.RVSort Carrier}
    {v v' : Fin (Kt (bL m b L) l) → CanonicalRV.RVSort Carrier}
    (h : shiftRel m b L u v) (h' : shiftRel m b L u v') : v = v' := by
  funext i
  apply Subtype.ext
  by_cases hi : i ∈ Set.range (index m b L)
  · obtain ⟨j, rfl⟩ := hi
    exact (h.1 j).trans (h'.1 j).symm
  · exact (h.2 i hi).trans (h'.2 i hi).symm

private theorem shiftRel_source_unique {u u' : Fin (Kt b l) → CanonicalRV.RVSort Carrier}
    {v : Fin (Kt (bL m b L) l) → CanonicalRV.RVSort Carrier}
    (h : shiftRel m b L u v) (h' : shiftRel m b L u' v) : u = u' := by
  funext j
  apply Subtype.ext
  have he := (h.1 j).symm.trans (h'.1 j)
  unfold shiftCode at he
  rcases hj : (εt b l).symm j with k | i
  · rw [hj] at he
    have hNZ : NonzeroRV (Sum.inr (rvOfField (tPow L)) : Carrier) := by
      refine ⟨(rvTag (rvOfField (tPow L))).property, ?_⟩
      rw [rv_tPow_coeff]
      simp only [coeffRV, dite_eq_right one_ne_zero]
      intro hzero
      change (Sum.inr (some _) : Carrier) = Sum.inr (none : RV) at hzero
      cases hzero
    exact AnnularBlowup.rvMul_right_cancel (u j).property (u' j).property hNZ he
  · rwa [hj] at he

/-- The ambient realizations of the truncations at the two scales are isomorphic,
after the cutoff indices shift by `mL`. -/
theorem scale_bijection {X : Set (Fin (n + l) → Carrier)}
    (hX : RationalIntegral m (mixedSet X))
    (U : DefSet (rawRVSpace (M := (C).N) (Kt b l)) ground)
    (V : DefSet (rawRVSpace (M := (C).N) (Kt (bL m b L) l)) ground)
    (hU : RealTruncTransfer.Trace U = fullTruncSet m b (mixedSet X))
    (hV : RealTruncTransfer.Trace V = fullTruncSet m (bL m b L) (mixedSet (scaleRaw L X))) :
    Nonempty (DefinableBijection U V) := by
  have htotal (u : RealTruncTransfer.Trace U) : ∃ v : RealTruncTransfer.Trace V, shiftRel m b L u.val v.val := by
    have hu : u.val ∈ fullTruncSet m b (mixedSet X) := by
      rw [← hU]
      exact u.property
    rw [mem_fullTruncSet_iff] at hu
    obtain ⟨p, hp, hr, he⟩ := hu
    have hq : RI m (scaleP L p) := by
      have h := rationalPoint_scale m L ⟨fun i => (hr.1 i).1, hr.2⟩
      exact ⟨fun i => ⟨h.1 i, rationalIntegral_scale m L hX _
        ((mem_mixedSet_scale' L X p).mpr hp) h.1 i⟩, h.2⟩
    have hv : truncOf m (bL m b L) (scaleP L p) ∈ RealTruncTransfer.Trace V := by
      rw [hV, mem_fullTruncSet_iff]
      exact ⟨_, (mem_mixedSet_scale' L X p).mpr hp, hq, rfl⟩
    exact ⟨⟨_, hv⟩, ⟨fun j => (shift_apply m b L p j).trans
      (congrArg (fun t => shiftCode b L j (t j).val) he).symm, fun i hi => shift_zero m b L p hr i hi⟩⟩
  have hsurj (v : RealTruncTransfer.Trace V) : ∃ u : RealTruncTransfer.Trace U, shiftRel m b L u.val v.val := by
    have hv : v.val ∈ fullTruncSet m (bL m b L) (mixedSet (scaleRaw L X)) := by
      rw [← hV]
      exact v.property
    rw [mem_fullTruncSet_iff] at hv
    obtain ⟨q, hq, hr, he⟩ := hv
    let p := unscaleP L q
    have hp : p ∈ mixedSet X := (mem_mixedSet_scale L X q).mp hq
    have h : RationalPoint m p := rationalPoint_unscale m L ⟨fun i => (hr.1 i).1, hr.2⟩
    have hr' : RI m p := ⟨fun i => ⟨h.1 i, hX p hp h.1 i⟩, h.2⟩
    have hu : truncOf m b p ∈ RealTruncTransfer.Trace U := by
      rw [hU, mem_fullTruncSet_iff]
      exact ⟨p, hp, hr', rfl⟩
    have he' : v.val = truncOf m (bL m b L) (scaleP L p) := by
      rw [he, show scaleP L p = q from scaleP_unscaleP L q]
    exact ⟨⟨_, hu⟩, ⟨fun j => (congrArg (fun t => (t (index m b L j)).val) he').trans
      (shift_apply m b L p j), fun i hi =>
      (congrArg (fun t => (t i).val) he').trans (shift_zero m b L p hr' i hi)⟩⟩
  let f := fun u => (htotal u).choose
  have hF (u : RealTruncTransfer.Trace U) : shiftRel m b L u.val (f u).val :=
    (htotal u).choose_spec
  have hbij : Function.Bijective f := by
    constructor
    · intro u u' he
      exact Subtype.ext (shiftRel_source_unique m b L (hF u) (he ▸ hF u'))
    · intro v
      obtain ⟨u, hu⟩ := hsurj v
      exact ⟨u, Subtype.ext (shiftRel_target_unique m b L (hF u) hu)⟩
  obtain ⟨R, hR, htrace⟩ := RealTruncGraph.lift_relation (shiftRel m b L) (shiftRel_definable (l := l) m b L)
  refine RealTruncTransfer.exists_bijection_of_trace U V R hR f hbij fun u hu v _ => ?_
  exact (htrace u v).trans ⟨fun h => ⟨⟨u, hu⟩, rfl, shiftRel_target_unique m b L (hF ⟨u, hu⟩) h⟩,
    fun ⟨a, ha, hb⟩ => ha ▸ hb ▸ hF a⟩

/-- Moving the VF scale by `L` multiplies the normalized class by the inverse affine-line
power `n m L`. The underlying RV truncations are isomorphic by shifting the coefficients. -/
theorem scale_compare (A : DefSet (rawMixedSpace (M := (C).N) n l) ground)
    (hX : RationalIntegral m (mixedSet (RealTruncation.trace A)))
    (hA : Invariant m b (mixedSet (RealTruncation.trace A)))
    (hB : Invariant m (bL m b L) (mixedSet
      (RealTruncation.trace (RealTruncBounds.scaleDefSet C L A))))
    (hRA : RVSupportDoublyBounded A.carrier)
    (hRB : RVSupportDoublyBounded (RealTruncBounds.scaleDefSet C L A).carrier) :
    normalizedTruncClass m (bL m b L) (RealTruncBounds.scaleDefSet C L A) hB hRB =
      normalizedTruncClass m b A hA hRA *
        Retraction.reducedRESAffineInv closedRealLaurentKummerGround.toPaperGround ^ (n * ((m : ℕ) * L)) := by
  let B := RealTruncBounds.scaleDefSet C L A
  let U := realTruncObject m b A hA hRA
  let V := realTruncObject m (bL m b L) B hB hRB
  have hu : RealTruncTransfer.Trace U = fullTruncSet m b (mixedSet (RealTruncation.trace A)) := by
    ext u
    exact realTruncObject_mem_trace m b A hA hRA u
  have hv : RealTruncTransfer.Trace V =
      fullTruncSet m (bL m b L) (mixedSet (scaleRaw L (RealTruncation.trace A))) := by
    rw [show mixedSet (scaleRaw L (RealTruncation.trace A)) =
      mixedSet (RealTruncation.trace B) from (RealTruncBounds.scaleDefSet_trace C L A).symm]
    ext u
    exact realTruncObject_mem_trace m (bL m b L) B hB hRB u
  obtain ⟨he⟩ := scale_bijection m b L hX U V hu hv
  have hc := RealRESClasses.reducedClass_bijection closedRealLaurentKummerGround.toPaperGround U V
    (RealLemma85.finiteValues m b A hA hRA) (RealLemma85.finiteValues m (bL m b L) B hB hRB) he
  unfold normalizedTruncClass
  rw [← hc, sum_bL, _root_.pow_add, mul_assoc]

end MotivicMilnor.Section3.RealTruncScale
