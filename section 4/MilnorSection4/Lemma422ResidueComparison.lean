import MilnorSection4.ComplexResidueObjects
import MilnorSection4.Lemma422Generators
import MilnorSection4.Lemma422ResidueLifts
import MilnorSection4.Lemma422Tubes
import Section2.RVMonomials

/-! Comparing the interpretations of residue objects and their valued-field lifts. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4.Lemma422

open ComplexPairs ComplexResidue Lemma422Tubes

private abbrev P := closedPuiseuxPaperGround
private abbrev ambient := DiamondIntegral.Section8.Closed.ambient
private abbrev O := realPuiseuxValuationRing
private abbrev M := realPuiseuxTCVFStructure
private abbrev B := realPuiseuxOrdFullBase
private abbrev RV := RealPuiseuxRV0

private abbrev tags {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) :=
  interpRVSet ambient A.obj.domain.carrier

private def normalTag {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) :
    Fin A.obj.arity → PuiseuxOriginal.RV :=
  Classical.choose x.property

private theorem normalTag_embed {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) :
    rvTupleEmbed A.obj.arity (normalTag A x) = x.val :=
  (Classical.choose_spec x.property).2

private def ambientTag {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) :
    A.obj.domain :=
  ⟨ambientRVOfNormal ambient ∘ normalTag A x, (Classical.choose_spec x.property).1⟩

private theorem ambientTag_injective {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) :
    Function.Injective (ambientTag A) := by
  intro x y he
  apply Subtype.ext
  rw [← normalTag_embed A x, ← normalTag_embed A y]
  congr 1
  funext i
  exact ambientRVOfNormal_injective ambient (congrFun (congrArg Subtype.val he) i)

private theorem exists_normalLabel {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) :
    ∃ t : Fin k → PuiseuxOriginal.RV, (ambientRVOfNormal ambient ∘ t) = (A.obj.volume (ambientTag A x)).val := by
  let H := ambientComplexPuiseuxHenselianSubstructure ambient
  have hx := (puiseuxRVTrace_iff ambient (ambientTag A x).val).mpr ⟨normalTag A x, rfl⟩
  exact (puiseuxRVTrace_iff ambient _).mp (H.map_rv_mem_trace A.obj.volume (ambientTag A x) hx)

private def normalLabel {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) :
    Fin k → PuiseuxOriginal.RV :=
  Classical.choose (exists_normalLabel A x)

private theorem normalLabel_ambient {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) :
    ambientRVOfNormal ambient ∘ normalLabel A x = (A.obj.volume (ambientTag A x)).val :=
  Classical.choose_spec (exists_normalLabel A x)

private def label {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) :
    Fin (2 * k) → RV :=
  rvTupleEmbed k (normalLabel A x)

private theorem label_finite {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (y : Fin (2 * k) → RV) :
    (label A ⁻¹' {y}).Finite := by
  by_cases h : (label A ⁻¹' {y}).Nonempty
  · obtain ⟨x, hx⟩ := h
    apply ((A.obj.finite (A.obj.volume (ambientTag A x))).preimage (ambientTag_injective A).injOn).subset
    intro z hz
    change A.obj.volume (ambientTag A z) = A.obj.volume (ambientTag A x)
    have he : normalLabel A z = normalLabel A x :=
      rvTupleEmbed_injective k ((Set.mem_singleton_iff.mp hz).trans (Set.mem_singleton_iff.mp hx).symm)
    apply Subtype.ext
    rw [← normalLabel_ambient A z, ← normalLabel_ambient A x, he]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

private theorem label_graph {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) :
    SortedDefinableOver M B.carrier (rvGraph (label A)) := by
  have h := interpRVSet_packed_definable ambient A.obj.volume.graphSet
  change SortedDefinableOver M B.carrier {a | a .rv ∈ _} at h
  convert h using 1
  ext a
  change (∃ x : tags A, x.val = a .rv ∘ Sum.inl ∧ label A x = a .rv ∘ Sum.inr) ↔ _
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨normalTag A x, normalLabel A x,
      ⟨ambientTag A x, rfl, (normalLabel_ambient A x).symm⟩, (normalTag_embed A x).trans hx, hy⟩
  · rintro ⟨t, p, ⟨u, hu, hp⟩, ht, hpr⟩
    change u.val = ambientRVOfNormal ambient ∘ t at hu
    have hut : (ambientRVOfNormal ambient ∘ t) ∈ A.obj.domain.carrier := by
      rw [← hu]
      exact u.property
    let x : tags A := ⟨rvTupleEmbed A.obj.arity t, ⟨t, hut, rfl⟩⟩
    have he : ambientTag A x = u := by
      apply Subtype.ext
      have htx : normalTag A x = t := rvTupleEmbed_injective _ (normalTag_embed A x)
      change (ambientRVOfNormal ambient ∘ normalTag A x) = u.val
      rw [htx]
      exact hu.symm
    refine ⟨x, ht, ?_⟩
    rw [← hpr]
    unfold label
    congr 1
    funext i
    apply ambientRVOfNormal_injective ambient
    have hvol : (A.obj.volume (ambientTag A x)).val = ambientRVOfNormal ambient ∘ p := by
      rw [he]
      exact hp
    exact (congrFun (normalLabel_ambient A x) i).trans (congrFun hvol i)

private theorem normalLabel_ne_zero {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k)
    (x : tags A) (i : Fin k) : normalLabel A x i ≠ none := by
  intro h
  have he := congrFun (normalLabel_ambient A x) i
  change ambientRVOfNormal ambient (normalLabel A x i) = _ at he
  rw [h, ← rvOfField_zero, ambientRVOfNormal_rvOfField, map_zero] at he
  apply A.obj.nonzero (ambientTag A x) i
  rw [← he]
  exact (CanonicalRV.encodedRv_zero_iff _).mpr rfl

private theorem normalLabel_pair_ne_zero {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k)
    (x : tags A) (i : Fin k) :
    (rvComplexToRealPair (normalLabel A x i)).1 ≠ 0 ∨
      (rvComplexToRealPair (normalLabel A x i)).2 ≠ 0 := by
  by_contra! h
  apply normalLabel_ne_zero A x i
  exact rvComplexToRealPair_injective (Prod.ext h.1 h.2)

private theorem normalLabel_pair_value {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k)
    (x : tags A) (i : Fin k) :
    let r := rvComplexToRealPair (normalLabel A x i)
    r.1 ≠ 0 → r.2 ≠ 0 → unsignedValue O r.1 = unsignedValue O r.2 := by
  intro r h₁ h₂
  have h := (mem_range_rvComplexToRealPair_iff r).mp ⟨normalLabel A x i, rfl⟩
  exact (h.resolve_left h₁).resolve_left h₂

private def half {k : ℕ} (j : Fin (2 * k)) : Fin k := ⟨j.val / 2, by omega⟩

private def representative (v : O.ValueGroup) : RealPuiseux :=
  Classical.choose (O.valuation_surjective v)

private theorem representative_value (v : O.ValueGroup) : O.valuation (representative v) = v :=
  Classical.choose_spec (O.valuation_surjective v)

private def center {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) (j : Fin (2 * k)) :
    RealPuiseux :=
  representative (leadingPairValue (normalLabel A x (half j)))

private theorem center_ne_zero {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k)
    (x : tags A) (j : Fin (2 * k)) : center A x j ≠ 0 := by
  intro h
  have he := representative_value (leadingPairValue (normalLabel A x (half j)))
  change O.valuation (center A x j) = _ at he
  rw [h, map_zero] at he
  have hmax := max_le_iff.mp he.ge
  rcases normalLabel_pair_ne_zero A x (half j) with h₁ | h₂
  · exact h₁ (map_eq_zero _ |>.mp (le_antisymm hmax.1 zero_le))
  · exact h₂ (map_eq_zero _ |>.mp (le_antisymm hmax.2 zero_le))

private theorem center_finite {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (j : Fin (2 * k)) :
    (Set.range fun x : tags A => center A x j).Finite := by
  let i := half j
  let f (v : Values.GammaTop (M := ambient.N)) : RealPuiseux :=
    if h : ∃ r, Values.vrv (ambientRVOfNormal ambient r) = v then
      representative (leadingPairValue (Classical.choose h)) else 0
  apply ((residue_label_values_finite A i).image f).subset
  rintro _ ⟨x, rfl⟩
  let r := normalLabel A x i
  have hr : ambientRVOfNormal ambient r = (A.obj.volume (ambientTag A x)).val i :=
    congrFun (normalLabel_ambient A x) i
  have he : ∃ s, Values.vrv (ambientRVOfNormal ambient s) =
      Values.vrv ((A.obj.volume (ambientTag A x)).val i) := ⟨r, congrArg Values.vrv hr⟩
  refine ⟨_, ⟨ambientTag A x, rfl⟩, ?_⟩
  change f (Values.vrv ((A.obj.volume (ambientTag A x)).val i)) = center A x j
  simp only [f, dite_eq_left he]
  exact congrArg representative (leadingPairValue_eq_of_vrv_eq
    ((Classical.choose_spec he).trans (congrArg Values.vrv hr).symm))

private theorem radius_eq_iff {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A) (i : Fin k)
    (v : O.ValueGroup) (hv : v ≠ 0) :
    leadingPairValue (normalLabel A x i) = v ↔
      unsignedValue O (label A x ⟨2 * i.val, by omega⟩) = v ∨
      unsignedValue O (label A x ⟨2 * i.val + 1, by omega⟩) = v := by
  rw [label, rvTupleEmbed_fst, rvTupleEmbed_snd]
  unfold leadingPairValue
  generalize hp : rvComplexToRealPair (normalLabel A x i) = p
  have hpair := normalLabel_pair_value A x i
  rw [hp] at hpair
  by_cases h₁ : p.1 = 0
  · simp [h₁, Ne.symm hv]
  · by_cases h₂ : p.2 = 0
    · simp [h₂, Ne.symm hv]
    · rw [hpair h₁ h₂, max_self, or_self]

private theorem unsigned_fiber {n : ℕ} (i : Fin n) (c : RealPuiseux) :
    SortedDefinableOver M B.carrier
      {a : SortedAssignment (CanonicalSort O) (RVVariables (Fin n)) |
        unsignedValue O (a .rv i) = O.valuation c} := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI := residueLinearOrder O realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue O) := standardStructure (Residue O)
  unfold M realPuiseuxTCVFStructure
  simpa only [Fin.forall_fin_one, unsignedValue_rv] using
    definable_unsigned_value_fiber O realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow
      (Var := RVVariables (Fin n)) (A := B.carrier) (fun _ : Fin 1 => i) (fun _ => ⟨rv O c, Set.mem_univ _⟩)

private theorem center_fiber {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k)
    (j : Fin (2 * k)) (c : RealPuiseux) :
    isRVSet M B {r | ∃ x : tags A, x.val = r ∧ center A x j = c} := by
  by_cases h : c ∈ Set.range (fun x : tags A => center A x j)
  · obtain ⟨x₀, hx₀⟩ := h
    have hc : c ≠ 0 := hx₀ ▸ center_ne_zero A x₀ j
    let i := half j
    have he (x : tags A) : center A x j = c ↔ leadingPairValue (normalLabel A x i) = O.valuation c := by
      constructor
      · intro h
        rw [← h, center, representative_value]
      · intro h
        change representative (leadingPairValue (normalLabel A x i)) = c
        rw [h, ← hx₀]
        exact congrArg representative (representative_value (leadingPairValue (normalLabel A x₀ i)))
    have hg : DefinableRelation M B.carrier
        (U := RVVariables (Fin (2 * A.obj.arity))) (V := RVVariables (Fin (2 * k)))
        (fun a b => ∃ x : tags A, x.val = a .rv ∧ label A x = b .rv) := by
      let f : ∀ s, RVVariables (Fin (2 * A.obj.arity) ⊕ Fin (2 * k)) s →
          SumVariables (RVVariables (Fin (2 * A.obj.arity))) (RVVariables (Fin (2 * k))) s
        | .vf => PEmpty.elim
        | .rv => id
      exact (label_graph A).pullback_relabel f
    have hdef := hg.preimage ((unsigned_fiber (n := 2 * k) ⟨2 * i.val, by omega⟩ c).union
      (unsigned_fiber ⟨2 * i.val + 1, by omega⟩ c))
    change SortedDefinableOver M B.carrier
      {a : SortedAssignment (CanonicalSort O) (RVVariables (Fin (2 * A.obj.arity))) |
        ∃ x : tags A, x.val = a .rv ∧ center A x j = c}
    convert hdef using 1
    ext a
    constructor
    · rintro ⟨x, hx, hcx⟩
      refine ⟨(fun s => match s with | .vf => PEmpty.elim | .rv => label A x), ?_, x, hx, rfl⟩
      exact (radius_eq_iff A x i _ ((map_ne_zero O.valuation).mpr hc)).mp ((he x).mp hcx)
    · rintro ⟨b, hb, x, hx, hlabel⟩
      refine ⟨x, hx, (he x).mpr ((radius_eq_iff A x i _ ((map_ne_zero O.valuation).mpr hc)).mpr ?_)⟩
      change unsignedValue O (b .rv _) = O.valuation c ∨ unsignedValue O (b .rv _) = O.valuation c at hb
      rwa [hlabel]
  · have he : {r | ∃ x : tags A, x.val = r ∧ center A x j = c} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨x, _, hx⟩ => h ⟨x, hx⟩)
    rw [he]
    exact ⟨.falsum, fun _ => Iff.rfl⟩


private theorem forall_pairs {k : ℕ} (Q : Fin (2 * k) → Prop) :
    (∀ j, Q j) ↔ ∀ i : Fin k, Q ⟨2 * i.val, by omega⟩ ∧ Q ⟨2 * i.val + 1, by omega⟩ := by
  constructor
  · exact fun h i => ⟨h _, h _⟩
  · intro h j
    by_cases hj : j.val % 2 = 0
    · exact (show (⟨2 * (half j).val, by omega⟩ : Fin (2 * k)) = j from
        Fin.ext (by unfold half; dsimp; omega)) ▸ (h (half j)).1
    · exact (show (⟨2 * (half j).val + 1, by omega⟩ : Fin (2 * k)) = j from
        Fin.ext (by unfold half; dsimp; omega)) ▸ (h (half j)).2

private theorem label_fibre {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (x : tags A)
    (c : Fin k → ComplexPuiseux) :
    (rvOfField ∘ c) = normalLabel A x ↔ ∀ j,
      if label A x j = 0 then O.valuation (vfTupleEquiv k c j) < O.valuation (center A x j)
      else rv O (vfTupleEquiv k c j) = label A x j := by
  rw [funext_iff, forall_pairs]
  apply forall_congr'
  intro i
  have h₁ : half (⟨2 * i.val, by omega⟩ : Fin (2 * k)) = i :=
    Fin.ext (by unfold half; dsimp; omega)
  have h₂ : half (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) = i :=
    Fin.ext (by unfold half; dsimp; omega)
  simp only [Function.comp_apply, label, center, h₁, h₂, representative_value,
    rvTupleEmbed_fst, rvTupleEmbed_snd, vfTupleEquiv_re, vfTupleEquiv_im]
  rw [← rvComplexToRealPair_injective.eq_iff (a := rvOfField (c i))]
  let r := rvComplexToRealPair (normalLabel A x i)
  have h := pair_rv_fibre (complexPuiseuxRe (c i)) (complexPuiseuxIm (c i)) r.1 r.2
    (normalLabel_pair_ne_zero A x i) (normalLabel_pair_value A x i)
  rw [← complexPuiseux_eq_re_add_I_mul_im] at h
  change rvComplexToRealPair (rvOfField (c i)) = r ↔ _
  rw [h]
  unfold leadingPairValue
  change (if r.1 = 0 then _ else _) ∧ (if r.2 = 0 then _ else _) ↔
    (if r.1 = 0 then _ < max (unsignedValue O r.1) (unsignedValue O r.2) else _) ∧
      (if r.2 = 0 then _ < max (unsignedValue O r.1) (unsignedValue O r.2) else _)
  by_cases h₁ : r.1 = 0
  · rw [h₁, map_zero, max_eq_right zero_le]
    by_cases h₂ : r.2 = 0
    · rw [h₂, map_zero]
    · simp only [ite_eq_right h₂]
      rfl
  · by_cases h₂ : r.2 = 0
    · rw [h₂, map_zero, max_eq_left zero_le]
      simp only [ite_eq_right h₁]
      rfl
    · simp only [ite_eq_right h₁, ite_eq_right h₂]
      rfl

private theorem mem_interp_lift {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k)
    (a : SortedAssignment (CanonicalSort O) (MixedVariables (2 * k) (Fin (2 * A.obj.arity)))) :
    a ∈ interpMixedSet ambient (gammaGroundObjectLift A.obj).carrier ↔
      ∃ x : tags A, x.val = a .rv ∧ ∀ j,
        if label A x j = 0 then O.valuation (a .vf j) < O.valuation (center A x j)
        else rv O (a .vf j) = label A x j := by
  constructor
  · rintro ⟨c, t, hc, ht, u, hu, hv⟩
    change u.val = ambientRVOfNormal ambient ∘ t at hu
    have hut : (ambientRVOfNormal ambient ∘ t) ∈ A.obj.domain.carrier := by
      rw [← hu]
      exact u.property
    let x : tags A := ⟨rvTupleEmbed A.obj.arity t, ⟨t, hut, rfl⟩⟩
    have he : ambientTag A x = u := by
      apply Subtype.ext
      have htx : normalTag A x = t := rvTupleEmbed_injective _ (normalTag_embed A x)
      change (ambientRVOfNormal ambient ∘ normalTag A x) = u.val
      rw [htx]
      exact hu.symm
    refine ⟨x, ht.symm, ?_⟩
    rw [hc]
    apply (label_fibre A x c).mp
    funext i
    apply ambientRVOfNormal_injective ambient
    rw [Function.comp_apply, ambientRVOfNormal_rvOfField]
    exact (congrFun hv i).symm.trans (by
      rw [← he]
      exact (congrFun (normalLabel_ambient A x) i).symm)
  · rintro ⟨x, hx, hc⟩
    let c := (vfTupleEquiv k).symm (a .vf)
    have he : vfTupleEquiv k c = a .vf := Equiv.apply_symm_apply (vfTupleEquiv k) _
    refine ⟨c, normalTag A x, he.symm, hx.symm.trans (normalTag_embed A x).symm,
      ambientTag A x, rfl, ?_⟩
    have hv := (label_fibre A x c).mpr (he.symm ▸ hc)
    funext i
    have h := congrArg (ambientRVOfNormal ambient) (congrFun hv i)
    rw [Function.comp_apply, ambientRVOfNormal_rvOfField] at h
    exact (congrFun (normalLabel_ambient A x) i).symm.trans h.symm

/-- Both real Euler characteristics of an interpreted complex residue lift equal the ungraded
class of its interpreted RV carrier. -/
theorem chiT_complexResidueLift (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) {k : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) :
    chiTb I T (closedD_VF (liftClass A.obj)) = ComplexResidue.classOf (complexRESObject ambient A) ∧
      chiTg I T (closedD_VF (liftClass A.obj)) = ComplexResidue.classOf (complexRESObject ambient A) := by
  letI := Preorder.topology RealPuiseux
  let W := tags A
  let hW := interpRVSet_definable ambient A.obj.domain
  let hp := label_graph A
  let hf := label_finite A
  let b := center A
  let hb := center_ne_zero A
  let hbrv := rvGraph_centers_definable hW b (center_finite A) (center_fiber A)
  let U := tubeRVObject W hW (label A) hp hf b hb hbrv
  have hU : U.IsResidue M B realPuiseuxSignedLabel := interpRVSet_finiteValues ambient A.property
  let V := complexFiniteVFObjToVFObject ambient (gammaGroundObjectLiftFinite A.obj)
  have hc : V.2.carrier = tubeCarrier U (tubeShift (label A) b) := by
    ext a
    exact (mem_interp_lift A a).trans
      (mem_tubeRVObject_carrier hW hp hf b hb hbrv a).symm
  have he : MixedDefinablyEquivalent M B V.2.carrier (tubeCarrier U (tubeShift (label A) b)) := by
    rw [← hc]
    exact MixedDefinablyEquivalent.refl V.2.definable
  have hh := chiT_residueTube I T U hU V (tubeShift (label A) b)
    (tubeShift_definable (label A) hp b (center_finite A) (center_fiber A)) he
  have hlift : closedD_VF (liftClass A.obj) = kTVFClass V := by
    exact D_VF_class ambient (gammaGroundObjectLiftFinite A.obj)
  have hcls : ungradedClass U hU = ComplexResidue.classOf (complexRESObject ambient A) := by
    rw [ungradedClass_eq_single]
    rfl
  have hsign : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hlift]
  simpa only [hcls, hsign, one_zsmul] using hh

end MotivicMilnor.Section4.Lemma422
