import MilnorSection4.Lemma422Tubes

/-! Euler characteristics of real residue inverse images in field coordinates. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open MotivicMilnor.Section3

namespace MotivicMilnor.Section4.Lemma422Tubes

private abbrev O := realPuiseuxValuationRing
private abbrev M := realPuiseuxTCVFStructure
private abbrev B := realPuiseuxOrdFullBase
private abbrev RV := RealPuiseuxRV0
private abbrev X := CanonicalSort O

/-- A definable tagged tube is the preimage of an RV lift under its fiber translation. -/
theorem tubeCarrier_definable {m : ℕ} (U : RVObject M B m)
    (shift : (Fin U.arity → RV) → Fin m → RealPuiseux)
    (hshift : DefinableRelation M B.carrier (U := ObjectLift.Vars U) (V := ObjectLift.Vars U)
      (fun a b => a .rv = b .rv ∧ ∀ i, b .vf i = a .vf i + shift (a .rv) i)) :
    SortedDefinableOver M B.carrier (tubeCarrier U shift) := by
  obtain ⟨e, he⟩ := tubeCarrier_equiv_lift U shift hshift
  have h := he.preimage (ObjectLift.definable U)
  convert h using 1
  ext a
  exact ⟨fun ha => ⟨(e ⟨a, ha⟩).val, (e ⟨a, ha⟩).property, ha, rfl⟩,
    fun ⟨_, _, ha, _⟩ => ha⟩

/-- A residue tuple in the real RV sort has each coordinate at value one or zero. -/
def RealResidueTuple {m : ℕ} (x : Fin m → RV) : Prop :=
  ∀ i, x i = 0 ∨ unsignedValue O (x i) = 1

/-- Only finitely many signed values occur on real residue tuples. -/
theorem realResidueTuple_finite {m : ℕ} (W : Set (Fin m → RV))
    (hW : ∀ x ∈ W, RealResidueTuple x) :
    (Set.range fun x : W => realPuiseuxSignedLabel ∘ x.val).Finite := by
  letI : Finite SignTypeˣ := Finite.of_injective (fun x : SignTypeˣ => (x : SignType)) Units.val_injective
  let S : Set (SignedValueGroup O) := Set.univ ×ˢ {1}
  have hS : S.Finite := (Set.toFinite _).prod (Set.finite_singleton _)
  refine (Set.Finite.pi' (fun _ : Fin m => hS)).subset ?_
  rintro _ ⟨x, rfl⟩ i
  change realPuiseuxSignedLabel (x.val i) ∈ S
  rcases hW x.val x.property i with h0 | h1
  · rw [h0]
    simp [S, signedLabel]
  · have hn : x.val i ≠ 0 := by
      intro he
      simp [he] at h1
    refine ⟨Set.mem_univ _, Set.mem_singleton_iff.mpr (Units.ext ?_)⟩
    rw [← unsignedValue_of_signedLabel O realPuiseuxValuationRing_isOrderConvex _ hn]
    exact h1

/-- The pure field carrier of the inverse image of a residue set. -/
def realResiduePreimage {m : ℕ} (W : Set (Fin m → RV)) :
    Set (SortedAssignment X (MixedVariables m (Fin 0))) :=
  {a | ∃ x ∈ W, ∀ i, if x i = 0 then a .vf i ∈ O.nonunits else rv O (a .vf i) = x i}

private def unitCenter {m : ℕ} {W : Set (Fin m → RV)} (_x : W) (_i : Fin m) : RealPuiseux := 1

private theorem unitCenter_finite {m : ℕ} {W : Set (Fin m → RV)} (i : Fin m) :
    (Set.range fun x : W => unitCenter x i).Finite :=
  (Set.finite_singleton 1).subset (by rintro _ ⟨x, rfl⟩; rfl)

private theorem unitCenter_fibers {m : ℕ} {W : Set (Fin m → RV)} (hW : isRVSet M B W)
    (i : Fin m) (c : RealPuiseux) : isRVSet M B (centerFiber (W := W) unitCenter i c) := by
  by_cases hc : c = 1
  · have e : centerFiber (W := W) unitCenter i c = W := by
      ext r
      exact ⟨fun ⟨x, hx, _⟩ => hx ▸ x.property, fun h => ⟨⟨r, h⟩, rfl, hc.symm⟩⟩
    rw [e]
    exact hW
  · have e : centerFiber (W := W) unitCenter i c = ∅ := by
      ext r
      exact ⟨fun ⟨_, _, hx⟩ => (hc hx.symm).elim, False.elim⟩
    rw [e]
    exact ⟨.falsum, fun _ => Iff.rfl⟩

/-- Real residue sets may be labeled in the degree of their arity by replacing zero by one. -/
def realResidueRVObject {m : ℕ} (W : Set (Fin m → RV)) (hW : isRVSet M B W) : RVObject M B m :=
  tubeRVObject W hW Subtype.val (definable_identity_label M B hW)
    (fun y => (Set.finite_singleton y).preimage Subtype.val_injective.injOn)
    unitCenter (fun _ _ => one_ne_zero)
    (rvGraph_centers_definable hW unitCenter unitCenter_finite (unitCenter_fibers hW))

private theorem mem_realResidueTagged {m : ℕ} {W : Set (Fin m → RV)} (hW : isRVSet M B W)
    (a : SortedAssignment X (MixedVariables m (Fin m))) :
    a ∈ tubeCarrier (realResidueRVObject W hW) (tubeShift (W := W) Subtype.val unitCenter) ↔
      a .rv ∈ W ∧ ∀ i, if a .rv i = 0 then a .vf i ∈ O.nonunits else rv O (a .vf i) = a .rv i := by
  have h := mem_tubeRVObject_carrier hW (p := Subtype.val) (definable_identity_label M B hW)
    (fun y => (Set.finite_singleton y).preimage Subtype.val_injective.injOn)
    unitCenter (fun _ _ => one_ne_zero)
    (rvGraph_centers_definable hW unitCenter unitCenter_finite (unitCenter_fibers hW)) a
  change a ∈ tubeCarrier (realResidueRVObject W hW) (tubeShift (W := W) Subtype.val unitCenter) ↔ _ at h
  rw [h]
  constructor
  · rintro ⟨x, hx, hf⟩
    rw [← hx]
    refine ⟨x.property, fun i => ?_⟩
    simpa only [unitCenter, map_one, ValuationSubring.mem_nonunits_iff] using hf i
  · rintro ⟨ha, hf⟩
    refine ⟨⟨_, ha⟩, rfl, fun i => ?_⟩
    simpa only [unitCenter, map_one, ValuationSubring.mem_nonunits_iff] using hf i

private def discardResidue {m : ℕ} (s : TCsort) :
    MixedVariables m (Fin 0) s → MixedVariables m (Fin m) s :=
  match s with | .vf => id | .rv => Fin.elim0

private theorem residueProjection_bijective {m : ℕ} {W : Set (Fin m → RV)}
    (hW : isRVSet M B W) (hres : ∀ x ∈ W, RealResidueTuple x) :
    Set.BijOn (fun a : SortedAssignment X (MixedVariables m (Fin m)) => fun s =>
      a s ∘ discardResidue s)
      (tubeCarrier (realResidueRVObject W hW) (tubeShift (W := W) Subtype.val unitCenter)) (realResiduePreimage W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hx, hf⟩ := (mem_realResidueTagged hW a).mp ha
    exact ⟨a .rv, hx, hf⟩
  · intro a ha a' ha' ee
    have hv : a .vf = a' .vf := congrFun ee .vf
    obtain ⟨hw, hf⟩ := (mem_realResidueTagged hW a).mp ha
    obtain ⟨hw', hf'⟩ := (mem_realResidueTagged hW a').mp ha'
    have recover (c : SortedAssignment X (MixedVariables m (Fin m))) (hc : c .rv ∈ W)
        (h : ∀ i, if c .rv i = 0 then c .vf i ∈ O.nonunits else rv O (c .vf i) = c .rv i) (i : Fin m) :
        c .rv i = if c .vf i ∈ O.nonunits then 0 else rv O (c .vf i) := by
      by_cases hz : c .rv i = 0
      · rw [ite_eq_left (by simpa only [ite_eq_left hz] using h i), hz]
      · have hr : rv O (c .vf i) = c .rv i := by simpa only [ite_eq_right hz] using h i
        have hu : O.valuation (c .vf i) = 1 := by
          rw [← unsignedValue_rv O, hr]
          exact (hres (c .rv) hc i).resolve_left hz
        rw [ite_eq_right, hr]
        simp only [ValuationSubring.mem_nonunits_iff, hu, lt_self_iff_false, not_false_eq_true]
    funext s i
    cases s with
    | vf => exact congrFun hv i
    | rv => rw [recover a hw hf i, recover a' hw' hf' i, hv]
  · intro y hy
    obtain ⟨r, hr, hf⟩ := hy
    let a : SortedAssignment X (MixedVariables m (Fin m)) := fun s => match s with
      | .vf => y .vf
      | .rv => r
    exact ⟨a, (mem_realResidueTagged hW a).mpr ⟨hr, hf⟩, by
      funext s i
      cases s with
      | vf => rfl
      | rv => exact i.elim0⟩

private theorem unitCenter_tube_definable {m : ℕ} {W : Set (Fin m → RV)} (hW : isRVSet M B W) :
    SortedDefinableOver M B.carrier
      (tubeCarrier (realResidueRVObject W hW) (tubeShift (W := W) Subtype.val unitCenter)) :=
  tubeCarrier_definable _ _ (tubeShift_definable Subtype.val (definable_identity_label M B hW)
    unitCenter unitCenter_finite (unitCenter_fibers hW))

/-- The inverse image of a definable residue set, in field coordinates only. -/
def realResidueTubeTVF {m : ℕ} (W : Set (Fin m → RV)) (hW : isRVSet M B W)
    (hres : ∀ x ∈ W, RealResidueTuple x) :
    letI := Preorder.topology RealPuiseux
    VFObject M B := by
  letI := Preorder.topology RealPuiseux
  refine ⟨m, {
    vfArity := m
    rvArity := 0
    carrier := realResiduePreimage W
    dimension := ambient_vf_dimension_bound _
    finiteFibers := fun _ => Set.toFinite _
    definable := ?_ }⟩
  have h := (mixed_projection_graph (M := M) (S := B) discardResidue).image (unitCenter_tube_definable hW)
  convert h using 1
  ext a
  exact ⟨fun ha => (residueProjection_bijective hW hres).surjOn ha,
    fun ⟨x, hx, he⟩ => he ▸ (residueProjection_bijective hW hres).mapsTo hx⟩

/-- The bounded Euler characteristic of a real residue inverse image is the residue class.
The geometric characteristic multiplies it by the sign of the field arity. -/
theorem chiT_realResidueTube (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) {m : ℕ} (W : Set (Fin m → RV)) (hW : isRVSet M B W)
    (hres : ∀ x ∈ W, RealResidueTuple x) :
    let e := ungradedClass (realResidueRVObject W hW) (realResidueTuple_finite W hres)
    chiTb I T (kTVFClass (realResidueTubeTVF W hW hres)) = e ∧
      chiTg I T (kTVFClass (realResidueTubeTVF W hW hres)) = ((-1 : ℤ) ^ m) • e := by
  letI := Preorder.topology RealPuiseux
  apply chiT_residueTube I T (realResidueRVObject W hW) (realResidueTuple_finite W hres)
    (realResidueTubeTVF W hW hres) (tubeShift (W := W) Subtype.val unitCenter)
  · exact tubeShift_definable Subtype.val (definable_identity_label M B hW)
      unitCenter unitCenter_finite (unitCenter_fibers hW)
  · exact (mixed_projection_equivalent discardResidue _ _ (unitCenter_tube_definable hW)
      (residueProjection_bijective hW hres)).symm

end MotivicMilnor.Section4.Lemma422Tubes
