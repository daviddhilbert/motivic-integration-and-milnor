import MilnorSection3.Zeta.RealParameterDescent
import MilnorSection3.Zeta.RealRESm
import «section 8».TruncGood
import «section 8».TruncInvariance
import FubiniTheorems.Decomposition.ElementaryRESExtensionData

/-!
# Section 3 · Truncation over the real Laurent ground

The concrete set of coefficients of a truncation is computed in the complex Puiseux model.
The real parameters give conjugation invariance, so the truncation descends to a definable
RV set over the real Laurent ground. Finite value support and level membership are proved
for its ambient extension.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVVolumeMaps
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section8
open DiamondIntegral.Section8.Truncation DiamondIntegral.Section8.PuiseuxValues
open MotivicMilnor.Section2

local instance concreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance concreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

namespace MotivicMilnor.Section3.RealTruncation

local notation "C" => Closed.ambient
local notation "K" => closedRealLaurentKummerGround
local notation "P" => closedRealLaurentKummerGround.toPaperGround
/-- The parameter set `ℝ((t))` of the ambient model. -/
abbrev realParameters : Set (Closed.ambient).N := closedRealLaurentKummerGround.S

local notation "S" => realParameters

variable {n l : ℕ}

/-- The given real-definable mixed set with its parameters regarded as complex parameters. -/
def toComplex (A : DefSet (rawMixedSpace (M := (C).N) n l) S) :
    DefSet (rawMixedSpace (M := (C).N) n l) ((C).G.real : Set (C).N) :=
  ⟨A.carrier, Space.Definable.mono _ A.definable (by
    have h := closedRealLaurent_S_subset_closedPuiseux
    change S ⊆ ((puiseuxPaperGround C).S : Set (C).N) at h
    rwa [puiseuxPaperGround_S_eq] at h)⟩

/-- Concrete mixed points of the ambient real-definable set, coded as a raw tuple. -/
abbrev trace (A : DefSet (rawMixedSpace (M := (C).N) n l) S) : Set (Fin (n + l) → Carrier) :=
  traceRaw C (toComplex A)

theorem mem_trace (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (p : (Fin n → Ser) × (Fin l → RV)) : p ∈ mixedSet (trace A) ↔ ePoint C p ∈ A.carrier :=
  mem_mixedSet_trace C (toComplex A) p

def conjPoint (p : (Fin n → Ser) × (Fin l → RV)) : (Fin n → Ser) × (Fin l → RV) :=
  (puiseuxConj ∘ p.1, puiseuxConjNormalRV ∘ p.2)

theorem conj_mixedRaw (p : (Fin n → Ser) × (Fin l → RV)) :
    mixedRaw (conjPoint p) = puiseuxConjLanguageEquiv ∘ mixedRaw p := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [mixedRaw, Fin.append_left, Function.comp_apply]
    rfl
  · simp only [mixedRaw, Fin.append_right, Function.comp_apply]
    rfl

theorem conj_mem (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (p : (Fin n → Ser) × (Fin l → RV)) :
    conjPoint p ∈ mixedSet (trace A) ↔ p ∈ mixedSet (trace A) := by
  change mixedRaw (conjPoint p) ∈ trace A ↔ mixedRaw p ∈ trace A
  rw [conj_mixedRaw]
  let R : Set (Fin (n + l) → (C).N) :=
    {z | z ∘ finSumFinEquiv ∈ (rawMixedSpace (M := (C).N) n l).preimage A.carrier}
  have hR : (S).Definable LRV R :=
    A.definable.preimage_comp (finSumFinEquiv : Fin n ⊕ Fin l → Fin (n + l))
  have h := KummerReal.realDefinable_invariant_deltaHat C hR deltaHatConj (mixedRaw p)
  change ((C).e ∘ puiseuxConjLanguageEquiv ∘ mixedRaw p) ∈ R ↔ ((C).e ∘ mixedRaw p) ∈ R
  simpa only [Function.comp_def, KummerReal.deltaHatLanguageEquiv_conj] using h

theorem conj_RI (m : ℕ+) (p : (Fin n → Ser) × (Fin l → RV)) (hp : RI m p) :
    RI m (conjPoint p) := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun j u hu => ?_⟩
  · intro q hq
    apply (hp.1 i).1 q
    intro h
    apply hq
    change starRingEnd ℂ (cf (p.1 i) q) = 0
    rw [h, map_zero]
  · intro q hq
    change starRingEnd ℂ (cf (p.1 i) q) = 0
    rw [(hp.1 i).2 q hq, map_zero]
  · rcases hj : p.2 j with _ | v
    · change puiseuxConjNormalRV (p.2 j) = some u at hu
      simp [hj, puiseuxConjNormalRV] at hu
    · have he : RealGround.conjRationalRVUnits v = u := by
        change puiseuxConjNormalRV (p.2 j) = some u at hu
        rw [hj] at hu
        exact Option.some.inj hu
      subst u
      exact hp.2 j v hj

private theorem conj_coeffRV (q : ℚ) (z : ℂ) :
    puiseuxConjNormalRV (coeffRV q z) = coeffRV q (starRingEnd ℂ z) := by
  by_cases hz : z = 0
  · simp [hz, coeffRV, puiseuxConjNormalRV]
  have hcz : starRingEnd ℂ z ≠ 0 := map_ne_zero _ |>.mpr hz
  simp only [coeffRV, hz, hcz]
  change some (q, Units.map (starRingEnd ℂ).toMonoidHom (Units.mk0 z hz)) =
    some (q, Units.mk0 (starRingEnd ℂ z) hcz)
  exact congrArg some (Prod.ext rfl (Units.ext rfl))

theorem conj_truncOf (m : ℕ+) (b : Fin n → ℕ)
    (p : (Fin n → Ser) × (Fin l → RV)) :
    truncOf m b (conjPoint p) = fun i => rvTag (puiseuxConjNormalRV (taggedRVEquiv (truncOf m b p i))) := by
  funext i
  unfold truncOf
  rcases (εt b l).symm i with k | j
  · simp only [Sum.elim_inl]
    congr 1
    exact (conj_coeffRV _ _).symm
  · rfl

theorem truncSet_conj (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (u : Fin (Kt b l) → CanonicalRV.RVSort Carrier) :
    (fun i => rvTag (puiseuxConjNormalRV (taggedRVEquiv (u i)))) ∈ fullTruncSet m b (mixedSet (trace A)) ↔
      u ∈ fullTruncSet m b (mixedSet (trace A)) := by
  have forward (x : Fin (Kt b l) → CanonicalRV.RVSort Carrier)
      (hx : x ∈ fullTruncSet m b (mixedSet (trace A))) :
      (fun i => rvTag (puiseuxConjNormalRV (taggedRVEquiv (x i)))) ∈
        fullTruncSet m b (mixedSet (trace A)) := by
    obtain ⟨p, hp, hr, rfl⟩ := (mem_fullTruncSet_iff m b _ _).mp hx
    exact (mem_fullTruncSet_iff m b _ _).mpr
      ⟨conjPoint p, (conj_mem A p).mpr hp, conj_RI m p hr, (conj_truncOf m b p).symm⟩
  refine ⟨fun hu => ?_, forward u⟩
  convert forward _ hu using 1
  funext i
  symm
  change rvTag (puiseuxConjNormalRV (puiseuxConjNormalRV (taggedRVEquiv (u i)))) = u i
  rw [puiseuxConjNormalRV_involutive]
  exact taggedRVEquiv.symm_apply_apply _

private theorem truncSet_conj_raw (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (z : Fin (Kt b l) → Carrier) :
    puiseuxConjLanguageEquiv ∘ z ∈ (rawRVSpace (M := Carrier) _).preimage
      (fullTruncSet m b (mixedSet (trace A))) ↔
        z ∈ (rawRVSpace (M := Carrier) _).preimage (fullTruncSet m b (mixedSet (trace A))) := by
  have forward (x : Fin (Kt b l) → Carrier)
      (hx : x ∈ (rawRVSpace (M := Carrier) _).preimage (fullTruncSet m b (mixedSet (trace A)))) :
      puiseuxConjLanguageEquiv ∘ x ∈
        (rawRVSpace (M := Carrier) _).preimage (fullTruncSet m b (mixedSet (trace A))) := by
    obtain ⟨u, hu, rfl⟩ := (rawRV_preimage_iff _ _).mp hx
    refine (rawRV_preimage_iff _ _).mpr ⟨_, (truncSet_conj m b A u).mpr hu, ?_⟩
    funext i
    have h := congrArg Subtype.val (taggedRVEquiv.symm_apply_apply (u i))
    change Sum.inr (taggedRVEquiv (u i)) = (u i).val at h
    change Sum.inr (puiseuxConjNormalRV (taggedRVEquiv (u i))) = puiseuxConjLanguageEquiv (u i).val
    rw [← h]
    rfl
  refine ⟨fun hz => ?_, forward z⟩
  have h := forward _ hz
  change (fun i => puiseuxConjLanguageEquiv (puiseuxConjLanguageEquiv (z i))) ∈ _ at h
  simpa only [show ∀ x, puiseuxConjLanguageEquiv (puiseuxConjLanguageEquiv x) = x
    from puiseuxConjLanguageEquiv_involutive] using h


section Extension

local notation "names" => RealParameterDescent.realNames C
local notation "c" => (Subtype.val : names → Carrier)

/-- Extend a real-definable concrete RV set to the fixed ambient model. -/
def extendRV {a : ℕ} (D : DefSet (rawRVSpace (M := Carrier) a) names) :
    DefSet (rawRVSpace (M := (C).N) a) S := by
  have he : Set.range ((C).e ∘ c) = S := by
    rw [Set.range_comp, Subtype.range_coe_subtype]
    exact RealParameterDescent.image_realNames C
  let D' : GammaGroundDefSet canonicalInterpret_isCanonical
      (EmptyGammaGround.base (Set.range c)) (rawRVSpace (M := Carrier) a) :=
    EmptyGammaGround.fromReal canonicalInterpret_isCanonical
      ⟨D.carrier, by rw [Subtype.range_coe_subtype]; exact D.definable⟩
  let E := elementaryNativeRVExtension canonicalInterpret_isCanonical (C).hc (C).e c D'
  exact ⟨E.carrier, he ▸ (EmptyGammaGround.toReal (C).hc E).definable⟩

theorem mem_extendRV {a : ℕ} (D : DefSet (rawRVSpace (M := Carrier) a) names)
    (u : Fin a → CanonicalRV.RVSort Carrier) :
    (elementaryRVMap (C).e ∘ u) ∈ (extendRV D).carrier ↔ u ∈ D.carrier :=
  elementaryNativeRVExtension_mem_image canonicalInterpret_isCanonical (C).hc (C).e c _ u

theorem finite_extendRV {a : ℕ} (D : DefSet (rawRVSpace (M := Carrier) a) names)
    (h : ((fun (u : Fin a → CanonicalRV.RVSort Carrier) => fun i => Values.vrv (u i)) '' D.carrier).Finite) :
    ((fun u => fun i => Values.vrv (u i)) '' (extendRV D).carrier).Finite :=
  elementaryNativeRVExtension_finite canonicalInterpret_isCanonical (C).hc (C).e c _ h

end Extension

/-- The real definition of the concrete set of coefficient and label tuples. -/
def concrete (m : ℕ+) (b : Fin n → ℕ) (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (Q : Finset (Fin l → ℤ)) (hi : Invariant m b (mixedSet (trace A)))
    (hQ : Covers m Q (mixedSet (trace A))) :
    DefSet (rawRVSpace (M := Carrier) (Kt b l)) (RealParameterDescent.realNames C) :=
  ⟨fullTruncSet m b (mixedSet (trace A)), RealParameterDescent.concrete_definable_of_conj C
    (fullTruncSet_definable m b Q (traceRaw_definableOver C (toComplex A)) hi hQ)
    (truncSet_conj_raw m b A)⟩

theorem finite_values (m : ℕ+) (b : Fin n → ℕ) (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (Q : Finset (Fin l → ℤ)) (hi : Invariant m b (mixedSet (trace A)))
    (hQ : Covers m Q (mixedSet (trace A))) :
    ((fun u => fun i => Values.vrv (u i)) '' (extendRV (concrete m b A Q hi hQ)).carrier).Finite := by
  apply finite_extendRV
  have h := fullTruncSet_finite_values m b Q (traceRaw_definableOver C (toComplex A)) hi hQ
  apply h.subset
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨⟨u, hu⟩, rfl⟩

theorem exists_patterns (m : ℕ+) (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hRV : RVSupportDoublyBounded A.carrier) :
    ∃ Q : Finset (Fin l → ℤ), Covers m Q (mixedSet (trace A)) := by
  obtain ⟨Q, hQ⟩ := covers_strace C m 0 (toComplex A) hRV
  refine ⟨Q, fun p hp hr hu => hQ p ?_ hr hu⟩
  rw [mem_mixedSet_scale]
  have h0 : unscaleP 0 p = p := Prod.ext (funext fun i => by simp [unscaleP, tInv]) rfl
  rwa [h0]

end MotivicMilnor.Section3.RealTruncation

namespace MotivicMilnor.Section3

local notation "C" => Closed.ambient
local notation "K" => closedRealLaurentKummerGround
local notation "S" => RealTruncation.realParameters

open RealTruncation

/-- Ambient definable RV set representing the truncation `A[m; b]` for nonnegative integer cutoff
numerators `b : Fin n → ℕ` (`b_i = m β_i`). It is built over complex Puiseux coefficients and
extended to the fixed ambient model over real Laurent-series parameters; the finite label cover
is used only to witness definability. -/
def realTruncObject {n l : ℕ} (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hi : Invariant m b (mixedSet (trace A))) (hRV : RVSupportDoublyBounded A.carrier) :
    DefSet (rawRVSpace (M := (C).N) (Kt b l)) S :=
  let h := exists_patterns m A hRV
  extendRV (concrete m b A (Classical.choose h) hi (Classical.choose_spec h))

/-- Specialization of `realTruncObject` to the complex Puiseux model over real Laurent-series
parameters: concrete points of `realTruncObject m b A hi hRV` correspond to coefficient-and-label
tuples in `fullTruncSet m b (mixedSet (trace A))`. -/
theorem realTruncObject_mem_trace {n l : ℕ} (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hi : Invariant m b (mixedSet (trace A))) (hRV : RVSupportDoublyBounded A.carrier)
    (u : Fin (Kt b l) → CanonicalRV.RVSort Carrier) :
    (elementaryRVMap (C).e ∘ u) ∈ (realTruncObject m b A hi hRV).carrier ↔
      u ∈ fullTruncSet m b (mixedSet (trace A)) :=
  mem_extendRV _ u

/-- Finiteness of the value-tuple image of `realTruncObject m b A hi hRV`, as needed to present it
as an `RES` object. -/
theorem realTruncObject_finite {n l : ℕ} (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hi : Invariant m b (mixedSet (trace A))) (hRV : RVSupportDoublyBounded A.carrier) :
    ((fun u => fun i => Values.vrv (u i)) '' (realTruncObject m b A hi hRV).carrier).Finite :=
  finite_values m b A _ hi _


namespace RealTruncation

/-- Each label of a rational truncation lies on the level lattice. -/
theorem truncOf_labelRational {n l : ℕ} (m : ℕ+) (b : Fin n → ℕ)
    (p : (Fin n → Ser) × (Fin l → RV)) (hp : RI m p)
    (i : Fin (Kt b l)) : LabelRational m (taggedRVEquiv (truncOf m b p i)) := by
  unfold truncOf
  rcases (εt b l).symm i with k | j
  · change LabelRational m (coeffRV (lev m k.2) (cf (p.1 k.1) (lev m k.2)))
    rw [coeffRV_eq_linePoint, ← zlev_natCast]
    exact labelRational_linePoint _ _ _
  · exact hp.2 j

end RealTruncation

/-- Lattice criterion for the underlying definable RV domain `realTruncObject`: every nonzero
coordinate of a point in `realTruncObject m b A hi hRV` has value in `m⁻¹ℤ` (while zero RV
coordinates receive lattice code `1`). -/
theorem realTruncObject_onLattice {n l : ℕ} (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hi : Invariant m b (mixedSet (trace A))) (hRV : RVSupportDoublyBounded A.carrier) :
    RealRESm.onLattice m (realTruncObject m b A hi hRV).carrier := by
  let D := realTruncObject m b A hi hRV
  let E : GammaGroundDefSet (K).hc (K).B_Γ (rawRVSpace (M := (C).N) (Kt b l)) :=
    GammaGroundDefSet.ofReal D
  apply (RealRESm.onLattice_iff_puCPoints m E (realTruncObject_finite m b A hi hRV)).mpr
  intro u hu i
  have hc : ∀ j, (u j).val ∈ Set.range (C).e := by
    intro j
    rw [← KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range C]
    exact hu.2 j
  choose z hz using hc
  have hsort (j : Fin (Kt b l)) : iRV (z j) := (e_sort C .rv (z j)).mp
    (by change iRV ((C).e (z j)); rw [hz]; exact (u j).property)
  let w : Fin (Kt b l) → CanonicalRV.RVSort Carrier := fun j => ⟨z j, hsort j⟩
  have he : elementaryRVMap (C).e ∘ w = u := funext fun j => Subtype.ext (hz j)
  have hw := (realTruncObject_mem_trace m b A hi hRV w).mp (he.symm ▸ hu.1)
  obtain ⟨p, _, hr, hwp⟩ := (mem_fullTruncSet_iff m b _ w).mp hw
  have hl := truncOf_labelRational m b p hr i
  rw [← hwp] at hl
  rw [← he]
  have hcode : ((elementaryRVMap (C).e ∘ w) i).val = (C).e (Sum.inr (taggedRVEquiv (w i))) :=
    congrArg (C).e (congrArg Subtype.val (taggedRVEquiv.symm_apply_apply (w i))).symm
  rw [hcode, ← RealLattice.tGamma_eq]
  exact (RealLattice.inLattice_iff_fixed C m _).mpr ((labelFixed_iff m _).mpr hl)

end MotivicMilnor.Section3
