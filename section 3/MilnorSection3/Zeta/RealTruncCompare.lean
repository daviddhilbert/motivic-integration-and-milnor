import MilnorSection3.Zeta.RealTruncGraph
import MilnorSection3.Zeta.RealTruncBounds
import MilnorSection3.Zeta.RealLemma85

/-!
# Section 3 · Normalized truncation along a special covariant chain

One sufficiently large scale makes the rational points of the sets in a finite
chain integral. At that scale each step uses its own compatible cutoff.
Cutoff independence compares these choices in the localized reduced RES ring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section8 DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealTruncCompare

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
private abbrev ground : Set (C).N := closedRealLaurentKummerGround.S
private abbrev MixedSet (n r : ℕ) := DefSet (rawMixedSpace (M := (C).N) n r) ground
private abbrev scaleDefSet {n r : ℕ} (L : ℕ) (A : MixedSet n r) := RealTruncBounds.scaleDefSet C L A
private abbrev scaleTrace {n r : ℕ} (L : ℕ) (A : MixedSet n r) := RealTruncBounds.scale C L A

variable {n r s : ℕ} (m : ℕ+) (A : MixedSet n r) (B : MixedSet n s)

/-- At every sufficiently large scale, the normalized classes coincide at all admissible cutoffs. -/
def EventualEq : Prop :=
  ∃ N : ℕ, ∀ L ≥ N, ∀ (bA bB : Fin n → ℕ)
    (hA : Invariant m bA (mixedSet (RealTruncation.trace (scaleDefSet L A))))
    (hB : Invariant m bB (mixedSet (RealTruncation.trace (scaleDefSet L B))))
    (hRA : RVSupportDoublyBounded (scaleDefSet L A).carrier)
    (hRB : RVSupportDoublyBounded (scaleDefSet L B).carrier),
    normalizedTruncClass m bA (scaleDefSet L A) hA hRA =
      normalizedTruncClass m bB (scaleDefSet L B) hB hRB

private theorem refl : EventualEq m A A :=
  ⟨0, fun L _ bA bB hA hB hRA _ =>
    normalizedTruncClass_independent m bA bB (scaleDefSet L A) hRA hA hB⟩

private theorem trans {t : ℕ} {D : MixedSet n t} (hB : ProperInvariant ground B.carrier)
    (hAB : EventualEq m A B) (hBD : EventualEq m B D) : EventualEq m A D := by
  obtain ⟨N₁, e₁⟩ := hAB
  obtain ⟨N₂, e₂⟩ := hBD
  refine ⟨max N₁ N₂, fun L hL bA bD hA hD hRA hRD => ?_⟩
  let _ := (P).valued
  have gB := good_of_proper C m (P).G (P).hv (RealTruncChain.complexSet C B)
    (hB.base_mono (RealTruncChain.real_subset_complex C))
  obtain ⟨bB, _, hBi⟩ := invariant_of_good C m gB L (fun _ => 0)
  have hs : mixedSet (RealTruncation.trace (scaleDefSet L B)) = mixedSet (scaleTrace L B) :=
    RealTruncBounds.scaleDefSet_trace C L B
  have hBi' : Invariant m bB (mixedSet (RealTruncation.trace (scaleDefSet L B))) :=
    Eq.mpr (congrArg (Invariant m bB) hs) hBi
  have hRB := RealTruncBounds.scaleDefSet_rvBounded C L B hB.rvBounded
  exact (e₁ L ((le_max_left _ _).trans hL) bA bB hA hBi' hRA hRB).trans
    (e₂ L ((le_max_right _ _).trans hL) bB bD hBi' hD hRB hRD)

private theorem of_step (f : Map A B)
    (hA : ProperInvariant ground A.carrier) (hB : ProperInvariant ground B.carrier)
    (hbij : Function.Bijective f) (hstep : StepCompat C m (RealTruncChain.complexMap C f)) :
    EventualEq m A B := by
  let _ := (P).valued
  have gA := good_of_proper C m (P).G (P).hv (RealTruncChain.complexSet C A)
    (hA.base_mono (RealTruncChain.real_subset_complex C))
  have gB := good_of_proper C m (P).G (P).hv (RealTruncChain.complexSet C B)
    (hB.base_mono (RealTruncChain.real_subset_complex C))
  obtain ⟨N₁, hN₁⟩ := gA.low
  obtain ⟨N₂, hN₂⟩ := gB.low
  refine ⟨max N₁ N₂, fun L hL bA bB hAi hBi hRA hRB => ?_⟩
  obtain ⟨cA, _, hcA⟩ := invariant_of_good C m gA L (fun _ => 0)
  obtain ⟨cB, hcB, hBc⟩ := invariant_of_good C m gB L cA
  obtain ⟨c, hbc, hF, hG⟩ := hstep L cB
  have hicA := invariant_mono m (fun i => (hcB i).trans (hbc i)) hcA
  have hicB := invariant_mono m hbc hBc
  have hsa : mixedSet (RealTruncation.trace (scaleDefSet L A)) = mixedSet (scaleTrace L A) :=
    RealTruncBounds.scaleDefSet_trace C L A
  have hsb : mixedSet (RealTruncation.trace (scaleDefSet L B)) = mixedSet (scaleTrace L B) :=
    RealTruncBounds.scaleDefSet_trace C L B
  have hiA : Invariant m c (mixedSet (RealTruncation.trace (scaleDefSet L A))) :=
    Eq.mpr (congrArg (Invariant m c) hsa) hicA
  have hiB : Invariant m c (mixedSet (RealTruncation.trace (scaleDefSet L B))) :=
    Eq.mpr (congrArg (Invariant m c) hsb) hicB
  obtain ⟨QA, hQA⟩ := gA.cov L
  obtain ⟨QB, hQB⟩ := gB.cov L
  rw [normalizedTruncClass_independent m bA c _ hRA hAi hiA,
    normalizedTruncClass_independent m bB c _ hRB hBi hiB]
  let UA := realTruncObject m c (scaleDefSet L A) hiA hRA
  let UB := realTruncObject m c (scaleDefSet L B) hiB hRB
  have htA : RealTruncTransfer.Trace UA = fullTruncSet m c (scaleTrace L A |> mixedSet) := by
    ext u
    rw [← hsa]
    exact realTruncObject_mem_trace m c _ hiA hRA u
  have htB : RealTruncTransfer.Trace UB = fullTruncSet m c (scaleTrace L B |> mixedSet) := by
    ext u
    rw [← hsb]
    exact realTruncObject_mem_trace m c _ hiB hRB u
  obtain ⟨e⟩ := RealTruncGraph.step_bijection m c L f hbij hF hG
    (hN₁ L ((le_max_left _ _).trans hL)) (hN₂ L ((le_max_right _ _).trans hL))
    hicA hicB hQA hQB UA UB htA htB
  have hc := RealRESClasses.reducedClass_bijection P UA UB
    (RealLemma85.finiteValues m c _ hiA hRA) (RealLemma85.finiteValues m c _ hiB hRB) e
  unfold normalizedTruncClass
  rw [hc]

/-- The normalized truncations at the ends of a real special covariant chain agree
at every sufficiently large common scale and all admissible cutoffs. -/
theorem chain_compare (f : Map A B) :
    letI := (P).valued
    SpecialCovariantChain (G := (P).G) A B f → EventualEq m A B := by
  let _ := (P).valued
  change SpecialCovariantChain (G := (P).G) A B f → _
  intro h
  exact RealTruncChain.compare_chain C m (P).hv (fun X Y => EventualEq m X Y)
    (fun X => refl m X) (fun hY hXY hYZ => trans m _ _ hY hXY hYZ)
    (fun g hX hY hbij hstep => of_step m _ _ g hX hY hbij hstep) h

end MotivicMilnor.Section3.RealTruncCompare
