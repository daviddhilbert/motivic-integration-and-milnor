import MilnorSection3.Zeta.RealLattice
import «section 8».TruncSteps

/-!
# Section 3 · Congruence along real special covariant chains

The regularization, centripetal and zero-centered steps have arbitrarily fine cutoffs
at which each step and its inverse respect congruence. These are geometric conclusions
of the complex-ground proofs. We enlarge the parameter base for these conclusions
while retaining each original real map.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealTruncChain

variable (C : PuiseuxAmbient)

private abbrev params (C : PuiseuxAmbient) : Set C.N := (realLaurentKummerGround C).S


theorem real_subset_complex : (params C) ⊆ (C.G.real : Set C.N) := by
  have h := realLaurentKummerGround_S_subset_puiseux C
  rwa [puiseuxPaperGround_S_eq] at h

/-- The same carrier, considered with complex Laurent parameters. -/
def complexSet {W : SpecialTransformations.DefinableGeometry.Space LRV C.N}
    (A : DefSet W (params C)) : DefSet W (C.G.real : Set C.N) :=
  ⟨A.carrier, Space.Definable.mono W A.definable (real_subset_complex C)⟩

/-- The same map, considered with complex Laurent parameters. -/
def complexMap {W V : SpecialTransformations.DefinableGeometry.Space LRV C.N}
    {A : DefSet W (params C)} {B : DefSet V (params C)} (f : Map A B) : Map (complexSet C A) (complexSet C B) where
  toFun := f.toFun
  graph_definable := Space.RelationDefinable.mono W V f.graph_definable (real_subset_complex C)

variable {n r s : ℕ}
  {A : DefSet (rawMixedSpace (M := C.N) n r) (params C)}
  {B : DefSet (rawMixedSpace (M := C.N) n s) (params C)}

private def complexZeroCentered (D : ZeroCenteredData A) :
    ZeroCenteredData (complexSet C A) where
  sourceProper := D.sourceProper.base_mono (real_subset_complex C)
  center := D.center
  center_nonzero := D.center_nonzero
  center_definable := D.center_definable.mono (real_subset_complex C)
  invariant := D.invariant

variable {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF C.N) G]

private def complexCentripetal (D : CentripetalData (G := G) A) :
    CentripetalData (G := G) (complexSet C A) where
  coordinate := D.coordinate
  activeTags := complexSet C D.activeTags
  focus := D.focus
  focusMap := complexMap C D.focusMap
  focusMap_eq := D.focusMap_eq
  sourceProper := D.sourceProper.base_mono (real_subset_complex C)
  sourceDoublyBounded := D.sourceDoublyBounded
  tagged := D.tagged
  continuous := D.continuous
  focusRV := D.focusRV
  coefficient := D.coefficient
  coefficient_nonzero := D.coefficient_nonzero
  coefficient_nonnegative := D.coefficient_nonnegative
  coefficient_definable := D.coefficient_definable.mono (real_subset_complex C)
  covariance u hu := by
    obtain ⟨α, β, hα, hβ, hInv, hCov, hBound⟩ := D.covariance u hu
    have h := Set.union_subset_union (real_subset_complex C) (Set.Subset.refl (Set.range (rvValues u)))
    exact ⟨α, β, hα.mono h, fun i => (hβ i).mono h, hInv, hCov, hBound⟩

/-- Base enlargement transports the same special covariant chain constructor by constructor. -/
theorem complexChain {f : Map A B} (D : SpecialCovariantChain (G := G) A B f) :
    SpecialCovariantChain (G := G) (complexSet C A) (complexSet C B) (complexMap C f) := by
  induction D with
  | identity A hA =>
    exact .identity (complexSet C A) (hA.base_mono (real_subset_complex C))
  | regularize A hA hVF =>
    exact .regularize (complexSet C A) (hA.base_mono (real_subset_complex C)) hVF
  | centripetal A D =>
    exact .centripetal (complexSet C A) (complexCentripetal C D)
  | zeroCentered A D =>
    exact .zeroCentered (complexSet C A) (complexZeroCentered C D)
  | comp _ _ hF hG => exact .comp hF hG

/-- Both real endpoints of the chain retain their proper invariance over the real ground. -/
theorem chain_proper {f : Map A B} (D : SpecialCovariantChain (G := G) A B f)
    (hv : ∀ x y : VF C.N, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y) :
    ProperInvariant (params C) A.carrier ∧ ProperInvariant (params C) B.carrier := by
  let Q := (realLaurentKummerGround C).toPaperGround
  let lin := GammaQE.gamma_piecewise_rational_affine (M := C.N)
  have h := D.properHomeomorphism Q.h00 Q.hc lin Q.hκ Q.hs hv Q.hsmall Q.hΓ
  exact ⟨h.inverseCovariant.target_properInvariant Q.h00 Q.hc lin Q.hκ Q.hs hv Q.hsmall Q.hΓ
    (fun a => ⟨f a, Map.inverse_apply f h.bijective a⟩),
    h.covariant.target_properInvariant Q.h00 Q.hc lin Q.hκ Q.hs hv Q.hsmall Q.hΓ h.bijective.surjective⟩

/-- Any transitive comparison valid for individual compatible bijections holds along special chains.
Each step can use its own cofinal cutoffs. -/
theorem compare_chain (m : ℕ+)
    (hv : ∀ x y : VF C.N, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (E : ∀ {r s}, DefSet (rawMixedSpace (M := C.N) n r) (params C) →
      DefSet (rawMixedSpace (M := C.N) n s) (params C) → Prop)
    (hrefl : ∀ {r} (X : DefSet (rawMixedSpace (M := C.N) n r) (params C)), E X X)
    (htrans : ∀ {r s t} {X : DefSet (rawMixedSpace (M := C.N) n r) (params C)}
      {Y : DefSet (rawMixedSpace (M := C.N) n s) (params C)}
      {Z : DefSet (rawMixedSpace (M := C.N) n t) (params C)},
      ProperInvariant (params C) Y.carrier → E X Y → E Y Z → E X Z)
    (hstep : ∀ {r s} {X : DefSet (rawMixedSpace (M := C.N) n r) (params C)}
      {Y : DefSet (rawMixedSpace (M := C.N) n s) (params C)} (f : Map X Y),
      ProperInvariant (params C) X.carrier → ProperInvariant (params C) Y.carrier →
      Function.Bijective f → StepCompat C m (complexMap C f) → E X Y)
    {f : Map A B} (D : SpecialCovariantChain (G := G) A B f) : E A B := by
  induction D with
  | identity X _ => exact hrefl X
  | regularize X hX hVF =>
    have h := chain_proper C (SpecialCovariantChain.regularize (G := G) X hX hVF) hv
    exact hstep (regularization X) h.1 h.2 (regularization_bijective X)
      (regularize_compat C m G hv (complexSet C X) (hX.base_mono (real_subset_complex C)) hVF)
  | centripetal X D =>
    have h := chain_proper C (SpecialCovariantChain.centripetal (G := G) X D) hv
    exact hstep D.bijection h.1 h.2 (D.bijective C.G.model00)
      (centripetal_compat C m G hv (complexSet C X) (complexCentripetal C D))
  | zeroCentered X D =>
    have h := chain_proper C (SpecialCovariantChain.zeroCentered (G := G) X D) hv
    exact hstep D.bijection h.1 h.2 (D.bijective C.G.model00)
      (zeroCentered_compat C m (complexSet C X) (complexZeroCentered C D))
  | comp hF _ ihF ihG => exact htrans (chain_proper C hF hv).2 ihF ihG

end MotivicMilnor.Section3.RealTruncChain
