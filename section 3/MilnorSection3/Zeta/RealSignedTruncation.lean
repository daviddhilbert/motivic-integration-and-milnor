import MilnorSection3.Zeta.RealLemma85
import MilnorSection3.Zeta.RealTruncBounds

/-!
# Section 3 · Truncation classes at signed cutoffs

An invariant subset of the valuation-ring polydisc is empty if any cutoff is negative.
This lets the indexed coefficient construction use natural indices while the normalized
class and its independence are stated at all of the paper's integral numerators.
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

namespace MotivicMilnor.Section3

local instance signedConcreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance signedConcreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

local notation "C" => Closed.ambient
local notation "K" => closedRealLaurentKummerGround
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "S" => RealTruncation.realParameters

open RealTruncation RealRESClasses RealTruncBounds

variable {n l : ℕ}

namespace RealSignedTruncation

/-- Clamping a negative cutoff to zero in an integral invariant set only alters the
presentation of the empty truncation. -/
theorem invariant (m : ℕ+) (b : Fin n → ℤ) (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hO : Integral C A.carrier) (hi : AmbInvariant C (signedRadius C m b) A.carrier) :
    Truncation.Invariant m (fun i => (b i).toNat) (mixedSet (trace A)) :=
  invariant_toNat C m b A hO hi

theorem empty_truncation (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hi : Truncation.Invariant m b (mixedSet (trace A))) (hRV : RVSupportDoublyBounded A.carrier)
    (hA : A.carrier = ∅) :
    (realTruncObject m b A hi hRV).carrier = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hne
  obtain ⟨u, hu, hC⟩ := RealRESm.exists_puCPoint (realTruncObject m b A hi hRV).definable hne
  have hc : ∀ j, (u j).val ∈ Set.range (C).e := by
    intro j
    rw [← KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range C]
    exact hC j
  choose z hz using hc
  have hs (j : Fin (Kt b l)) : iRV (z j) := (e_sort C .rv (z j)).mp
    (by change iRV ((C).e (z j)); rw [hz]; exact (u j).property)
  let w : Fin (Kt b l) → CanonicalRV.RVSort Carrier := fun j => ⟨z j, hs j⟩
  have he : elementaryRVMap (C).e ∘ w = u := funext fun j => Subtype.ext (hz j)
  have hw := (realTruncObject_mem_trace m b A hi hRV w).mp (he.symm ▸ hu)
  obtain ⟨p, hp, _, _⟩ := (mem_fullTruncSet_iff m b _ w).mp hw
  have hmem := (mem_trace A p).mp hp
  exact (hA ▸ hmem).elim

/-- The affine line as a unit in the localized reduced RES ring. -/
def affineUnit : (ReducedRESAffineLoc P)ˣ :=
  Units.mkOfMulEqOne (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
    (Retraction.reducedRESAffineClass P)) (Retraction.reducedRESAffineInv P)
    (Retraction.reducedRESAffineClass_mul_inv P)

end RealSignedTruncation

/-- Definable RV truncation of an integral invariant set `A ⊆ Oⁿ × RVˡ` at denominator `m : ℕ+`
and signed integer cutoff numerators `b : Fin n → ℤ` (`β_i = b_i / m`). When any `b_i < 0`,
integrality forces `A` to be empty, so clamping `b_i` via `Int.toNat` preserves the truncation;
no finite-to-one assumption on the VF projection is needed to form this object. -/
def realTruncObjectSigned (m : ℕ+) (b : Fin n → ℤ) (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hO : Integral C A.carrier) (hi : AmbInvariant C (signedRadius C m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier) :
    DefSet (rawRVSpace (M := (C).N) (Kt (fun i => (b i).toNat) l)) S :=
  realTruncObject m (fun i => (b i).toNat) A (RealSignedTruncation.invariant m b A hO hi) hRV

/-- Level-`m` lattice criterion `RealRESm.onLattice m` for the underlying RV domain of the
signed-cutoff truncation `realTruncObjectSigned`. -/
theorem realTruncObjectSigned_onLattice (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hO : Integral C A.carrier) (hi : AmbInvariant C (signedRadius C m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier) :
    RealRESm.onLattice m (realTruncObjectSigned m b A hO hi hRV).carrier :=
  realTruncObject_onLattice m _ A _ hRV

/-- Real-ground `RES` object associated with `realTruncObjectSigned m b A hO hi hRV`, using the
canonical structural map (which replaces any zero RV coordinate by the unit). -/
def realTruncRESObject (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hO : Integral C A.carrier) (hi : AmbInvariant C (signedRadius C m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier) :
    GammaGroundRESObject (K).hc (K).B_Γ (Kt (fun i => (b i).toNat) l) :=
  nativeRESObjectOfGammaSet (K).hc (K).B_Γ
    (GammaGroundDefSet.ofReal (realTruncObjectSigned m b A hO hi hRV))
    (realTruncObject_finite m _ A _ hRV)

/-- States `RESm m` membership for the signed-cutoff truncation object `realTruncRESObject`. -/
theorem realTruncRESObject_RESm (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hO : Integral C A.carrier) (hi : AmbInvariant C (signedRadius C m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier) :
    RESm m (realTruncRESObject m b A hO hi hRV) :=
  realTruncObjectSigned_onLattice m b A hO hi hRV

/-- The normalized reduced-RES class `[A[m; b]] * [𝔸]^{-∑ b_i}` in `ReducedRESAffineLoc P` using
the signed integer cutoff numerators `b : Fin n → ℤ` in the exponent (including the empty case). -/
def normalizedTruncClassSigned (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hO : Integral C A.carrier) (hi : AmbInvariant C (signedRadius C m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier) : ReducedRESAffineLoc P :=
  algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
    (reducedClass P (realTruncObjectSigned m b A hO hi hRV) (RealLemma85.finiteValues m _ A _ hRV)) *
    ((RealSignedTruncation.affineUnit ^ (-∑ i, b i) : (ReducedRESAffineLoc P)ˣ) : ReducedRESAffineLoc P)

namespace RealSignedTruncation

theorem signed_eq_clamped (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hO : Integral C A.carrier) (hi : AmbInvariant C (signedRadius C m b) A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier) :
    normalizedTruncClassSigned m b A hO hi hRV =
      normalizedTruncClass m (fun i => (b i).toNat) A (invariant m b A hO hi) hRV := by
  let D := realTruncObject m (fun i => (b i).toNat) A (invariant m b A hO hi) hRV
  let a := algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
    (reducedClass P D (RealLemma85.finiteValues m _ A _ hRV))
  change a * ((affineUnit ^ (-∑ i, b i) : (ReducedRESAffineLoc P)ˣ) : ReducedRESAffineLoc P) =
    a * Retraction.reducedRESAffineInv P ^ (∑ i, (b i).toNat)
  by_cases hne : A.carrier.Nonempty
  · have hb := nonneg_of_nonempty C m b hO hi hne
    have hs : ((∑ i, (b i).toNat : ℕ) : ℤ) = ∑ i, b i := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hb i))
    rw [← hs, zpow_neg, zpow_natCast, ← inv_pow]
    rfl
  · have he : D.carrier = ∅ := empty_truncation m (fun i => (b i).toNat) A
      (invariant m b A hO hi) hRV (Set.not_nonempty_iff_eq_empty.mp hne)
    have ha : a = 0 := by
      dsimp only [a]
      rw [reducedClass_empty P _ _ he, map_zero]
    rw [ha, zero_mul, zero_mul]

end RealSignedTruncation

/-- Cutoff independence of `normalizedTruncClassSigned` across arbitrary signed integer numerators
`b, b' : Fin n → ℤ` (parametrizing cutoffs in `(m⁻¹ℤ)ⁿ`) for any integral invariant set `A` with
doubly bounded RV labels. -/
theorem normalizedTruncClassSigned_independent (m : ℕ+) (b b' : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S) (hO : Integral C A.carrier)
    (hi : AmbInvariant C (signedRadius C m b) A.carrier)
    (hi' : AmbInvariant C (signedRadius C m b') A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier) :
    normalizedTruncClassSigned m b A hO hi hRV = normalizedTruncClassSigned m b' A hO hi' hRV := by
  rw [RealSignedTruncation.signed_eq_clamped, RealSignedTruncation.signed_eq_clamped]
  exact normalizedTruncClass_independent m _ _ A hRV _ _

/-- The canonical normalized truncation class `Ã[m]` in `ReducedRESAffineLoc P`, defined by
selecting an admissible signed cutoff `b : Fin n → ℤ` via `Classical.choose h`; it is independent
of this choice by `Atilde_eq_normalizedTruncClass`. -/
def Atilde (m : ℕ+) (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hO : Integral C A.carrier) (hRV : RVSupportDoublyBounded A.carrier)
    (h : ∃ b : Fin n → ℤ, AmbInvariant C (signedRadius C m b) A.carrier) :
    ReducedRESAffineLoc P :=
  normalizedTruncClassSigned m (Classical.choose h) A hO (Classical.choose_spec h) hRV

/-- Identifies the canonical representative `Atilde m A hO hRV h` in `ReducedRESAffineLoc P` with
the normalized class `normalizedTruncClassSigned m b A hO hi hRV` at any admissible signed
cutoff `b : Fin n → ℤ`. -/
theorem Atilde_eq_normalizedTruncClass (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S) (hO : Integral C A.carrier)
    (hRV : RVSupportDoublyBounded A.carrier)
    (h : ∃ b' : Fin n → ℤ, AmbInvariant C (signedRadius C m b') A.carrier)
    (hi : AmbInvariant C (signedRadius C m b) A.carrier) :
    Atilde m A hO hRV h = normalizedTruncClassSigned m b A hO hi hRV :=
  normalizedTruncClassSigned_independent m _ b A hO _ hi hRV

end MotivicMilnor.Section3
