import MilnorSection3.Zeta.RealTruncation
import MilnorSection3.Zeta.RealTruncTransfer
import MilnorSection3.Zeta.RealValueLines

/-!
# Section 3 · Cutoff independence of the reduced truncation class

Enlarging the cutoff adds one residue line for each new coefficient. The product formula is
proved over the real parameters by detecting a coordinate bijection on the concrete Puiseux
model. The residue lines become affine lines in the reduced RES ring, so the normalization
cancels the additional factors.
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
open DiamondIntegral.Section8.GammaCells
open MotivicMilnor.Section2

local instance lemma85ConcreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance lemma85ConcreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

namespace MotivicMilnor.Section3

local notation "C" => Closed.ambient
local notation "K" => closedRealLaurentKummerGround
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "S" => RealTruncation.realParameters

open RealTruncation RealRESClasses

variable {n l : ℕ}

/-- The normalized reduced-RES class `[A[m; b]] * [𝔸]^{-∑ b_i}` in `ReducedRESAffineLoc P` for the
real-definable truncation at denominator `m : ℕ+` and nonnegative integer cutoff numerators
`b : Fin n → ℕ` (representing `b_i = m β_i`, so `∑ b_i = m ∑ β_i`). -/
def normalizedTruncClass (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hi : Invariant m b (mixedSet (trace A))) (hRV : RVSupportDoublyBounded A.carrier) :
    ReducedRESAffineLoc P :=
  algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
    (reducedClass P (realTruncObject m b A hi hRV) (by
      have h := realTruncObject_finite m b A hi hRV
      apply h.subset
      rintro _ ⟨u, rfl⟩
      exact ⟨u.val, u.property, rfl⟩)) *
    Retraction.reducedRESAffineInv P ^ (∑ i, b i)

namespace RealLemma85

theorem finiteValues (m : ℕ+) (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S)
    (hi : Invariant m b (mixedSet (trace A))) (hRV : RVSupportDoublyBounded A.carrier) :
    FiniteValues P (realTruncObject m b A hi hRV) := by
  have h := realTruncObject_finite m b A hi hRV
  apply h.subset
  rintro _ ⟨u, rfl⟩
  exact ⟨u.val, u.property, rfl⟩

private abbrev ECount {b b' : Fin n → ℕ} := Fintype.card (Extra b b')

/-- The lower-cutoff coordinates and the extra coefficients, in their respective orders. -/
def cutoffEquiv {b b' : Fin n → ℕ} (h : ∀ i, b i ≤ b' i) :
    Fin (Kt b' l) ≃ Fin (Kt b l + ECount (b := b) (b' := b')) :=
  (εt b' l).symm.trans ((splitEquiv h).trans ((Equiv.sumCongr (εt b l)
    (Fintype.equivFin (Extra b b'))).trans finSumFinEquiv))

private theorem cutoffEquiv_low {b b' : Fin n → ℕ} (h : ∀ i, b i ≤ b' i)
    (a : Idx b ⊕ Fin l) :
    (cutoffEquiv (l := l) h).symm (Fin.castAdd _ (εt b l a)) =
      εt b' l ((splitEquiv h).symm (.inl a)) := by
  simp only [cutoffEquiv, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply, Equiv.symm_symm]

private theorem cutoffEquiv_high {b b' : Fin n → ℕ} (h : ∀ i, b i ≤ b' i)
    (a : Extra b b') :
    (cutoffEquiv (l := l) h).symm (Fin.natAdd _ (Fintype.equivFin (Extra b b') a)) =
      εt b' l (.inl a.val) := by
  simp only [cutoffEquiv, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply, Equiv.symm_symm,
    splitEquiv_symm_extra]

theorem mem_cutoff_product (m : ℕ+) {b b' : Fin n → ℕ} (h : ∀ i, b i ≤ b' i)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S) (hRV : RVSupportDoublyBounded A.carrier)
    (hi : Invariant m b (mixedSet (trace A))) (hi' : Invariant m b' (mixedSet (trace A)))
    (u : Fin (Kt b' l) → CanonicalRV.RVSort Carrier) :
    u ∈ RealTruncTransfer.Trace (realTruncObject m b' A hi' hRV) ↔
      u ∘ (cutoffEquiv (l := l) h).symm ∈ RealTruncTransfer.Trace
        (resSetProduct (P).hc (realTruncObject m b A hi hRV)
          (RealValueLines.lines (extraWt m (Fintype.equivFin (Extra b b'))))
          (finiteValues m b A hi hRV) (RealValueLines.lines_finite _)) := by
  change elementaryRVMap (C).e ∘ u ∈ (realTruncObject m b' A hi' hRV).carrier ↔
    (elementaryRVMap (C).e ∘ (u ∘ (cutoffEquiv (l := l) h).symm)) ∈
      (resSetProduct (P).hc (realTruncObject m b A hi hRV)
        (RealValueLines.lines (extraWt m (Fintype.equivFin (Extra b b'))))
        (finiteValues m b A hi hRV) (RealValueLines.lines_finite _)).carrier
  rw [realTruncObject_mem_trace, resSetProduct_mem, RealValueLines.mem_lines]
  let v := fun a => taggedRVEquiv (u (εt b' l a))
  have hl : (fun i => (elementaryRVMap (C).e ∘ (u ∘ (cutoffEquiv (l := l) h).symm))
      (Fin.castAdd _ i)) ∈ (realTruncObject m b A hi hRV).carrier ↔
      restrict h v ∈ truncSet m b (mixedSet (trace A)) := by
    exact (realTruncObject_mem_trace m b A hi hRV _).trans (by
      unfold fullTruncSet
      have he : (fun a => taggedRVEquiv (u ((cutoffEquiv (l := l) h).symm (Fin.castAdd _ (εt b l a))))) =
          restrict h v := by
        funext a
        rw [cutoffEquiv_low]
        cases a with
        | inl k => rw [splitEquiv_symm_low]; rfl
        | inr j => rw [splitEquiv_symm_label]; rfl
      rw [Set.mem_ofPred_eq]
      exact Iff.of_eq (congrArg (fun w => w ∈ truncSet m b (mixedSet (trace A))) he))
  have hh : (∀ j, (elementaryRVMap (C).e ∘ (u ∘ (cutoffEquiv (l := l) h).symm))
      (Fin.natAdd _ j) ∈ valueLineSet K (extraWt m (Fintype.equivFin (Extra b b')) j)) ↔
      ∀ a : Extra b b', v (.inl a.val) ∈ Line (lev m a.val.2) := by
    rw [← (Fintype.equivFin (Extra b b')).forall_congr_right]
    apply forall_congr'
    intro a
    simp only [Function.comp_apply, cutoffEquiv_high, extraWt]
    have ea := (Fintype.equivFin (Extra b b')).symm_apply_apply a
    rw [ea]
    let x := u (εt b' l (.inl a.val))
    have ex : elementaryRVMap (C).e x = eRV C (taggedRVEquiv x) := by
      apply Subtype.ext
      exact congrArg (C).e (congrArg Subtype.val (taggedRVEquiv.symm_apply_apply x)).symm
    change elementaryRVMap (C).e x ∈ _ ↔ taggedRVEquiv x ∈ _
    rw [ex]
    exact RealValueLines.mem_valueLine _ _
  rw [hl, hh]
  change v ∈ truncSet m b' (mixedSet (trace A)) ↔ _
  rw [lemma_8_5_sets m h _ hi]
  constructor
  · exact fun ⟨hu, hv⟩ => ⟨hu, fun a => hv a.val⟩
  · rintro ⟨hu, hv⟩
    refine ⟨hu, fun k => ?_⟩
    by_cases hk : b k.1 < (k.2 : ℕ)
    · exact hv ⟨k, hk⟩
    · obtain ⟨a, ha⟩ := (lowEquiv h).surjective ⟨k, hk⟩
      obtain ⟨p, _, _, _, hp⟩ := hu
      have hval := congrFun hp (.inl a)
      change v (.inl (restrictIdx h a)) = coeffRV (lev m a.2) (cf (p.1 a.1) (lev m a.2)) at hval
      have hidx : restrictIdx h a = k := congrArg Subtype.val ha
      rw [← hidx, hval]
      exact coeffRV_mem_line _ _

/-- Refining the cutoff multiplies the unnormalized class by one copy of `[A]` per extra
coefficient. -/
theorem reducedClass_refine (m : ℕ+) {b b' : Fin n → ℕ} (h : ∀ i, b i ≤ b' i)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S) (hRV : RVSupportDoublyBounded A.carrier)
    (hi : Invariant m b (mixedSet (trace A))) (hi' : Invariant m b' (mixedSet (trace A))) :
    reducedClass P (realTruncObject m b' A hi' hRV) (finiteValues m b' A hi' hRV) =
      reducedClass P (realTruncObject m b A hi hRV) (finiteValues m b A hi hRV) *
        Retraction.reducedRESAffineClass P ^ ECount (b := b) (b' := b') := by
  let D := realTruncObject m b A hi hRV
  let D' := realTruncObject m b' A hi' hRV
  let lines := RealValueLines.lines (extraWt m (Fintype.equivFin (Extra b b')))
  let G := resSetProduct (P).hc D lines (finiteValues m b A hi hRV) (RealValueLines.lines_finite _)
  have he := mem_cutoff_product m h A hRV hi hi'
  let π := cutoffEquiv (l := l) h
  have hb : Set.BijOn (fun u => u ∘ π.symm) (RealTruncTransfer.Trace D') (RealTruncTransfer.Trace G) := by
    refine ⟨fun u hu => (he u).mp hu, ?_, ?_⟩
    · intro x _ y _ heq
      exact funext fun i => by simpa only [Function.comp_apply, Equiv.symm_apply_apply]
        using (congrFun heq (π i))
    · intro y hy
      have hcomp : (y ∘ π) ∘ π.symm = y := funext fun i => congrArg y (π.apply_symm_apply i)
      exact ⟨y ∘ π, (he _).mpr (hcomp.symm ▸ hy), hcomp⟩
  rw [RealTruncTransfer.reducedClass_reindex_of_trace D' G (finiteValues m b' A hi' hRV)
    (originalDomain_finite_values (P).hc _) π.symm hb, reducedClass_product, RealValueLines.reduced_lines]

/-- Comparable cutoffs give the same normalized class. -/
theorem normalizedTruncClass_refine (m : ℕ+) {b b' : Fin n → ℕ} (h : ∀ i, b i ≤ b' i)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S) (hRV : RVSupportDoublyBounded A.carrier)
    (hi : Invariant m b (mixedSet (trace A))) (hi' : Invariant m b' (mixedSet (trace A))) :
    normalizedTruncClass m b' A hi' hRV = normalizedTruncClass m b A hi hRV := by
  have hs : (∑ i, b' i) = (∑ i, b i) + ECount (b := b) (b' := b') := by
    have he := card_extend (l := l) h
    rw [card_idx, card_idx] at he
    change (∑ i, b' i) = (∑ i, b i) + Fintype.card (Extra b b')
    omega
  rw [normalizedTruncClass, normalizedTruncClass, reducedClass_refine m h A hRV hi hi',
    hs, map_mul, map_pow, pow_add]
  calc
    _ = (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
        (reducedClass P (realTruncObject m b A hi hRV) (finiteValues m b A hi hRV)) *
        Retraction.reducedRESAffineInv P ^ (∑ i, b i)) *
      (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) (Retraction.reducedRESAffineClass P) *
        Retraction.reducedRESAffineInv P) ^ ECount (b := b) (b' := b') := by
          rw [mul_pow]
          ring
    _ = _ := by rw [Retraction.reducedRESAffineClass_mul_inv, one_pow, mul_one]

end RealLemma85

/-- Cutoff independence for `normalizedTruncClass` in `ReducedRESAffineLoc P`: for a fixed
positive integer denominator `m : ℕ+`, the normalized reduced RES class `[A[m; b]] * [𝔸]^{-∑ b_i}`
does not depend on the choice of nonnegative integer cutoff numerators `b : Fin n → ℕ`. -/
theorem normalizedTruncClass_independent (m : ℕ+) (b b' : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := (C).N) n l) S) (hRV : RVSupportDoublyBounded A.carrier)
    (hi : Invariant m b (mixedSet (trace A))) (hi' : Invariant m b' (mixedSet (trace A))) :
    normalizedTruncClass m b A hi hRV = normalizedTruncClass m b' A hi' hRV := by
  let c := fun i => max (b i) (b' i)
  have h₀ : ∀ i, b i ≤ c i := fun i => le_max_left _ _
  have h₁ : ∀ i, b' i ≤ c i := fun i => le_max_right _ _
  have hc := invariant_mono m h₀ hi
  exact (RealLemma85.normalizedTruncClass_refine m h₀ A hRV hi hc).symm.trans
    (RealLemma85.normalizedTruncClass_refine m h₁ A hRV hi' hc)

end MotivicMilnor.Section3
