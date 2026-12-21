import MilnorSection3.Zeta.RealTruncChain
import MilnorSection3.Zeta.RealParameterDescent
import «section 8».TruncGood
import Section9.AffineMixedMaps

/-!
# Section 3 · Bounds and cutoffs for truncation over the real ground

The concrete truncation construction uses nonnegative integral indices and finitely many
label value patterns. An integral ambient set invariant at a cutoff can be nonempty only if
each cutoff is nonnegative. Valuation compatibility and enlargement of the real parameters
give the required concrete bounds, invariance, and label hypotheses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry SpecialTransformations.Section9
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section6 DiamondIntegral.Section8
open DiamondIntegral.Section8.Truncation DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.GammaCells
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealTruncBounds

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

variable (C : PuiseuxAmbient) {n l : ℕ}

private abbrev params : Set C.N := (realLaurentKummerGround C).S

local notation "S" => params C
local notation "π" => uniformizerValue C
local notation "Γ" => Values.Gamma (M := C.N)

def signedRadius (m : ℕ+) (b : Fin n → ℤ) : Fin n → Γ :=
  fun i => qpow π ((b i : ℚ) / (m : ℕ))

def Integral (A : Set (Mixed C.N n l)) : Prop :=
  ∀ a ∈ A, ∀ i, 1 ≤ Values.vfValueHom (a.1 i)

theorem ambInvariant_iff_alphaInvariant {ρ : Fin n → Γ} {A : Set (Mixed C.N n l)} :
    AmbInvariant C ρ A ↔ ∀ u, AlphaInvariant ρ (vfFibre A u) := by
  constructor
  · intro h u x y hxy
    exact ⟨fun hx => h (x, u) hx y hxy, fun hy => h (y, u) hy x hxy.symm⟩
  · intro h a ha x hx
    exact ((h a.2) a.1 x hx).mp ha

/-- A negative-coordinate cutoff forces an invariant subset of the valuation-ring polydisc
to be empty. Move one coordinate by a monomial with exponent strictly between the cutoff
and zero. Both points cannot be integral because their difference has negative value. -/
theorem nonneg_of_nonempty (m : ℕ+) (b : Fin n → ℤ) {A : Set (Mixed C.N n l)}
    (hO : Integral C A) (hInv : AmbInvariant C (signedRadius C m b) A)
    (hne : A.Nonempty) : ∀ i, 0 ≤ b i := by
  intro i
  by_contra! h
  let β : ℚ := (b i : ℚ) / (m : ℕ)
  have hm : (0 : ℚ) < (m : ℕ) := by exact_mod_cast m.pos
  have hβ : β < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) hm
  obtain ⟨q, hq, hq0⟩ := exists_between hβ
  obtain ⟨f, hf, _, hord⟩ := Galois.exists_rvOfField (Multiplicative.ofAdd q, (1 : ℂˣ))
  let w := eVF C f
  have hw : Values.vfValueHom w = (qpow π q).val := by
    rw [value_eVF C f hf, hord]
    rfl
  obtain ⟨a, ha⟩ := hne
  let x := Function.update a.1 i (a.1 i - w)
  have hclose : Congruent (signedRadius C m b) a.1 x := by
    intro j
    by_cases hji : j = i
    · subst j
      change (qpow π β).val < Values.vfValueHom (a.1 i - x i)
      rw [show x i = a.1 i - w from Function.update_self i _ _, sub_sub_cancel, hw]
      exact (Hm.qpow_lt_iff C).mpr hq
    · change (signedRadius C m b j).val < Values.vfValueHom (a.1 j - x j)
      rw [show x j = a.1 j from Function.update_of_ne hji _ _, sub_self]
      exact gamma_lt_value_zero _
  have hx := hInv a ha x hclose
  have hdiff := (le_min (hO a ha i) (hO (x, a.2) hx i)).trans
    (vfValue_min_le_sub (a.1 i) (x i))
  rw [show x i = a.1 i - w from Function.update_self i _ _, sub_sub_cancel, hw] at hdiff
  have hsmall : (qpow π q).val < (qpow π 0).val := (Hm.qpow_lt_iff C).mpr hq0
  rw [Hm.qpow_zero' C] at hsmall
  exact (not_lt_of_ge hdiff) hsmall

theorem rad_toNat (m : ℕ+) (b : Fin n → ℤ) (hb : ∀ i, 0 ≤ b i) :
    rad C m (fun i => (b i).toNat) 0 = signedRadius C m b := by
  funext i
  have hi : ((b i).toNat : ℚ) = b i := by exact_mod_cast Int.toNat_of_nonneg (hb i)
  simp [rad, lev, signedRadius, hi]

theorem isIntegral_of_ambient {y : Ser} (hy : 1 ≤ Values.vfValueHom (eVF C y)) :
    IsIntegral y := by
  by_cases hz : y = 0
  · exact isIntegral_of_ordS (by rw [hz, ordS_zero]; exact le_top)
  apply isIntegral_of_ordS
  have hne : (y : HahnSeries ℚ ℂ) ≠ 0 := fun h => hz (Subtype.ext h)
  rw [ordS, ← HahnSeries.order_eq_orderTop_of_ne_zero hne, WithTop.coe_le_coe]
  apply (Hm.qpow_le_iff C).mp
  rw [Hm.qpow_zero' C]
  rw [value_eVF C y hz] at hy
  exact hy

/-- The scaled trace used by the complex proof, on the same real-definable ambient set. -/
abbrev scale (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S) :
    Set (Fin (n + l) → Carrier) :=
  strace C L (RealTruncChain.complexSet C A)

theorem mem_scaled_trace (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (p : (Fin n → Ser) × (Fin l → RV)) :
    p ∈ mixedSet (scale C L A) ↔ ePoint C (unscaleP L p) ∈ A.carrier :=
  mem_strace C L (RealTruncChain.complexSet C A) p

theorem mem_scale_zero (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (p : (Fin n → Ser) × (Fin l → RV)) :
    p ∈ mixedSet (scale C 0 A) ↔ ePoint C p ∈ A.carrier := by
  rw [mem_scaled_trace]
  rw [show unscaleP 0 p = p from Prod.ext (funext fun i => by simp [unscaleP, tInv]) rfl]

theorem scale_zero_eq_trace (A : DefSet (rawMixedSpace (M := C.N) n l) S) :
    mixedSet (scale C 0 A) = mixedSet (traceRaw C (RealTruncChain.complexSet C A)) := by
  ext p
  rw [mem_scale_zero, mem_mixedSet_trace]
  rfl

theorem rationalIntegral_zero (m : ℕ+) (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (hO : Integral C A.carrier) :
    RationalIntegral m (mixedSet (traceRaw C (RealTruncChain.complexSet C A))) := by
  intro p hp _ i
  rw [mem_mixedSet_trace] at hp
  exact isIntegral_of_ambient C (hO _ hp i)

theorem invariant_toNat (m : ℕ+) (b : Fin n → ℤ)
    (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (hO : Integral C A.carrier) (hInv : AmbInvariant C (signedRadius C m b) A.carrier) :
    Truncation.Invariant m (fun i => (b i).toNat)
      (mixedSet (traceRaw C (RealTruncChain.complexSet C A))) := by
  by_cases hne : A.carrier.Nonempty
  · have hb := nonneg_of_nonempty C m b hO hInv hne
    rw [← scale_zero_eq_trace]
    have hrad : AmbInvariant C (rad C m (fun i => (b i).toNat) 0) A.carrier := by
      rwa [rad_toNat C m b hb]
    exact invariant_strace C m (fun i => (b i).toNat) 0 (RealTruncChain.complexSet C A) hrad
  · intro x x' u hx _
    exact (hne ⟨_, (mem_mixedSet_trace C (RealTruncChain.complexSet C A) (x, u)).mp hx⟩).elim

theorem covers (m : ℕ+) (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (hRV : RVSupportDoublyBounded A.carrier) :
    ∃ Q : Finset (Fin l → ℤ), Covers m Q (mixedSet (scale C L A)) :=
  covers_strace C m L (RealTruncChain.complexSet C A) hRV

theorem labelsNonzero (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (hRV : RVSupportDoublyBounded A.carrier) :
    LabelsNonzero (mixedSet (scale C L A)) :=
  labelsNonzero_strace C L (RealTruncChain.complexSet C A) hRV

theorem labelsNonzero_zero (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (hRV : RVSupportDoublyBounded A.carrier) :
    LabelsNonzero (mixedSet (traceRaw C (RealTruncChain.complexSet C A))) := by
  rw [← scale_zero_eq_trace]
  exact labelsNonzero C 0 A hRV

theorem eVF_tPow_field (L : ℕ) : eVF C (tPow L) ∈ ambientRealLaurentSubfield C := by
  have ht : eVF C tS = (RealGround.realAmbientUniformizer C).val :=
    (RealGround.realAmbientUniformizer_val_eq C).symm
  have hpow : eVF C (tPow L) = (RealGround.realAmbientUniformizer C).val ^ L := by
    change eVF C (tS ^ L) = _
    rw [eVF_eq, map_pow, ← eVF_eq, ht]
  rw [hpow]
  exact pow_mem (RealGround.realAmbientUniformizer C).property L

theorem eVF_tPow_mem (L : ℕ) : (eVF C (tPow L)).val ∈ S :=
  Or.inl ⟨_, eVF_tPow_field C L, rfl⟩

theorem tPow_realName (L : ℕ) :
    Sum.inl (tPow L) ∈ RealParameterDescent.realNames C :=
  eVF_tPow_mem C L

theorem rv_tPow_realName (L : ℕ) :
    Sum.inr (rvOfField (tPow L)) ∈ RealParameterDescent.realNames C := by
  change C.e (Sum.inr (rvOfField (tPow L))) ∈ S
  rw [← ambientPuiseux_rv_val C.e]
  exact Or.inr ⟨_, ⟨eVF C (tPow L), eVF_tPow_field C L, rfl⟩, rfl⟩

theorem vf_zero_mem : (0 : VF C.N).val ∈ S :=
  Or.inl ⟨_, (ambientRealLaurentSubfield C).zero_mem, rfl⟩

/-- Multiply the field coordinates by `t^L` and retain the RV labels. -/
def scaleMap (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S) :
    Map A (DefSet.univ (rawMixedSpace (M := C.N) n l) S) :=
  affineMixedMap A (fun _ => eVF C (tPow L)) (fun _ => 0)
    (fun _ => eVF_tPow_mem C L) (fun _ => vf_zero_mem C)

theorem scaleMap_apply (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S) (a : A) :
    (scaleMap C L A a).val = (fun i => eVF C (tPow L) * a.val.1 i, a.val.2) := by
  simp [scaleMap]

def scaleDefSet (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S) :
    DefSet (rawMixedSpace (M := C.N) n l) S :=
  ⟨Set.range (fun a => (scaleMap C L A a).val), (scaleMap C L A).definable_image⟩

def ambientUnscale (L : ℕ) (p : Mixed C.N n l) : Mixed C.N n l :=
  (fun i => eVF C (tInv L) * p.1 i, p.2)

theorem mem_scaleDefSet (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (p : Mixed C.N n l) :
    p ∈ (scaleDefSet C L A).carrier ↔ ambientUnscale C L p ∈ A.carrier := by
  have hL : eVF C (tInv L) * eVF C (tPow L) = 1 := by
    rw [eVF_eq, eVF_eq, ← map_mul, tInv, inv_mul_cancel₀ (tPow_ne_zero L), map_one]
  constructor
  · rintro ⟨a, rfl⟩
    change ambientUnscale C L (scaleMap C L A a).val ∈ A.carrier
    rw [scaleMap_apply]
    have h : ambientUnscale C L (fun i => eVF C (tPow L) * a.val.1 i, a.val.2) = a.val :=
      Prod.ext (funext fun i => by change _ * (_ * _) = _; rw [← mul_assoc, hL, one_mul]) rfl
    exact h.symm ▸ a.property
  · intro hp
    let a : A := ⟨ambientUnscale C L p, hp⟩
    refine ⟨a, ?_⟩
    change (scaleMap C L A a).val = p
    rw [scaleMap_apply]
    apply Prod.ext
    · funext i
      change eVF C (tPow L) * (eVF C (tInv L) * p.1 i) = p.1 i
      rw [← mul_assoc, mul_comm (eVF C (tPow L)), hL, one_mul]
    · rfl

theorem unscale_ePoint (L : ℕ) (p : (Fin n → Ser) × (Fin l → RV)) :
    ambientUnscale C L (ePoint C p) = ePoint C (unscaleP L p) := by
  apply Prod.ext
  · funext i
    change eVF C (tInv L) * eVF C (p.1 i) = eVF C (tInv L * p.1 i)
    rw [eVF_eq, eVF_eq, eVF_eq, map_mul]
  · rfl

theorem scaleDefSet_trace (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S) :
    mixedSet (traceRaw C (RealTruncChain.complexSet C (scaleDefSet C L A))) =
      mixedSet (scale C L A) := by
  ext p
  rw [mem_mixedSet_trace, mem_scaled_trace]
  exact (mem_scaleDefSet C L A (ePoint C p)).trans (by rw [unscale_ePoint])

theorem scaleDefSet_rvBounded (L : ℕ) (A : DefSet (rawMixedSpace (M := C.N) n l) S)
    (hRV : RVSupportDoublyBounded A.carrier) : RVSupportDoublyBounded (scaleDefSet C L A).carrier := by
  obtain ⟨γ, hγ⟩ := hRV
  exact ⟨γ, fun p hp i => hγ (ambientUnscale C L p) ((mem_scaleDefSet C L A p).mp hp) i⟩

end MotivicMilnor.Section3.RealTruncBounds
