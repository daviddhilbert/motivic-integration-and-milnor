import MilnorSection3.Zeta.RealDagger
import MilnorSection3.Zeta.RealTheorem319RV
import MilnorSection2.DiamondEuler
import «section 4».RVStrictBoundedCompatibility

/-!
# Section 3.4 · Theorem 3.19 over the real Laurent ground

The chart calculation extends by additivity to the bounded RV ring. The zeta series
and `𝔼^◇` both descend modulo the annular ideal, and a constant zero-form diamond
object has an integral in the image of the natural subring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open DiamondIntegral.Section4 DiamondIntegral.Section6 DiamondIntegral.Section8.RationalSeries
open MotivicMilnor.Section2
open SpecialTransformations.Section3

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "J" => relativeAnnularIdeal P

variable {R : Type*} [CommRing R] (θ : ReducedRESRing P →+* R) (L : Rˣ)

namespace RealTheorem319

open RVStrictBoundedComparison

/-- The strict bounded RV classes additively generate the bounded RV ring, so chart
limits give the limit for every class using the integer-part extension of `Z`. -/
theorem hasLimit_ring (x : MeasuredBoundedRVRing P) :
    HasLimit L (realZeta θ L x) (-(θ (diamondRetraction P x))) := by
  let e := equivalence (P).BT
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy := ObjectClassAdditiveGeneration.mem_span (RVStrictBoundedCompatibility.presentation (P).BT) y
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨k, a⟩, rfl⟩ := hy
    change HasLimit L (realZeta θ L (equivalence (P).BT (objectClass a)))
      (-(θ (diamondRetraction P (equivalence (P).BT (objectClass a)))))
    rw [equivalence_objectClass]
    refine RealTheorem319RV.hasLimit_proper θ L a.toBoundedChart ?_
    intro u hu i
    exact ⟨a.toChart.domain_definable.proper u hu i, a.infinity_free u hu i⟩
  | zero => simpa only [map_zero, neg_zero] using hasLimit_zero L
  | add y z _ _ hy hz =>
    simpa only [map_add, neg_add] using hy.add L hz
  | neg y _ hy =>
    simpa only [map_neg] using RealDagger.hasLimit_neg L hy

/-- The map `𝔼^◇` on `K μRV^db[*] / J_var` in (3.16), obtained by descent from the
bounded RV ring. -/
def eulerOnQuotient : (MeasuredBoundedRVRing P ⧸ J) →+* ReducedRESRing P :=
  Ideal.Quotient.lift J (diamondRetraction P) fun _ hx =>
    RingHom.mem_ker.mp (diamondRetraction_relativeAnnularIdeal_zero P hx)

private theorem of_hasLimit {s : PowerSeries R} {c : R} (h : HasLimit L s (-c)) :
    ∃ z : DaggerFinite L, daggerExpansion L z = s ∧ -limitAtInfinity L z = c :=
  ⟨RealDagger.daggerOfHasLimit L h, RealDagger.expansion_daggerOfHasLimit L h, by simp⟩

end RealTheorem319

/-- In the proof of Theorem 3.19, the zeta series of a class modulo `J_var` (for `∫^◇[𝒳] = [𝐔]/J_var`
it is `Z¹(T)`).

Both the series and its limit are well defined on the annular quotient. The integer-part
extension allows an arbitrary quotient class here, including the image of the natural subring. -/
theorem theorem_3_19_quotient (hL : (L : R) = θ (Retraction.reducedRESAffineClass P))
    (q : MeasuredBoundedRVRing P ⧸ J) :
    ∃ z : DaggerFinite L, daggerExpansion L z = realZetaQuotient θ L hL q ∧
      -limitAtInfinity L z = θ (RealTheorem319.eulerOnQuotient q) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [RealZeta.quotient_mk]
  exact RealTheorem319.of_hasLimit L (RealTheorem319.hasLimit_ring θ L x)

/-- Theorem 3.19, reduced to the RV side as in its proof: for `𝐔` in the natural subring, the
series `Z([𝐔])(T)` lies in the dagger ring and its limit at infinity is `−(Ξ ∘ Θ ∘ 𝔼^◇)([𝐔])`.

Here `x` is any element of the natural subring. The coefficient ring is arbitrary and
`θ` incorporates `Ξ ∘ Θ`, and `L` is the chosen unit representing `θ([A])`. The witness
`z` expresses both membership in the dagger ring and the existence of a finite limit. -/
theorem theorem_3_19 (hL : (L : R) = θ (Retraction.reducedRESAffineClass P))
    (x : naturalRingAll θ) :
    ∃ z : DaggerFinite L, daggerExpansion L z = realZeta θ L x ∧
      -limitAtInfinity L z = θ (diamondRetraction P x) := by
  have h := theorem_3_19_quotient θ L hL (Ideal.Quotient.mk J x)
  rw [RealZeta.quotient_mk] at h
  exact h

/-- Theorem 3.19, equation (3.16): the zeta function lies in the dagger ring, and minus its limit
at infinity is the image of `[𝒳]` under `Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇`.

The statement applies to every diamond VF object with constant zero form, expressed by
`1` in the multiplicative value group, in place of the particular object `𝒳`.
The localized coefficient map `Ξ ∘ Θ` is replaced by `θ` and `L = θ([A])`. -/
theorem theorem_3_19_vf (hL : (L : R) = θ (Retraction.reducedRESAffineClass P))
    {k : ℕ} (A : DiamondVFObject P k) (hA : ∀ p, gammaMapValue A.form p = 1) :
    ∃ z : DaggerFinite L,
      daggerExpansion L z = realZetaQuotient θ L hL
        (theorem_2_6_diamondIntegral P (diamondKVFClass P A)) ∧
      -limitAtInfinity L z = θ (RealTheorem319.eulerOnQuotient
        (theorem_2_6_diamondIntegral P (diamondKVFClass P A))) := by
  obtain ⟨x, hxn, hx⟩ := remark_3_14_integral_mem_natural_image θ A 0 (by simpa using hA)
  rw [← hx, RealZeta.quotient_mk]
  exact theorem_3_19 θ L hL ⟨x, hxn⟩

end MotivicMilnor.Section3
