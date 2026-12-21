import «section 8».LiftTrunc

/-!
# Section 3 · The projection of a truncation of a lift

Above a fixed pattern of the structural values, the free coefficients and the
labels determine the truncation of a lift. The projection is a bijection on
Puiseux points. This is the geometric part of the complex library's
`Truncation.piece_class`, stated independently of the coefficient homomorphism
so it can be used with real-definable sets.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.GammaCells

namespace MotivicMilnor.Section3.RealLiftGeometry

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

variable (P : PuiseuxAmbient) {n : ℕ}
variable (U : DiamondIntegral.Section6.MeasuredRVObject (M := P.N) (P.G.real : Set P.N) n)
variable (m : ℕ+) (L : ℕ) (b : Fin n → ℕ)
variable (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1)
variable (Q : Finset (Fin U.object.arity → ℤ))
  (hA : Invariant m b (mixedSet (strace P L (SpecialTransformations.Section4.rvLift U.object))))
  (hQ : Covers m Q (mixedSet (strace P L (SpecialTransformations.Section4.rvLift U.object))))

include hform in
/-- The coordinate selection of the complex lift comparison is bijective on Puiseux points.
The library calculates its contribution in the complex motive ring. Here the bijection
itself is used to transfer the same calculation to the real ground. -/
theorem piece_bijOn {w : Values.Gamma (M := P.N)} {z : Fin n → ℤ}
    {D : DefSet (rawRVSpace (M := Carrier) U.object.arity) {c | baseCarrier c}}
    (hD : IsPiece P U m w z D)
    (hDf : (Set.range (fun u : D => fun i => Values.vrv (u.val i))).Finite)
    (hz0 : ∀ i, 0 ≤ z i + (m : ℕ) * L) (hzb : ∀ i, lead m L z i ≤ b i) :
    Set.BijOn (fun (x : Fin (Kt b U.object.arity) → CanonicalRV.RVSort Carrier) j =>
      x (piz P U m L b z j))
      (Tpiece b (fullTruncDefSet m b Q (strace_definableOver P L _) hA hQ) D).carrier
      (resSetProduct canonicalInterpret_isCanonical D (Lines m L b z) hDf
        (Lines_finite m L b z)).carrier := by
  refine ⟨?_, ?_, ?_⟩
  · rintro r ⟨hrT, hrD⟩
    rw [resSetProduct_mem]
    refine ⟨?_, ?_⟩
    · convert hrD using 1
      funext j
      simp only [piz, Fin.append_left]
    · rw [mem_Lines]
      intro s'
      simp only [piz, Fin.append_right]
      obtain ⟨p, -, -, rfl⟩ := (mem_fullTruncSet_iff m b _ r).mp hrT
      rw [truncOf_coeff]
      exact coeffRV_mem_line _ _
  · rintro r ⟨hrT, hrD⟩ r' ⟨hr'T, -⟩ heq
    obtain ⟨⟨x, t⟩, hp, -, rfl⟩ := (mem_fullTruncSet_iff m b _ r).mp hrT
    obtain ⟨⟨x', t'⟩, hp', -, rfl⟩ := (mem_fullTruncSet_iff m b _ r').mp hr'T
    have hlab : t = t' := funext fun j => by
      have h := congrFun heq (Fin.castAdd _ j)
      simp only [piz, Fin.append_left, truncOf_label] at h
      exact taggedRVEquiv.symm.injective h
    subst hlab
    have hDp : (fun j => rvTag (t j)) ∈ D.carrier := by
      convert hrD using 1
      funext j
      exact (truncOf_label m b (x, t) j).symm
    obtain ⟨hU, u, hu, hz⟩ := labels_data P U m hform hD hDp
    obtain ⟨hU1, hx⟩ := (mem_lift P U L x t).mp hp
    obtain ⟨hU2, hx'⟩ := (mem_lift P U L x' t).mp hp'
    have hxu : ∀ i, rvOfField (tInv L * x i) = some (u i) := fun i => (hx i).trans (hu i)
    have hx'u : ∀ i, rvOfField (tInv L * x' i) = some (u i) := fun i => (hx' i).trans (hu i)
    funext a
    obtain ⟨c, rfl⟩ : ∃ c, a = εt b _ c := ⟨(εt b _).symm a, by simp⟩
    rcases c with kk | j
    · by_cases hf : lead m L z kk.1 < (kk.2 : ℕ)
      · have h := congrFun heq (Fin.natAdd _ (εf m L b z ⟨kk, hf⟩))
        simpa only [piz, Fin.append_right, Equiv.symm_apply_apply] using h
      · push Not at hf
        rw [truncOf_coeff, truncOf_coeff]
        simp only [truncPoint]
        rcases Nat.lt_or_eq_of_le hf with hlt | heq'
        · rw [(cf_lift m L x hxu z hz hz0 kk.1 kk.2).1 hlt, (cf_lift m L x' hx'u z hz hz0 kk.1 kk.2).1 hlt]
        · rw [(cf_lift m L x hxu z hz hz0 kk.1 kk.2).2 heq', (cf_lift m L x' hx'u z hz hz0 kk.1 kk.2).2 heq']
    · rw [truncOf_label, truncOf_label]
  · intro s hs
    rw [resSetProduct_mem] at hs
    obtain ⟨hsD, hsL⟩ := hs
    rw [mem_Lines] at hsL
    let t : Fin U.object.arity → RV := fun j => taggedRVEquiv (s (Fin.castAdd _ j))
    have htD : (fun j => rvTag (t j)) ∈ D.carrier := by
      convert hsD using 1
      funext j
      exact taggedRVEquiv.symm_apply_apply _
    obtain ⟨hU, u, hu, hz⟩ := labels_data P U m hform hD htD
    let c : Idx b → ℂ := fun kk =>
      if h : lead m L z kk.1 < (kk.2 : ℕ) then lineCoeff (taggedRVEquiv (s (Fin.natAdd _ (εf m L b z ⟨kk, h⟩))))
      else if (kk.2 : ℕ) = lead m L z kk.1 then ((u kk.1).2 : ℂ) else 0
    let x := polyRep m b c
    have hlead : ∀ i, c ⟨i, ⟨lead m L z i, Nat.lt_succ_of_le (hzb i)⟩⟩ = ((u i).2 : ℂ) := by
      intro i
      simp only [c, lt_irrefl, dite_false, ite_true]
    have hrv : ∀ i, rvOfField (tInv L * x i) = some (u i) := by
      intro i
      have hui : u i = (Multiplicative.ofAdd ((z i : ℚ) / (m : ℕ)), (u i).2) :=
        Prod.ext (by show (u i).1 = Multiplicative.ofAdd ((z i : ℚ) / (m : ℕ)); rw [← hz i]; rfl) rfl
      rw [hui]
      apply rv_of_coeffs
      · intro δ hδ
        rw [cf_tInv_mul]
        by_cases hlev : ∃ j : Fin (b i + 1), δ + L = lev m j
        · obtain ⟨j, hj⟩ := hlev
          rw [hj, cf_polyRep_level]
          have hjl : (j : ℕ) < lead m L z i := by
            rw [← lev_lt_lead_iff m L z i (hz0 i)]
            linarith
          simp only [c, not_lt.mpr hjl.le, dite_false, hjl.ne, ite_false]
        · push Not at hlev
          exact cf_polyRep_of_not_level m b c i _ hlev
      · rw [cf_tInv_mul]
        have he : (z i : ℚ) / (m : ℕ) + L = lev m ((⟨lead m L z i, Nat.lt_succ_of_le (hzb i)⟩ :
            Fin (b i + 1)) : ℕ) := (lev_lead m L z i (hz0 i)).symm
        rw [he, cf_polyRep_level, hlead]
    have hlift : (x, t) ∈ mixedSet (strace P L (SpecialTransformations.Section4.rvLift U.object)) :=
      (mem_lift P U L x t).mpr ⟨hU, fun i => (hrv i).trans (hu i).symm⟩
    have hRI : RI m (x, t) := by
      refine ⟨fun i => ⟨polyRep_rational m b c i, polyRep_integral m b c i⟩, fun j => ?_⟩
      have h1 := ((hD _).mp htD).1.1.2 j
      exact label_rational_of_lattice P m (r := rvTag (t j)) h1
    refine ⟨truncOf m b (x, t), ⟨(mem_fullTruncSet_iff m b _ _).mpr ⟨_, hlift, hRI, rfl⟩, ?_⟩, ?_⟩
    · convert htD using 1
      funext j
      exact truncOf_label m b (x, t) j
    · funext a
      refine Fin.addCases (fun j => ?_) (fun s' => ?_) a
      · simp only [piz, Fin.append_left]
        rw [truncOf_label]
        exact taggedRVEquiv.symm_apply_apply _
      · simp only [piz, Fin.append_right]
        rw [truncOf_coeff]
        set kk := ((εf m L b z).symm s')
        have hf : lead m L z kk.val.1 < (kk.val.2 : ℕ) := kk.property
        change rvTag (truncPoint m b (polyRep m b c) kk.val) = _
        rw [truncPoint_polyRep]
        simp only [c, hf, dite_true]
        have hk : (⟨kk.val, hf⟩ : Free m L b z) = kk := rfl
        rw [hk, Equiv.apply_symm_apply]
        apply taggedRVEquiv.injective
        change coeffRV (lev m kk.val.2) (lineCoeff (taggedRVEquiv (s (Fin.natAdd _ s')))) = _
        exact coeffRV_lineCoeff (hsL s')


end MotivicMilnor.Section3.RealLiftGeometry
