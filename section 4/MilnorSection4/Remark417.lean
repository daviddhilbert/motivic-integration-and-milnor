import MilnorSection4.MilnorFiberT
import MilnorSection4.Remark49Values
import MilnorSection4.ThetaCompatibility

/-!
# Corollary 4.18 and Remark 4.17

Corollary 4.18 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin) without further
hypotheses: `corollary_4_18_of_values` (`MilnorFiberT.lean`) assumes the two value-group identities of
Remark 4.9, which are proved in `Remark49Values.lean`.

Remark 4.17 composes diagram (3.1) with diagram (4.1): the semialgebraic Euler characteristic of
the real motivic Milnor fibre `𝒮¹ = Vol_puR([𝒳¹])` from Section 3 equals the bounded generalized
Euler characteristic `χ^T_b([𝒳¹])`, and hence matches `χ(F̄_{a,r})` (Theorem 4.15); similarly, the
geometric volume `Vol_{puR,g}([𝒳¹])` yields `χ^T_g([𝒳¹])`, which equals `-χ(F_{a,r})`. The final
vertical arrow of diagram (4.1) is `χ ∘ Θ_puR` (`ThetaCompatibility.lean`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-- The identity `χ^T_g([𝒳¹]) = (-1)^d χ^T_b([𝒳¹])` for an étale chart of dimension `d`, read in
`ℤ` (the step of the proof of Corollary 4.18 that goes through Remark 2.8 and diagrams (3.1),
(4.1)). -/
theorem eK_chiTg_realNonarchimedeanMilnorFiber_eq
    (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) (C : GermChart) (hC : C.EtaleAtOrigin) :
    eK (chiTg I T (realNonarchimedeanMilnorFiberClass C)) =
      (-1 : ℤ) ^ C.dim * eK (chiTb I T (realNonarchimedeanMilnorFiberClass C)) :=
  eK_chiTg_realNonarchimedeanMilnorFiber_eq_of_values I T eK
    (fun _ _ hy => (tGammaChi_signedPullback_of_mem_degree T hy).1)
    (fun _ _ hy => (tGammaChi_signedPullback_of_mem_degree T hy).2) C hC

/-- **Corollary 4.18**: for an étale chart `C` of dimension `d` and sufficiently small
`0 < a ≪ r ≪ 1`, the closed topological Milnor fibre `F̄_{a,r}` and open topological Milnor fibre
`F_{a,r}` satisfy `χ(F̄_{a,r}) = (-1)^(d-1) χ(F_{a,r})` (when `d = 0`, both fibres are empty). -/
theorem corollary_4_18
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) (C : GermChart) (hC : C.EtaleAtOrigin) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r) =
          (-1 : ℤ) ^ (C.dim - 1) *
            ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) :=
  corollary_4_18_of_values hQE hcell heuler htriv I T eK
    (fun _ _ hy => (tGammaChi_signedPullback_of_mem_degree T hy).1)
    (fun _ _ hy => (tGammaChi_signedPullback_of_mem_degree T hy).2) C hC

/-- **Remark 4.17, bounded part**: the real motivic Milnor fibre `𝒮¹` is `Vol_puR([𝒳¹])`, and its
semialgebraic Euler characteristic `χ(𝒮¹)` is `χ^T_b([𝒳¹])` (diagrams (3.1) and (4.1) composed). -/
theorem remark_4_17_bounded (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) (C : GermChart) (hC : C.EtaleAtOrigin) :
    positiveMotivicMilnorClass C hC =
        VolPuR (Algebra.GrothendieckAddGroup.of (traceVFSemiringClass (realMilnorVFObject C hC))) ∧
      kRVarEuler hcell heuler (positiveMotivicMilnorClass C hC) =
        eK (chiTb I T (realNonarchimedeanMilnorFiberClass C)) := by
  refine ⟨remark_3_20 C hC, ?_⟩
  rw [remark_3_20 C hC]
  set x := Algebra.GrothendieckAddGroup.of (traceVFSemiringClass (realMilnorVFObject C hC))
  have hV : VolPuR x = ThetaPuR (retractionBM M₀ hdiv₀ (traceVFIntegral M₀ x)) := rfl
  have h1 := RingHom.congr_fun (kRVarEuler_comp_ThetaPuR hcell heuler eK)
    (retractionBM M₀ hdiv₀ (traceVFIntegral M₀ x))
  have h2 := RingHom.congr_fun (remark_4_9_diagram_bounded' I T).2.2 x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
  rw [hV, h1, ← h2, traceVFToTVF_realMilnorVFObject]

/-- **Remark 4.17, geometric part**: the Euler characteristic of the geometric real volume
`Vol_{puR,g}([𝒳¹])` (in `K RVar[[A]^{-1}]`) is `χ^T_g([𝒳¹])`. -/
theorem remark_4_17_geometric (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) (C : GermChart) (hC : C.EtaleAtOrigin) :
    kRVarEulerLoc hcell heuler (krVarAffineLocEquiv
        (VolPuRG (Algebra.GrothendieckAddGroup.of
          (traceVFSemiringClass (realMilnorVFObject C hC))))) =
      eK (chiTg I T (realNonarchimedeanMilnorFiberClass C)) := by
  set x := Algebra.GrothendieckAddGroup.of (traceVFSemiringClass (realMilnorVFObject C hC))
  have hV : VolPuRG x = ThetaPuRAffineLoc (retractionGM M₀ hdiv₀ (traceVFIntegral M₀ x)) := rfl
  have h1 := RingHom.congr_fun (kRVarEulerLoc_comp_ThetaPuRAffineLoc hcell heuler eK)
    (retractionGM M₀ hdiv₀ (traceVFIntegral M₀ x))
  have h2 := RingHom.congr_fun (remark_4_9_diagram_geometric' I T).2.2 x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
  rw [hV, h1, ← h2, traceVFToTVF_realMilnorVFObject]

/-- **Remark 4.17 with Theorem 4.15**: for `0 < a ≪ r ≪ 1`, the semialgebraic Euler characteristic
`kRVarEuler` of `𝒮¹` agrees with the o-minimal Euler characteristic of the closed topological
Milnor fibre, while `kRVarEulerLoc` of `Vol_{puR,g}` equals the negative of the o-minimal Euler
characteristic of the open topological Milnor fibre. -/
theorem remark_4_17
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) (C : GermChart) (hC : C.EtaleAtOrigin) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        kRVarEuler hcell heuler (positiveMotivicMilnorClass C hC) =
          ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r) ∧
        kRVarEulerLoc hcell heuler (krVarAffineLocEquiv
            (VolPuRG (Algebra.GrothendieckAddGroup.of
              (traceVFSemiringClass (realMilnorVFObject C hC))))) =
          -ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) := by
  obtain ⟨r₀, hr₀, h415⟩ := theorem_4_15 hQE hcell heuler htriv I T eK C
  refine ⟨r₀, hr₀, fun r hr hrl => ?_⟩
  obtain ⟨a₀, ha₀, h⟩ := h415 r hr hrl
  refine ⟨a₀, ha₀, fun a ha hal => ?_⟩
  obtain ⟨hb, hg⟩ := h a ha hal
  exact ⟨(remark_4_17_bounded hcell heuler I T eK C hC).2.trans hb,
    (remark_4_17_geometric hcell heuler I T eK C hC).trans hg⟩

end MotivicMilnor.Section4
