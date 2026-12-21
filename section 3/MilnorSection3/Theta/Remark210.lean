import MilnorSection2.Diamond
import MilnorSection3.Theta.Volumes

/-!
# Section 3 · Upper portion of the summary diagram (Remark 2.10)

Formalization of Remark 2.10 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin):
appending the retraction compatibility diagram (2.7) (`𝔼^◇ = 𝔼_b ∘ forget` on `K μRV^db[*]`,
descended modulo the relative annular ideal `J_var`) to the left square of the diamond integration
diagram (2.4) (`∫ ∘ forget = forget ∘ ∫^◇`) and composing with the equivariant realization
isomorphism `Θ : !K RES ≃+* K^{δ̂} Var_ℝ` over `S = ℝ((t))` yields the upper portion of the
paper's summary diagram:

* the descended diamond retraction `𝔼^◇ : K μRV^db[*] / J_var →+* !K RES`
  (`diamondRetractionOnQuotient`) and its compatibility with `𝔼_b : K RV[*] / (P − 1) →+* !K RES`
  (`diagram_2_7_jVar`);
* the pre-realization upper square `𝔼^◇ ∘ ∫^◇ = 𝔼_b ∘ ∫ ∘ forget` on `K μVF^◇[*]` for any
  `PaperGround M` (`remark_2_10_reducedRES`);
* the equivariant upper-diagram equality `Θ ∘ 𝔼^◇ ∘ ∫^◇ = Θ ∘ 𝔼_b ∘ ∫ ∘ forget = Vol^{δ̂} ∘ forget`
  on `K μVF^◇[*]` over `S = ℝ((t))` (`remark_2_10_ambient`, `remark_2_10`, `remark_2_10_volDelta`);
* the real-point specialization `Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇ = Vol^ℝ ∘ forget = Vol_puR ∘ (−/F_puR) ∘ forget`
  connecting the upper portion of the summary diagram to the real-Puiseux volume operator
  (`remark_2_10_real_ambient`, `remark_2_10_real`).

Conventions: the value group `Γ` is written multiplicatively, `KRVar` is presented as the quotient
of `K Var_ℝ` by the ideal of varieties without real points, and the working category of dihedral
varieties uses affine orbit neighbourhoods instead of quasi-projectivity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Classical
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

/-! ### Part 1: Descended diamond retraction `𝔼^◇` on `K μRV^db[*] / J_var` and pre-`Θ` square -/

section GeneralPaperGround

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The diamond Euler retraction `𝔼^◇ : K μRV^db[*] / J_var →+* !K RES`, obtained by descending
`diamondRetraction P : K μRV^db[*] →+* !K RES` along the vanishing of `𝔼^◇` on the relative
annular ideal `J_var` (`diamondRetraction_relativeAnnularIdeal_zero P`). -/
def diamondRetractionOnQuotient (P : PaperGround M) :
    MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P →+* ReducedRESRing P :=
  Ideal.Quotient.lift (relativeAnnularIdeal P) (diamondRetraction P)
    (fun _ hx => RingHom.mem_ker.mp (diamondRetraction_relativeAnnularIdeal_zero P hx))

@[simp]
theorem diamondRetractionOnQuotient_mk (P : PaperGround M) (x : MeasuredBoundedRVRing P) :
    diamondRetractionOnQuotient P (Ideal.Quotient.mk (relativeAnnularIdeal P) x) =
      diamondRetraction P x :=
  rfl

/-- **Diagram (2.7) on `K μRV^db[*] / J_var`**:
descending diagram (2.7) (`diamondRetraction P = retractionB P ∘ forgetBoundedToOrdinaryRV P`)
modulo `J_var` on the source and `(P − 1)` on the intermediate ring gives the equality of ring
homomorphisms `𝔼^◇ = 𝔼_b ∘ forget : K μRV^db[*] / J_var →+* !K RES`. -/
theorem diagram_2_7_jVar (P : PaperGround M) :
    diamondRetractionOnQuotient P =
      (retractionBOnQuotient P).comp (diamondRVQuotientToOrdinary P) := by
  apply Ideal.Quotient.ringHom_ext
  exact diagram_2_7 P

/-- **Remark 2.10 (pre-`Θ` upper rectangle over any `PaperGround M`)**:
appending the quotient form of diagram (2.7) (`diagram_2_7_jVar P`) to the left square of
diagram (2.4) (`theorem_2_6_diagram_left P`) gives the equality of ring homomorphisms
`𝔼^◇ ∘ ∫^◇ = 𝔼_b ∘ ∫ ∘ forget : K μVF^◇[*] →+* !K RES`. -/
theorem remark_2_10_reducedRES (P : PaperGround M) :
    (diamondRetractionOnQuotient P).comp (theorem_2_6_diamondIntegral P).toRingHom =
      ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom).comp
        (forgetDiamondToVF P) := by
  calc (diamondRetractionOnQuotient P).comp (theorem_2_6_diamondIntegral P).toRingHom
      = ((retractionBOnQuotient P).comp (diamondRVQuotientToOrdinary P)).comp
          (theorem_2_6_diamondIntegral P).toRingHom := by
            rw [diagram_2_7_jVar P]
    _ = (retractionBOnQuotient P).comp
          ((diamondRVQuotientToOrdinary P).comp (theorem_2_6_diamondIntegral P).toRingHom) :=
          RingHom.comp_assoc _ _ _
    _ = (retractionBOnQuotient P).comp
          ((theorem_2_4_vfIntegral P).toRingHom.comp (forgetDiamondToVF P)) := by
          rw [theorem_2_6_diagram_left P]
    _ = ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom).comp
          (forgetDiamondToVF P) :=
          (RingHom.comp_assoc _ _ _).symm

end GeneralPaperGround

/-! ### Part 2: Remark 2.10 with `Θ : !K RES ≃+* K^{δ̂} Var_ℝ` over `ℝ((t))` -/

/-- **Remark 2.10 (general `PuiseuxAmbient`)**:
appending diagram (2.7) to the left square of diagram (2.4) and composing with the equivariant
realization isomorphism `Θ : !K RES ≃+* K^{δ̂} Var_ℝ` yields the equality of ring homomorphisms
`Θ ∘ 𝔼^◇ ∘ ∫^◇ = Θ ∘ 𝔼_b ∘ ∫ ∘ forget : K μVF^◇[*] →+* K^{δ̂} Var_ℝ` over `S = ℝ((t))`. -/
theorem remark_2_10_ambient (A : PuiseuxAmbient) :
    ((ThetaAmbient A).toRingHom.comp
          (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
        (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom =
      (((ThetaAmbient A).toRingHom.comp
            (retractionBOnQuotient (realLaurentPaperGround A))).comp
          (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom).comp
        (forgetDiamondToVF (realLaurentPaperGround A)) := by
  let P := realLaurentPaperGround A
  calc ((ThetaAmbient A).toRingHom.comp (diamondRetractionOnQuotient P)).comp
        (theorem_2_6_diamondIntegral P).toRingHom
      = (ThetaAmbient A).toRingHom.comp
          ((diamondRetractionOnQuotient P).comp (theorem_2_6_diamondIntegral P).toRingHom) :=
          RingHom.comp_assoc _ _ _
    _ = (ThetaAmbient A).toRingHom.comp
          (((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom).comp
            (forgetDiamondToVF P)) := by
          rw [remark_2_10_reducedRES P]
    _ = (((ThetaAmbient A).toRingHom.comp (retractionBOnQuotient P)).comp
          (theorem_2_4_vfIntegral P).toRingHom).comp (forgetDiamondToVF P) := by
          simp only [RingHom.comp_assoc]

/-- **Remark 2.10 (`Vol^{δ̂}` form, general `PuiseuxAmbient`)**:
`Θ ∘ 𝔼^◇ ∘ ∫^◇ = Vol^{δ̂} ∘ forget` as ring homomorphisms `K μVF^◇[*] →+* K^{δ̂} Var_ℝ`. -/
theorem remark_2_10_volDelta_ambient (A : PuiseuxAmbient) :
    ((ThetaAmbient A).toRingHom.comp
          (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
        (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom =
      (VolDeltaAmbient A).comp (forgetDiamondToVF (realLaurentPaperGround A)) :=
  remark_2_10_ambient A

/-- **Remark 2.10 (upper portion of the summary diagram over `S = ℝ((t))`)**:
appending the retraction compatibility diagram (2.7) to the left square of the diamond integration
diagram (2.4) and composing with the equivariant realization isomorphism
`Θ : !K RES ≃+* K^{δ̂} Var_ℝ` over `S = ℝ((t))` (`closedRealLaurentKummerGround`) gives the
equality of ring homomorphisms
`Θ ∘ 𝔼^◇ ∘ ∫^◇ = Θ ∘ 𝔼_b ∘ ∫ ∘ forget : K μVF^◇[*] →+* K^{δ̂} Var_ℝ`. -/
theorem remark_2_10 :
    (Theta.toRingHom.comp
          (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
        (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom =
      ((Theta.toRingHom.comp
            (retractionBOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
          (theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom).comp
        (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround) :=
  remark_2_10_ambient DiamondIntegral.Section8.Closed.ambient

/-- Pointwise form of Remark 2.10 on every element `x ∈ K μVF^◇[*]`:
`Θ(𝔼^◇(∫^◇ x)) = Θ(𝔼_b(∫ (forget x)))`. -/
theorem remark_2_10_apply
    (x : DiamondVFRing closedRealLaurentKummerGround.toPaperGround) :
    Theta (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround
        (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround x)) =
      Theta (retractionBOnQuotient closedRealLaurentKummerGround.toPaperGround
        (theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround
          (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround x))) :=
  RingHom.congr_fun remark_2_10 x

/-- **Remark 2.10 (`Vol^{δ̂}` form over `S = ℝ((t))`)**:
`Θ ∘ 𝔼^◇ ∘ ∫^◇ = Vol^{δ̂} ∘ forget : K μVF^◇[*] →+* K^{δ̂} Var_ℝ`. -/
theorem remark_2_10_volDelta :
    (Theta.toRingHom.comp
          (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
        (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom =
      VolDelta.comp (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround) :=
  remark_2_10

/-! ### Part 3: Composition with `Ξ` and connection to `Vol^ℝ` and `Vol_puR` -/

/-- **Remark 2.10 + Remark 3.13 (real-point summary diagram, general `PuiseuxAmbient`)**:
composing Remark 2.10 with `Ξ : K^{δ̂} Var_ℝ →+* K RVar` identifies `Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇` with
both `Vol^ℝ ∘ forget` and `Vol_puR ∘ (−/F_puR) ∘ forget` as ring homomorphisms
`K μVF^◇[*] →+* K RVar`. -/
theorem remark_2_10_real_ambient (A : PuiseuxAmbient) :
    (Xi.comp
          (((ThetaAmbient A).toRingHom.comp
              (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
            (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom)) =
        (VolRealAmbient A).comp (forgetDiamondToVF (realLaurentPaperGround A)) ∧
      (Xi.comp
          (((ThetaAmbient A).toRingHom.comp
              (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
            (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom)) =
        ((VolPuRAmbient A).comp
            (vfTraceRingHom (realPuiseuxHenselianSubstructure A))).comp
          (forgetDiamondToVF (realLaurentPaperGround A)) := by
  have h1 :
      Xi.comp
          (((ThetaAmbient A).toRingHom.comp
              (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
            (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom) =
        (VolRealAmbient A).comp (forgetDiamondToVF (realLaurentPaperGround A)) := by
    rw [remark_2_10_volDelta_ambient A, ← RingHom.comp_assoc]
    rfl
  exact ⟨h1, by rw [volume_trace_square_ambient A]; exact h1⟩

/-- **Remark 2.10 + Remark 3.13 (real-point summary diagram over `S = ℝ((t))`)**:
`Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇ = Vol^ℝ ∘ forget = Vol_puR ∘ (−/F_puR) ∘ forget` on `K μVF^◇[*]`. -/
theorem remark_2_10_real :
    Xi.comp
        ((Theta.toRingHom.comp
            (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
          (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom) =
      VolReal.comp (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround) ∧
    Xi.comp
        ((Theta.toRingHom.comp
            (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
          (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom) =
      (VolPuR.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure)).comp
        (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround) :=
  remark_2_10_real_ambient DiamondIntegral.Section8.Closed.ambient

end MotivicMilnor.Section3
