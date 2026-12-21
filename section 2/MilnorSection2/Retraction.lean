import MilnorSection2.Setting
import MilnorSection2.ValueHull
import MilnorSection2.Tensor
import «section 4».Section4LinkedRemarks
import «section 4».Section4GammaAffineDischarged
import «section 4».RESDimensionFreeCategory
import FubiniTheorems.Prerequisites.Euler.Section3RVRingEquivalences
import FubiniTheorems.Prerequisites.Euler.Section3TensorRingEquivalences
import FubiniTheorems.Prerequisites.Euler.Section3TensorComparisonSquares
import FubiniTheorems.Prerequisites.Euler.GammaOrdinaryTranslations
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundTails
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundGammaRESLift

/-!
# Section 2 · Proposition 2.7 (the retractions `E_g` and `E_b`)

Formalization of Proposition 2.7 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin)
in the standing setting `PaperGround M` (`MilnorSection2/Setting.lean`).

## Conventions and encodings

* **Domain `K RV[*]`**: the Grothendieck ring `GammaGroundRVGrothendieckRing P.hc P.B_Γ`, which is
  the target of `psiGroup P` in `MilnorSection2/Tensor.lean`. The retractions from
  `diamond_integral` (`Section4LinkedRemarks.geometricRetraction`, `boundedRetraction`, and
  `RVT001OrdinaryNormalization`) live on the chart presentation `RVOrdinaryRing.Ring P.B_Γ` (and its
  quotient by `P - 1`), and are transported to `GammaGroundRVGrothendieckRing P.hc P.B_Γ` through
  the ring equivalence `Section3RVRingEquivalences.ordinary P.hc P.B_Γ`.
* **Targets `!K RES`, `!K RES[[1]^{-1}]`, and `!K RES[[A]^{-1}]`**:
  - `!K RES` is `ReducedRESRing P := RESDimensionFreeReduction.Ring P.B_Γ`, which is `K RES[*]`
    modulo both the identification of degrees (`[1] = 1`, `RESDimensionFreeRing.degreeIdeal`) and
    the value-fibre relations `[γ^♯] = [G_m]` for definable `γ ∈ Γ`
    (`RESOrdinaryReduction.fibreIdeal`, matching [Forey–Yin, Notation 4.3]).
  - `!K RES[[A]^{-1}]` is `ReducedRESAffineLoc P := RESAffineLocalization.Target P.B_Γ`, i.e.,
    `Localization.Away (Retraction.reducedRESAffineClass P)` where `[A] = [G_m] + [1] = [G_m] + 1`.
  - `!K RES[[1]^{-1}]` is `ReducedRESPointLoc P := Localization.Away (Retraction.reducedRESPointClass P)`,
    canonically isomorphic to `!K RES` via `reducedRESPointLocEquiv P` since `[1] = 1` in `!K RES`.
    In `Retraction.reducedRESHomogPointLocEquiv` and `Retraction.retractionB_homogPointLoc_psiGroup`,
    we also record the canonical isomorphism with the degree-zero homogeneous localization
    `(!K RES[*][[1]^{-1}])_0` (`RESPointLocalization.Ring P.B_Γ`), where `[1]` retains degree `1`
    and `[1]^{-(k+l)}` cancels degree `k + l` before forgetting degrees.
* **Multiplicative value group `Γ`**: the paper writes `Γ` additively (`0`, `γ + δ`, `(0, +∞)`);
  the Lean libraries write `Values.Gamma` multiplicatively (`1`, `γ * δ`, `{γ | 1 < γ 0}`), while
  preserving the additive/valuative order direction (`1 < vrv(u)` means `v(x) > 0`, i.e.,
  `RV^{\circ\circ}`). In `PaperGround M`, `P.B_Γ = ⟨P.S, Γ(S)⟩` and `gammaDefinable_B_Γ_iff_BT`
  (`ValueHull.lean`) shows that `P.B_Γ`-definable elements of `Γ` coincide with `S`-definable
  elements (`ℚ ⊗ Γ(S)`).
* **Degree of `P - 1` in clause (i)**: the element `P = [1] - [RV^{\circ\circ}]`
  (`Retraction.rvClassP P`) lies in degree `1` (`K RV[1]`, proved in `Retraction.rvClassP_degree_one`),
  while `1` is the multiplicative identity in degree `0` (`K RV[0]`), so `P - 1` lies in `K RV[*]`
  (mixing degrees `1` and `0`, just as in [Forey–Yin, §3–4]).
* **Homogeneous pieces `K RES[k]` and `K Γ[l]`**: represented by the group completions
  `Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k)` and
  `Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)`, embedded injectively into
  `K RES[*]` and `K Γ[*]` via `Retraction.resDegreeHom P k` and `Retraction.gammaDegreeHom P l`.
  We prove in `Retraction.resDegreeHom_range_iff_chartGradedPiece` and
  `Retraction.gammaDegreeHom_range_iff_chartGradedPiece` that their ranges match the chart-ring
  gradings `RESOrdinaryGrading.gradedPiece P.B_Γ k` and `GammaOrdinaryGrading.gradedPiece P.B_Γ l`
  exactly.
* **Euler characteristics `χ_g` and `χ_b`**: defined on `K Γ[*] = GammaGroundGammaGrothendieckRing
  P.hc P.B_Γ` by transporting `GammaOrdinaryEulerEvaluation.evaluation` at `t = (1 : ℤ)` across
  `Section3GammaRingEquivalences.ordinary P.hc P.B_Γ`. On every definable piece `G`, `chiG` agrees
  with the alternating sum of cell dimensions from
  `GammaContinuousDecomposition.euler_characteristic_discharged` ([Forey–Yin, Remark 4.2]), and
  both `chiG` and `chiB` are invariant under definable coordinate translations
  `gammaObjectCoordTranslate`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4
open Algebra.GrothendieckAddGroup
open scoped BigOperators TensorProduct

namespace MotivicMilnor.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

attribute [local instance] gammaGroundUnmeasuredTensorGammaRing
  gammaGroundUnmeasuredTensorFiniteGammaRing gammaGroundUnmeasuredTensorRVRing

/-! ### Auxiliary constructions and transport lemmas (`MotivicMilnor.Section2.Retraction`) -/

namespace Retraction

/-- The unary Γ rational-affine input, discharged in `diamond_integral`. -/
abbrev linearInput : DiamondIntegral.Section2.GammaPiecewiseRationalAffineInput (M := M) :=
  DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine (M := M)

/-- The ordinary presentation of `P.B_Γ` that `diamond_integral` requires
(`ApprovedT001Presentation.Ordinary`), constructed from its Section 3 tensor kernel theorem. -/
theorem ordinaryPresentation (P : PaperGround M) :
    ApprovedT001Presentation.Ordinary P.B_Γ :=
  Section3T001Integration.ordinary (hc := P.hc) P.context.uncountable.le P.hs P.h00
    P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma

/-- The graded Euler evaluation `K RV[*] → !K RES[*]` on the chart presentation. -/
def chartEval (P : PaperGround M) (kind : EulerKind) :
    RVOrdinaryRing.Ring P.B_Γ →+* RESOrdinaryReduction.ReducedRing P.B_Γ :=
  RVT001OrdinaryDescent.evaluation P.h00 (linearInput (M := M)) P.context.uncountable.le P.hs
    P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
    (ordinaryPresentation P) kind

/-- The `ℤ`-valued o-minimal Euler characteristic on the ordinary Γ chart ring. -/
def chartChi (P : PaperGround M) (kind : EulerKind) :
    GammaOrdinaryRing.Ring P.B_Γ →+* ℤ :=
  GammaOrdinaryEulerEvaluation.evaluation P.h00 (linearInput (M := M)) P.context.uncountable.le
    P.hs P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
    (1 : ℤ) kind

/-- The raw bounded retraction `K RV[*] → !K RES` on the chart presentation. -/
def chartBoundedRaw (P : PaperGround M) :
    RVOrdinaryRing.Ring P.B_Γ →+* RESDimensionFreeReduction.Ring P.B_Γ :=
  RVT001OrdinaryNormalization.boundedRaw P.h00 (linearInput (M := M)) P.context.uncountable.le P.hs
    P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
    (ordinaryPresentation P)

/-- The raw homogeneous geometric retraction `K RV[*] → (!K RES[*][[A]^{-1}])_0` on the chart
presentation. -/
def chartHomogeneousRaw (P : PaperGround M) :
    RVOrdinaryRing.Ring P.B_Γ →+* RESAffineLocalization.Source P.B_Γ :=
  RVT001OrdinaryNormalization.homogeneousRaw P.h00 (linearInput (M := M)) P.context.uncountable.le
    P.hs P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
    (ordinaryPresentation P)

/-- The raw geometric retraction `K RV[*] → !K RES[[A]^{-1}]` on the chart presentation. -/
def chartGeometricRaw (P : PaperGround M) :
    RVOrdinaryRing.Ring P.B_Γ →+* RESAffineLocalization.Target P.B_Γ :=
  (RESAffineLocalization.comparison P.B_Γ).comp (chartHomogeneousRaw P)

theorem chartBoundedRaw_eq_linked (P : PaperGround M) :
    chartBoundedRaw P =
      (Section4LinkedRemarks.boundedRetraction P.hc P.h00 P.context.uncountable.le P.hs
        P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma).comp
        (RVOrdinaryPNormalization.quotient P.B_Γ) := by
  ext x
  rfl

theorem chartGeometricRaw_eq_linked (P : PaperGround M) :
    chartGeometricRaw P =
      (Section4LinkedRemarks.geometricRetraction P.hc P.h00 P.context.uncountable.le P.hs
        P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma).comp
        (RVOrdinaryPNormalization.quotient P.B_Γ) := by
  ext x
  rfl

/-- In `Localization.Away a`, `algebraMap a * invSelf a = 1`. -/
theorem algebraMap_mul_invSelf {R : Type*} [CommRing R] (a : R) :
    algebraMap R (Localization.Away a) a * IsLocalization.Away.invSelf a = 1 := by
  have h := IsLocalization.mk'_spec (Localization.Away a) (1 : R)
    (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
  rw [map_one] at h
  exact (mul_comm _ _).trans h

/-- In `Localization.Away a`, the fraction `r / a^n` equals `algebraMap r * (a⁻¹)^n`. -/
theorem localization_mk_pow_eq_mul_invSelf_pow {R : Type*} [CommRing R] (a r : R) (n : ℕ) :
    Localization.mk r (⟨a ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a) =
      algebraMap R (Localization.Away a) r * (IsLocalization.Away.invSelf a) ^ n := by
  symm
  rw [Localization.mk_eq_mk'_apply]
  apply (IsLocalization.eq_mk'_iff_mul_eq (S := Localization.Away a)).mpr
  change (algebraMap R (Localization.Away a) r * (IsLocalization.Away.invSelf a) ^ n) *
      algebraMap R (Localization.Away a) (a ^ n) = algebraMap R (Localization.Away a) r
  have hinv : IsLocalization.Away.invSelf a * algebraMap R (Localization.Away a) a = 1 :=
    (mul_comm _ _).trans (algebraMap_mul_invSelf a)
  rw [map_pow, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

/-- In `Localization.Away a`, if `a = 1`, then `invSelf a = 1`. -/
theorem invSelf_eq_one_of_eq_one {R : Type*} [CommRing R] {a : R} (ha : a = 1) :
    (IsLocalization.Away.invSelf a : Localization.Away a) = 1 := by
  subst ha
  have h := algebraMap_mul_invSelf (1 : R)
  rwa [map_one, one_mul] at h

/-- Canonical ring isomorphism `Localization.Away a ≃+* R` when `a = 1`. -/
def localizationAwayOneEquiv {R : Type*} [CommRing R] {a : R} (ha : a = 1) :
    Localization.Away a ≃+* R := by
  subst ha
  let f : Localization.Away (1 : R) →+* R :=
    IsLocalization.Away.lift (1 : R) (g := RingHom.id R) isUnit_one
  let g : R →+* Localization.Away (1 : R) := algebraMap R (Localization.Away (1 : R))
  have hfg : f.comp g = RingHom.id R := by
    apply RingHom.ext
    intro x
    exact IsLocalization.Away.lift_eq (S := Localization.Away (1 : R)) (1 : R)
      (g := RingHom.id R) isUnit_one x
  have hgf : g.comp f = RingHom.id (Localization.Away (1 : R)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (1 : R))
    apply RingHom.ext
    intro x
    exact congrArg g (IsLocalization.Away.lift_eq (S := Localization.Away (1 : R)) (1 : R)
      (g := RingHom.id R) isUnit_one x)
  exact RingEquiv.ofRingHom f g hfg hgf

@[simp] theorem localizationAwayOneEquiv_algebraMap {R : Type*} [CommRing R] {a : R}
    (ha : a = 1) (x : R) :
    localizationAwayOneEquiv ha (algebraMap R (Localization.Away a) x) = x := by
  subst ha
  exact IsLocalization.Away.lift_eq (S := Localization.Away (1 : R)) (1 : R)
    (g := RingHom.id R) isUnit_one x

/-- Extensionality for `GammaOrdinaryCharts.Chart` by equality of underlying support sets. -/
theorem gammaOrdinaryChart_ext {B : Base (M := M)} {n : ℕ}
    {a b : GammaOrdinaryCharts.Chart B n} (h : a.support = b.support) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Cast the codomain of a `GammaGroundBijection` along an equality of `GammaGroundGammaObject`s. -/
def castRVLiftBijection {P : PaperGround M} {k : ℕ}
    {A : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := M) k)}
    {U V : GammaGroundGammaObject P.hc P.B_Γ 1} (h : U = V)
    (f : GammaGroundBijection A U.rvLift.domain) :
    GammaGroundBijection A V.rvLift.domain := by
  subst h
  exact f

/-! #### Special classes and canonical maps into `!K RES`, `!K RES[[A]^{-1}]`, `!K RES[[1]^{-1}]` -/

/-- The class `[G_m]` of the multiplicative torus in `!K RES = RESDimensionFreeReduction.Ring P.B_Γ`. -/
abbrev reducedRESTorusClass (P : PaperGround M) : RESDimensionFreeReduction.Ring P.B_Γ :=
  RVOrdinaryDimensionFreeEvaluation.torusClass P.B_Γ

/-- The image of the degree-`1` point class `[1]` in `!K RES` (which equals `1`). -/
abbrev reducedRESPointClass (P : PaperGround M) : RESDimensionFreeReduction.Ring P.B_Γ :=
  RESDimensionFreeReduction.fromGradedReduced P.B_Γ (RESOrdinaryReduction.pointClass P.B_Γ)

/-- In `!K RES`, the degree-`1` point class `[1]` becomes `1`. -/
@[simp] theorem reducedRESPointClass_eq_one (P : PaperGround M) :
    reducedRESPointClass P = 1 :=
  RVOrdinaryDimensionFreeEvaluation.point_value_one P.B_Γ

/-- The class `[A] = [G_m] + [1]` of the affine line in `!K RES`. -/
abbrev reducedRESAffineClass (P : PaperGround M) : RESDimensionFreeReduction.Ring P.B_Γ :=
  RESAffineLocalization.dimensionFreeAffine P.B_Γ

/-- In `!K RES`, the class of the affine line satisfies `[A] = [G_m] + 1`. -/
theorem reducedRESAffineClass_eq (P : PaperGround M) :
    reducedRESAffineClass P = reducedRESTorusClass P + 1 :=
  RVOrdinaryDimensionFreeEvaluation.affineClass_eq P.B_Γ

/-- The inverse `[A]^{-1}` of the affine line class in `!K RES[[A]^{-1}]`. -/
def reducedRESAffineInv (P : PaperGround M) : RESAffineLocalization.Target P.B_Γ :=
  IsLocalization.Away.invSelf (reducedRESAffineClass P)

/-- `[A] * [A]^{-1} = 1` in `!K RES[[A]^{-1}]`. -/
@[simp] theorem reducedRESAffineClass_mul_inv (P : PaperGround M) :
    algebraMap (RESDimensionFreeReduction.Ring P.B_Γ) (RESAffineLocalization.Target P.B_Γ)
        (reducedRESAffineClass P) * reducedRESAffineInv P = 1 :=
  algebraMap_mul_invSelf (reducedRESAffineClass P)

/-- The inverse `[1]^{-1}` of the degree-`1` point class in `!K RES[[1]^{-1}]`. -/
def reducedRESPointInv (P : PaperGround M) : Localization.Away (reducedRESPointClass P) :=
  IsLocalization.Away.invSelf (reducedRESPointClass P)

/-- `[1] * [1]^{-1} = 1` in `!K RES[[1]^{-1}]`. -/
@[simp] theorem reducedRESPointClass_mul_inv (P : PaperGround M) :
    algebraMap (RESDimensionFreeReduction.Ring P.B_Γ) (Localization.Away (reducedRESPointClass P))
        (reducedRESPointClass P) * reducedRESPointInv P = 1 :=
  algebraMap_mul_invSelf (reducedRESPointClass P)

/-- Since `[1] = 1` in `!K RES`, `[1]^{-1} = 1` in `!K RES[[1]^{-1}]`. -/
@[simp] theorem reducedRESPointInv_eq_one (P : PaperGround M) :
    reducedRESPointInv P = 1 :=
  invSelf_eq_one_of_eq_one (reducedRESPointClass_eq_one P)

/-- Canonical ring isomorphism `!K RES ≃+* (!K RES[*][[1]^{-1}])_0` identifying `!K RES` with the
degree-zero homogeneous localization of the graded reduced RES ring `!K RES[*]` at the degree-`1`
point `[1]` ([Forey–Yin, Remark 4.4]). -/
def reducedRESHomogPointLocEquiv (P : PaperGround M) :
    RESDimensionFreeReduction.Ring P.B_Γ ≃+* RESPointLocalization.Ring P.B_Γ :=
  RESPointLocalization.dimensionFreeEquiv P.B_Γ

/-- Canonical quotient homomorphism from the categorical graded ring `K RES[*]` to the graded
reduced ring `!K RES[*]` (`RESOrdinaryReduction.ReducedRing P.B_Γ`). -/
def resToGradedReducedRES (P : PaperGround M) :
    RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ) →+*
      RESOrdinaryReduction.ReducedRing P.B_Γ :=
  (RESOrdinaryReduction.quotient P.B_Γ).comp
    (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm.toRingHom

/-- Canonical quotient homomorphism `K RES[*] → !K RES` (forgetting degrees and identifying
`[γ^♯] = [G_m]` for definable `γ ∈ Γ`). -/
def resToReducedRES (P : PaperGround M) :
    RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ) →+* RESDimensionFreeReduction.Ring P.B_Γ :=
  (RESDimensionFreeReduction.fromOrdinary P.B_Γ).comp
    (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm.toRingHom

/-- Canonical ring homomorphism `K RES[*] → !K RES[[A]^{-1}]`. -/
def resToReducedRESAffineLoc (P : PaperGround M) :
    RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ) →+* RESAffineLocalization.Target P.B_Γ :=
  (algebraMap (RESDimensionFreeReduction.Ring P.B_Γ) (RESAffineLocalization.Target P.B_Γ)).comp
    (resToReducedRES P)

/-- Canonical ring homomorphism `K RES[*] → !K RES[[1]^{-1}]`. -/
def resToReducedRESPointLoc (P : PaperGround M) :
    RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ) →+*
      Localization.Away (reducedRESPointClass P) :=
  (algebraMap (RESDimensionFreeReduction.Ring P.B_Γ)
    (Localization.Away (reducedRESPointClass P))).comp (resToReducedRES P)

theorem resToReducedRES_eq_comp_graded (P : PaperGround M) :
    resToReducedRES P =
      (RESDimensionFreeReduction.fromGradedReduced P.B_Γ).comp (resToGradedReducedRES P) := by
  ext x
  rfl

/-- `resToReducedRES P : K RES[*] → !K RES` is surjective. -/
theorem resToReducedRES_surjective (P : PaperGround M) :
    Function.Surjective (resToReducedRES P) := by
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Section3RESRingEquivalences.ordinary P.hc P.B_Γ x, ?_⟩
  change RESDimensionFreeReduction.fromOrdinary P.B_Γ
    ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
      (Section3RESRingEquivalences.ordinary P.hc P.B_Γ x)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

/-- Identification of `!K RES` with the quotient of `RESDimensionFreeCategory.Ring P.B_Γ`
(the Grothendieck ring of the dimension-free category `RES` of [Forey–Yin, Definition 4.1]) by
the value-fibre ideal `[γ^♯] = [G_m]`. -/
def reducedRES_equiv_dimensionFreeCategoryQuotient (P : PaperGround M) :
    (RESDimensionFreeCategory.Ring P.B_Γ ⧸
        Ideal.comap (RESDimensionFreeCategory.equivalence P.B_Γ).toRingHom
          (RESDimensionFreeReduction.fibreIdeal P.B_Γ)) ≃+*
      RESDimensionFreeReduction.Ring P.B_Γ := by
  let e := RESDimensionFreeCategory.equivalence P.B_Γ
  let I := RESDimensionFreeReduction.fibreIdeal P.B_Γ
  have hmap : I = Ideal.map e.toRingHom (Ideal.comap e.toRingHom I) :=
    (Ideal.map_comap_of_surjective e.toRingHom e.surjective I).symm
  exact Ideal.quotientEquiv (Ideal.comap e.toRingHom I) I e hmap

/-! #### Native objects for `[1]`, `RV^{\circ\circ}`, `γ^♯`, and `P = [1] - [RV^{\circ\circ}]` -/

/-- The native degree-1 RES point object `{1} ⊆ RV^1` over `P.B_Γ`. -/
def nativePointRESObject (P : PaperGround M) : GammaGroundRESObject P.hc P.B_Γ 1 :=
  Section3RVChartBridge.nativeRES P.hc (RESFibreObjects.point P.B_Γ)

/-- The native degree-1 RV point object `{1} ⊆ RV^1` over `P.B_Γ`. -/
def nativePointRVObject (P : PaperGround M) : GammaGroundRVObject P.hc P.B_Γ 1 :=
  (nativePointRESObject P).obj

/-- The native degree-1 RV object `RV^{\circ\circ} = (1, +∞)^♯` (additively `(0, +∞)^♯`)
over `P.B_Γ`. -/
def nativePositiveTailRVObject (P : PaperGround M) : GammaGroundRVObject P.hc P.B_Γ 1 :=
  (GammaGroundGammaObject.single (gammaGroundGammaPositiveTail (hc := P.hc) (B := P.B_Γ))).rvLift

/-- The native Γ piece of `Section3GammaChartBridge.nativeOrdinary` on the positive ray chart
equals `gammaGroundGammaPositiveTail`. -/
theorem nativeOrdinary_rayChart_eq_positiveTail (P : PaperGround M) :
    Section3GammaChartBridge.nativeOrdinary P.hc
        (GammaOrdinaryCharts.ofWeighted (RVMeasuredSpecialClasses.rayChart P.B_Γ)) =
      GammaGroundGammaObject.single (gammaGroundGammaPositiveTail (hc := P.hc) (B := P.B_Γ)) := by
  apply congrArg GammaGroundGammaObject.single
  exact gammaGroundDefSet_eq_of_carrier_eq rfl

/-- The singleton `{γ} ⊆ Γ^1` as a finite-Γ object `GammaGroundFiniteGammaObject`. -/
def singletonFiniteGammaObject (P : PaperGround M) (γ : Values.Gamma (M := M))
    (hγ : GammaDefinableClosureAtBase P.B_Γ γ) :
    GammaGroundFiniteGammaObject P.hc P.B_Γ 1 :=
  ⟨GammaGroundGammaObject.single (gammaSingletonPiece P γ hγ), fun _ => by
    apply (Set.finite_singleton (![γ] : Fin 1 → Values.Gamma (M := M))).subset
    intro g hg
    change g = ![γ]
    funext i
    fin_cases i
    exact hg⟩

/-- The native `RES[1]` object representing the value fibre `γ^♯ = vrv⁻¹(γ) ⊆ RV^×` for a
definable element `γ ∈ Γ`, built from `RESFibreObjects.fibre`. -/
def nativeGammaFibreRESObject (P : PaperGround M) (γ : Values.Gamma (M := M))
    (hγ : GammaDefinableClosureAtBase P.B_Γ γ) : GammaGroundRESObject P.hc P.B_Γ 1 :=
  Section3RVChartBridge.nativeRES P.hc
    (RESFibreObjects.fibre P.B_Γ γ 1 hγ (GammaGroupNames.one_definable_base P.B_Γ))

/-- Bijection between `nativeGammaFibreRESObject P γ hγ` and
`(singletonFiniteGammaObject P γ hγ).resLift`. -/
def nativeGammaFibre_bijection_singletonLift (P : PaperGround M) (γ : Values.Gamma (M := M))
    (hγ : GammaDefinableClosureAtBase P.B_Γ γ) :
    GammaGroundBijection (nativeGammaFibreRESObject P γ hγ).obj.domain
      (singletonFiniteGammaObject P γ hγ).resLift.obj.domain := by
  have hpiece :
      Section3GammaChartBridge.nativeOrdinary P.hc
          (GammaOrdinaryCharts.ofWeighted
            (RESFibreObjects.gammaFibre P.B_Γ γ 1 hγ (GammaGroupNames.one_definable_base P.B_Γ))) =
        GammaGroundGammaObject.single (gammaSingletonPiece P γ hγ) := by
    apply congrArg GammaGroundGammaObject.single
    exact gammaGroundDefSet_eq_of_carrier_eq rfl
  let f : GammaGroundBijection (nativeGammaFibreRESObject P γ hγ).obj.domain
      (Section3GammaChartBridge.nativeOrdinary P.hc
          (GammaOrdinaryCharts.ofWeighted
            (RESFibreObjects.gammaFibre P.B_Γ γ 1 hγ
              (GammaGroupNames.one_definable_base P.B_Γ)))).rvLift.domain :=
    Section3GammaSharpBridge.ordinary (hc := P.hc)
      (GammaOrdinaryCharts.ofWeighted
        (RESFibreObjects.gammaFibre P.B_Γ γ 1 hγ (GammaGroupNames.one_definable_base P.B_Γ)))
  exact castRVLiftBijection hpiece f

theorem gammaFibre_class_eq_singletonLift (P : PaperGround M) (γ : Values.Gamma (M := M))
    (hγ : GammaDefinableClosureAtBase P.B_Γ γ) :
    (of (gammaGroundRESDirectSumClass (nativeGammaFibreRESObject P γ hγ)) :
        Section3RESClassCuts.OrdinaryRing P.hc P.B_Γ) =
      of (gammaGroundRESDirectSumClass (singletonFiniteGammaObject P γ hγ).resLift) :=
  Section3RESClassCuts.ordinary_iso (nativeGammaFibre_bijection_singletonLift P γ hγ)

/-- Under `K RES[*] → !K RES`, the degree-`1` point class `[1]` maps to `1`. -/
theorem resToReducedRES_point (P : PaperGround M) :
    resToReducedRES P (of (gammaGroundRESDirectSumClass (nativePointRESObject P))) = 1 := by
  change RESDimensionFreeReduction.fromOrdinary P.B_Γ
      ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3RESClassCuts.ordinaryClass (nativePointRESObject P))) = 1
  have hpt :
      (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3RESClassCuts.ordinaryClass (nativePointRESObject P)) =
        RESOrdinaryRing.objectClass (RESFibreObjects.point P.B_Γ) := by
    apply (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).injective
    rw [RingEquiv.apply_symm_apply, Section3RESRingEquivalences.ordinary_class]
    rfl
  rw [hpt]
  exact RVOrdinaryDimensionFreeEvaluation.point_value_one P.B_Γ

/-- Under `K RES[*] → !K RES`, every definable value fibre `[γ^♯]` (`γ ∈ Γ` definable) maps to
`[G_m]` (cf. [Forey–Yin, §4]). -/
theorem resToReducedRES_gammaFibre (P : PaperGround M) (γ : Values.Gamma (M := M))
    (hγ : GammaDefinableClosureAtBase P.B_Γ γ) :
    resToReducedRES P
        (of (gammaGroundRESDirectSumClass (singletonFiniteGammaObject P γ hγ).resLift)) =
      reducedRESTorusClass P := by
  rw [← gammaFibre_class_eq_singletonLift P γ hγ]
  change RESDimensionFreeReduction.fromGradedReduced P.B_Γ
      (RESOrdinaryReduction.quotient P.B_Γ
        ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3RESClassCuts.ordinaryClass (nativeGammaFibreRESObject P γ hγ)))) = _
  have hfib :
      (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3RESClassCuts.ordinaryClass (nativeGammaFibreRESObject P γ hγ)) =
        RESOrdinaryRing.objectClass
          (RESFibreObjects.fibre P.B_Γ γ 1 hγ (GammaGroupNames.one_definable_base P.B_Γ)) := by
    apply (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).injective
    rw [RingEquiv.apply_symm_apply, Section3RESRingEquivalences.ordinary_class]
    rfl
  rw [hfib, RESOrdinaryReduction.fibre_class]
  rfl

/-- The special degree-`1` element `P = [1] - [RV^{\circ\circ}] ∈ K RV[1]`
(in `GammaGroundRVGrothendieckRing P.hc P.B_Γ`), where `[1]` is the class of the degree-`1` point
`{1} ⊆ RV^1` and `[RV^{\circ\circ}]` is the class of `(0, +∞)^♯ = {u ∈ RV^× | 1 < vrv(u)}`
(multiplicative notation for `Γ`). -/
def rvClassP (P : PaperGround M) : GammaGroundRVGrothendieckRing P.hc P.B_Γ :=
  of (gammaGroundRVSemiringClass (nativePointRVObject P)) -
    of (gammaGroundRVSemiringClass (nativePositiveTailRVObject P))

/-- `P` lies in the degree-`1` graded piece `K RV[1]` of `K RV[*]`. -/
theorem rvClassP_degree_one (P : PaperGround M) :
    gammaGroundRVGroupDirectSumEquiv (rvClassP P) =
      DirectSum.of (fun d => Algebra.GrothendieckAddGroup (GammaGroundRVKPlus P.hc P.B_Γ d)) 1
        (of (gammaGroundRVClass (nativePointRVObject P)) -
          of (gammaGroundRVClass (nativePositiveTailRVObject P))) := by
  unfold rvClassP
  rw [map_sub, gammaGroundRVGroupDirectSumEquiv_class, gammaGroundRVGroupDirectSumEquiv_class,
    map_sub]

/-- `P` is the image under `psiGroup P` of `[1] ⊗ 1 - 1 ⊗ [(0, +∞)]`
(written multiplicatively with `(1, +∞) = gammaGroundGammaPositiveTail`). -/
theorem rvClassP_eq_psiGroup (P : PaperGround M) :
    rvClassP P =
      psiGroup P
        (of (gammaGroundRESDirectSumClass (nativePointRESObject P))
            ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ] 1 -
          1 ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single
                (gammaGroundGammaPositiveTail (hc := P.hc) (B := P.B_Γ))))) := by
  unfold psiGroup
  rw [RingHom.map_sub, Section3TensorComparisonSquares.ordinary_native_tmul,
    Section3TensorComparisonSquares.ordinary_native_tmul, map_one, map_one, mul_one, one_mul,
    ringCompletionMap_of, ringCompletionMap_of, gammaGroundRESToRVSemiring_class,
    gammaGroundGammaToRVSemiring_class]
  rfl

/-- Transport of `RVOrdinaryPNormalization.pClass` to `GammaGroundRVGrothendieckRing` equals
`rvClassP P = [1] - [RV^{\circ\circ}]`. -/
theorem rvEquiv_pClass (P : PaperGround M) :
    Section3RVRingEquivalences.ordinary P.hc P.B_Γ (RVOrdinaryPNormalization.pClass P.B_Γ) =
      rvClassP P := by
  rw [← RVOrdinaryBalancedSpecialClasses.comparison_pPreimage,
    ← Section3TensorComparisonSquares.ordinary]
  unfold RVOrdinaryBalancedSpecialClasses.pPreimage RVOrdinaryBalancedSpecialClasses.pointPreimage
    RVOrdinaryBalancedSpecialClasses.rayClass
  rw [RingEquiv.map_sub, RingHom.map_sub, Section3TensorRingEquivalences.ordinary_tmul,
    Section3TensorRingEquivalences.ordinary_tmul, RingEquiv.map_one, RingEquiv.map_one,
    Section3RESRingEquivalences.ordinary_class, Section3GammaRingEquivalences.ordinary_class,
    Section3TensorComparisonSquares.ordinary_native_tmul,
    Section3TensorComparisonSquares.ordinary_native_tmul,
    map_one, map_one, mul_one, one_mul]
  change ringCompletionMap gammaGroundRESToRVSemiring
      (of (gammaGroundRESDirectSumClass (nativePointRESObject P))) -
    ringCompletionMap gammaGroundGammaToRVSemiring
      (of (gammaGroundGammaSemiringClass
        (Section3GammaChartBridge.nativeOrdinary P.hc
          (GammaOrdinaryCharts.ofWeighted (RVMeasuredSpecialClasses.rayChart P.B_Γ))))) = _
  rw [ringCompletionMap_of, ringCompletionMap_of,
    gammaGroundRESToRVSemiring_class, gammaGroundGammaToRVSemiring_class,
    nativeOrdinary_rayChart_eq_positiveTail]
  rfl

/-! #### Fixed-degree embeddings `K RES[k] →+ K RES[*]` and `K Γ[l] →+ K Γ[*]` -/

/-- The canonical additive embedding of the degree-`k` piece `K RES[k]` into `K RES[*]`. -/
def resDegreeHom (P : PaperGround M) (k : ℕ) :
    Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k) →+
      RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ) :=
  additiveCompletionMap (DirectSum.of (GammaGroundRESKPlus P.hc P.B_Γ) k)

/-- The canonical additive embedding of the degree-`l` piece `K Γ[l]` into `K Γ[*]`. -/
def gammaDegreeHom (P : PaperGround M) (l : ℕ) :
    Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l) →+
      GammaGroundGammaGrothendieckRing P.hc P.B_Γ :=
  additiveCompletionMap
    (gammaGroundGammaKPlusToSemiring (hc := P.hc) (ground := P.B_Γ) (k := l))

@[simp] theorem resDegreeHom_of_object (P : PaperGround M) {k : ℕ}
    (A : GammaGroundRESObject P.hc P.B_Γ k) :
    resDegreeHom P k (of (gammaGroundRESClass A)) = of (gammaGroundRESDirectSumClass A) := by
  unfold resDegreeHom
  rw [additiveCompletionMap_of]
  rfl

@[simp] theorem gammaDegreeHom_of_object (P : PaperGround M) {l : ℕ}
    (U : GammaGroundGammaObject P.hc P.B_Γ l) :
    gammaDegreeHom P l (of (gammaGroundGammaClass U)) = of (gammaGroundGammaSemiringClass U) := by
  unfold gammaDegreeHom
  rw [additiveCompletionMap_of, gammaGroundGammaKPlusToSemiring_class]

/-- `resDegreeHom P k : K RES[k] →+ K RES[*]` is injective. -/
theorem resDegreeHom_injective (P : PaperGround M) (k : ℕ) :
    Function.Injective (resDegreeHom P k) := by
  intro a b hab
  let E := completionDirectSumEquiv (GammaGroundRESKPlus P.hc P.B_Γ)
  have hcomp : E.toAddMonoidHom.comp (resDegreeHom P k) =
      DirectSum.of (fun d => Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ d)) k := by
    apply completionAddHom_ext
    intro c
    rw [AddMonoidHom.comp_apply, resDegreeHom, additiveCompletionMap_of]
    exact completionDirectSumEquiv_of (GammaGroundRESKPlus P.hc P.B_Γ) k c
  have he := congrArg (fun t => E t k) hab
  have ha := congrArg (fun d => d k) (DFunLike.congr_fun hcomp a)
  have hb := congrArg (fun d => d k) (DFunLike.congr_fun hcomp b)
  change E (resDegreeHom P k a) k = _ at ha
  change E (resDegreeHom P k b) k = _ at hb
  rw [ha, hb, DirectSum.of_eq_same, DirectSum.of_eq_same] at he
  exact he

/-- `gammaDegreeHom P l : K Γ[l] →+ K Γ[*]` is injective. -/
theorem gammaDegreeHom_injective (P : PaperGround M) (l : ℕ) :
    Function.Injective (gammaDegreeHom P l) := by
  intro a b hab
  let E := (ringCompletionCongr
      (gammaGroundGammaSemiringEquivDirectSum (hc := P.hc) (ground := P.B_Γ))).toAddEquiv.trans
    (completionDirectSumEquiv (GammaGroundGammaKPlus P.hc P.B_Γ))
  have hcomp : E.toAddMonoidHom.comp (gammaDegreeHom P l) =
      DirectSum.of (fun d => Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ d)) l := by
    apply completionAddHom_ext
    intro c
    obtain ⟨U, rfl⟩ := gammaGroundGammaClass_surjective c
    change E (gammaDegreeHom P l (of (gammaGroundGammaClass U))) = _
    rw [gammaDegreeHom_of_object]
    change completionDirectSumEquiv (GammaGroundGammaKPlus P.hc P.B_Γ)
      (ringCompletionCongr (gammaGroundGammaSemiringEquivDirectSum (hc := P.hc) (ground := P.B_Γ))
        (of (gammaGroundGammaSemiringClass U))) = _
    rw [ringCompletionCongr_of]
    simp only [gammaGroundGammaSemiringEquivDirectSum, RingEquiv.ofRingHom_apply,
      gammaGroundGammaPresentationToDirectSum_class]
    exact completionDirectSumEquiv_of (GammaGroundGammaKPlus P.hc P.B_Γ) l (gammaGroundGammaClass U)
  have he := congrArg (fun t => E t l) hab
  have ha := congrArg (fun d => d l) (DFunLike.congr_fun hcomp a)
  have hb := congrArg (fun d => d l) (DFunLike.congr_fun hcomp b)
  change E (gammaDegreeHom P l a) l = _ at ha
  change E (gammaDegreeHom P l b) l = _ at hb
  rw [ha, hb, DirectSum.of_eq_same, DirectSum.of_eq_same] at he
  exact he

/-- Compatibility of `Section3RESRingEquivalences.ordinary.symm` with the degree-`k` inclusion
`K RES[k] →+ K RES[*]`. -/
theorem resEquiv_symm_degree_mem (P : PaperGround M) (k : ℕ)
    (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k)) :
    (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm (resDegreeHom P k x) ∈
      RESOrdinaryGrading.gradedPiece P.B_Γ k := by
  let monHom : RESOrdinaryRing.Ring P.B_Γ →+ Polynomial (RESOrdinaryRing.Ring P.B_Γ) :=
    (Polynomial.monomial k).toAddMonoidHom
  let f : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k) →+
      Polynomial (RESOrdinaryRing.Ring P.B_Γ) :=
    (RESOrdinaryGrading.coaction P.B_Γ).toAddMonoidHom.comp
      ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm.toAddEquiv.toAddMonoidHom.comp
        (resDegreeHom P k))
  let g : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k) →+
      Polynomial (RESOrdinaryRing.Ring P.B_Γ) :=
    monHom.comp
      ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm.toAddEquiv.toAddMonoidHom.comp
        (resDegreeHom P k))
  have hfg : f = g := by
    apply completionAddHom_ext
    intro a
    obtain ⟨A, rfl⟩ := gammaGroundRESClass_surjective a
    change RESOrdinaryGrading.coaction P.B_Γ
        ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
          (resDegreeHom P k (of (gammaGroundRESClass A)))) =
      Polynomial.monomial k
        ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
          (resDegreeHom P k (of (gammaGroundRESClass A))))
    rw [resDegreeHom_of_object]
    change RESOrdinaryGrading.coaction P.B_Γ
        ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3RESClassCuts.ordinaryClass A)) =
      Polynomial.monomial k
        ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3RESClassCuts.ordinaryClass A))
    rw [Section3RESRingEquivalences.ordinary_symm_class]
    exact RESOrdinaryGrading.coaction_class P.B_Γ (Section3RVChartBridge.chartRES A)
  exact DFunLike.congr_fun hfg x

/-- Exact match between the categorical degree-`k` piece `K RES[k]` (range of `resDegreeHom P k`)
and the chart-ring grading `RESOrdinaryGrading.gradedPiece P.B_Γ k`. -/
theorem resDegreeHom_range_iff_chartGradedPiece (P : PaperGround M) (k : ℕ)
    (z : RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ)) :
    (∃ x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k),
        resDegreeHom P k x = z) ↔
      (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm z ∈
        RESOrdinaryGrading.gradedPiece P.B_Γ k := by
  constructor
  · rintro ⟨x, rfl⟩
    exact resEquiv_symm_degree_mem P k x
  · intro hz
    let E := completionDirectSumEquiv (GammaGroundRESKPlus P.hc P.B_Γ)
    let d := E z
    have hback : ∀ n (a : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ n)),
        E.symm (DirectSum.of (fun j => Algebra.GrothendieckAddGroup
          (GammaGroundRESKPlus P.hc P.B_Γ j)) n a) = resDegreeHom P n a := by
      intro n a
      apply E.injective
      rw [AddEquiv.apply_symm_apply]
      have hcomp : E.toAddMonoidHom.comp (resDegreeHom P n) =
          DirectSum.of (fun j => Algebra.GrothendieckAddGroup
            (GammaGroundRESKPlus P.hc P.B_Γ j)) n := by
        apply completionAddHom_ext
        intro c
        rw [AddMonoidHom.comp_apply, resDegreeHom, additiveCompletionMap_of]
        exact completionDirectSumEquiv_of (GammaGroundRESKPlus P.hc P.B_Γ) n c
      exact (DFunLike.congr_fun hcomp a).symm
    have hz_sum : z = ∑ i ∈ d.support, resDegreeHom P i (d i) := by
      calc
        z = E.symm d := (E.symm_apply_apply z).symm
        _ = E.symm (∑ i ∈ d.support, DirectSum.of (fun j => Algebra.GrothendieckAddGroup
              (GammaGroundRESKPlus P.hc P.B_Γ j)) i (d i)) :=
              congrArg E.symm (DirectSum.sum_support_of d).symm
        _ = ∑ i ∈ d.support, E.symm (DirectSum.of (fun j => Algebra.GrothendieckAddGroup
              (GammaGroundRESKPlus P.hc P.B_Γ j)) i (d i)) := map_sum E.symm _ _
        _ = ∑ i ∈ d.support, resDegreeHom P i (d i) :=
              Finset.sum_congr rfl fun i _ => hback i (d i)
    refine ⟨d k, ?_⟩
    apply (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm.injective
    have hlhs :
        (RESOrdinaryGrading.coaction P.B_Γ
          ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm z)).coeff k =
          (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm z := by
      change RESOrdinaryGrading.coaction P.B_Γ
        ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm z) =
        Polynomial.monomial k ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm z) at hz
      rw [hz, Polynomial.coeff_monomial, ite_eq_left rfl]
    have hrhs :
        (RESOrdinaryGrading.coaction P.B_Γ
          ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm z)).coeff k =
          (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm (resDegreeHom P k (d k)) := by
      rw [hz_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ i,
          (RESOrdinaryGrading.coaction P.B_Γ
            ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm (resDegreeHom P i (d i)))).coeff k =
          if i = k then (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
            (resDegreeHom P i (d i)) else 0 := by
        intro i
        have hi : RESOrdinaryGrading.coaction P.B_Γ
            ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm (resDegreeHom P i (d i))) =
            Polynomial.monomial i ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
              (resDegreeHom P i (d i))) := resEquiv_symm_degree_mem P i (d i)
        rw [hi, Polynomial.coeff_monomial]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with hk
      · rfl
      · have hdk : d k = 0 := by
          by_contra hne
          exact hk (DFinsupp.mem_support_toFun d k |>.mpr hne)
        rw [hdk, map_zero, map_zero]
    exact hrhs.symm.trans hlhs

/-- Compatibility of `Section3GammaRingEquivalences.ordinary.symm` with the degree-`l` inclusion
`K Γ[l] →+ K Γ[*]`. -/
theorem gammaEquiv_symm_degree_mem (P : PaperGround M) (l : ℕ)
    (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)) :
    (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm (gammaDegreeHom P l y) ∈
      GammaOrdinaryGrading.gradedPiece P.B_Γ l := by
  let monHom : GammaOrdinaryRing.Ring P.B_Γ →+ Polynomial (GammaOrdinaryRing.Ring P.B_Γ) :=
    (Polynomial.monomial l).toAddMonoidHom
  let f : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l) →+
      Polynomial (GammaOrdinaryRing.Ring P.B_Γ) :=
    (GammaOrdinaryGrading.coaction P.B_Γ).toAddMonoidHom.comp
      ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm.toAddEquiv.toAddMonoidHom.comp
        (gammaDegreeHom P l))
  let g : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l) →+
      Polynomial (GammaOrdinaryRing.Ring P.B_Γ) :=
    monHom.comp
      ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm.toAddEquiv.toAddMonoidHom.comp
        (gammaDegreeHom P l))
  have hfg : f = g := by
    apply completionAddHom_ext
    intro a
    obtain ⟨U, rfl⟩ := gammaGroundGammaClass_surjective a
    change GammaOrdinaryGrading.coaction P.B_Γ
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
          (gammaDegreeHom P l (of (gammaGroundGammaClass U)))) =
      Polynomial.monomial l
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
          (gammaDegreeHom P l (of (gammaGroundGammaClass U))))
    rw [gammaDegreeHom_of_object]
    change GammaOrdinaryGrading.coaction P.B_Γ
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3GammaNativeClassCuts.ordinaryClass U)) =
      Polynomial.monomial l
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3GammaNativeClassCuts.ordinaryClass U))
    rw [Section3GammaRingEquivalences.ordinary_symm_class]
    unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
    exact sum_mem fun i _ =>
      GammaOrdinaryGrading.class_mem P.B_Γ (Section3GammaChartBridge.ordinaryFamily U i)
  exact DFunLike.congr_fun hfg y

/-- Exact match between the categorical degree-`l` piece `K Γ[l]` (range of `gammaDegreeHom P l`)
and the chart-ring grading `GammaOrdinaryGrading.gradedPiece P.B_Γ l`. -/
theorem gammaDegreeHom_range_iff_chartGradedPiece (P : PaperGround M) (l : ℕ)
    (z : GammaGroundGammaGrothendieckRing P.hc P.B_Γ) :
    (∃ y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l),
        gammaDegreeHom P l y = z) ↔
      (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm z ∈
        GammaOrdinaryGrading.gradedPiece P.B_Γ l := by
  constructor
  · rintro ⟨y, rfl⟩
    exact gammaEquiv_symm_degree_mem P l y
  · intro hz
    let E := (ringCompletionCongr
        (gammaGroundGammaSemiringEquivDirectSum (hc := P.hc) (ground := P.B_Γ))).toAddEquiv.trans
      (completionDirectSumEquiv (GammaGroundGammaKPlus P.hc P.B_Γ))
    let d := E z
    have hback : ∀ n (a : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ n)),
        E.symm (DirectSum.of (fun j => Algebra.GrothendieckAddGroup
          (GammaGroundGammaKPlus P.hc P.B_Γ j)) n a) = gammaDegreeHom P n a := by
      intro n a
      apply E.injective
      rw [AddEquiv.apply_symm_apply]
      have hcomp : E.toAddMonoidHom.comp (gammaDegreeHom P n) =
          DirectSum.of (fun j => Algebra.GrothendieckAddGroup
            (GammaGroundGammaKPlus P.hc P.B_Γ j)) n := by
        apply completionAddHom_ext
        intro c
        obtain ⟨U, rfl⟩ := gammaGroundGammaClass_surjective c
        change E (gammaDegreeHom P n (of (gammaGroundGammaClass U))) = _
        rw [gammaDegreeHom_of_object]
        change completionDirectSumEquiv (GammaGroundGammaKPlus P.hc P.B_Γ)
          (ringCompletionCongr (gammaGroundGammaSemiringEquivDirectSum (hc := P.hc) (ground := P.B_Γ))
            (of (gammaGroundGammaSemiringClass U))) = _
        rw [ringCompletionCongr_of]
        simp only [gammaGroundGammaSemiringEquivDirectSum, RingEquiv.ofRingHom_apply,
          gammaGroundGammaPresentationToDirectSum_class]
        exact completionDirectSumEquiv_of (GammaGroundGammaKPlus P.hc P.B_Γ) n
          (gammaGroundGammaClass U)
      exact (DFunLike.congr_fun hcomp a).symm
    have hz_sum : z = ∑ i ∈ d.support, gammaDegreeHom P i (d i) := by
      calc
        z = E.symm d := (E.symm_apply_apply z).symm
        _ = E.symm (∑ i ∈ d.support, DirectSum.of (fun j => Algebra.GrothendieckAddGroup
              (GammaGroundGammaKPlus P.hc P.B_Γ j)) i (d i)) :=
              congrArg E.symm (DirectSum.sum_support_of d).symm
        _ = ∑ i ∈ d.support, E.symm (DirectSum.of (fun j => Algebra.GrothendieckAddGroup
              (GammaGroundGammaKPlus P.hc P.B_Γ j)) i (d i)) := map_sum E.symm _ _
        _ = ∑ i ∈ d.support, gammaDegreeHom P i (d i) :=
              Finset.sum_congr rfl fun i _ => hback i (d i)
    refine ⟨d l, ?_⟩
    apply (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm.injective
    have hlhs :
        (GammaOrdinaryGrading.coaction P.B_Γ
          ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm z)).coeff l =
          (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm z := by
      change GammaOrdinaryGrading.coaction P.B_Γ
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm z) =
        Polynomial.monomial l ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm z) at hz
      rw [hz, Polynomial.coeff_monomial, ite_eq_left rfl]
    have hrhs :
        (GammaOrdinaryGrading.coaction P.B_Γ
          ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm z)).coeff l =
          (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm (gammaDegreeHom P l (d l)) := by
      rw [hz_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ i,
          (GammaOrdinaryGrading.coaction P.B_Γ
            ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm (gammaDegreeHom P i (d i)))).coeff l =
          if i = l then (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
            (gammaDegreeHom P i (d i)) else 0 := by
        intro i
        have hi : GammaOrdinaryGrading.coaction P.B_Γ
            ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm (gammaDegreeHom P i (d i))) =
            Polynomial.monomial i ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
              (gammaDegreeHom P i (d i))) := gammaEquiv_symm_degree_mem P i (d i)
        rw [hi, Polynomial.coeff_monomial]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · have hdl : d l = 0 := by
          by_contra hne
          exact hl (DFinsupp.mem_support_toFun d l |>.mpr hne)
        rw [hdl, map_zero, map_zero]
    exact hrhs.symm.trans hlhs

/-- On any element of degree `l` in `K Γ[*]`, `GammaOrdinaryRESEvaluation.evaluation` evaluates to
`χ(y) * [G_m]^l` in `!K RES[*]`. -/
theorem gammaRESEval_on_degree (P : PaperGround M) (kind : EulerKind) (l : ℕ)
    (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)) :
    GammaOrdinaryRESEvaluation.evaluation P.h00 (linearInput (M := M)) P.context.uncountable.le
        P.hs P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
        kind ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm (gammaDegreeHom P l y)) =
      (chartChi P kind
          ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm (gammaDegreeHom P l y)) :
        RESOrdinaryReduction.ReducedRing P.B_Γ) *
        RESOrdinaryReduction.torusClass P.B_Γ ^ l := by
  let f : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l) →+
      RESOrdinaryReduction.ReducedRing P.B_Γ :=
    (GammaOrdinaryRESEvaluation.evaluation P.h00 (linearInput (M := M)) P.context.uncountable.le
        P.hs P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
        kind).toAddMonoidHom.comp
      ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm.toAddEquiv.toAddMonoidHom.comp
        (gammaDegreeHom P l))
  let g : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l) →+
      RESOrdinaryReduction.ReducedRing P.B_Γ :=
    (AddMonoidHom.mulRight (RESOrdinaryReduction.torusClass P.B_Γ ^ l)).comp
      ((Int.castAddHom (RESOrdinaryReduction.ReducedRing P.B_Γ)).comp
        ((chartChi P kind).toAddMonoidHom.comp
          ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm.toAddEquiv.toAddMonoidHom.comp
            (gammaDegreeHom P l))))
  have hfg : f = g := by
    apply completionAddHom_ext
    intro a
    obtain ⟨U, rfl⟩ := gammaGroundGammaClass_surjective a
    change GammaOrdinaryRESEvaluation.evaluation _ _ _ _ _ _ _ _ kind
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
          (gammaDegreeHom P l (of (gammaGroundGammaClass U)))) =
      (chartChi P kind
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
          (gammaDegreeHom P l (of (gammaGroundGammaClass U)))) :
        RESOrdinaryReduction.ReducedRing P.B_Γ) *
        RESOrdinaryReduction.torusClass P.B_Γ ^ l
    rw [gammaDegreeHom_of_object]
    change GammaOrdinaryRESEvaluation.evaluation _ _ _ _ _ _ _ _ kind
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3GammaNativeClassCuts.ordinaryClass U)) =
      (chartChi P kind
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3GammaNativeClassCuts.ordinaryClass U)) :
        RESOrdinaryReduction.ReducedRing P.B_Γ) *
        RESOrdinaryReduction.torusClass P.B_Γ ^ l
    rw [Section3GammaRingEquivalences.ordinary_symm_class]
    unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
    rw [map_sum, map_sum, Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [GammaOrdinaryRESEvaluation.evaluation_class]
    unfold chartChi
    rw [GammaOrdinaryEulerEvaluation.evaluation_class, one_pow, mul_one, Int.cast_id]
  exact DFunLike.congr_fun hfg y

/-- The chart corresponding to each piece of `gammaObjectCoordTranslate P U i δ hδ` equals
`GammaOrdinaryTranslations.translatedChart` of the corresponding piece of `U`. -/
theorem coordTranslate_piece_chart_eq (P : PaperGround M) {l : ℕ}
    (U : GammaGroundGammaObject P.hc P.B_Γ l) (i : Fin l)
    (δ : Values.Gamma (M := M)) (hδ : GammaDefinableClosureAtBase P.B_Γ δ) (t : Fin U.tags) :
    Section3GammaChartBridge.chart ((gammaObjectCoordTranslate P U i δ hδ).piece t) =
      GammaOrdinaryTranslations.translatedChart P.B_Γ
        (gammaGroundSparseValueTuple i δ) (gammaSparseValueTuple_definable i δ hδ)
        (Section3GammaChartBridge.chart (U.piece t)) := by
  apply gammaOrdinaryChart_ext
  change ((gammaObjectCoordTranslate P U i δ hδ).piece t).carrier =
    GammaTranslation.translated (gammaGroundSparseValueTuple i δ) (U.piece t).carrier
  ext η
  change Fin l → Values.Gamma (M := M) at η
  change (fun j => (gammaGroundSparseValueTuple i δ j)⁻¹ * η j) ∈ (U.piece t).carrier ↔
    η ∈ GammaTranslation.shift (gammaGroundSparseValueTuple i δ) '' (U.piece t).carrier
  constructor
  · intro hη
    refine ⟨fun j => (gammaGroundSparseValueTuple i δ j)⁻¹ * η j, hη, ?_⟩
    funext j
    exact mul_inv_cancel_left _ _
  · rintro ⟨g, hg, rfl⟩
    have h : (fun j => (gammaGroundSparseValueTuple i δ j)⁻¹ *
        GammaTranslation.shift (gammaGroundSparseValueTuple i δ) g j) = g := by
      funext j
      exact inv_mul_cancel_left _ _
    rw [h]
    exact hg

/-- Evaluation of `chartEval` on the transported image of `psiGroup P (x ⊗ y)` for `x : K RES[k]`
and `y : K Γ[l]`. -/
theorem chartEval_psiGroup_tmul (P : PaperGround M) (kind : EulerKind) {k l : ℕ}
    (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
    (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)) :
    chartEval P kind
        ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
          (psiGroup P
            (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
              gammaDegreeHom P l y))) =
      RESOrdinaryReduction.quotient P.B_Γ
          ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm (resDegreeHom P k x)) *
        ((chartChi P kind
            ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm (gammaDegreeHom P l y)) :
          RESOrdinaryReduction.ReducedRing P.B_Γ) *
          RESOrdinaryReduction.torusClass P.B_Γ ^ l) := by
  let xr := resDegreeHom P k x
  let yr := gammaDegreeHom P l y
  let xc := (Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm xr
  let yc := (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm yr
  have hten :
      Section3TensorRingEquivalences.ordinary P.hc P.B_Γ
          (xc ⊗ₜ[GammaOrdinaryFiniteRing.Ring P.B_Γ] yc) =
        xr ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ] yr := by
    rw [Section3TensorRingEquivalences.ordinary_tmul, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
  have hcomp :
      (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
          (psiGroup P (xr ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ] yr)) =
        RVOrdinaryBalancedTensor.comparison P.B_Γ
          (xc ⊗ₜ[GammaOrdinaryFiniteRing.Ring P.B_Γ] yc) := by
    rw [← hten]
    change (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
        (gammaGroundUnmeasuredGroupTensorMap
          (Section3TensorRingEquivalences.ordinary P.hc P.B_Γ _)) = _
    rw [Section3TensorComparisonSquares.ordinary, RingEquiv.symm_apply_apply]
  change chartEval P kind ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
      (psiGroup P (xr ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ] yr))) = _
  rw [hcomp]
  unfold chartEval
  rw [RVT001OrdinaryDescent.evaluation_comparison, RVOrdinaryBalancedTensor.evaluation_tmul]
  rw [gammaRESEval_on_degree P kind l y]

/-- The graded image `chartEval P kind` on `Ψ(x ⊗ y)` for `x ∈ K RES[k]`, `y ∈ K Γ[l]` lies in
homogeneous degree `k + l` of `!K RES[*]`. -/
theorem chartEval_psiGroup_tmul_mem (P : PaperGround M) (kind : EulerKind) {k l : ℕ}
    (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
    (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)) :
    chartEval P kind
        ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
          (psiGroup P
            (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
              gammaDegreeHom P l y))) ∈
      RESReductionGradings.ordinaryPiece P.B_Γ (k + l) := by
  rw [chartEval_psiGroup_tmul]
  have hx : RESOrdinaryReduction.quotient P.B_Γ
      ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm (resDegreeHom P k x)) ∈
      RESReductionGradings.ordinaryPiece P.B_Γ k :=
    RESReductionGradings.ordinary_quotient_mem P.B_Γ (resEquiv_symm_degree_mem P k x)
  have hy : ((chartChi P kind
        ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm (gammaDegreeHom P l y)) :
        RESOrdinaryReduction.ReducedRing P.B_Γ) *
      RESOrdinaryReduction.torusClass P.B_Γ ^ l) ∈ RESReductionGradings.ordinaryPiece P.B_Γ l := by
    rw [← gammaRESEval_on_degree P kind l y]
    exact GammaOrdinaryRESEvaluation.evaluation_mem P.h00 (linearInput (M := M))
      P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
      P.context.nontrivial_definable_gamma kind (gammaEquiv_symm_degree_mem P l y)
  exact SetLike.mul_mem_graded hx hy

end Retraction

/-! ### Paper statements: targets, Euler characteristics, and Proposition 2.7 -/

/-- The reduced dimension-free residue Grothendieck ring `!K RES`.

Formalized in the standing setting `P : PaperGround M` as `RESDimensionFreeReduction.Ring P.B_Γ`
(the quotient of `K RES[*]` by both the degree-identification ideal `([1] - 1)` and the value-fibre
ideal `([γ^♯] - [G_m])`, canonically isomorphic to `K RES / ([γ^♯] - [G_m])`; see
`Retraction.resToReducedRES_point`, `Retraction.resToReducedRES_gammaFibre`, and
`Retraction.reducedRES_equiv_dimensionFreeCategoryQuotient`). -/
abbrev ReducedRESRing (P : PaperGround M) := RESDimensionFreeReduction.Ring P.B_Γ

/-- The affine localization `!K RES[[A]^{-1}]` appearing as the target of `E_g` in Proposition 2.7.

Formalized as `RESAffineLocalization.Target P.B_Γ = Localization.Away (Retraction.reducedRESAffineClass P)`,
where `[A] = [G_m] + [1] = [G_m] + 1` in `!K RES`. -/
abbrev ReducedRESAffineLoc (P : PaperGround M) := RESAffineLocalization.Target P.B_Γ

/-- The point localization `!K RES[[1]^{-1}]` appearing as the target of `E_b` in Proposition 2.7.

Formalized as `Localization.Away (Retraction.reducedRESPointClass P)`, where `[1]` is the class of a
degree-`1` point in `!K RES` (which equals `1`). -/
abbrev ReducedRESPointLoc (P : PaperGround M) :=
  Localization.Away (Retraction.reducedRESPointClass P)

/-- **Proposition 2.7**: canonical ring isomorphism `!K RES[[1]^{-1}] ≃+* !K RES`, because the
degree-`1` point class `[1]` equals `1` in `!K RES` (`Retraction.reducedRESPointClass_eq_one`). -/
def reducedRESPointLocEquiv (P : PaperGround M) :
    ReducedRESPointLoc P ≃+* ReducedRESRing P :=
  Retraction.localizationAwayOneEquiv (Retraction.reducedRESPointClass_eq_one P)

/-- The geometric o-minimal Euler characteristic `χ_g : K Γ[*] →+* ℤ` (see
[Forey–Yin, Remark 4.2]), mapping polytope classes in `GammaGroundGammaGrothendieckRing P.hc P.B_Γ`
(the `K Γ[*]` factor in `psiGroup P`) to integers by transporting
`GammaOrdinaryEulerEvaluation.evaluation` at `t = 1` across
`Section3GammaRingEquivalences.ordinary P.hc P.B_Γ`. -/
def chiG (P : PaperGround M) : GammaGroundGammaGrothendieckRing P.hc P.B_Γ →+* ℤ :=
  (Retraction.chartChi P EulerKind.geometric).comp
    (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm.toRingHom

/-- The bounded o-minimal Euler characteristic `χ_b : K Γ[*] →+* ℤ` (see [Forey–Yin, Remark 4.2]),
mapping polytope classes in `GammaGroundGammaGrothendieckRing P.hc P.B_Γ` (the `K Γ[*]` factor in
`psiGroup P`) to integers by transporting `GammaOrdinaryEulerEvaluation.evaluation` at `t = 1`
across `Section3GammaRingEquivalences.ordinary P.hc P.B_Γ`. -/
def chiB (P : PaperGround M) : GammaGroundGammaGrothendieckRing P.hc P.B_Γ →+* ℤ :=
  (Retraction.chartChi P EulerKind.bounded).comp
    (Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm.toRingHom

/-- Cellular formula for `chiG P` (cf. [Forey–Yin, Remark 4.2],
`GammaContinuousDecomposition.euler_characteristic_discharged`): every definable piece `G ⊆ Γ^l`
has a continuous cell decomposition whose alternating sum of cell dimensions equals `χ_g([G])`, and
all continuous cell decompositions of `G` yield the same alternating sum. -/
theorem chiG_euler_characteristic_discharged (P : PaperGround M) {l : ℕ}
    (G : GammaGroundGammaPiece P.hc P.B_Γ l) :
    ∃ D : GammaContinuousCells.Decomposition P.B_Γ l G.carrier,
      chiG P (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single G))) =
        ∑ i : Fin D.size, (-1 : ℤ) ^ D.dimension i ∧
      ∀ E : GammaContinuousCells.Decomposition P.B_Γ l G.carrier,
        (∑ j : Fin E.size, (-1 : ℤ) ^ E.dimension j) =
          ∑ i : Fin D.size, (-1 : ℤ) ^ D.dimension i := by
  have hsingle :
      chiG P (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single G))) =
        GammaIteratedIntegral.integrateAll P.h00 P.context.uncountable.le P.hs P.B_Γ
          P.context.small_real P.context.small_gamma EulerKind.geometric l
          (GammaIndicators.indicatorFamily P.B_Γ G.carrier
            ((Section3GammaCodeBridge.native_iff G.carrier).mp G.definable)) := by
    change Retraction.chartChi P EulerKind.geometric
      ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3GammaNativeClassCuts.ordinaryClass (GammaGroundGammaObject.single G))) = _
    rw [Section3GammaRingEquivalences.ordinary_symm_class]
    unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
    change Retraction.chartChi P EulerKind.geometric
      (∑ i : Fin 1, GammaOrdinaryRing.objectClass
        (Section3GammaChartBridge.ordinaryFamily (GammaGroundGammaObject.single G) i)) = _
    rw [Fin.sum_univ_one]
    unfold Retraction.chartChi
    rw [GammaOrdinaryEulerEvaluation.evaluation_class, one_pow, mul_one]
    rfl
  rw [hsingle]
  exact GammaContinuousDecomposition.euler_characteristic_discharged P.h00 P.context.uncountable.le
    P.hs P.B_Γ P.context.small_real P.context.small_gamma l G.carrier
    ((Section3GammaCodeBridge.native_iff G.carrier).mp G.definable)

/-- **Proposition 2.7**: `chiG P` is unchanged under definable coordinate translations
`U ↦ U + δ e_i` (written multiplicatively as `gammaObjectCoordTranslate P U i δ hδ` from
`MilnorSection2/Tensor.lean`). -/
theorem chiG_coordTranslate (P : PaperGround M) {l : ℕ}
    (U : GammaGroundGammaObject P.hc P.B_Γ l) (i : Fin l)
    (δ : Values.Gamma (M := M)) (hδ : GammaDefinableClosureAtBase P.B_Γ δ) :
    chiG P (of (gammaGroundGammaSemiringClass (gammaObjectCoordTranslate P U i δ hδ))) =
      chiG P (of (gammaGroundGammaSemiringClass U)) := by
  change Retraction.chartChi P EulerKind.geometric
      ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3GammaNativeClassCuts.ordinaryClass (gammaObjectCoordTranslate P U i δ hδ))) =
    Retraction.chartChi P EulerKind.geometric
      ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3GammaNativeClassCuts.ordinaryClass U))
  rw [Section3GammaRingEquivalences.ordinary_symm_class,
    Section3GammaRingEquivalences.ordinary_symm_class]
  unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  change Retraction.chartChi P EulerKind.geometric
      (GammaOrdinaryRing.objectClass
        (Section3GammaChartBridge.chart ((gammaObjectCoordTranslate P U i δ hδ).piece t))) =
    Retraction.chartChi P EulerKind.geometric
      (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart (U.piece t)))
  rw [Retraction.coordTranslate_piece_chart_eq P U i δ hδ t]
  exact GammaOrdinaryTranslations.evaluation_translated P.h00 (Retraction.linearInput (M := M))
    P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
    P.context.nontrivial_definable_gamma (1 : ℤ) EulerKind.geometric
    (gammaGroundSparseValueTuple i δ) (gammaSparseValueTuple_definable i δ hδ)
    (Section3GammaChartBridge.chart (U.piece t))

/-- **Proposition 2.7**: `chiB P` is unchanged under definable coordinate translations
`U ↦ U + δ e_i` (written multiplicatively as `gammaObjectCoordTranslate P U i δ hδ` from
`MilnorSection2/Tensor.lean`). -/
theorem chiB_coordTranslate (P : PaperGround M) {l : ℕ}
    (U : GammaGroundGammaObject P.hc P.B_Γ l) (i : Fin l)
    (δ : Values.Gamma (M := M)) (hδ : GammaDefinableClosureAtBase P.B_Γ δ) :
    chiB P (of (gammaGroundGammaSemiringClass (gammaObjectCoordTranslate P U i δ hδ))) =
      chiB P (of (gammaGroundGammaSemiringClass U)) := by
  change Retraction.chartChi P EulerKind.bounded
      ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3GammaNativeClassCuts.ordinaryClass (gammaObjectCoordTranslate P U i δ hδ))) =
    Retraction.chartChi P EulerKind.bounded
      ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3GammaNativeClassCuts.ordinaryClass U))
  rw [Section3GammaRingEquivalences.ordinary_symm_class,
    Section3GammaRingEquivalences.ordinary_symm_class]
  unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  change Retraction.chartChi P EulerKind.bounded
      (GammaOrdinaryRing.objectClass
        (Section3GammaChartBridge.chart ((gammaObjectCoordTranslate P U i δ hδ).piece t))) =
    Retraction.chartChi P EulerKind.bounded
      (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart (U.piece t)))
  rw [Retraction.coordTranslate_piece_chart_eq P U i δ hδ t]
  exact GammaOrdinaryTranslations.evaluation_translated P.h00 (Retraction.linearInput (M := M))
    P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
    P.context.nontrivial_definable_gamma (1 : ℤ) EulerKind.bounded
    (gammaGroundSparseValueTuple i δ) (gammaSparseValueTuple_definable i δ hδ)
    (Section3GammaChartBridge.chart (U.piece t))

/-- **Proposition 2.7**: the geometric retraction ring homomorphism
`E_g : K RV[*] →+* !K RES[[A]^{-1}]` on `GammaGroundRVGrothendieckRing P.hc P.B_Γ` (the target of
`psiGroup P`), obtained by transporting `Section4LinkedRemarks.geometricRetraction` across
`Section3RVRingEquivalences.ordinary P.hc P.B_Γ`. -/
def retractionG (P : PaperGround M) :
    GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* ReducedRESAffineLoc P :=
  (Retraction.chartGeometricRaw P).comp
    (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm.toRingHom

/-- **Proposition 2.7**: the bounded retraction ring homomorphism `E_b : K RV[*] →+* !K RES` on
`GammaGroundRVGrothendieckRing P.hc P.B_Γ` (the target of `psiGroup P`), obtained by transporting
`Section4LinkedRemarks.boundedRetraction` across
`Section3RVRingEquivalences.ordinary P.hc P.B_Γ`. -/
def retractionB (P : PaperGround M) :
    GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* ReducedRESRing P :=
  (Retraction.chartBoundedRaw P).comp
    (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm.toRingHom

/-- **Proposition 2.7**: the bounded retraction ring homomorphism
`E_b : K RV[*] →+* !K RES[[1]^{-1}]` with target
`ReducedRESPointLoc P = Localization.Away (Retraction.reducedRESPointClass P)`. -/
def retractionBPointLoc (P : PaperGround M) :
    GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* ReducedRESPointLoc P :=
  (algebraMap (ReducedRESRing P) (ReducedRESPointLoc P)).comp (retractionB P)

/-- **Proposition 2.7**: under the canonical isomorphism
`reducedRESPointLocEquiv P : !K RES[[1]^{-1}] ≃+* !K RES`, `retractionBPointLoc P` corresponds to
`retractionB P`. -/
theorem retractionBPointLoc_comp_equiv (P : PaperGround M) :
    (reducedRESPointLocEquiv P).toRingHom.comp (retractionBPointLoc P) = retractionB P := by
  ext z
  change reducedRESPointLocEquiv P
    (algebraMap (ReducedRESRing P) (ReducedRESPointLoc P) (retractionB P z)) = retractionB P z
  exact Retraction.localizationAwayOneEquiv_algebraMap
    (Retraction.reducedRESPointClass_eq_one P) (retractionB P z)

/-- **Proposition 2.7 (i)** for `retractionG P`: `E_g(P - 1) = 0` in `!K RES[[A]^{-1}]`.

Note on encoding: `P = [1] - [RV^{\circ\circ}]` (`Retraction.rvClassP P`) lies in degree `1`
(`K RV[1]`, proved in `Retraction.rvClassP_degree_one`), while `1` is the multiplicative identity in
degree `0` (`K RV[0]`), so `P - 1` lies in `K RV[*]` (mixing degrees `1` and `0`, matching
[Forey–Yin, §3–4]). -/
theorem retractionG_p_sub_one (P : PaperGround M) :
    retractionG P (Retraction.rvClassP P - 1) = 0 := by
  change Retraction.chartGeometricRaw P
      ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm (Retraction.rvClassP P - 1)) = 0
  rw [← Retraction.rvEquiv_pClass, map_sub, map_one, RingEquiv.symm_apply_apply]
  change RESAffineLocalization.comparison P.B_Γ
    (Retraction.chartHomogeneousRaw P (RVOrdinaryPNormalization.pClass P.B_Γ - 1)) = 0
  have hmem : RVOrdinaryPNormalization.pClass P.B_Γ - 1 ∈ RVOrdinaryPNormalization.pIdeal P.B_Γ :=
    Ideal.subset_span (Set.mem_singleton _)
  have hzero : Retraction.chartHomogeneousRaw P (RVOrdinaryPNormalization.pClass P.B_Γ - 1) = 0 :=
    RVT001OrdinaryNormalization.homogeneous_ideal_zero P.h00 (Retraction.linearInput (M := M))
      P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
      P.context.nontrivial_definable_gamma (Retraction.ordinaryPresentation P) hmem
  rw [hzero, map_zero]

/-- **Proposition 2.7 (i)** for `retractionB P`: `E_b(P - 1) = 0` in `!K RES`.

Note on encoding: `P = [1] - [RV^{\circ\circ}]` (`Retraction.rvClassP P`) lies in degree `1`
(`Retraction.rvClassP_degree_one`), while `1` is the multiplicative identity in degree `0`, so
`P - 1` lies in `K RV[*]`. -/
theorem retractionB_p_sub_one (P : PaperGround M) :
    retractionB P (Retraction.rvClassP P - 1) = 0 := by
  change Retraction.chartBoundedRaw P
      ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm (Retraction.rvClassP P - 1)) = 0
  rw [← Retraction.rvEquiv_pClass, map_sub, map_one, RingEquiv.symm_apply_apply]
  have hmem : RVOrdinaryPNormalization.pClass P.B_Γ - 1 ∈ RVOrdinaryPNormalization.pIdeal P.B_Γ :=
    Ideal.subset_span (Set.mem_singleton _)
  exact RVT001OrdinaryNormalization.bounded_ideal_zero P.h00 (Retraction.linearInput (M := M))
    P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
    P.context.nontrivial_definable_gamma (Retraction.ordinaryPresentation P) hmem

/-- **Proposition 2.7 (i)** for `retractionBPointLoc P`: `E_b(P - 1) = 0` in `!K RES[[1]^{-1}]`. -/
theorem retractionBPointLoc_p_sub_one (P : PaperGround M) :
    retractionBPointLoc P (Retraction.rvClassP P - 1) = 0 := by
  unfold retractionBPointLoc
  rw [RingHom.comp_apply, retractionB_p_sub_one, map_zero]

/-- **Proposition 2.7 (ii)** for `E_g`: for any `x ∈ K RES[k]` and `y ∈ K Γ[l]`,

  `E_g(Ψ(x ⊗ y)) = χ_g(y) * x * [G_m]^l * [A]^{-(k+l)}`

Stated in `PaperGround M` for arbitrary `x : K RES[k]` and `y : K Γ[l]` (group completions of the
degree-`k` and degree-`l` positive Grothendieck monoids, matching the chart gradings via
`Retraction.resDegreeHom_range_iff_chartGradedPiece` and
`Retraction.gammaDegreeHom_range_iff_chartGradedPiece`), using `psiGroup P` for `Ψ(x ⊗ y)`,
`chiG P` for `χ_g`, `Retraction.resToReducedRESAffineLoc P` for the image of `x` in
`!K RES[[A]^{-1}]`, `Retraction.reducedRESTorusClass P` for `[G_m]`, and
`Retraction.reducedRESAffineInv P` for `[A]^{-1}`. -/
theorem retractionG_psiGroup (P : PaperGround M) {k l : ℕ}
    (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
    (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)) :
    retractionG P
        (psiGroup P
          (Retraction.resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            Retraction.gammaDegreeHom P l y)) =
      (chiG P (Retraction.gammaDegreeHom P l y) : ReducedRESAffineLoc P) *
        Retraction.resToReducedRESAffineLoc P (Retraction.resDegreeHom P k x) *
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (Retraction.reducedRESTorusClass P)) ^ l *
        (Retraction.reducedRESAffineInv P) ^ (k + l) := by
  let z := Retraction.chartEval P EulerKind.geometric
    ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
      (psiGroup P
        (Retraction.resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
          Retraction.gammaDegreeHom P l y)))
  have hz_mem : z ∈ RESReductionGradings.ordinaryPiece P.B_Γ (k + l) :=
    Retraction.chartEval_psiGroup_tmul_mem P EulerKind.geometric x y
  change RESAffineLocalization.comparison P.B_Γ (RESAffineNormalization.normalize P.B_Γ z) = _
  rw [RESAffineNormalization.comparison_homogeneous P.B_Γ hz_mem,
    Retraction.localization_mk_pow_eq_mul_invSelf_pow]
  have hz_eq : z =
      RESOrdinaryReduction.quotient P.B_Γ
          ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm (Retraction.resDegreeHom P k x)) *
        ((chiG P (Retraction.gammaDegreeHom P l y) : RESOrdinaryReduction.ReducedRing P.B_Γ) *
          RESOrdinaryReduction.torusClass P.B_Γ ^ l) :=
    Retraction.chartEval_psiGroup_tmul P EulerKind.geometric x y
  rw [hz_eq]
  simp only [map_mul, map_intCast, map_pow]
  change (Retraction.resToReducedRESAffineLoc P (Retraction.resDegreeHom P k x) *
      ((chiG P (Retraction.gammaDegreeHom P l y) : ReducedRESAffineLoc P) *
        algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (Retraction.reducedRESTorusClass P) ^ l)) *
      Retraction.reducedRESAffineInv P ^ (k + l) = _
  ring

/-- **Proposition 2.7 (ii)** for `E_b` into `!K RES` (`ReducedRESRing P`): for any `x ∈ K RES[k]`
and `y ∈ K Γ[l]`,

  `E_b(Ψ(x ⊗ y)) = χ_b(y) * x * [G_m]^l`

since `[1] = 1` in `!K RES` (see `retractionBPointLoc_psiGroup` for `!K RES[[1]^{-1}]` and
`Retraction.retractionB_homogPointLoc_psiGroup` for the homogeneous-fraction form in
`(!K RES[*][[1]^{-1}])_0`). -/
theorem retractionB_psiGroup (P : PaperGround M) {k l : ℕ}
    (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
    (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)) :
    retractionB P
        (psiGroup P
          (Retraction.resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            Retraction.gammaDegreeHom P l y)) =
      (chiB P (Retraction.gammaDegreeHom P l y) : ReducedRESRing P) *
        Retraction.resToReducedRES P (Retraction.resDegreeHom P k x) *
        (Retraction.reducedRESTorusClass P) ^ l := by
  have heval :
      Retraction.chartEval P EulerKind.bounded
          ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
            (psiGroup P
              (Retraction.resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
                Retraction.gammaDegreeHom P l y))) =
        RESOrdinaryReduction.quotient P.B_Γ
            ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
              (Retraction.resDegreeHom P k x)) *
          ((chiB P (Retraction.gammaDegreeHom P l y) : RESOrdinaryReduction.ReducedRing P.B_Γ) *
            RESOrdinaryReduction.torusClass P.B_Γ ^ l) :=
    Retraction.chartEval_psiGroup_tmul P EulerKind.bounded x y
  change RESDimensionFreeReduction.fromGradedReduced P.B_Γ
      (Retraction.chartEval P EulerKind.bounded
        ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
          (psiGroup P
            (Retraction.resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
              Retraction.gammaDegreeHom P l y)))) = _
  rw [heval]
  simp only [map_mul, map_intCast, map_pow]
  change Retraction.resToReducedRES P (Retraction.resDegreeHom P k x) *
      ((chiB P (Retraction.gammaDegreeHom P l y) : ReducedRESRing P) *
        (Retraction.reducedRESTorusClass P) ^ l) = _
  ring

/-- **Proposition 2.7 (ii)** for `E_b` into `!K RES[[1]^{-1}]` (`ReducedRESPointLoc P`): for any
`x ∈ K RES[k]` and `y ∈ K Γ[l]`,

  `E_b(Ψ(x ⊗ y)) = χ_b(y) * x * [G_m]^l * [1]^{-(k+l)}`

where `[1]^{-(k+l)}` is `(Retraction.reducedRESPointInv P) ^ (k + l)`. -/
theorem retractionBPointLoc_psiGroup (P : PaperGround M) {k l : ℕ}
    (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
    (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)) :
    retractionBPointLoc P
        (psiGroup P
          (Retraction.resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            Retraction.gammaDegreeHom P l y)) =
      (chiB P (Retraction.gammaDegreeHom P l y) : ReducedRESPointLoc P) *
        Retraction.resToReducedRESPointLoc P (Retraction.resDegreeHom P k x) *
        (algebraMap (ReducedRESRing P) (ReducedRESPointLoc P)
          (Retraction.reducedRESTorusClass P)) ^ l *
        (Retraction.reducedRESPointInv P) ^ (k + l) := by
  unfold retractionBPointLoc
  rw [RingHom.comp_apply, retractionB_psiGroup P x y, map_mul, map_mul, map_intCast, map_pow,
    Retraction.reducedRESPointInv_eq_one, one_pow, mul_one]
  rfl

/-- **Proposition 2.7** (invariance of clause (ii) under coefficient translations): for every
generating relation `[X] ⊗ [U] ∼ [X] ⊗ [U + δ e_i]` (`gammaObjectCoordTranslate P U i δ hδ`,
written multiplicatively), the right-hand sides in clause (ii) for `E_g` and `E_b` are unchanged,
by `chiG_coordTranslate` and `chiB_coordTranslate`. -/
theorem rhs_invariant_of_coefficientTranslation (P : PaperGround M) {k l : ℕ}
    (X : GammaGroundRESObject P.hc P.B_Γ k) (U : GammaGroundGammaObject P.hc P.B_Γ l)
    (i : Fin l) (δ : Values.Gamma (M := M)) (hδ : GammaDefinableClosureAtBase P.B_Γ δ) :
    ((chiG P (of (gammaGroundGammaSemiringClass (gammaObjectCoordTranslate P U i δ hδ))) :
          ReducedRESAffineLoc P) *
        Retraction.resToReducedRESAffineLoc P (of (gammaGroundRESDirectSumClass X)) *
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (Retraction.reducedRESTorusClass P)) ^ l *
        (Retraction.reducedRESAffineInv P) ^ (k + l) =
      (chiG P (of (gammaGroundGammaSemiringClass U)) : ReducedRESAffineLoc P) *
        Retraction.resToReducedRESAffineLoc P (of (gammaGroundRESDirectSumClass X)) *
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (Retraction.reducedRESTorusClass P)) ^ l *
        (Retraction.reducedRESAffineInv P) ^ (k + l)) ∧
    ((chiB P (of (gammaGroundGammaSemiringClass (gammaObjectCoordTranslate P U i δ hδ))) :
          ReducedRESPointLoc P) *
        Retraction.resToReducedRESPointLoc P (of (gammaGroundRESDirectSumClass X)) *
        (algebraMap (ReducedRESRing P) (ReducedRESPointLoc P)
          (Retraction.reducedRESTorusClass P)) ^ l *
        (Retraction.reducedRESPointInv P) ^ (k + l) =
      (chiB P (of (gammaGroundGammaSemiringClass U)) : ReducedRESPointLoc P) *
        Retraction.resToReducedRESPointLoc P (of (gammaGroundRESDirectSumClass X)) *
        (algebraMap (ReducedRESRing P) (ReducedRESPointLoc P)
          (Retraction.reducedRESTorusClass P)) ^ l *
        (Retraction.reducedRESPointInv P) ^ (k + l)) := by
  rw [chiG_coordTranslate P U i δ hδ, chiB_coordTranslate P U i δ hδ]
  exact ⟨rfl, rfl⟩

/-- **Proposition 2.7** (well-definedness on `RingCon.ker (psi P)`): on
`K₊ RES[*] ⊗_{K₊ Γ^fin[*]} K₊ Γ[*]`, the compositions of `E_g`, `E_b`, and
`retractionBPointLoc P` with `of ∘ Ψ` descend along `unmeasuredCoefficientTranslationCongruence P`
(`= RingCon.ker (psi P)`). -/
theorem retractions_constant_on_psi_ker_congruence (P : PaperGround M)
    {a b : GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ}
    (hab : unmeasuredCoefficientTranslationCongruence P a b) :
    retractionG P (of (psi P a)) = retractionG P (of (psi P b)) ∧
      retractionB P (of (psi P a)) = retractionB P (of (psi P b)) ∧
      retractionBPointLoc P (of (psi P a)) = retractionBPointLoc P (of (psi P b)) := by
  rw [← psi_ker_eq_coefficientTranslationCongruence P] at hab
  have heq : psi P a = psi P b := hab
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

/-- **Proposition 2.7** (bundled statement).

Formalized in the standing setting `P : PaperGround M` on `GammaGroundRVGrothendieckRing P.hc P.B_Γ`
(the target of `psiGroup P`), with targets `ReducedRESAffineLoc P = !K RES[[A]^{-1}]` and
`ReducedRESPointLoc P = !K RES[[1]^{-1}] ≃+* ReducedRESRing P = !K RES` (via
`reducedRESPointLocEquiv P`), element `Retraction.rvClassP P ∈ K RV[1]`
(`P = [1] - [RV^{\circ\circ}]`, written multiplicatively), and Euler characteristics `chiG P`,
`chiB P`. -/
theorem proposition_2_7 (P : PaperGround M) :
    ∃ (E_g : GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* ReducedRESAffineLoc P)
      (E_b : GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* ReducedRESPointLoc P),
      E_g (Retraction.rvClassP P - 1) = 0 ∧
      E_b (Retraction.rvClassP P - 1) = 0 ∧
      (∀ (k l : ℕ)
        (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
        (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)),
        E_g (psiGroup P
            (Retraction.resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
              Retraction.gammaDegreeHom P l y)) =
          (chiG P (Retraction.gammaDegreeHom P l y) : ReducedRESAffineLoc P) *
            Retraction.resToReducedRESAffineLoc P (Retraction.resDegreeHom P k x) *
            (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
              (Retraction.reducedRESTorusClass P)) ^ l *
            (Retraction.reducedRESAffineInv P) ^ (k + l) ∧
        E_b (psiGroup P
            (Retraction.resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
              Retraction.gammaDegreeHom P l y)) =
          (chiB P (Retraction.gammaDegreeHom P l y) : ReducedRESPointLoc P) *
            Retraction.resToReducedRESPointLoc P (Retraction.resDegreeHom P k x) *
            (algebraMap (ReducedRESRing P) (ReducedRESPointLoc P)
              (Retraction.reducedRESTorusClass P)) ^ l *
            (Retraction.reducedRESPointInv P) ^ (k + l)) :=
  ⟨retractionG P, retractionBPointLoc P,
    retractionG_p_sub_one P, retractionBPointLoc_p_sub_one P,
    fun _ _ x y => ⟨retractionG_psiGroup P x y, retractionBPointLoc_psiGroup P x y⟩⟩

/-! ### Additional properties and links to `diamond_integral` (`MotivicMilnor.Section2.Retraction`) -/

namespace Retraction

/-- Explicit formula for `χ_g` on a single definable Γ-piece `G ⊆ Γ^l` via
`GammaIteratedIntegral.integrateAll`. -/
theorem chiG_single_piece (P : PaperGround M) {l : ℕ}
    (G : GammaGroundGammaPiece P.hc P.B_Γ l) :
    chiG P (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single G))) =
      GammaIteratedIntegral.integrateAll P.h00 P.context.uncountable.le P.hs P.B_Γ
        P.context.small_real P.context.small_gamma EulerKind.geometric l
        (GammaIndicators.indicatorFamily P.B_Γ G.carrier
          ((Section3GammaCodeBridge.native_iff G.carrier).mp G.definable)) := by
  change chartChi P EulerKind.geometric
    ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
      (Section3GammaNativeClassCuts.ordinaryClass (GammaGroundGammaObject.single G))) = _
  rw [Section3GammaRingEquivalences.ordinary_symm_class]
  unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
  change chartChi P EulerKind.geometric
    (∑ i : Fin 1, GammaOrdinaryRing.objectClass
      (Section3GammaChartBridge.ordinaryFamily (GammaGroundGammaObject.single G) i)) = _
  rw [Fin.sum_univ_one]
  unfold chartChi
  rw [GammaOrdinaryEulerEvaluation.evaluation_class, one_pow, mul_one]
  rfl

/-- Explicit formula for `χ_b` on a single definable Γ-piece `G ⊆ Γ^l` via
`GammaIteratedIntegral.integrateAll`. -/
theorem chiB_single_piece (P : PaperGround M) {l : ℕ}
    (G : GammaGroundGammaPiece P.hc P.B_Γ l) :
    chiB P (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single G))) =
      GammaIteratedIntegral.integrateAll P.h00 P.context.uncountable.le P.hs P.B_Γ
        P.context.small_real P.context.small_gamma EulerKind.bounded l
        (GammaIndicators.indicatorFamily P.B_Γ G.carrier
          ((Section3GammaCodeBridge.native_iff G.carrier).mp G.definable)) := by
  change chartChi P EulerKind.bounded
    ((Section3GammaRingEquivalences.ordinary P.hc P.B_Γ).symm
      (Section3GammaNativeClassCuts.ordinaryClass (GammaGroundGammaObject.single G))) = _
  rw [Section3GammaRingEquivalences.ordinary_symm_class]
  unfold Section3GammaFamilyClasses.ordinaryValue GammaOrdinaryFiniteFamilies.familyClass
  change chartChi P EulerKind.bounded
    (∑ i : Fin 1, GammaOrdinaryRing.objectClass
      (Section3GammaChartBridge.ordinaryFamily (GammaGroundGammaObject.single G) i)) = _
  rw [Fin.sum_univ_one]
  unfold chartChi
  rw [GammaOrdinaryEulerEvaluation.evaluation_class, one_pow, mul_one]
  rfl

/-- On the positive ray `(0, +∞)` (multiplicatively `{γ | 1 < γ 0}`), `χ_g((0, +∞)) = -1`. -/
theorem chiG_positiveTail (P : PaperGround M) :
    chiG P (of (gammaGroundGammaSemiringClass
      (GammaGroundGammaObject.single
        (gammaGroundGammaPositiveTail (hc := P.hc) (B := P.B_Γ))))) = -1 := by
  rw [chiG_single_piece]
  exact GammaCounterweightedRay.positiveRay_integral P.h00 P.context.uncountable.le P.hs P.B_Γ
    P.context.small_real P.context.small_gamma EulerKind.geometric

/-- On the positive ray `(0, +∞)` (multiplicatively `{γ | 1 < γ 0}`), `χ_b((0, +∞)) = 0`. -/
theorem chiB_positiveTail (P : PaperGround M) :
    chiB P (of (gammaGroundGammaSemiringClass
      (GammaGroundGammaObject.single
        (gammaGroundGammaPositiveTail (hc := P.hc) (B := P.B_Γ))))) = 0 := by
  rw [chiB_single_piece]
  exact GammaCounterweightedRay.positiveRay_integral P.h00 P.context.uncountable.le P.hs P.B_Γ
    P.context.small_real P.context.small_gamma EulerKind.bounded

/-- Compatibility of `retractionG` with `Section4LinkedRemarks.geometricRetraction`. -/
theorem retractionG_eq_linked (P : PaperGround M) :
    retractionG P =
      ((Section4LinkedRemarks.geometricRetraction P.hc P.h00 P.context.uncountable.le P.hs
          P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma).comp
        (RVOrdinaryPNormalization.quotient P.B_Γ)).comp
      (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm.toRingHom := by
  unfold retractionG
  rw [chartGeometricRaw_eq_linked]

/-- Compatibility of `retractionB` with `Section4LinkedRemarks.boundedRetraction`. -/
theorem retractionB_eq_linked (P : PaperGround M) :
    retractionB P =
      ((Section4LinkedRemarks.boundedRetraction P.hc P.h00 P.context.uncountable.le P.hs
          P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma).comp
        (RVOrdinaryPNormalization.quotient P.B_Γ)).comp
      (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm.toRingHom := by
  unfold retractionB
  rw [chartBoundedRaw_eq_linked]

/-- Homogeneous-localization form of clause (ii) for `E_b`: under the canonical isomorphism
`reducedRESHomogPointLocEquiv P : !K RES ≃+* (!K RES[*][[1]^{-1}])_0`, `E_b(Ψ(x ⊗ y))` is the
degree-zero homogeneous fraction `(χ_b(y) * x * [G_m]^l) / [1]^{k+l}` in
`HomogeneousLocalization.Away (RESReductionGradings.ordinaryPiece P.B_Γ) [1]`. -/
theorem retractionB_homogPointLoc_psiGroup (P : PaperGround M) {k l : ℕ}
    (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
    (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)) :
    reducedRESHomogPointLocEquiv P
        (retractionB P
          (psiGroup P
            (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
              gammaDegreeHom P l y))) =
      HomogeneousLocalization.Away.mk (RESReductionGradings.ordinaryPiece P.B_Γ)
        (RESPointLocalization.point_mem P.B_Γ) (k + l)
        ((chiB P (gammaDegreeHom P l y) : RESOrdinaryReduction.ReducedRing P.B_Γ) *
          resToGradedReducedRES P (resDegreeHom P k x) *
          (RESOrdinaryReduction.torusClass P.B_Γ) ^ l)
        (by
          have hz :
              chartEval P EulerKind.bounded
                  ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
                    (psiGroup P
                      (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
                        gammaDegreeHom P l y))) ∈
                RESReductionGradings.ordinaryPiece P.B_Γ (k + l) :=
            chartEval_psiGroup_tmul_mem P EulerKind.bounded x y
          have h :
              chartEval P EulerKind.bounded
                  ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
                    (psiGroup P
                      (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
                        gammaDegreeHom P l y))) =
                resToGradedReducedRES P (resDegreeHom P k x) *
                  ((chiB P (gammaDegreeHom P l y) : RESOrdinaryReduction.ReducedRing P.B_Γ) *
                    RESOrdinaryReduction.torusClass P.B_Γ ^ l) :=
            chartEval_psiGroup_tmul P EulerKind.bounded x y
          have heq :
              chartEval P EulerKind.bounded
                  ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
                    (psiGroup P
                      (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
                        gammaDegreeHom P l y))) =
                (chiB P (gammaDegreeHom P l y) : RESOrdinaryReduction.ReducedRing P.B_Γ) *
                  resToGradedReducedRES P (resDegreeHom P k x) *
                  (RESOrdinaryReduction.torusClass P.B_Γ) ^ l := by
            rw [h]
            ring
          rw [heq] at hz
          simpa only [smul_eq_mul, mul_one] using hz) := by
  let z := chartEval P EulerKind.bounded
    ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
      (psiGroup P
        (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
          gammaDegreeHom P l y)))
  have hz_mem : z ∈ RESReductionGradings.ordinaryPiece P.B_Γ (k + l) :=
    chartEval_psiGroup_tmul_mem P EulerKind.bounded x y
  have h1 :
      reducedRESHomogPointLocEquiv P (RESDimensionFreeReduction.fromGradedReduced P.B_Γ z) =
        PointLocalizationNormalization.normalize (RESReductionGradings.ordinaryCoaction P.B_Γ)
          (RESDimensionFreeReduction.pointClass P.B_Γ) (RESPointLocalization.point_mem P.B_Γ) z := by
    unfold reducedRESHomogPointLocEquiv RESPointLocalization.dimensionFreeEquiv
      RESDimensionFreeReduction.fromGradedReduced
    change RESPointLocalization.normalizedEquiv P.B_Γ
      ((RESDimensionFreeReduction.normalizationEquiv P.B_Γ).symm
        (RESDimensionFreeReduction.normalizationEquiv P.B_Γ
          (Ideal.Quotient.mk (RESDimensionFreeReduction.pointIdeal P.B_Γ) z))) = _
    rw [RingEquiv.symm_apply_apply]
    exact PointLocalizationEquivalence.equiv_mk (RESReductionGradings.ordinaryCoaction P.B_Γ)
      (RESDimensionFreeReduction.pointClass P.B_Γ) (RESPointLocalization.point_mem P.B_Γ) z
  change reducedRESHomogPointLocEquiv P (RESDimensionFreeReduction.fromGradedReduced P.B_Γ z) = _
  rw [h1, PointLocalizationNormalization.normalize_homogeneous
    (RESReductionGradings.ordinaryCoaction P.B_Γ) (RESDimensionFreeReduction.pointClass P.B_Γ)
    (RESPointLocalization.point_mem P.B_Γ) hz_mem]
  have hz_eq :
      z = (chiB P (gammaDegreeHom P l y) : RESOrdinaryReduction.ReducedRing P.B_Γ) *
        resToGradedReducedRES P (resDegreeHom P k x) *
        (RESOrdinaryReduction.torusClass P.B_Γ) ^ l := by
    have h := chartEval_psiGroup_tmul P EulerKind.bounded x y
    change z = resToGradedReducedRES P (resDegreeHom P k x) *
      ((chiB P (gammaDegreeHom P l y) : RESOrdinaryReduction.ReducedRing P.B_Γ) *
        RESOrdinaryReduction.torusClass P.B_Γ ^ l) at h
    rw [h]
    ring
  congr 1

/-- Object-generator specialization of `retractionG_psiGroup`:
for `A : GammaGroundRESObject P.hc P.B_Γ k` and `I : GammaGroundGammaObject P.hc P.B_Γ l`,
`E_g(Ψ([A] ⊗ [I])) = χ_g([I]) [A] [G_m]^l [A]^{-(k+l)}`. -/
theorem retractionG_psiGroup_objects (P : PaperGround M) {k l : ℕ}
    (A : GammaGroundRESObject P.hc P.B_Γ k) (I : GammaGroundGammaObject P.hc P.B_Γ l) :
    retractionG P
        (psiGroup P
          (of (gammaGroundRESDirectSumClass A)
            ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            of (gammaGroundGammaSemiringClass I))) =
      (chiG P (of (gammaGroundGammaSemiringClass I)) : ReducedRESAffineLoc P) *
        resToReducedRESAffineLoc P (of (gammaGroundRESDirectSumClass A)) *
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) (reducedRESTorusClass P)) ^ l *
        (reducedRESAffineInv P) ^ (k + l) := by
  simpa only [resDegreeHom_of_object, gammaDegreeHom_of_object] using
    retractionG_psiGroup P (of (gammaGroundRESClass A)) (of (gammaGroundGammaClass I))

/-- Object-generator specialization of `retractionB_psiGroup`:
for `A : GammaGroundRESObject P.hc P.B_Γ k` and `I : GammaGroundGammaObject P.hc P.B_Γ l`,
`E_b(Ψ([A] ⊗ [I])) = χ_b([I]) [A] [G_m]^l`. -/
theorem retractionB_psiGroup_objects (P : PaperGround M) {k l : ℕ}
    (A : GammaGroundRESObject P.hc P.B_Γ k) (I : GammaGroundGammaObject P.hc P.B_Γ l) :
    retractionB P
        (psiGroup P
          (of (gammaGroundRESDirectSumClass A)
            ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            of (gammaGroundGammaSemiringClass I))) =
      (chiB P (of (gammaGroundGammaSemiringClass I)) : ReducedRESRing P) *
        resToReducedRES P (of (gammaGroundRESDirectSumClass A)) *
        (reducedRESTorusClass P) ^ l := by
  simpa only [resDegreeHom_of_object, gammaDegreeHom_of_object] using
    retractionB_psiGroup P (of (gammaGroundRESClass A)) (of (gammaGroundGammaClass I))

/-- Object-generator specialization of `retractionBPointLoc_psiGroup`:
for `A : GammaGroundRESObject P.hc P.B_Γ k` and `I : GammaGroundGammaObject P.hc P.B_Γ l`,
`E_b(Ψ([A] ⊗ [I])) = χ_b([I]) [A] [G_m]^l [1]^{-(k+l)}`. -/
theorem retractionBPointLoc_psiGroup_objects (P : PaperGround M) {k l : ℕ}
    (A : GammaGroundRESObject P.hc P.B_Γ k) (I : GammaGroundGammaObject P.hc P.B_Γ l) :
    retractionBPointLoc P
        (psiGroup P
          (of (gammaGroundRESDirectSumClass A)
            ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            of (gammaGroundGammaSemiringClass I))) =
      (chiB P (of (gammaGroundGammaSemiringClass I)) : ReducedRESPointLoc P) *
        resToReducedRESPointLoc P (of (gammaGroundRESDirectSumClass A)) *
        (algebraMap (ReducedRESRing P) (ReducedRESPointLoc P) (reducedRESTorusClass P)) ^ l *
        (reducedRESPointInv P) ^ (k + l) := by
  simpa only [resDegreeHom_of_object, gammaDegreeHom_of_object] using
    retractionBPointLoc_psiGroup P (of (gammaGroundRESClass A)) (of (gammaGroundGammaClass I))

/-- The tensor-level composites `E_g ∘ Ψ`, `E_b ∘ Ψ`, and `E_b' ∘ Ψ` vanish on the kernel ideal
`unmeasuredCoefficientTranslationIdeal P` (= `RingHom.ker (psiGroup P)`). -/
theorem retractions_comp_psiGroup_ker (P : PaperGround M) :
    unmeasuredCoefficientTranslationIdeal P ≤
        RingHom.ker ((retractionG P).comp (psiGroup P)) ∧
      unmeasuredCoefficientTranslationIdeal P ≤
        RingHom.ker ((retractionB P).comp (psiGroup P)) ∧
      unmeasuredCoefficientTranslationIdeal P ≤
        RingHom.ker ((retractionBPointLoc P).comp (psiGroup P)) := by
  rw [← psiGroup_ker_eq_coefficientTranslationIdeal P]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change retractionG P (psiGroup P z) = 0
    rw [RingHom.mem_ker.mp hz, map_zero]
  · intro z hz
    change retractionB P (psiGroup P z) = 0
    rw [RingHom.mem_ker.mp hz, map_zero]
  · intro z hz
    change retractionBPointLoc P (psiGroup P z) = 0
    rw [RingHom.mem_ker.mp hz, map_zero]

/-- `E_b : K RV[*] → !K RES` is surjective (a retraction onto `!K RES`). -/
theorem retractionB_surjective (P : PaperGround M) :
    Function.Surjective (retractionB P) := by
  rw [retractionB_eq_linked]
  have h1 := Section4LinkedRemarks.boundedRetraction_surjective P.hc P.h00
    P.context.uncountable.le P.hs P.B_Γ P.context.small_real P.context.small_gamma
    P.context.nontrivial_definable_gamma
  have h2 : Function.Surjective (RVOrdinaryPNormalization.quotient P.B_Γ) :=
    Ideal.Quotient.mk_surjective
  have h3 : Function.Surjective (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm :=
    (Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm.surjective
  exact h1.comp (h2.comp h3)

/-- Uniqueness of `E_g`: any ring homomorphism `K RV[*] → !K RES[[A]^{-1}]` satisfying
Proposition 2.7(ii) equals `retractionG P` (by surjectivity of `Ψ`). -/
theorem retractionG_unique (P : PaperGround M)
    (Φ : GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* ReducedRESAffineLoc P)
    (hΦ : ∀ (k l : ℕ)
      (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
      (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)),
      Φ (psiGroup P
          (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            gammaDegreeHom P l y)) =
        (chiG P (gammaDegreeHom P l y) : ReducedRESAffineLoc P) *
          resToReducedRESAffineLoc P (resDegreeHom P k x) *
          (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) (reducedRESTorusClass P)) ^ l *
          (reducedRESAffineInv P) ^ (k + l)) :
    Φ = retractionG P := by
  have hcomp : Φ.comp (psiGroup P) = (retractionG P).comp (psiGroup P) := by
    let e := gammaGroundUnmeasuredTensorCompletionEquiv (hc := P.hc) (B := P.B_Γ)
    let f1 : RingCompletion (GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) →+*
        ReducedRESAffineLoc P := (Φ.comp (psiGroup P)).comp e.toRingHom
    let f2 : RingCompletion (GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) →+*
        ReducedRESAffineLoc P := ((retractionG P).comp (psiGroup P)).comp e.toRingHom
    have he : f1 = f2 := by
      apply Algebra.GrothendieckAddGroup.ringHom_ext
      intro t
      obtain ⟨L, rfl⟩ := gammaGroundUnmeasuredTensor_object_normal_form t
      rw [map_list_sum of, map_list_sum f1, map_list_sum f2]
      congr 1
      rw [List.map_map, List.map_map, List.map_map, List.map_map]
      apply List.map_congr_left
      intro u _
      change Φ (psiGroup P (e (of (gammaGroundRESDirectSumClass u.residue
            ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
            gammaGroundGammaSemiringClass u.gamma)))) =
        retractionG P (psiGroup P (e (of (gammaGroundRESDirectSumClass u.residue
            ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
            gammaGroundGammaSemiringClass u.gamma))))
      rw [gammaGroundUnmeasuredTensorCompletionEquiv_tmul]
      have h1 := hΦ u.residueDegree u.gammaDegree
        (of (gammaGroundRESClass u.residue)) (of (gammaGroundGammaClass u.gamma))
      simp only [resDegreeHom_of_object, gammaDegreeHom_of_object] at h1
      exact h1.trans (retractionG_psiGroup_objects P u.residue u.gamma).symm
    apply RingHom.ext
    intro z
    have hz := RingHom.congr_fun he (e.symm z)
    change Φ (psiGroup P (e (e.symm z))) = retractionG P (psiGroup P (e (e.symm z))) at hz
    rw [RingEquiv.apply_symm_apply] at hz
    exact hz
  apply RingHom.ext
  intro v
  obtain ⟨z, rfl⟩ := psiGroup_surjective P v
  exact RingHom.congr_fun hcomp z

/-- Uniqueness of `E_b`: any ring homomorphism `K RV[*] → !K RES` satisfying Proposition 2.7(ii)
equals `retractionB P` (by surjectivity of `Ψ`). -/
theorem retractionB_unique (P : PaperGround M)
    (Φ : GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* ReducedRESRing P)
    (hΦ : ∀ (k l : ℕ)
      (x : Algebra.GrothendieckAddGroup (GammaGroundRESKPlus P.hc P.B_Γ k))
      (y : Algebra.GrothendieckAddGroup (GammaGroundGammaKPlus P.hc P.B_Γ l)),
      Φ (psiGroup P
          (resDegreeHom P k x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            gammaDegreeHom P l y)) =
        (chiB P (gammaDegreeHom P l y) : ReducedRESRing P) *
          resToReducedRES P (resDegreeHom P k x) *
          (reducedRESTorusClass P) ^ l) :
    Φ = retractionB P := by
  have hcomp : Φ.comp (psiGroup P) = (retractionB P).comp (psiGroup P) := by
    let e := gammaGroundUnmeasuredTensorCompletionEquiv (hc := P.hc) (B := P.B_Γ)
    let f1 : RingCompletion (GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) →+*
        ReducedRESRing P := (Φ.comp (psiGroup P)).comp e.toRingHom
    let f2 : RingCompletion (GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) →+*
        ReducedRESRing P := ((retractionB P).comp (psiGroup P)).comp e.toRingHom
    have he : f1 = f2 := by
      apply Algebra.GrothendieckAddGroup.ringHom_ext
      intro t
      obtain ⟨L, rfl⟩ := gammaGroundUnmeasuredTensor_object_normal_form t
      rw [map_list_sum of, map_list_sum f1, map_list_sum f2]
      congr 1
      rw [List.map_map, List.map_map, List.map_map, List.map_map]
      apply List.map_congr_left
      intro u _
      change Φ (psiGroup P (e (of (gammaGroundRESDirectSumClass u.residue
            ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
            gammaGroundGammaSemiringClass u.gamma)))) =
        retractionB P (psiGroup P (e (of (gammaGroundRESDirectSumClass u.residue
            ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
            gammaGroundGammaSemiringClass u.gamma))))
      rw [gammaGroundUnmeasuredTensorCompletionEquiv_tmul]
      have h1 := hΦ u.residueDegree u.gammaDegree
        (of (gammaGroundRESClass u.residue)) (of (gammaGroundGammaClass u.gamma))
      simp only [resDegreeHom_of_object, gammaDegreeHom_of_object] at h1
      exact h1.trans (retractionB_psiGroup_objects P u.residue u.gamma).symm
    apply RingHom.ext
    intro z
    have hz := RingHom.congr_fun he (e.symm z)
    change Φ (psiGroup P (e (e.symm z))) = retractionB P (psiGroup P (e (e.symm z))) at hz
    rw [RingEquiv.apply_symm_apply] at hz
    exact hz
  apply RingHom.ext
  intro v
  obtain ⟨z, rfl⟩ := psiGroup_surjective P v
  exact RingHom.congr_fun hcomp z

/-- Distinctness of `E_g` and `E_b` in `!K RES[[A]^{-1}]` (matching [Forey–Yin, Remark 4.4]):
`E_g` and the image of `E_b` in `!K RES[[A]^{-1}]` are distinct ring homomorphisms
(as `E_b([1]) = 1` whereas `E_g([1]) = [A]^{-1} ≠ 1`). -/
theorem retractionG_ne_retractionB_in_affineLoc (P : PaperGround M) :
    retractionG P ≠
      (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)).comp (retractionB P) := by
  intro he
  apply Section4LinkedRemarks.normalized_retractions_distinct P.hc P.h00 P.context.uncountable.le
    P.hs P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro z
  have hz := RingHom.congr_fun he (Section3RVRingEquivalences.ordinary P.hc P.B_Γ z)
  rw [retractionG_eq_linked, retractionB_eq_linked] at hz
  change Section4LinkedRemarks.geometricRetraction P.hc P.h00 P.context.uncountable.le P.hs
      P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
      (RVOrdinaryPNormalization.quotient P.B_Γ
        ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
          (Section3RVRingEquivalences.ordinary P.hc P.B_Γ z))) =
    algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
      (Section4LinkedRemarks.boundedRetraction P.hc P.h00 P.context.uncountable.le P.hs
        P.B_Γ P.context.small_real P.context.small_gamma P.context.nontrivial_definable_gamma
        (RVOrdinaryPNormalization.quotient P.B_Γ
          ((Section3RVRingEquivalences.ordinary P.hc P.B_Γ).symm
            (Section3RVRingEquivalences.ordinary P.hc P.B_Γ z)))) at hz
  rw [RingEquiv.symm_apply_apply] at hz
  exact hz

end Retraction

end MotivicMilnor.Section2
