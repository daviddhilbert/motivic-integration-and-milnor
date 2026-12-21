import MilnorSection2.Basic
import MilnorSection2.Setting
import MilnorSection2.ValueHull
import MilnorSection2.Pillars
import MilnorSection2.Tensor
import MilnorSection2.Integral
import MilnorSection2.Bounded
import MilnorSection2.Radius
import MilnorSection2.Diamond
import MilnorSection2.Retraction
import MilnorSection2.DiamondEuler
import MilnorSection2.Kummer
import MilnorSection2.Monomial

/-!
# Paper statements for Section 2 (Hrushovski–Kazhdan style integration)

This module collects the paper statements of Section 2 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin), in the numbering of the revised text, proved from the
supporting modules of `MilnorSection2`.

## Definitions recorded by reference

* **Opening paragraph (standing setting)**: encoded by `PaperGround`, with concrete Puiseux
  inhabitant `closedPuiseuxPaperGround` over `ℂ((t))` (`MilnorSection2/Setting.lean`).
* **Remark 2.1 (imaginary sort `Γ` and value fibres `γ^♯`)**: `Gamma`, `Values.gammaPullback`,
  `GammaParameters.GammaDefinableClosureAtBase` (`MilnorSection2/ValueHull.lean`).
* **Remark 2.2 (valuative discs, sort parameter sets, code preimages)**: `IsValuativeDisc`,
  `rvParameters`, `kParameters`, `gammaOnlyBase`, `resCodeSet`, `resGammaCodeSet`
  (`MilnorSection2/Pillars.lean`).
* **Equations (2.1)–(2.2) and Proposition 2.3 (tensor maps and coefficient translations)**: `psi`,
  `muPsi`, `psiGroup`, `muPsiGroup`, `unmeasuredCoefficientTranslationRel`,
  `unmeasuredCoefficientTranslationCongruence`, `unmeasuredCoefficientTranslationIdeal`,
  `measuredCoefficientTranslationRel`, `measuredCoefficientTranslationCongruence`,
  `measuredCoefficientTranslationIdeal` (`MilnorSection2/Tensor.lean`).
* **Special congruences and lifting maps before Theorem 2.4**: `isp`, `ispBounded`, `rvPrincipalP`,
  `ispIdeal`, `muIsp`, `muIspDegree`, `muRVPrincipalP`, `muIspIdeal`, `liftMap`, `liftMapGroup`,
  `muLiftMap`, `muLiftMapGroup` (`MilnorSection2/Integral.lean`).
* **Theorem 2.4 (integrals)**: `theorem_2_4_vfPositiveIntegral`, `theorem_2_4_vfIntegral`,
  `theorem_2_4_muVFPositiveIntegral`, `theorem_2_4_muVFIntegral`, `theorem_2_4_muVFGradedIntegral`,
  `theorem_2_4_muVFGradedIntegralInverse` (`MilnorSection2/Integral.lean`).
* **Boundedness, `γ`-invariance, proper invariance, and `μVF^◇`**: `IsBoundedSet`,
  `IsDoublyBoundedSet`, `muPsiDB`, `muPsiDBGroup`, `maximalIdeal`, `puncturedMaximalIdeal`,
  `IsScalarGammaInvariant`, `IsProperInvariant`, `RVDBObject`, `DiamondVFObject`,
  `DiamondVFMorphism`, `diamondVFGroupoid`, `forgetDiamondToVF` (`MilnorSection2/Bounded.lean`).
* **Notation 2.5 and relative annular ideal `J_var`**: `rvPositiveGamma`,
  `UnmeasuredBoundedRVRing`, `MeasuredBoundedRVRing`, `pGammaWithPoint`, `pGamma`, `radiusIdeal`,
  `RelativeAnnularDatum`, `relativeAnnularObject`, `relativeAnnularIdeal`, `muBoundedLiftRing`,
  `muBoundedLiftGradedHom` (`MilnorSection2/Radius.lean`).
* **Theorem 2.6 (diamond integral)**: `theorem_2_6_diamondIntegral`,
  `theorem_2_6_diamondGradedIntegral`, `theorem_2_6_diamondGradedIntegralInverse`,
  `diamondRVQuotientToOrdinary`, `diamondRVQuotientToMeasured` (`MilnorSection2/Diamond.lean`).
* **Proposition 2.7 (uniform retractions to `RES`)**: `chiG`, `chiB`, `retractionG`, `retractionB`,
  `retractionBPointLoc`, `reducedRESPointLocEquiv` (`MilnorSection2/Retraction.lean`).
* **Proposition 2.9 and `𝔼^◇`**: `muRetractionDB`, `diamondRetraction`, `retractionGOnQuotient`,
  `retractionBOnQuotient` (`MilnorSection2/DiamondEuler.lean`).
* **Kummer ground, residue lines, Example 2.12, and Definition 2.13**: `KummerGround`,
  `rationalValue`, `ValueLine`, `ValueLineProduct`, `KummerRootTorsor`, `kummerCoord`,
  `kummerCoordImage`, `kummerWeightAuto`, `example_2_12_muHatEquivGalois`,
  `example_2_12_muHatEquivRVAut` (`MilnorSection2/Kummer.lean`).
* **Monomial decompositions**: `monomialMap`, `monomialEquiv`, `monomialDefinableBijection`,
  `gammaPreimage`, `MonomialPiece`, `MonomialDecomposition`, `MonomialPiece.residueRESObject`
  (`MilnorSection2/Monomial.lean`).

## Open item

* **Remark 2.10** (appending diagram (2.7) to the left square of (2.4) to obtain the upper portion
  of the summary diagram involving `Θ`): waits for the homomorphism `Θ` in Section 3.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory CategoryTheory.Limits Topology
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.Section6 SpecialTransformations.Section6.RVGraphLanguage
open SpecialTransformations.Section7
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section7
open MotivicMilnor.Section2

namespace MotivicMilnor.Section2.Paper

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Opening paragraph (standing assumptions) -/

/-- **Opening paragraph of Section 2 (standing assumptions and consequences)**.

Over any `PaperGround M`: (1) `Γ(S)` is nontrivial, (2) `rv` is surjective in `S`, (3) the
valuation ring of `VF(S)` is a henselian local ring, and (4) the standing hypotheses are inhabited
by the concrete Puiseux ambient over `ℂ((t))`. -/
theorem standing_assumptions (P : PaperGround M) :
    (∃ γ ∈ vfFieldGamma P.field, γ ≠ 1) ∧
    (∀ t : RVInfinity M, t.val ∈ P.S → ∃ a : VF M, a.val ∈ P.S ∧ rv M a = t) ∧
    HenselianLocalRing (P.v.comap P.field.subtype).valuationSubring ∧
    Nonempty (PaperGround DiamondIntegral.Section8.Closed.ambient.N) :=
  ⟨P.gamma_nontrivial, P.rv_surjective_in_S, P.henselian, closedPuiseuxPaperGround_nonempty⟩

/-! ### Remark 2.1 -/

/-- **Remark 2.1**.

Characterizes `S`-definable elements and points over `P : PaperGround M` (with `Γ` written
multiplicatively, so `γ ∈ ℚ ⊗ Γ(S)` becomes `∃ n : ℕ, n ≠ 0 ∧ γ ^ n ∈ P.gamma`):
- `γ` lies in `GammaDefinableClosureAtBase P.BT` iff `γ ^ n ∈ P.gamma` for some nonzero `n : ℕ`;
- `γ` is the valuation of a point `t : RV M` in `definableClosure (P.S : Set M)` iff
  `γ ∈ P.gamma`. -/
theorem remark_2_1 (P : PaperGround M) (γ : Gamma M) :
    (GammaDefinableClosureAtBase P.BT γ ↔ ∃ n : ℕ, n ≠ 0 ∧ γ ^ n ∈ P.gamma) ∧
    ((∃ t : RV M, rvFiniteValue t = γ ∧ t.val.val ∈ definableClosure (P.S : Set M)) ↔
      γ ∈ P.gamma) :=
  ⟨remark_2_1_divisibleHull P γ, remark_2_1_definablePoint_rv P γ⟩

/-! ### Remark 2.2 -/

/-- **Remark 2.2**.

Proved unconditionally over `PaperGround M`:
1. **C-minimality**: any `S`-definable subset of `VF M` lies in the Boolean closure (`IsBoolComb`)
   of valuative discs (with centers and radii in the ambient model `M`).
2. **Orthogonality of `K` and `Γ`**: every `S`-definable `A ⊆ K^k × Γ^{n-k}` (`k ≤ n`) is a finite
   union of `S`-definable products `A'_i ×ˢ A''_i ⊆ K^k × Γ^{n-k}`, and whenever `A` is functional
   in either its `K^k`-projection or its `Γ^{n-k}`-projection, the corresponding image projection
   (`Prod.snd '' A` or `Prod.fst '' A`) is finite.
3. **Stable embeddedness of `RV`, `K`, and `Γ`**:
   - every `S`-definable subset of `RV^q` is QF-definable in `RVBase` over `RV(S)` and
     `RV(S)`-definable in `LRV`;
   - every `S`-definable subset of `K^n` is definable in `Language.ring` over `K(S)` and
     `K(S)`-definable in `LRV`;
   - every `S`-definable subset of `Γ^k` is a `HalfspaceBoolean` over `Γ(S)`, definable over the
     pure `Γ(S)`-base `⟨∅, Γ(S)⟩`, and `RV(S)`-definable in `LRV`. -/
theorem remark_2_2 (P : PaperGround M) :
    (∀ A : Set (VF M), (P.S : Set M).Definable₁ LRV (Subtype.val '' A) →
      IsBoolComb {D : Set (VF M) | IsValuativeDisc P D} A) ∧
    (∀ {n k : ℕ} (_hk : k ≤ n)
      (A : Set ((Fin k → ModelResidue M) × (Fin (n - k) → Gamma M))),
      (P.S : Set M).Definable LRV (resGammaCodeSet A) →
        (∃ (I : Type) (_ : Fintype I)
          (A' : I → Set (Fin k → ModelResidue M))
          (A'' : I → Set (Fin (n - k) → Gamma M)),
          (∀ i, (P.S : Set M).Definable LRV (resCodeSet (A' i))) ∧
          (∀ i, (P.S : Set M).Definable LRV (GammaStable.codeSet (A'' i))) ∧
          A = ⋃ i : I, A' i ×ˢ A'' i) ∧
        ((∀ a γ₁ γ₂, (a, γ₁) ∈ A → (a, γ₂) ∈ A → γ₁ = γ₂) → (Prod.snd '' A).Finite) ∧
        ((∀ γ a₁ a₂, (a₁, γ) ∈ A → (a₂, γ) ∈ A → a₁ = a₂) → (Prod.fst '' A).Finite)) ∧
    (∀ {q : ℕ} (U : Set (Fin q → RVInfinity M)),
      (P.S : Set M).Definable LRV (RawRVSet U) →
        (∃ φ : (RVBase[[SubRV (P.S : Set M)]]).Formula (Fin q), φ.IsQF ∧
          ∀ u, u ∈ U ↔ @Formula.Realize _ _ (ambientWithParameters P.S) _ φ u) ∧
        (rvParameters (P.S : Set M)).Definable LRV (RawRVSet U)) ∧
    (∀ {n : ℕ} (U : Set (Fin n → ModelResidue M)),
      (P.S : Set M).Definable LRV (resCodeSet U) →
        (letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
         (residueParameterField P.S : Set (ModelResidue M)).Definable Language.ring U) ∧
        (kParameters (P.S : Set M)).Definable LRV (resCodeSet U)) ∧
    (∀ {k : ℕ} (X : Set (Fin k → Gamma M)),
      (P.S : Set M).Definable LRV (GammaStable.codeSet X) →
        GammaStable.HalfspaceBoolean (P.gamma : Set (Gamma M)) X ∧
        DefinableOverBase (gammaOnlyBase P) (fun _ : Fin k => .rv) (GammaStable.codeSet X) ∧
        (rvParameters (P.S : Set M)).Definable LRV (GammaStable.codeSet X)) := by
  refine ⟨fun A hA => remark_2_2_cMinimal P A hA, ?_,
    fun U hU => remark_2_2_stablyEmbedded_rv P U hU,
    fun U hU => remark_2_2_stablyEmbedded_res P U hU,
    fun X hX => remark_2_2_stablyEmbedded_gamma P X hX⟩
  intro n k hk A hA
  refine ⟨?_, remark_2_2_orthogonality_fun_to_gamma P hk A hA,
    remark_2_2_orthogonality_fun_to_res P hk A hA⟩
  obtain ⟨I, hfin, A', A'', _, _, hdef', hdef'', hEq⟩ := remark_2_2_orthogonality P hk A hA
  exact ⟨I, hfin, A', A'', hdef', hdef'', hEq⟩

/-! ### Equations (2.1)–(2.2): the tensor homomorphisms `Ψ` and `μΨ` -/

/-- **Equations (2.1)–(2.2) (the graded semiring homomorphisms `Ψ`, `μΨ` and their groupifications)**.

Packages the generator formulas, uniqueness from generators, degree compatibility, and groupified
generator formulas for `psi P`, `muPsi P`, `psiGroup P`, and `muPsiGroup P`. -/
theorem tensor_maps (P : PaperGround M) :
    (∀ (k l : ℕ) (A : GammaGroundRESObject P.hc P.B_Γ k) (I : GammaGroundGammaObject P.hc P.B_Γ l),
      psi P (gammaGroundRESDirectSumClass A ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
        gammaGroundGammaSemiringClass I) =
        gammaGroundRVSemiringClass (A.obj.product I.rvLift)) ∧
    (∀ Φ : GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ →+*
        GammaGroundRVPositiveSemiring P.hc P.B_Γ,
      (∀ (k l : ℕ) (A : GammaGroundRESObject P.hc P.B_Γ k)
        (I : GammaGroundGammaObject P.hc P.B_Γ l),
        Φ (gammaGroundRESDirectSumClass A ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
          gammaGroundGammaSemiringClass I) =
          gammaGroundRVSemiringClass (A.obj.product I.rvLift)) →
      Φ = psi P) ∧
    (∀ (k : ℕ) {x : GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ},
      x ∈ psiSourceDegree P k →
        ∃ y : GammaGroundRVKPlus P.hc P.B_Γ k, psi P x = gammaGroundRVKPlusToSemiring y) ∧
    (∀ (k l : ℕ) (A : GammaGroundMeasuredRESObject P.hc P.B_Γ k)
      (I : GammaGroundMeasuredGammaObject P.hc P.B_Γ l),
      muPsi P (gammaGroundMeasuredRESDirectSumClass A ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring P.hc P.B_Γ]
        gammaGroundMeasuredGammaSemiringClass I) =
        gammaGroundMeasuredRVSemiringClass (A.obj.product I.rvLift)) ∧
    (∀ Φ : GammaGroundMeasuredPositiveTensor P.hc P.B_Γ →+*
        GammaGroundMeasuredRVPositiveSemiring P.hc P.B_Γ,
      (∀ (k l : ℕ) (A : GammaGroundMeasuredRESObject P.hc P.B_Γ k)
        (I : GammaGroundMeasuredGammaObject P.hc P.B_Γ l),
        Φ (gammaGroundMeasuredRESDirectSumClass A ⊗ₜ[GammaGroundMeasuredFiniteGammaPositiveSemiring P.hc P.B_Γ]
          gammaGroundMeasuredGammaSemiringClass I) =
          gammaGroundMeasuredRVSemiringClass (A.obj.product I.rvLift)) →
      Φ = muPsi P) ∧
    (∀ (k : ℕ) {x : GammaGroundMeasuredPositiveTensor P.hc P.B_Γ},
      x ∈ muPsiSourceDegree P k →
        ∃ y : GammaGroundMeasuredRVKPlus P.hc P.B_Γ k,
          muPsi P x = gammaGroundMeasuredRVKPlusToSemiring y) ∧
    (∀ (k l : ℕ) (A : GammaGroundRESObject P.hc P.B_Γ k) (I : GammaGroundGammaObject P.hc P.B_Γ l),
      psiGroup P
        ((of (gammaGroundRESDirectSumClass A)) ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
          (of (gammaGroundGammaSemiringClass I))) =
        of (gammaGroundRVSemiringClass (A.obj.product I.rvLift))) ∧
    (∀ (k l : ℕ) (A : GammaGroundMeasuredRESObject P.hc P.B_Γ k)
      (I : GammaGroundMeasuredGammaObject P.hc P.B_Γ l),
      muPsiGroup P
        ((of (gammaGroundMeasuredRESDirectSumClass A)) ⊗ₜ[GammaGroundMeasuredFiniteGammaGrothendieckRing P.hc P.B_Γ]
          (of (gammaGroundMeasuredGammaSemiringClass I))) =
        of (gammaGroundMeasuredRVSemiringClass (A.obj.product I.rvLift))) :=
  ⟨fun _ _ A I => psi_apply_generators P A I,
   fun Φ hΦ => psi_unique_of_generators P Φ hΦ,
   fun k _ hx => psi_maps_degree P k hx,
   fun _ _ A I => muPsi_apply_generators P A I,
   fun Φ hΦ => muPsi_unique_of_generators P Φ hΦ,
   fun k _ hx => muPsi_maps_degree P k hx,
   fun _ _ A I => psiGroup_apply_generators P A I,
   fun _ _ A I => muPsiGroup_apply_generators P A I⟩

/-! ### Proposition 2.3 -/

/-- **Proposition 2.3** ([Forey–Yin, Proposition 3.18]).

Includes graded surjectivity and the explicit coefficient-translation kernel congruences for `psi P`
and `muPsi P`, together with the groupified surjectivities and kernel ideals for `psiGroup P` and
`muPsiGroup P`. -/
theorem proposition_2_3 (P : PaperGround M) :
    Function.Surjective (psi P) ∧
    (∀ (k : ℕ) (y : GammaGroundRVKPlus P.hc P.B_Γ k),
      ∃ x ∈ psiSourceDegree P k, psi P x = gammaGroundRVKPlusToSemiring y) ∧
    RingCon.ker (psi P) = unmeasuredCoefficientTranslationCongruence P ∧
    Function.Surjective (muPsi P) ∧
    (∀ (k : ℕ) (y : GammaGroundMeasuredRVKPlus P.hc P.B_Γ k),
      ∃ x ∈ muPsiSourceDegree P k, muPsi P x = gammaGroundMeasuredRVKPlusToSemiring y) ∧
    RingCon.ker (muPsi P) = measuredCoefficientTranslationCongruence P ∧
    Function.Surjective (psiGroup P) ∧
    RingHom.ker (psiGroup P) = unmeasuredCoefficientTranslationIdeal P ∧
    Function.Surjective (muPsiGroup P) ∧
    RingHom.ker (muPsiGroup P) = measuredCoefficientTranslationIdeal P :=
  ⟨psi_surjective P,
   psi_surjective_in_degree P,
   psi_ker_eq_coefficientTranslationCongruence P,
   muPsi_surjective P,
   muPsi_surjective_in_degree P,
   muPsi_ker_eq_coefficientTranslationCongruence P,
   psiGroup_surjective P,
   psiGroup_ker_eq_coefficientTranslationIdeal P,
   muPsiGroup_surjective P,
   muPsiGroup_ker_eq_coefficientTranslationIdeal P⟩

/-! ### Unnumbered paragraphs before Theorem 2.4 (`isp`, `μisp`, `P`, `𝕃`, `μ𝕃`) -/

/-- **Unnumbered paragraphs before Theorem 2.4 (`isp`, `μisp`, `P`, `𝕃`, `μ𝕃`)**.

Collects the generator descriptions of `isp P`, `ispIdeal P`, `muIsp P`, and `muIspIdeal P`
(including homogeneity of `muIspIdeal P` and `rvPrincipalP P = [1] − [RV°°]`), together with the
values of `liftMap P` on `[1]` and `[RV°°]`, the relation `liftMapGroup P (rvPrincipalP P - 1) = 0`,
and the measured essential bijection showing `muLiftMapGroup P (muRVPrincipalP P) = 0`. -/
theorem isp_and_lift_relations (P : PaperGround M) :
    isp P = ringConGen (fun x y => x = rvOneClass P ∧ y = rvPositiveInftyClass P) ∧
    rvPrincipalP P = of (rvOneClass P) - of (rvPositiveClass P) ∧
    ispIdeal P = relationIdeal (fun x y => x = rvOneClass P ∧ y = rvPositiveInftyClass P) ∧
    muIsp P = ringConGen (fun x y => x = muRVOneClass P ∧ y = muRVPositiveClass P) ∧
    (muIspIdeal P).IsHomogeneous (gammaGroundMeasuredRVGradedPiece P.hc P.B_Γ) ∧
    muIspIdeal P = relationIdeal (fun x y => x = muRVOneClass P ∧ y = muRVPositiveClass P) ∧
    liftMap P (rvOneClass P) = gammaGroundVFSemiringClass (onePlusMaximalIdealVF P) ∧
    gammaGroundVFSemiringClass (onePlusMaximalIdealVF P) =
      gammaGroundVFSemiringClass (maximalIdealVF P) ∧
    liftMap P (rvPositiveClass P) = gammaGroundVFSemiringClass (puncturedMaximalIdealVF P) ∧
    liftMapGroup P (rvPrincipalP P - 1) = 0 ∧
    (letI := P.valued
     letI := P.charZero
     Nonempty (GammaGroundMeasuredVFHom P.context.uncountable.le P.hs P.context.small_real P.hv
       (maximalIdealMeasuredVF P) (puncturedMaximalIdealMeasuredVF P))) ∧
    (letI := P.valued
     letI := P.charZero
     muLiftMapGroup P (muRVPrincipalP P) = 0) :=
  ⟨isp_eq_ringConGen P,
   rvPrincipalP_eq P,
   ispIdeal_eq_relationIdeal P,
   muIsp_eq_ringConGen P,
   muIspIdeal_isHomogeneous P,
   muIspIdeal_eq_relationIdeal P,
   liftMap_rvOne_eq_onePlusMaximalIdeal P,
   onePlusMaximalIdealVF_class_eq_maximalIdealVF P,
   liftMap_rvPositive P,
   liftMapGroup_rvPrincipalP_sub_one P,
   maximalIdeal_essentialBijection_punctured P,
   muLiftMapGroup_rvPrincipalP P⟩

/-! ### Theorem 2.4 -/

/-- **Theorem 2.4**.

States both the unmeasured and measured Grothendieck-ring integrals:
- degreewise characterization and uniqueness of `theorem_2_4_vfPositiveIntegral P k`, together with
  colimit compatibility for `theorem_2_4_vfIntegral P`;
- degreewise characterization and uniqueness of `theorem_2_4_muVFPositiveIntegral P k`, together
  with the mutual-inverse graded identities for `theorem_2_4_muVFGradedIntegral` and
  `theorem_2_4_muVFGradedIntegralInverse` and degree compatibility for
  `theorem_2_4_muVFIntegral P`. -/
theorem theorem_2_4 (P : PaperGround M) :
    (letI := P.valued
     ∀ (k : ℕ),
       (∀ (A : GammaGroundVFObject P.hc P.B_Γ k) (i : Fin (k + 1))
         (U : GammaGroundRVObject P.hc P.B_Γ i.val),
         theorem_2_4_vfPositiveIntegral P k (gammaGroundVFClass A) =
           (ispBounded P k).mk' (gammaGroundRVBoundedClass i U) ↔
           gammaGroundVFClass A =
             gammaGroundVFClass ((gammaGroundObjectLiftVF U).raise (Nat.le_of_lt_succ i.isLt))) ∧
       (∀ (e : GammaGroundVFKPlus P.hc P.B_Γ k →+ (ispBounded P k).Quotient),
         (∀ (i : Fin (k + 1)) (U : GammaGroundRVObject P.hc P.B_Γ i.val),
           e (gammaGroundVFClass ((gammaGroundObjectLiftVF U).raise (Nat.le_of_lt_succ i.isLt))) =
             (ispBounded P k).mk' (gammaGroundRVBoundedClass i U)) →
         e = (theorem_2_4_vfPositiveIntegral P k).toAddMonoidHom)) ∧
    (letI := P.valued
     (∀ k : ℕ,
       (theorem_2_4_vfIntegral P).toAddMonoidHom.comp
           (((gammaGroundVFRingColimitCocone (C := P.context) (hc := P.hc)).ι.app k).hom) =
         (Integral.rvBoundedQuotientGroupToRing P k).comp
           (additiveCompletionMap (theorem_2_4_vfPositiveIntegral P k).toAddMonoidHom)) ∧
     (theorem_2_4_vfRingIsColimit P).desc (Integral.vfToRVQuotientGroupCocone P) =
       AddCommGrpCat.ofHom (theorem_2_4_vfIntegral P).toAddMonoidHom) ∧
    (letI := P.valued
     letI := P.charZero
     ∀ (k : ℕ),
       (∀ (A : GammaGroundMeasuredVFData P.hc P.B_Γ k) (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k),
         theorem_2_4_muVFPositiveIntegral P k
             (gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv A) =
           (muIspDegree P k).mk' (gammaGroundMeasuredRVClass U) ↔
           gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv A =
             gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv
               (gammaGroundMeasuredObjectLift U)) ∧
       (∀ (e : GammaGroundMeasuredVFKPlus (hc := P.hc) (ground := P.B_Γ)
             P.context.uncountable.le P.hs P.context.small_real P.hv k →+ (muIspDegree P k).Quotient),
         (∀ U : GammaGroundMeasuredRVObject P.hc P.B_Γ k,
           e (gammaGroundMeasuredVFClass P.context.uncountable.le P.hs P.context.small_real P.hv
               (gammaGroundMeasuredObjectLift U)) =
             (muIspDegree P k).mk' (gammaGroundMeasuredRVClass U)) →
         e = (theorem_2_4_muVFPositiveIntegral P k).toAddMonoidHom)) ∧
    (letI := P.valued
     letI := P.charZero
     letI := theorem_2_4_muVFSemiring P
     (theorem_2_4_muVFGradedIntegralInverse P).comp (theorem_2_4_muVFGradedIntegral P) =
       GradedRingHom.id (gammaGroundMeasuredVFGradedPiece P.context P.hc P.hv) ∧
     (theorem_2_4_muVFGradedIntegral P).comp (theorem_2_4_muVFGradedIntegralInverse P) =
       GradedRingHom.id (gammaGroundMeasuredRVQuotientPiece P.hc P.B_Γ) ∧
     (∀ k : ℕ,
       (theorem_2_4_muVFIntegral P).toAddMonoidHom.comp
           (gammaGroundMeasuredVFGroupInclusion (C := P.context) (hc := P.hc) (hv := P.hv) k) =
         (Integral.muRVDegreeQuotientToRing P k).comp
           (additiveCompletionMap (theorem_2_4_muVFPositiveIntegral P k).toAddMonoidHom))) :=
  ⟨fun k => ⟨theorem_2_4_vfPositiveIntegral_characterization P k,
     theorem_2_4_vfPositiveIntegral_unique P k⟩,
   ⟨theorem_2_4_vfIntegral_colimit_compat P, theorem_2_4_vfIntegral_eq_colimit_desc P⟩,
   fun k => ⟨theorem_2_4_muVFPositiveIntegral_characterization P,
     theorem_2_4_muVFPositiveIntegral_unique P k⟩,
   ⟨theorem_2_4_muVFGradedIntegral_inverse_comp P,
    theorem_2_4_muVFGradedIntegral_comp_inverse P,
    theorem_2_4_muVFIntegral_directSum_compat P⟩⟩

/-! ### Boundedness, equation (2.3), `γ`-invariance, proper invariant sets, and `μVF^◇` -/

/-- **Unnumbered statements between Theorem 2.4 and Notation 2.5 (including equation (2.3))**.

Packages the boundedness, invariance, and `μVF^◇` results:
- valuation-box characterizations of `IsBoundedSet` and `IsDoublyBoundedSet`, and doubly
  boundedness of volumes and form values on doubly bounded measured RV objects;
- surjectivity of `muPsiDB P` and the restriction identity (2.3) linking `muPsiGroup P` with
  `muPsiDBGroup P`;
- scalar `γ`-invariance properties of finite sets, `maximalIdeal P`, `puncturedMaximalIdeal P`,
  and lifts of `RVDBObject P k`;
- existence of the groupoid structure on `DiamondVFObject P k` and the forgetful ring
  homomorphism `DiamondKVFRing P →+* GammaGroundVFGrothendieckRing P.hc P.B_Γ`. -/
theorem bounded_and_proper_invariant (P : PaperGround M) :
    (∀ {n m l : ℕ} (A : Set (ValuedCoordinates (M := M) n m l)),
      (IsBoundedSet P A ↔
        ∃ γ : Gamma M, valim A ⊆ {x | ∀ i, x i ∈ Set.Icc γ.val Values.infinity}) ∧
      (IsDoublyBoundedSet P A ↔
        ∃ γ : Gamma M, valim A ⊆ {x | ∀ i, x i ∈ Set.Icc (γ⁻¹).val γ.val})) ∧
    (∀ {k : ℕ} (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k),
      RVValueDoublyBounded U.underlying.domain.carrier →
        RVValueDoublyBounded (Set.range fun u : U.underlying.domain => (U.underlying.volume u).val) ∧
        ∃ γ : Gamma M, ∀ u : U.underlying.domain,
          γ⁻¹ ≤ gammaGroundFormValue U.form u ∧ gammaGroundFormValue U.form u ≤ γ) ∧
    (Function.Surjective (muPsiDB P) ∧
      (muPsiGroup P).comp
          ((Section3TensorRingEquivalences.measured P.hc P.B_Γ).toRingHom.comp
            (RVBoundedTensorComparison.toFull P.B_Γ).toRingHom) =
        ((Section3RVRingEquivalences.measured P.hc P.B_Γ).toRingHom.comp
          (RVBoundedMaps.forget P.B_Γ)).comp (muPsiDBGroup P)) ∧
    (∀ {A : Set (VF M)}, A.Nonempty → A.Finite → ¬ ∃ γ : Gamma M, IsScalarGammaInvariant P γ A) ∧
    (∀ γ : Gamma M, IsScalarGammaInvariant P γ (maximalIdeal P) ↔ (1 : Gamma M) ≤ γ) ∧
    (∀ γ : Gamma M, ¬ IsScalarGammaInvariant P γ (puncturedMaximalIdeal P)) ∧
    (∀ {k : ℕ} (U : RVDBObject P k),
      IsProperInvariant P (gammaGroundObjectLift U.obj).carrier ∧
      IsDoublyBoundedSet P
        {p : ValuedCoordinates (M := M) k U.obj.arity 0 |
          p.1 ∈ (gammaGroundObjectLift U.obj).carrier}) ∧
    (∀ k : ℕ, Nonempty (CategoryTheory.Groupoid.{0, 0} (DiamondVFObject P k))) ∧
    Nonempty (DiamondKVFRing P →+* GammaGroundVFGrothendieckRing P.hc P.B_Γ) :=
  ⟨fun A => ⟨isBoundedSet_iff_box P A, isDoublyBoundedSet_iff_box P A⟩,
   fun U hU => muRVObject_images_doublyBounded P U hU,
   ⟨muPsiDB_surjective P, muPsiDBGroup_restriction_of_muPsiGroup P⟩,
   fun hne hfin => nonempty_finite_not_invariant P hne hfin,
   maximalIdeal_gammaInvariant_iff P,
   puncturedMaximalIdeal_not_gammaInvariant P,
   fun U => ⟨rvLift_isProperInvariant P U, rvLift_isDoublyBounded P U⟩,
   fun k => ⟨diamondVFGroupoid P k⟩,
   ⟨forgetDiamondToVF P⟩⟩

/-! ### Notation 2.5 -/

/-- **Notation 2.5**.

Collects the properties of bounded point classes and the radius ideal `radiusIdeal P`:
- every `unmeasuredBoundedPointClass` equals `unmeasuredBoundedOneClass P`, whereas
  `measuredBoundedPointClass` equals `measuredBoundedOneClass P` iff `γ = 1`;
- `pGammaWithPoint P γ hγ t` does not depend on the lift `t : RadiusLift P.BT γ`, and
  `radiusIdeal P` is spanned by `pGamma P γ hγ` for `γ ∈ gammaNonneg P`;
- the images of `radiusIdeal P` under `forgetBoundedToOrdinaryRV P` and
  `forgetBoundedToMeasuredRV P` lie in `ispIdeal P` and `muIspIdeal P`, respectively. -/
theorem notation_2_5 (P : PaperGround M) :
    (∀ {γ : Gamma M} (t : RVRadiusGenerators.RadiusLift P.BT γ),
      unmeasuredBoundedPointClass P t.point t.definable = unmeasuredBoundedOneClass P) ∧
    (∀ {γ : Gamma M} (t : RVRadiusGenerators.RadiusLift P.BT γ),
      measuredBoundedPointClass P t.point t.definable = measuredBoundedOneClass P ↔ γ = 1) ∧
    (∀ (γ : Gamma M) (hγ : γ ∈ gammaNonneg P) (t u : RVRadiusGenerators.RadiusLift P.BT γ),
      pGammaWithPoint P γ hγ t = pGammaWithPoint P γ hγ u) ∧
    radiusIdeal P =
      Ideal.span {x | ∃ γ : Gamma M, ∃ hγ : γ ∈ gammaNonneg P, x = pGamma P γ hγ} ∧
    Ideal.map (forgetBoundedToOrdinaryRV P) (radiusIdeal P) ≤ ispIdeal P ∧
    Ideal.map (forgetBoundedToMeasuredRV P) (radiusIdeal P) ≤ muIspIdeal P :=
  ⟨fun t => unmeasuredBoundedPoint_eq_one P t,
   fun t => measuredBoundedPoint_eq_one_iff P t,
   pGammaWithPoint_independent P,
   radiusIdeal_eq_span P,
   radiusIdeal_map_le_ispIdeal P,
   radiusIdeal_map_le_muIspIdeal P⟩

/-! ### Relative annular ideal `J_var` and inclusion `(P_Γ) ⊆ J_var` -/

/-- **Relative annular objects and `J_var` (paragraph after Notation 2.5)**.

States that `relativeAnnularIdeal P` is spanned by the generators `relativeAnnularGenerator D` over
all `k` and `D : RelativeAnnularDatum P k`, and that it contains `radiusIdeal P`. -/
theorem relative_annular_ideal (P : PaperGround M) :
    relativeAnnularIdeal P =
      Ideal.span {x | ∃ (k : ℕ) (D : RelativeAnnularDatum P k), x = relativeAnnularGenerator D} ∧
    radiusIdeal P ≤ relativeAnnularIdeal P :=
  ⟨relativeAnnularIdeal_eq_span P, radiusIdeal_le_relativeAnnularIdeal P⟩

/-! ### Surjectivity and kernel of `μ𝕃 : K μRV^db[*] ↠ K μVF^◇[*]` -/

/-- **Paragraph before Theorem 2.6 ([Forey–Yin, Corollary 6.37, Proposition 7.24, Remark 7.25])**.

States that `muBoundedLiftRing P` is surjective both globally and in each graded degree `k`,
preserves the degree-`k` graded pieces, and has kernel equal to `relativeAnnularIdeal P`. -/
theorem muBoundedLift_surjective_ker (P : PaperGround M) :
    Function.Surjective (muBoundedLiftRing P) ∧
    (∀ (k : ℕ) {y : DiamondVFRing P}, y ∈ diamondVFGradedPiece P k →
      ∃ x ∈ measuredBoundedRVGradedPiece P k, muBoundedLiftRing P x = y) ∧
    (∀ (k : ℕ) {x : MeasuredBoundedRVRing P}, x ∈ measuredBoundedRVGradedPiece P k →
      muBoundedLiftRing P x ∈ diamondVFGradedPiece P k) ∧
    RingHom.ker (muBoundedLiftRing P) = relativeAnnularIdeal P :=
  ⟨muBoundedLiftRing_surjective P,
   fun k _ hy => muBoundedLiftRing_surjective_in_degree P k hy,
   fun _ _ hx => (muBoundedLiftGradedHom P).map_mem hx,
   muBoundedLiftRing_ker_eq_relativeAnnularIdeal P⟩

/-! ### Theorem 2.6 -/

/-- **Theorem 2.6** ([Forey–Yin, Theorem 7.26, Corollary 7.27]) and diagram (2.4).

Collects the characterizing identities of `theorem_2_6_diamondIntegral P`:
- factoring `Ideal.Quotient.mk (relativeAnnularIdeal P)` uniquely through `muBoundedLiftRing P`;
- mutual inverse identities for `theorem_2_6_diamondGradedIntegral` and
  `theorem_2_6_diamondGradedIntegralInverse`;
- commutative compatibilities with `theorem_2_4_vfIntegral P` (via `forgetDiamondToVF P`) and
  `theorem_2_4_muVFIntegral P` (via `forgetDiamondToMuVF P`). -/
theorem theorem_2_6 (P : PaperGround M) :
    ((theorem_2_6_diamondIntegral P).toRingHom.comp (muBoundedLiftRing P) =
      Ideal.Quotient.mk (relativeAnnularIdeal P)) ∧
    (∀ f : DiamondVFRing P →+* MeasuredBoundedRVRing P ⧸ relativeAnnularIdeal P,
      f.comp (muBoundedLiftRing P) = Ideal.Quotient.mk (relativeAnnularIdeal P) →
      f = (theorem_2_6_diamondIntegral P).toRingHom) ∧
    ((theorem_2_6_diamondGradedIntegralInverse P).comp (theorem_2_6_diamondGradedIntegral P) =
      GradedRingHom.id (diamondVFGradedPiece P)) ∧
    ((theorem_2_6_diamondGradedIntegral P).comp (theorem_2_6_diamondGradedIntegralInverse P) =
      GradedRingHom.id (measuredBoundedRVQuotientPiece P)) ∧
    ((theorem_2_4_vfIntegral P).toRingHom.comp (forgetDiamondToVF P) =
      (diamondRVQuotientToOrdinary P).comp (theorem_2_6_diamondIntegral P).toRingHom) ∧
    (letI := P.valued
     letI := P.charZero
     letI := theorem_2_4_muVFSemiring P
     (theorem_2_4_muVFIntegral P).toRingHom.comp (forgetDiamondToMuVF P) =
      (diamondRVQuotientToMeasured P).comp (theorem_2_6_diamondIntegral P).toRingHom) :=
  ⟨theorem_2_6_diamondIntegral_comp_muBoundedLiftRing P,
   theorem_2_6_diamondIntegral_unique P,
   theorem_2_6_diamondGradedIntegral_inverse_comp P,
   theorem_2_6_diamondGradedIntegral_comp_inverse P,
   (theorem_2_6_diagram P).1,
   (theorem_2_6_diagram P).2⟩

/-! ### Proposition 2.7 -/

/-- **Proposition 2.7** (and equation (2.5)).

Packages three statements for `P : PaperGround M`:
- a ring isomorphism `ReducedRESPointLoc P ≃+* ReducedRESRing P`;
- the existence of `E_g` and `E_b` on `GammaGroundRVGrothendieckRing P.hc P.B_Γ` vanishing on
  `Retraction.rvClassP P - 1` with the explicit formulas on `psiGroup P (x ⊗ₜ y)`;
- invariance of `chiG P` and `chiB P` under `gammaObjectCoordTranslate`. -/
theorem proposition_2_7 (P : PaperGround M) :
    Nonempty (ReducedRESPointLoc P ≃+* ReducedRESRing P) ∧
    (∃ (E_g : GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* ReducedRESAffineLoc P)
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
            (Retraction.reducedRESPointInv P) ^ (k + l))) ∧
    (∀ {l : ℕ} (U : GammaGroundGammaObject P.hc P.B_Γ l) (i : Fin l)
      (δ : Gamma M) (hδ : GammaDefinableClosureAtBase P.B_Γ δ),
      chiG P (of (gammaGroundGammaSemiringClass (gammaObjectCoordTranslate P U i δ hδ))) =
        chiG P (of (gammaGroundGammaSemiringClass U)) ∧
      chiB P (of (gammaGroundGammaSemiringClass (gammaObjectCoordTranslate P U i δ hδ))) =
        chiB P (of (gammaGroundGammaSemiringClass U))) :=
  ⟨⟨reducedRESPointLocEquiv P⟩,
   MotivicMilnor.Section2.proposition_2_7 P,
   fun U i δ hδ => ⟨chiG_coordTranslate P U i δ hδ, chiB_coordTranslate P U i δ hδ⟩⟩

/-! ### Remark 2.8 -/

/-- **Remark 2.8** (equation (2.6)).

States that for a proper invariant object `A : GammaGroundFiniteVFObject P.hc P.B_Γ` with
`vfDimension A.domain.carrier = (n : WithBot ℕ)`, applying `retractionGOnQuotient P` to
`theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A))` equals the `algebraMap` image of
`retractionBOnQuotient P` on the same integral multiplied by
`(Retraction.reducedRESAffineInv P) ^ n`. -/
theorem remark_2_8 (P : PaperGround M)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (hA : IsProperInvariant P A.domain.carrier)
    (n : ℕ)
    (hdim : letI := P.valued; DiamondIntegral.Section2.vfDimension A.domain.carrier = (n : WithBot ℕ)) :
    retractionGOnQuotient P
        (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A))) =
      algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (retractionBOnQuotient P
            (theorem_2_4_vfIntegral P (of (gammaGroundVFSemiringClass A)))) *
        (Retraction.reducedRESAffineInv P) ^ n :=
  MotivicMilnor.Section2.remark_2_8 P A hA n hdim

/-! ### Proposition 2.9 and [Forey–Yin, Lemma 4.18] -/

/-- **Proposition 2.9** and **[Forey–Yin, Lemma 4.18]**.

Asserts the existence of a graded ring homomorphism `E` from `measuredBoundedRVGradedPiece P` to
`gradedReducedRESPiece P` whose kernel contains both `radiusIdeal P` and `relativeAnnularIdeal P`,
and which agrees with `forgetMuRESToGradedReducedRES P` after `muRESToMeasuredBoundedRV P`. -/
theorem proposition_2_9 (P : PaperGround M) :
    ∃ E : GradedRingHom (measuredBoundedRVGradedPiece P) (gradedReducedRESPiece P),
      radiusIdeal P ≤ RingHom.ker E.toRingHom ∧
      relativeAnnularIdeal P ≤ RingHom.ker E.toRingHom ∧
      ∀ x : RingCompletion (GammaGroundMeasuredRESDirectSum P.hc P.B_Γ),
        E (muRESToMeasuredBoundedRV P x) = forgetMuRESToGradedReducedRES P x :=
  ⟨muRetractionDB P,
   muRetractionDB_radiusIdeal_zero P,
   muRetractionDB_relativeAnnularIdeal_zero P,
   muRetractionDB_on_muRES P⟩

/-! ### `𝔼^◇` and diagram (2.7) -/

/-- **`𝔼^◇` and diagram (2.7)** ([Forey–Yin, Remark 4.14]).

States that `diamondRetraction P` factors as `(retractionB P).comp (forgetBoundedToOrdinaryRV P)`,
and that the induced quotient homomorphism from `MeasuredBoundedRVRing P ⧸ radiusIdeal P` agrees
with `retractionBOnQuotient P` after forgetting volume forms into the quotient by `ispIdeal P`. -/
theorem diagram_2_7 (P : PaperGround M) :
    diamondRetraction P = (retractionB P).comp (forgetBoundedToOrdinaryRV P) ∧
    Ideal.Quotient.lift (radiusIdeal P) (diamondRetraction P) (diamondRetraction_radiusIdeal_zero P) =
      (retractionBOnQuotient P).comp
        (Ideal.Quotient.lift (radiusIdeal P)
          ((Ideal.Quotient.mk (ispIdeal P)).comp (forgetBoundedToOrdinaryRV P))
          (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr
            (radiusIdeal_map_le_ispIdeal P (Ideal.mem_map_of_mem _ hx)))) :=
  ⟨MotivicMilnor.Section2.diagram_2_7 P, diagram_2_7_quotient P⟩

/-! ### Remark 2.11 -/

/-- **Remark 2.11**.

States the evaluations on the point class `[1]`:
- `retractionG P (of (rvOneClass P)) = Retraction.reducedRESAffineInv P` while
  `diamondRetraction P (measuredBoundedOneClass P) = retractionB P (of (rvOneClass P)) = 1`;
- since `Retraction.reducedRESAffineInv P ≠ 1`, the compositions of `retractionG P` and
  `diamondRetraction P` with the forgetful and `algebraMap` homomorphisms are distinct. -/
theorem remark_2_11 (P : PaperGround M) :
    retractionG P (of (rvOneClass P)) = Retraction.reducedRESAffineInv P ∧
    diamondRetraction P (measuredBoundedOneClass P) = retractionB P (of (rvOneClass P)) ∧
    retractionB P (of (rvOneClass P)) = 1 ∧
    Retraction.reducedRESAffineInv P ≠ 1 ∧
    (retractionG P).comp (forgetBoundedToOrdinaryRV P) ≠
      (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)).comp (diamondRetraction P) :=
  MotivicMilnor.Section2.remark_2_11 P

/-! ### Paragraph before Example 2.12 (residue lines and `RES` decomposition) -/

/-- **Paragraph before Example 2.12 (rational values, residue lines `L_q`, and `RES` decomposition)**. -/
theorem residue_lines_and_res_decomposition (K : KummerGround M) :
    (∀ (a : ℤ) (N : ℕ+),
      GammaDefinableClosureAtBase K.BT (rationalValue K ((a : ℚ) / (N : ℕ))) ∧
      ∀ γ : Gamma M, γ ^ (N : ℕ) = K.tGamma ^ a ↔ γ = rationalValue K ((a : ℚ) / (N : ℕ))) ∧
    (∀ q : ℚ, Module.finrank (ModelResidue M) (ValueLine K q) = 1) ∧
    (∀ {k : ℕ} (U : GammaGroundRESObject K.hc K.B_Γ k),
      ∃ (I : Type) (_ : Fintype I) (N : I → ℕ+) (a : I → Fin U.obj.arity → ℤ)
        (pieces : I → GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) U.obj.arity))
        (hdom : ∀ i, (pieces i).carrier ⊆ U.obj.domain.carrier),
        (∀ i, (pieces i).carrier ⊆ valueLineProductSet K (N i) (a i)) ∧
        Pairwise (fun i j => Disjoint (pieces i).carrier (pieces j).carrier) ∧
        U.obj.domain.carrier = ⋃ i, (pieces i).carrier ∧
        gammaGroundRESClass U =
          ∑ i : I, gammaGroundRESClass (U.restrict (pieces i) (hdom i))) :=
  ⟨fun a N => ⟨rationalValue_definable K a N, fun γ => rationalValue_spec K a N γ⟩,
   ValueLine.finrank_eq_one K,
   fun U => res_finite_disjoint_union_valueLineProducts K U⟩

/-! ### Example 2.12 -/

/-- **Example 2.12** (`S = ℂ((t))`).

Packages the concrete Puiseux-series calculations over `ℂ((t))`:
- the isomorphisms of `muHat` with `Gal(ℂ⟨⟨t⟩⟩ / ℂ((t)))` and `inducedRVAutSubgroup`, and their
  compatibility;
- the Kummer ratio formula `σ τ / τ = puiseuxConstant (muHatProj N ...)` for `N`-th roots `τ` of
  the uniformizer and its independence of `τ`;
- unique representation of elements of `ActualRVUnits` of value `a / N` and the explicit action
  formula for `example_2_12_muHatEquivRVAut σ`. -/
theorem example_2_12 :
    Nonempty (muHat ≃*
      (DiamondIntegral.Section5.PuiseuxSeries ℂ ≃ₐ[puiseuxBaseSubfield ℂ]
        DiamondIntegral.Section5.PuiseuxSeries ℂ)) ∧
    Nonempty (muHat ≃* inducedRVAutSubgroup) ∧
    (example_2_12_muHatEquivGalois.trans example_2_12_galoisEquivRVAut =
      example_2_12_muHatEquivRVAut) ∧
    (∀ (σ : DiamondIntegral.Section5.PuiseuxSeries ℂ ≃ₐ[puiseuxBaseSubfield ℂ]
        DiamondIntegral.Section5.PuiseuxSeries ℂ)
      (N : ℕ+) (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ),
      τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val →
      σ τ / τ =
        puiseuxConstant ((muHatProj N (example_2_12_muHatEquivGalois.symm σ)).val : ℂ)) ∧
    (∀ (σ : DiamondIntegral.Section5.PuiseuxSeries ℂ ≃ₐ[puiseuxBaseSubfield ℂ]
        DiamondIntegral.Section5.PuiseuxSeries ℂ)
      (N : ℕ+) (τ₁ τ₂ : DiamondIntegral.Section5.PuiseuxSeries ℂ),
      τ₁ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val →
      τ₂ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val →
      σ τ₁ / τ₁ = σ τ₂ / τ₂) ∧
    (∀ {N : ℕ+} (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
      (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val)
      (a : ℤ) (u : ActualRVUnits),
      (puiseuxRVUnitEquiv u).1 = Multiplicative.ofAdd ((a : ℚ) / (N : ℕ)) →
      ∃! c : ℂˣ, u = puiseuxConstRV c * puiseuxRVOfRoot τ hτ ^ a) ∧
    (∀ (σ : muHat) {N : ℕ+} (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
      (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val)
      (a : ℤ) (c : ℂˣ),
      (example_2_12_muHatEquivRVAut σ).val (puiseuxConstRV c * puiseuxRVOfRoot τ hτ ^ a) =
        puiseuxConstRV (c * (muHatProj N σ).val ^ a) * puiseuxRVOfRoot τ hτ ^ a) :=
  ⟨⟨example_2_12_muHatEquivGalois⟩,
   ⟨example_2_12_muHatEquivRVAut⟩,
   example_2_12_identifications_compat,
   example_2_12_galois_ratio_eq,
   example_2_12_galois_ratio_indep,
   fun {_} τ hτ a u hu => example_2_12_unique_representation τ hτ a u hu,
   fun σ {_} τ hτ a c => example_2_12_rvAction_formula σ τ hτ a c⟩

/-! ### Definition 2.13 -/

/-- **Definition 2.13 (Kummer coordinates)**.

Collects the five properties of Kummer coordinates for `K : KummerGround M`:
- `KummerRootTorsor K N` is nonempty with a simply transitive action of `rootsOfUnity N`;
- `kummerCoord K N a r` is bijective and preserves zero coordinates;
- for `U ⊆ valueLineProductSet K N a`, `kummerCoordImage K N a r U.carrier` is constructible
  over both `residueParameterField K.S` and `⊤ : Subfield (ModelResidue M)`;
- changing `r` to `ζ • r` transforms `kummerCoord` and `kummerCoordImage` by
  `kummerWeightAuto a ζ.val`;
- changing level from `N` to `M'` (when `N ∣ M'`) compares `kummerCoord` and `kummerCoordImage`
  through `kummerWeightAuto a ζ.val` for a root `ζ` with `(ζ • r).val = s.val ^ (M' / N)`. -/
theorem definition_2_13 (K : KummerGround M) :
    (∀ N : ℕ+, Nonempty (KummerRootTorsor K N) ∧
      ∀ r s : KummerRootTorsor K N, ∃! ζ : rootsOfUnity (N : ℕ) (ModelResidue M), ζ • r = s) ∧
    (∀ {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (r : KummerRootTorsor K N),
      Function.Bijective (kummerCoord K N a r) ∧
      ∀ (u : ValueLineProduct K N a) (j : Fin n), u j = 0 → kummerCoord K N a r u j = 0) ∧
    (∀ {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (r : KummerRootTorsor K N)
      (U : GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) n)),
      U.carrier ⊆ valueLineProductSet K N a →
      (∃ C : Set (PrimeSpectrum (MvPolynomial (Fin n) (residueParameterField K.S))),
        IsConstructible C ∧ ∀ x : Fin n → ModelResidue M,
          x ∈ kummerCoordImage K N a r U.carrier ↔
            fieldTuplePrime (residueParameterField K.S) x ∈ C) ∧
      (∃ C : Set (PrimeSpectrum (MvPolynomial (Fin n) (⊤ : Subfield (ModelResidue M)))),
        IsConstructible C ∧ ∀ x : Fin n → ModelResidue M,
          x ∈ kummerCoordImage K N a r U.carrier ↔
            fieldTuplePrime (⊤ : Subfield (ModelResidue M)) x ∈ C)) ∧
    (∀ {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (r : KummerRootTorsor K N)
      (ζ : rootsOfUnity (N : ℕ) (ModelResidue M))
      (U : Set (Fin n → CanonicalRV.RVSort M)),
      (∀ u : ValueLineProduct K N a,
        kummerCoord K N a (ζ • r) u = kummerWeightAuto a ζ.val (kummerCoord K N a r u)) ∧
      kummerCoordImage K N a (ζ • r) U =
        kummerWeightAuto a ζ.val '' kummerCoordImage K N a r U) ∧
    (∀ {n : ℕ} (N M' : ℕ+) (hdiv : (N : ℕ) ∣ (M' : ℕ)) (a : Fin n → ℤ)
      (r : KummerRootTorsor K N) (s : KummerRootTorsor K M'),
      let a' : Fin n → ℤ := fun j => a j * Int.ofNat ((M' : ℕ) / (N : ℕ))
      ∃ ζ : rootsOfUnity (N : ℕ) (ModelResidue M),
        (ζ • r).val = s.val ^ ((M' : ℕ) / (N : ℕ)) ∧
        (∀ u : ValueLineProduct K N a,
          kummerCoord K M' a' s (valueLineProductCast K N M' hdiv a u) =
            kummerWeightAuto a ζ.val (kummerCoord K N a r u)) ∧
        (∀ U : Set (Fin n → CanonicalRV.RVSort M),
          kummerCoordImage K M' a' s U =
            kummerWeightAuto a ζ.val '' kummerCoordImage K N a r U)) :=
  ⟨kummerRootTorsor_simply_transitive K,
   fun N a r => ⟨kummerCoord_bijective K N a r, kummerCoord_apply_zero K N a r⟩,
   fun N a r U hU =>
     ⟨kummerCoordImage_constructible_over_baseResidue K N a r U hU,
      kummerCoordImage_constructible K N a r U hU⟩,
   fun N a r ζ U => ⟨kummerCoord_smul K N a r ζ, kummerCoordImage_smul K N a r ζ U⟩,
   fun N M' hdiv a r s => kummerCoord_change_level K N M' hdiv a r s⟩

/-! ### Monomial decompositions (paragraph after Definition 2.13) -/

/-- **Monomial decompositions (paragraph after Definition 2.13; [Forey–Yin, Lemma 5.1])**.

Collects three facts for `P : PaperGround M`:
- `monomialMap P A` and `monomialMap P A⁻¹` are mutual inverses on unit tuples and satisfy
  `rvUnitTupleValues (monomialMap P A u) = gammaMatrixAction P A (rvUnitTupleValues u)`;
- every `P.B_Γ`-definable subset `U` of `rawRVUnitSpace n` has a `MonomialDecomposition P U`;
- each `piece : MonomialPiece P U` has `gammaGroundRVSemiringClass` equal to that of the product of
  `piece.residueRESObject.obj` with `Monomial.rvUnitObject P (gammaPreimage P piece.gamma)`. -/
theorem monomial_decomposition (P : PaperGround M) :
    (∀ {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) (u : Fin n → (CanonicalRV.RVSort M)ˣ),
      monomialMap P A⁻¹ (monomialMap P A u) = u ∧
      monomialMap P A (monomialMap P A⁻¹ u) = u ∧
      rvUnitTupleValues (monomialMap P A u) = gammaMatrixAction P A (rvUnitTupleValues u)) ∧
    (∀ {n : ℕ} (U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)),
      Nonempty (MonomialDecomposition P U)) ∧
    (∀ {n : ℕ} {U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)}
      (piece : MonomialPiece P U),
      gammaGroundRVSemiringClass (Monomial.rvUnitObject P piece.piece) =
        gammaGroundRVSemiringClass
          (piece.residueRESObject.obj.product
            (Monomial.rvUnitObject P (gammaPreimage P piece.gamma)))) :=
  ⟨fun A u => ⟨monomialMap_inv_left P A u, monomialMap_inv_right P A u, vrv_monomialMap P A u⟩,
   fun U => monomialDecomposition_exists P U,
   fun piece => piece.rvClass_eq_product⟩

end MotivicMilnor.Section2.Paper
