import MilnorSection4.Literature
import MilnorSection4.OrderedPuiseux
import MilnorSection4.PuiseuxEuler
import MilnorSection4.ModelTransfer
import MilnorSection4.TConvexIntegral
import MilnorSection4.Remark49Maps
import MilnorSection4.Remark49
import MilnorSection4.Remark49Values
import MilnorSection4.SignedValueGroup

/-!
# Paper statements for Section 4.1 (The universal additive invariant)

This module collects the paper statements of Subsection 4.1 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin), through Remark 4.9, proved by direct reference to the supporting
modules of `MilnorSection4`. All literature inputs are supplied through `Section4Literature`
(`MilnorSection4/Literature.lean`).

## Conventions

* **Multiplicative value groups**: both the traditional value group of the `t`-adic valuation on
  `RealPuiseux` and the signed value group `RealPuiseuxGamma` are written multiplicatively. Thus
  the valuation ring `O` consists of elements of valuation at most `1` (nonnegative Puiseux order),
  the maximal ideal `𝓜` consists of elements of valuation strictly less than `1` (strictly positive
  Puiseux order), and the additive group `ℚ` of Puiseux exponents is written `Multiplicative ℚ` in
  `RealPuiseuxRV ≃* Multiplicative ℚ × ℝˣ`. When expressing piecewise `GL_k(ℚ)`-transformations on
  signed value sets, the unsigned value group is wrapped in `Additive`.
* **Local order topologies and local orders**: the order topology on `RealPuiseux` is installed
  locally (`letI := Preorder.topology RealPuiseux`) rather than as a global instance, and
  `MotivicMilnor.Section3.RealPuiseuxClosed` is not opened here. Likewise, the induced total orders
  on `Residue realPuiseuxValuationRing`, `RealPuiseuxRV`, `RealPuiseuxRV0`, and `RealPuiseuxGamma`
  are passed locally (`residueLinearOrder`, `realPuiseuxRVLinearOrder`,
  `realPuiseuxRV0LinearOrder`, `realPuiseuxGammaLinearOrder`).
* **The signed value group and `RV₀`**: the quotient `RealPuiseuxGamma = RealPuiseuxRV ⧸ K^+` of
  Notation 4.1 is a double cover of the traditional unsigned value group, with kernel
  `{1, v(-1)}`. Adjoining a distinguished element for the value of `0` is written
  `RealPuiseuxRV0 = WithZero RealPuiseuxRV` (corresponding to `RV ∪ {∞}` in additive notation),
  with `0` ordered between negative and positive leading-term classes.
* **The theory `T = RCF` and universal definitional expansion**: `rcfTheory` axiomatizes real
  closed fields in `orderedFieldLanguage`, and `rcfUnivTheory` is its conservative universal
  definitional expansion (adding symbols for square roots and roots of monic odd-degree
  polynomials) used to satisfy the universal-axiomatization requirement of the `T`-convex
  integration framework.

## Definitions recorded by reference

* **Opening of Section 4.1 (`T = RCF`, `ℝ ⊆ ℝ⟨⟨t⟩⟩`, convex hull `O`, residue field `K`, and
  `K^+`)**: `rcfTheory`, `realToRealPuiseux`, `realToRealPuiseuxEmb`,
  `realToRealPuiseuxElemEmb`, `realPuiseuxValuation`, `realPuiseuxValuationRing`,
  `realPuiseuxConstantCoeff`, `realPuiseuxResidueEquiv`, `realPuiseuxResidueOrderIso`,
  `realPuiseuxResidueLEquiv`, `realPuiseuxProperTConvexPair`, `RealPuiseuxRV`, `RealPuiseuxRV0`,
  `realPuiseuxRV0LinearOrder`, `realPuiseuxRVLinearOrder`, `realPuiseuxRVPosSubgroup`,
  `realPuiseuxPositiveResidueSubgroup` (`MilnorSection4/OrderedPuiseux.lean`), and
  `rcfUnivLanguage`, `rcfUnivTerms`, `rcfUnivTheory`, `rcfUnivConvexUniversalTheory`,
  `rcfUnivConvexTheory`, `rcfUnivRationalPowerGraph`, `realPuiseuxUnivTCVFStructure`,
  `realPuiseuxFullBase`, `realPuiseuxCanonicalQEModel` (`MilnorSection4/PuiseuxEuler.lean`).
* **Notation 4.1 (signed value group `Γ = RV / K^+` and signed valuation `v = vrv ∘ rv`)**:
  `RealPuiseuxGamma`, `realPuiseuxVrv`, `realPuiseuxSignedVal`, `realPuiseuxVrv0`,
  `realPuiseuxSignedVal0`, `realPuiseuxGammaEquivSignedValueGroup`,
  `realPuiseuxGamma0LinearOrder`, `realPuiseuxGammaLinearOrder`, `realPuiseuxGammaToUnsigned`
  (`MilnorSection4/OrderedPuiseux.lean`).
* **Example 4.2 (`RV ≃* ℚ ⊕ ℝˣ`, `Γ ≃* ±e^ℚ`, and `puR` as a `TCVF`-model)**:
  `realPuiseuxLeadingTerm`, `realPuiseuxRVEquiv`, `realPuiseuxRV0Equiv`, `expRatSubgroup`,
  `ratEquivExpRatSubgroup`, `signedExpRatSubgroup`, `realPuiseuxGammaEquivSignedExp`,
  `realPuiseuxGammaOrderIsoSignedExp`, `rationalPowerGraph`, `realPuiseuxNamedFieldPowers`,
  `realPuiseuxRVPow`, `realPuiseuxNamedRVPowers`, `realPuiseuxTCVFStructure`
  (`MilnorSection4/OrderedPuiseux.lean`).
* **Categories `TVF[k]`, `TRV[k]`, `TRES[k]`, `TRES`, Grothendieck rings, and model transfer**:
  `realPuiseuxOrdFullBase`, `realPuiseuxSignedLabel`, `TVF`, `TVFStar`, `TRV`, `TRVStar`,
  `TRVAtMost`, `TRESGraded`, `TRES`, `KPlusTVFStar`, `KPlusTVF`, `KTVFStar`, `KPlusTRVStar`,
  `KPlusTRVAtMost`, `KTRVStar`, `realPuiseuxBlowupCongruence`, `KPlusTRVStarModIsp`,
  `KPlusTRVAtMostModIsp`, `realPuiseuxElementaryBlowupIdeal`, `KPlusTRESStar`, `KTRESStar`,
  `KPlusTRES`, `KTRES`, `RealPuiseuxDefinableTransfer`, `RealPuiseuxModelTransferData`,
  `RealPuiseuxIntegrationAndEulerData` (`MilnorSection4/ModelTransfer.lean`).
* **Definition 4.3 (`TΓ`-categories, piecewise `GL_k(ℚ)`, `K TΓ^fin`, and `Ψ^T`)**:
  `realPuiseuxVrvLabel`, `tGammaSharp`, `TGammaDefinable`, `realPuiseuxIdealValues`, `TGammaObj`,
  `TGammaHom`, `TGamma`, `TGammaFin`, `KPlusTGammaStar`, `tGammaClass`, `tGammaPieceClass`,
  `KTGammaStar`, `KTGamma`, `KTRESGraded`, `KTRVGraded`, `KPlusTGammaFinStar`, `tGammaFinClass`,
  `KTGammaFinStar`, `KTGammaFin`, `kTGammaFinStarEquivPoly`, `kTGammaFinEquivInt`,
  `tGammaFinToTGamma`, `tGammaFinToTRES`, `tGammaFinToTRV`, `tGammaSharpObject`,
  `TGammaPiecewiseGL`, `RealPuiseuxTGammaAndPsiData` (`MilnorSection4/TConvexIntegral.lean`).
* **Remark 4.4 (explicit description of `K₊ TRES` and `K TRES ≃+* ℤ`)**: `TRESExplicit`,
  `kPlusTRESEquivExplicit`, `kTRESEquivInt` (`MilnorSection4/TConvexIntegral.lean`), and
  `Section4Literature.eK` (`MilnorSection4/Literature.lean`).
* **Proposition 4.5, Theorems 4.6–4.7, and Example 4.8**: `kTRESStarPointClass`,
  `kTRESStarAffineClass`, `includeResidueRingHom`, `forgetDegreeRingHom`, `tcvfPointClass`,
  `tcvfMultiplierClass`, `tcvfClassP`, `tcvfAffineClass`, `vfAtMostTransition`,
  `rvAtMostTransition`, `rvAtMostModIspTransition`, `ringIntegralT`, `chiTg`, `chiTb`,
  `kTVFClass`, `maximalIdealTVF`, `posMaximalIdealTVF`, `halfOpenDiffPosMaximalIdealTVF`,
  `kTRESStarLocAffineDegZero`, `kTRESStarLocPointDegZero`, `kTRESStarPointDivAffine`,
  `kTRESStarPointDivPoint` (`MilnorSection4/TConvexIntegral.lean`).
* **Remark 4.9 (comparison between algebraic trace integrals over `ℝ⟨⟨t⟩⟩` and `T`-convex
  integrals)**: `M₀`, `hdiv₀`, `realVFToAmbient`, `traceVFFunctorToTVF`, `traceRVFunctorToTRV`,
  `traceRESFunctorToTRES`, `traceGammaFunctorToTGamma`, `traceVFToTVFPlus`, `traceVFToTVF`,
  `traceRVToTRVPlus`, `traceRVToTRV`, `traceRVQuotToTRVQuot`, `traceRESToTRESPlus`,
  `traceRESToTRES`, `reducedRESToTRES`, `reducedRESTraceToTRES`,
  `reducedRESTraceAffineLocToTRES`, `gammaTraceToTGammaPlus`, `gammaTraceToTGamma`
  (`MilnorSection4/Remark49Maps.lean`), together with `signedPullbackRingHom`
  (`MilnorSection4/Remark49Values.lean`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3 MotivicMilnor.Section4
open scoped TensorProduct

namespace MotivicMilnor.Section4.Paper

/-! ### Opening of Section 4.1 (`T = RCF`, `ℝ ≼ ℝ⟨⟨t⟩⟩`, `T`-convex ring `O`, `RV`, `K`, `K^+`) -/

/-- **Opening of Section 4.1 (for `T = RCF` and `puR = ℝ⟨⟨t⟩⟩`)**:

1. Under `L : Section4Literature`, the theory `rcfTheory` of real closed fields is complete,
   o-minimal, and has the same models as `realTheory = Th(ℝ)`. Its conservative universal
   definitional expansion `rcfUnivTheory` is universally axiomatizable, admits quantifier
   elimination, is complete, and is o-minimal, and its proper `T`-convex theory
   `rcfUnivConvexTheory` admits quantifier elimination.
2. Both `ℝ` and `RealPuiseux` are real closed models of `rcfTheory`; `RealPuiseux` is a
   nonarchimedean ordered field containing `ℝ` via `realToRealPuiseux`, and `ℝ` embeds
   elementarily into `RealPuiseux`.
3. The `t`-adic valuation ring `O = realPuiseuxValuationRing` is the convex hull of `ℝ` in
   `RealPuiseux`, is nontrivial (proper), is a `T`-convex subring in both `orderedFieldLanguage`
   and `rcfUnivLanguage`, and matches parameter-free definable continuous functions with the
   residue field.
4. The principal unit group `1 + 𝓜` is order-convex in `RealPuiseuxˣ`, so the field order induces
   a total order on `RV` (making the positive subgroup `RV^+` a linearly ordered commutative group)
   and on the residue field `K`. The residue map identifies `K` with `ℝ` as an ordered
   `rcfTheory`-model, and the positive residue elements `K^+` form an order-convex subgroup of
   `RV`. -/
theorem section_4_1_opening (L : Section4Literature) :
    (rcfTheory.IsComplete ∧
      IsOMinimalFieldTheory.{0, 0, 0} rcfTheory ∧
      (∀ (M : Type 0) [orderedFieldLanguage.Structure M],
        M ⊨ realTheory ↔ M ⊨ rcfTheory) ∧
      rcfUnivTheory.IsUniversal ∧
      EliminatesQuantifiers rcfUnivTheory ∧
      rcfUnivTheory.IsComplete ∧
      IsOMinimalFieldTheory.{0, 0, 0} rcfUnivTheory ∧
      EliminatesQuantifiers rcfUnivConvexTheory) ∧
    ((letI := standardStructure ℝ; ℝ ⊨ rcfTheory) ∧
      IsRealClosed RealPuiseux ∧
      (letI := standardStructure RealPuiseux; RealPuiseux ⊨ rcfTheory) ∧
      (letI := standardStructure RealPuiseux; RealPuiseux ⊨ realTheory) ∧
      StrictMono realToRealPuiseux ∧
      ((∃ ε : RealPuiseux, 0 < ε ∧ ∀ r : ℝ, 0 < r → ε < realToRealPuiseux r) ∧
        (∃ M : RealPuiseux, ∀ r : ℝ, realToRealPuiseux r < M)) ∧
      (letI := standardStructure ℝ; letI := standardStructure RealPuiseux;
        ∃ emb : ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux,
          ∀ r : ℝ, emb r = realToRealPuiseux r)) ∧
    ((∀ x : RealPuiseux, x ∈ realPuiseuxValuationRing ↔
        ∃ a b : ℝ, realToRealPuiseux a ≤ x ∧ x ≤ realToRealPuiseux b) ∧
      IsOrderConvex realPuiseuxValuationRing ∧
      realPuiseuxValuationRing.valuation.IsNontrivial ∧
      (letI := standardStructure RealPuiseux; letI := Preorder.topology RealPuiseux;
        IsTConvex orderedFieldLanguage realPuiseuxValuationRing) ∧
      (letI := rcfUnivStandardStructure RealPuiseux; letI := Preorder.topology RealPuiseux;
        IsTConvex rcfUnivLanguage realPuiseuxValuationRing) ∧
      (letI := standardStructure RealPuiseux;
        letI := residueLinearOrder realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex;
        letI := standardStructure (Residue realPuiseuxValuationRing);
        letI := Preorder.topology RealPuiseux;
        letI := Preorder.topology (Residue realPuiseuxValuationRing);
        MatchesContinuousFunctions orderedFieldLanguage realPuiseuxValuationRing)) ∧
    (Set.OrdConnected {u : RealPuiseuxˣ | u ∈ realPuiseuxValuationRing.principalUnitGroup} ∧
      (∀ s t : RealPuiseuxRV,
        (letI := realPuiseuxRVLinearOrder; s < t) ↔
          ∀ x y : RealPuiseuxˣ,
            rvUnit realPuiseuxValuationRing x = s → rvUnit realPuiseuxValuationRing y = t →
              (x : RealPuiseux) < (y : RealPuiseux)) ∧
      (letI := realPuiseuxRVLinearOrder; IsOrderedMonoid realPuiseuxRVPosSubgroup) ∧
      (∀ x : realPuiseuxValuationRing,
        realPuiseuxResidueEquiv (IsLocalRing.residue realPuiseuxValuationRing x) =
          (x.val : HahnSeries ℚ ℝ).coeff 0) ∧
      (∀ r : ℝ,
        realPuiseuxResidueEquiv.symm r =
          IsLocalRing.residue realPuiseuxValuationRing
            ⟨realToRealPuiseux r, realToRealPuiseux_mem_valuationRing r⟩) ∧
      (∀ r s : Residue realPuiseuxValuationRing,
        letI := residueLinearOrder realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex;
        realPuiseuxResidueEquiv r ≤ realPuiseuxResidueEquiv s ↔ r ≤ s) ∧
      (letI := residueLinearOrder realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex;
        letI := standardStructure (Residue realPuiseuxValuationRing);
        Residue realPuiseuxValuationRing ⊨ rcfTheory) ∧
      (∀ t : RealPuiseuxRV,
        t ∈ realPuiseuxPositiveResidueSubgroup ↔
          ∃ r : Residue realPuiseuxValuationRing,
            (letI := residueLinearOrder realPuiseuxValuationRing
              realPuiseuxValuationRing_isOrderConvex;
              0 < r) ∧
            (t : RealPuiseuxRV0) = residueRV realPuiseuxValuationRing r) ∧
      (letI := realPuiseuxRVLinearOrder;
        Set.OrdConnected (realPuiseuxPositiveResidueSubgroup : Set RealPuiseuxRV))) :=
  ⟨⟨rcfTheory_isComplete L.hQE,
    isOMinimalFieldTheory_rcfTheory_of_qe L.hQE,
    fun M _ => models_realTheory_iff_models_rcfTheory L.hQE M,
    rcfUnivTheory_isUniversal,
    rcfUnivTheory_eliminatesQuantifiers L.hQE,
    rcfUnivTheory_isComplete L.hQE,
    isOMinimalFieldTheory_rcfUnivTheory L.hQE,
    L.hQEv⟩,
   ⟨real_models_rcfTheory,
    realPuiseuxIsRealClosed,
    realPuiseux_models_rcfTheory,
    realPuiseux_models_realTheory L.hQE,
    realToRealPuiseux_strictMono,
    realPuiseux_nonarchimedean,
    ⟨realToRealPuiseuxElemEmb L.hQE, realToRealPuiseuxElemEmb_apply L.hQE⟩⟩,
   ⟨realPuiseuxValuationRing_eq_convexHull,
    realPuiseuxValuationRing_isOrderConvex,
    realPuiseuxValuationRing_nontrivial,
    realPuiseux_isTConvex L.hQE,
    PuiseuxEuler.realPuiseux_isTConvex_rcfUniv L.hQE,
    realPuiseux_matchesContinuousFunctions L.hQE⟩,
   ⟨realPuiseuxPrincipalUnitGroup_isConvex,
    realPuiseuxRV_lt_iff_representatives,
    realPuiseuxRVPos_isOrderedMonoid,
    realPuiseuxResidueEquiv_residue,
    realPuiseuxResidueEquiv_symm_eq_residue,
    realPuiseuxResidueEquiv_le_iff,
    realPuiseuxResidue_models_rcfTheory,
    mem_realPuiseuxPositiveResidueSubgroup_iff_exists_pos_residue,
    realPuiseuxPositiveResidueSubgroup_isConvex⟩⟩

/-! ### Notation 4.1: signed valuation and two-to-one quotient onto the unsigned value group -/

/-- **Notation 4.1**:

1. The quotient homomorphism `realPuiseuxVrv : RealPuiseuxRV →* RealPuiseuxGamma` is surjective
   with kernel `K^+ = realPuiseuxPositiveResidueSubgroup`.
2. The signed valuation `realPuiseuxSignedVal : RealPuiseuxˣ →* RealPuiseuxGamma` is the
   composition `realPuiseuxVrv ∘ rvUnit`, extending to `realPuiseuxSignedVal0` on `RealPuiseux`.
3. `realPuiseuxGammaToUnsigned` maps `RealPuiseuxGamma` surjectively onto the unsigned value
   group with two-element kernel `{1, realPuiseuxSignedVal (-1)}`, making `RealPuiseuxGamma` a
   two-to-one extension of the unsigned value group.
4. The same holds for every linearly ordered field `F` with an order-convex valuation subring `O`,
   hence for every nonarchimedean model of a `T`-convex theory: with `K^+` the classes of the positive
   units, `Γ = RV / K^+` and `v = vrv ∘ rv`, two elements have the same signed value exactly when they
   have the same valuation and the same sign; `Γ` is the disjoint union of its positive part and the
   translate of the positive part by `v(-1)`; the positive part maps bijectively onto the unsigned value
   group, and every fibre of `Γ` over it has two elements. For `ℝ⟨⟨t⟩⟩` these are the objects of 1–3.
5. Euler characteristics: the inverse image of a set `I` of `l`-tuples of unsigned values, under the
   double cover in each coordinate, is the disjoint union of the `2^l` sign translates of the positive lift
   of `I`, so every additive function invariant under sign changes takes on it `2^l` times its value on
   the positive lift. For `ℝ⟨⟨t⟩⟩`, given the Euler characteristics of the signed value group (a
   `RealPuiseuxTGammaAndPsiData`, constructed in Remark 4.9), the bounded and geometric ones are, in
   degree `l`, `2^l` times those of the unsigned group. -/
theorem notation_4_1 :
    Function.Surjective realPuiseuxVrv ∧
    realPuiseuxVrv.ker = realPuiseuxPositiveResidueSubgroup ∧
    (∀ x : RealPuiseuxˣ,
      realPuiseuxSignedVal x = realPuiseuxVrv (rvUnit realPuiseuxValuationRing x)) ∧
    (∀ x : RealPuiseuxˣ,
      realPuiseuxSignedVal0 (x : RealPuiseux) =
        (realPuiseuxSignedVal x : WithZero RealPuiseuxGamma)) ∧
    Function.Surjective realPuiseuxGammaToUnsigned ∧
    ((realPuiseuxGammaToUnsigned.ker : Set RealPuiseuxGamma) =
        {1, realPuiseuxSignedVal (-1)} ∧
      realPuiseuxSignedVal (-1) ≠ 1) ∧
    (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (O : ValuationSubring F)
        (hO : IsOrderConvex O),
      (∀ s : RV O, s ∈ SignedValueGroup.positiveResidueSubgroup O hO ↔
        ∃ x : Fˣ, 0 < (x : F) ∧ O.valuation (x : F) = 1 ∧ rvUnit O x = s) ∧
      Function.Surjective (SignedValueGroup.vrv O hO) ∧
      (SignedValueGroup.vrv O hO).ker = SignedValueGroup.positiveResidueSubgroup O hO ∧
      (∀ x : Fˣ, SignedValueGroup.signedVal O hO x = SignedValueGroup.vrv O hO (rvUnit O x)) ∧
      (∀ x y : Fˣ, SignedValueGroup.signedVal O hO x = SignedValueGroup.signedVal O hO y ↔
        O.valuation (x : F) = O.valuation (y : F) ∧ (0 < (x : F) ↔ 0 < (y : F))) ∧
      (∀ x : Fˣ, SignedValueGroup.toUnsigned O hO (SignedValueGroup.signedVal O hO x) =
        Units.map O.valuation.toMonoidHom x) ∧
      Function.Surjective (SignedValueGroup.toUnsigned O hO) ∧
      ((SignedValueGroup.toUnsigned O hO).ker : Set (SignedValueGroup.Gamma O hO)) =
        {1, SignedValueGroup.signedVal O hO (-1)} ∧
      SignedValueGroup.signedVal O hO (-1) ≠ 1 ∧
      (∀ g : SignedValueGroup.Gamma O hO,
        (g ∈ SignedValueGroup.gammaPos O hO ∨
          SignedValueGroup.signedVal O hO (-1) * g ∈ SignedValueGroup.gammaPos O hO) ∧
        ¬ (g ∈ SignedValueGroup.gammaPos O hO ∧
          SignedValueGroup.signedVal O hO (-1) * g ∈ SignedValueGroup.gammaPos O hO)) ∧
      Function.Bijective
        (fun g : SignedValueGroup.gammaPos O hO => SignedValueGroup.toUnsigned O hO g) ∧
      (∀ γ : O.ValueGroupˣ,
        Set.ncard {g : SignedValueGroup.Gamma O hO | SignedValueGroup.toUnsigned O hO g = γ} = 2) ∧
      (∀ {l : ℕ} (I : Set (Fin l → O.ValueGroupˣ)),
        SignedValueGroup.doubleCover O hO I =
            ⋃ ε, SignedValueGroup.signTranslate O hO ε '' SignedValueGroup.lift O hO I ∧
          Pairwise (Function.onFun Disjoint
            (fun ε => SignedValueGroup.signTranslate O hO ε '' SignedValueGroup.lift O hO I)) ∧
          Set.BijOn (fun (g : Fin l → SignedValueGroup.Gamma O hO) i =>
            SignedValueGroup.toUnsigned O hO (g i)) (SignedValueGroup.lift O hO I) I ∧
          ∀ (𝒟 : Set (Set (Fin l → SignedValueGroup.Gamma O hO)))
            (χ : Set (Fin l → SignedValueGroup.Gamma O hO) → ℤ),
            ∅ ∈ 𝒟 → (∀ ⦃A B⦄, A ∈ 𝒟 → B ∈ 𝒟 → A ∪ B ∈ 𝒟) → χ ∅ = 0 →
            (∀ ⦃A B⦄, A ∈ 𝒟 → B ∈ 𝒟 → Disjoint A B → χ (A ∪ B) = χ A + χ B) →
            (∀ ε ⦃A⦄, A ∈ 𝒟 → χ (SignedValueGroup.signTranslate O hO ε '' A) = χ A) →
            (∀ ε, SignedValueGroup.signTranslate O hO ε '' SignedValueGroup.lift O hO I ∈ 𝒟) →
            χ (SignedValueGroup.doubleCover O hO I) =
              2 ^ l * χ (SignedValueGroup.lift O hO I))) ∧
    (SignedValueGroup.vrv realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex =
        realPuiseuxVrv ∧
      SignedValueGroup.signedVal realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex =
        realPuiseuxSignedVal ∧
      SignedValueGroup.toUnsigned realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex =
        realPuiseuxGammaToUnsigned) ∧
    (∀ (T : RealPuiseuxTGammaAndPsiData) {l : ℕ} {y : TraceGammaGrothendieckRing M₀},
      y ∈ traceGammaDegreeSubgroup M₀ l →
        T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y ∧
        T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y) :=
  ⟨QuotientGroup.mk'_surjective realPuiseuxPositiveResidueSubgroup,
   QuotientGroup.ker_mk' realPuiseuxPositiveResidueSubgroup,
   fun _ => rfl,
   realPuiseuxSignedVal0_coe_unit,
   realPuiseuxGammaToUnsigned_surjective,
   realPuiseuxGammaToUnsigned_ker_eq_pair,
   fun O hO =>
     ⟨SignedValueGroup.mem_positiveResidueSubgroup_iff O hO,
      SignedValueGroup.vrv_surjective O hO,
      SignedValueGroup.vrv_ker O hO,
      fun _ => rfl,
      SignedValueGroup.signedVal_eq_iff O hO,
      SignedValueGroup.toUnsigned_signedVal O hO,
      SignedValueGroup.toUnsigned_surjective O hO,
      SignedValueGroup.toUnsigned_ker_eq_pair O hO,
      SignedValueGroup.signedVal_neg_one_ne_one O hO,
      SignedValueGroup.gammaPos_or_neg O hO,
      SignedValueGroup.toUnsigned_gammaPos_bijective O hO,
      SignedValueGroup.toUnsigned_fibre_ncard O hO,
      fun I =>
        ⟨SignedValueGroup.doubleCover_eq_iUnion O hO I,
         SignedValueGroup.pairwise_disjoint_signTranslate_lift O hO I,
         SignedValueGroup.toUnsigned_lift_bijOn O hO I,
         SignedValueGroup.chi_doubleCover O hO I⟩⟩,
   ⟨SignedValueGroup.vrv_realPuiseux,
    SignedValueGroup.signedVal_realPuiseux,
    SignedValueGroup.toUnsigned_realPuiseux⟩,
   fun T {_ _} hy => tGammaChi_signedPullback_of_mem_degree T hy⟩

/-! ### Example 4.2: `puR` as a model of `TCVF` with signed valuation `±e^ℚ` -/

/-- **Example 4.2 (the `TCVF`-structure on `puR = ℝ⟨⟨t⟩⟩`)**:

1. The leading-term isomorphism `realPuiseuxRVEquiv : RealPuiseuxRV ≃* Multiplicative ℚ × ℝˣ`
   identifies `rv` with the leading-term pair `(q, a_q)`, and extends to `realPuiseuxRV0Equiv`
   after adjoining `0` (corresponding to `∞`).
2. Restricted to `ℚ ⊕ ℝ^+`, the order on `RV` agrees with the lexicographic order on `ℚᵒᵈ × ℝ^+`;
   restricted to `ℚ ⊕ ℝ^-`, it agrees with the lexicographic order on `ℚ × ℝ^-`; no single
   lexicographic order on `ℚ × ℝˣ` works on both sign branches simultaneously, as witnessed by
   `(0, -1) < (1, -1)` alongside `(1, 1) < (0, 1)`.
3. The signed value group `Γ = RV / K^+` is isomorphic as an ordered group to the subgroup
   `±e^ℚ = e^ℚ ∪ -e^ℚ` of `ℝˣ` (with `ℚ ≃* e^ℚ` given by `q ↦ e^q`), carrying the signed valuation
   of a nonzero series with leading term `(q, a_q)` to `sgn(a_q) e^{-q}`.
4. Under `L : Section4Literature`, `RealPuiseux` with its canonical `L_RCF^RV`-structure
   `realPuiseuxTCVFStructure` (and its universal expansion `realPuiseuxUnivTCVFStructure`) is a
   canonical model of `TCVF` satisfying all the `TCVF` axioms for `rcfTheory`, `realTheory`, and
   `rcfUnivTheory`. -/
theorem example_4_2 (L : Section4Literature) :
    ((∀ x : RealPuiseuxˣ,
        realPuiseuxRVEquiv (rvUnit realPuiseuxValuationRing x) = realPuiseuxLeadingTerm x) ∧
      (∀ {x : RealPuiseux} (hx : x ≠ 0),
        realPuiseuxRV0Equiv (rv realPuiseuxValuationRing x) =
          (realPuiseuxLeadingTerm (Units.mk0 x hx) :
            WithZero (Multiplicative ℚ × ℝˣ)))) ∧
    ((∀ s t : RealPuiseuxRV,
        0 < ((realPuiseuxRVEquiv s).2 : ℝ) → 0 < ((realPuiseuxRVEquiv t).2 : ℝ) →
          ((letI := realPuiseuxRVLinearOrder; s < t) ↔
            toLex (OrderDual.toDual (realPuiseuxRVEquiv s).1.toAdd,
                ((realPuiseuxRVEquiv s).2 : ℝ)) <
              toLex (OrderDual.toDual (realPuiseuxRVEquiv t).1.toAdd,
                ((realPuiseuxRVEquiv t).2 : ℝ)))) ∧
      (∀ s t : RealPuiseuxRV,
        ((realPuiseuxRVEquiv s).2 : ℝ) < 0 → ((realPuiseuxRVEquiv t).2 : ℝ) < 0 →
          ((letI := realPuiseuxRVLinearOrder; s < t) ↔
            toLex ((realPuiseuxRVEquiv s).1.toAdd, ((realPuiseuxRVEquiv s).2 : ℝ)) <
              toLex ((realPuiseuxRVEquiv t).1.toAdd, ((realPuiseuxRVEquiv t).2 : ℝ)))) ∧
      (letI := realPuiseuxRVLinearOrder;
        realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (0 : ℚ), (-1 : ℝˣ)) <
          realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (1 : ℚ), (-1 : ℝˣ)) ∧
        realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (1 : ℚ), (1 : ℝˣ)) <
          realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (0 : ℚ), (1 : ℝˣ)))) ∧
    ((∀ u : ℝˣ,
        u ∈ signedExpRatSubgroup ↔
          (u : ℝ) ∈ Set.range (fun q : ℚ => Real.exp (q : ℝ)) ∪
            Set.range (fun q : ℚ => -Real.exp (q : ℝ))) ∧
      (∀ q : ℚ,
        ((ratEquivExpRatSubgroup (Multiplicative.ofAdd q) : ℝˣ) : ℝ) = Real.exp (q : ℝ)) ∧
      (∀ x : RealPuiseuxˣ,
        ((realPuiseuxGammaEquivSignedExp (realPuiseuxSignedVal x) : ℝˣ) : ℝ) =
          ((SignType.sign (x.val : HahnSeries ℚ ℝ).leadingCoeff : ℤ) : ℝ) *
            Real.exp (-((x.val : HahnSeries ℚ ℝ).order : ℝ))) ∧
      (∀ a b : RealPuiseuxGamma,
        (letI := realPuiseuxGammaLinearOrder; a < b) ↔
          ((realPuiseuxGammaEquivSignedExp a : ℝˣ) : ℝ) <
            ((realPuiseuxGammaEquivSignedExp b : ℝˣ) : ℝ))) ∧
    ((letI := standardStructure RealPuiseux;
        letI := residueLinearOrder realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex;
        letI := standardStructure (Residue realPuiseuxValuationRing);
        letI := Preorder.topology RealPuiseux;
        letI := Preorder.topology (Residue realPuiseuxValuationRing);
        CanonicalTCVFModel realPuiseuxValuationRing rcfTheory
          (OrderedPuiseux.rcfRatPow RealPuiseux) realPuiseuxRVPow) ∧
      (letI : Field (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : IsStrictOrderedRing (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : orderedFieldLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
          standardStructure RealPuiseux;
        letI : CommGroupWithZero (CanonicalSort realPuiseuxValuationRing .rv) := inferInstance;
        letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) :=
          realPuiseuxRV0LinearOrder;
        TCVFAxioms rcfTheory terms rationalPowerGraph realPuiseuxTCVFStructure
          realPuiseuxValuationRing) ∧
      (letI : Field (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : IsStrictOrderedRing (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : orderedFieldLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
          standardStructure RealPuiseux;
        letI : CommGroupWithZero (CanonicalSort realPuiseuxValuationRing .rv) := inferInstance;
        letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) :=
          realPuiseuxRV0LinearOrder;
        TCVFAxioms realTheory terms rationalPowerGraph realPuiseuxTCVFStructure
          realPuiseuxValuationRing) ∧
      (letI : Field (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : IsStrictOrderedRing (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance;
        letI : rcfUnivLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
          rcfUnivStandardStructure RealPuiseux;
        letI : CommGroupWithZero (CanonicalSort realPuiseuxValuationRing .rv) := inferInstance;
        letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) :=
          realPuiseuxRV0LinearOrder;
        TCVFAxioms rcfUnivTheory rcfUnivTerms rcfUnivRationalPowerGraph
          realPuiseuxUnivTCVFStructure realPuiseuxValuationRing)) :=
  ⟨⟨realPuiseuxRVEquiv_rvUnit, fun hx => realPuiseuxRV0Equiv_rv_ne_zero hx⟩,
   ⟨realPuiseuxRV_pos_lt_iff_lex,
    realPuiseuxRV_neg_lt_iff_lex,
    realPuiseuxRV_not_global_lex⟩,
   ⟨mem_signedExpRatSubgroup_iff,
    fun _ => rfl,
    realPuiseuxGammaEquivSignedExp_signedVal,
    realPuiseuxGammaEquivSignedExp_lt_iff⟩,
   ⟨realPuiseux_canonicalTCVFModel L.hQE,
    realPuiseux_tcvfAxioms L.hQE,
    realPuiseux_tcvfAxioms_realTheory L.hQE,
    realPuiseux_tcvfAxioms_rcfUniv L.hQE⟩⟩

/-! ### Categories `TVF[k]`, `TRV[k]`, `TRES[k]`, `TRES` and transferred `∫₊`, `∫`, `χ` for `puR` -/

/-- **Section 4.1 (`TVF[k]`, `TRV[k]`, `TRES[k]`, `TRES` and transferred integration/Euler data for
`puR`)**:

Over the `TCVF`-model `RealPuiseux` using the full parameter base `realPuiseuxOrdFullBase`, under
`L : Section4Literature`:
1. The two-point Euler ring identities (`TwoPointEulerFacts`) hold.
2. There is a saturated elementary extension `M.c` of `RealPuiseux` (`RealPuiseuxModelTransferData`)
   identifying all definable sets, bijections, categories (`TVF[k]`, `TVF_*`, `TRV[k]`, `TRV[*]`,
   `TRV[≤ k]`, `TRES[k]`, `TRES`), and Grothendieck semirings and rings of `RealPuiseux` with those
   over the image of `RealPuiseux` in `M.c`, compatibly with object classes and lifts.
3. Transporting the integration and Euler homomorphisms back to `RealPuiseux` yields
   `I : RealPuiseuxIntegrationAndEulerData`: the positive integral
   `∫₊ : K₊ TVF_* ≃+* K₊ TRV[*] / isp`, the filtered isomorphisms
   `K₊ TVF[k] ≃+ K₊ TRV[≤ k] / isp[k]`, the groupified integral
   `∫ : K TVF_* ≃+* K TRV[*] / (1 + [RV°°] - [1])`, the two-point Euler homomorphism `∫^G`, the two
   distinct integer Euler characteristics `∫^R_g, ∫^R_b : K TVF_* →+* ℤ` (exhausting all ring
   homomorphisms `K TVF_* →+* ℤ`), and the residue Euler characteristic `χ_K : K₊ TRES[*] →+* ℤ`,
   pinned down by their characterizing equations on lifts and residue objects. -/
theorem section_4_1_categories (L : Section4Literature) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    TwoPointEulerFacts ∧
    ∃ (M : RealPuiseuxModelTransferData L.hQE) (I : RealPuiseuxIntegrationAndEulerData),
      (∀ X : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase,
        letI := M.c.field; letI := M.c.order
        letI : TopologicalSpace (CanonicalSort M.c.ring .vf) := Preorder.topology M.A
        M.vfSemiringEquiv
            (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase X) =
          fieldClass M.c.structureOn (realPuiseuxImageBase M.c L.hQE M.e)
            (M.vfObjEquiv X)) ∧
      (∀ U : GradedObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase,
        letI := M.c.field
        M.rvSemiringEquiv
            (objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase U) =
          objectClass M.c.structureOn (realPuiseuxImageBase M.c L.hQE M.e)
            (M.gradedObjEquiv U)) ∧
      (∀ U : GradedObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase,
        letI := M.c.field; letI := M.c.order; letI := M.c.orderedRing
        letI := M.c.languageStructure; letI := M.c.residueStructure
        letI : TopologicalSpace (CanonicalSort M.c.ring .vf) := Preorder.topology M.A
        M.vfSemiringEquiv (liftObjectClass U) = liftObjectClass (M.gradedObjEquiv U)) ∧
      (∀ a : KPlusTRVStar,
        I.positiveIntegral (liftClassHom I.liftsRV a) =
          realPuiseuxBlowupCongruence.mk' a) ∧
      (∀ (k : ℕ) (a : KPlusTVF k),
        rvAtMostInclusion realPuiseuxOrdFullBase realPuiseuxOrdNeg k
            (I.positiveIntegralAtMost k a) =
          I.positiveIntegral a.1) ∧
      (∀ a : KPlusTRVStar,
        I.ringIntegral (SemiringGroupification.of _ (liftClassHom I.liftsRV a)) =
          Ideal.Quotient.mk realPuiseuxElementaryBlowupIdeal
            (SemiringGroupification.of _ a)) ∧
      (∀ x : KTVFStar, I.integralG x = I.eGamma (I.ringIntegral x)) ∧
      (∀ x : KTVFStar, I.integralRg x = geometricEvaluation (I.integralG x)) ∧
      (∀ x : KTVFStar, I.integralRb x = boundedEvaluation (I.integralG x)) ∧
      I.integralRg ≠ I.integralRb ∧
      (∀ f : KTVFStar →+* ℤ, f = I.integralRg ∨ f = I.integralRb) ∧
      I.residueEuler
        (residueClass
          (residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
            realPuiseuxRVPow realPuiseuxOrdFullBase)
          (residuePoint_finite realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
            realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxSignedLabel)) = 1 ∧
      (∀ {k : ℕ} (U : RVObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase k)
          (hu : U.IsResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            realPuiseuxSignedLabel),
        I.integralRg (SemiringGroupification.of _ (liftObjectClass ⟨k, U⟩)) =
            (-1) ^ k * I.residueEuler (residueClass U hu) ∧
          I.integralRb (SemiringGroupification.of _ (liftObjectClass ⟨k, U⟩)) =
            I.residueEuler (residueClass U hu)) := by
  obtain ⟨hTwoPt, ⟨M⟩⟩ := realPuiseux_modelTransfer L.hQE L.hQEv L.residueModel L.pullback
    L.wilkie L.tyne L.geometry' L.vanDenDries L.euler' L.mms44 L.mms47 L.mms412
  let I := M.toIntegrationAndEulerData
  exact ⟨hTwoPt, M, I,
    M.vfSemiringEquiv_fieldClass,
    M.rvSemiringEquiv_objectClass,
    M.vfSemiringEquiv_liftObjectClass,
    I.positiveIntegral_lift,
    I.positiveIntegralAtMost_total,
    I.ringIntegral_lift,
    I.integralG_eq,
    I.integralRg_eq,
    I.integralRb_eq,
    I.integralRg_ne_integralRb,
    I.integral_ringHom,
    I.residueEuler_point,
    I.integralR_lift_residue⟩

/-! ### Definition 4.3: `TΓ`-categories, piecewise `GL_k(ℚ)`, `K TΓ^fin`, and `Ψ^T` -/

/-- **Definition 4.3 (and the accompanying remarks on piecewise `GL_k(ℚ)` morphisms, `K TΓ^fin`,
and `Ψ^T`)**:

1. Every morphism in `TΓ[k]` over `RealPuiseux` is definably a piecewise `GL_k(ℚ)`-transformation.
2. For every `k`, `K TΓ^fin[k]` is canonically isomorphic to `ℤ` via cardinality
   (`kTGammaFinEquivInt`), and `K TΓ^fin[*]` is canonically isomorphic as a ring to `ℤ[X]`
   (`kTGammaFinStarEquivPoly`), sending a finite object `U ∈ TΓ^fin[k]` to `|U| · X^k`.
3. There is a `K TΓ^fin[*]`-linear graded ring isomorphism
   `Ψ^T : K TRES[*] ⊗_{K TΓ^fin[*]} K TΓ[*] ≃ₐ[K TΓ^fin[*]] K TRV[*]`, sending `x ⊗ y` to
   `includeResidueRingHom x * valueFactor y` (where `valueFactor` sends each definable piece
   `D ⊆ Γ^k` to its `RV`-pullback `D^♯`), carrying `K TRES[k] ⊗ K TΓ[l]` into `K TRV[k + l]`, and
   surjecting onto each graded piece `K TRV[n]`. -/
theorem definition_4_3 (L : Section4Literature) :
    (∀ {k : ℕ} {U V : TGamma k} (f : U ⟶ V), Nonempty (TGammaPiecewiseGL f)) ∧
    (∀ {k : ℕ} (U : TGammaFin k),
      kTGammaFinEquivInt k
          ⟨SemiringGroupification.of KPlusTGammaFinStar (tGammaFinClass U),
            AddSubgroup.subset_closure ⟨U, rfl⟩⟩ =
        (Nat.card U.obj.Points : ℤ)) ∧
    (∀ {k : ℕ} (U : TGammaFin k),
      kTGammaFinStarEquivPoly
          (SemiringGroupification.of KPlusTGammaFinStar (tGammaFinClass U)) =
        Polynomial.C (Nat.card U.obj.Points : ℤ) * Polynomial.X ^ k) ∧
    ∃ T : RealPuiseuxTGammaAndPsiData,
      (∀ {k : ℕ} (D : Set (Fin k → RealPuiseuxGamma)) (hD : TGammaDefinable D),
        T.valueFactorPlus (tGammaPieceClass D hD) =
          objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            ⟨k, tGammaSharpObject D hD⟩) ∧
      (∀ x : KPlusTGammaStar,
        T.valueFactor (SemiringGroupification.of KPlusTGammaStar x) =
          SemiringGroupification.of KPlusTRVStar (T.valueFactorPlus x)) ∧
      (∀ (x : KTRESStar) (y : KTGammaStar),
        T.psiT (x ⊗ₜ[KTGammaFinStar] y) = includeResidueRingHom x * T.valueFactor y) ∧
      (∀ {k l : ℕ} {x : KTRESStar} {y : KTGammaStar},
        x ∈ KTRESGraded k → y ∈ KTGamma l →
          T.psiT (x ⊗ₜ[KTGammaFinStar] y) ∈ KTRVGraded (k + l)) ∧
      (∀ {n : ℕ} {z : KTRVStar}, z ∈ KTRVGraded n →
        ∃ y : KTGammaStar, y ∈ KTGamma n ∧
          T.psiT ((1 : KTRESStar) ⊗ₜ[KTGammaFinStar] y) = z) := by
  obtain ⟨T⟩ := L.nonempty_tGammaAndPsiData
  exact ⟨fun f => tGamma_morphism_piecewise_GL_Q L.hQE L.hQEv L.residueModel L.pullback L.wilkie
      L.tyne L.geometry' L.vanDenDries L.euler' L.mms44 L.mms47 L.mms412 f,
    fun U => kTGammaFinEquivInt_of U,
    fun U => kTGammaFinStarEquivPoly_of U,
    T,
    T.valueFactorPlus_piece,
    T.valueFactor_of,
    T.psiT_tmul,
    T.psiT_graded,
    T.psiT_graded_surj⟩

/-! ### Remark 4.4: explicit description of `K₊ TRES` and `K TRES ≃+* ℤ` -/

/-- **Remark 4.4 (explicit description of `K₊ TRES` and groupification `K TRES ≃+* ℤ`)**:

1. The semiring `K₊ TRES` over `RealPuiseux` is generated by the isomorphism classes of definable
   subsets of the positive residue line `K^+`.
2. `K₊ TRES` is canonically isomorphic as a semiring (`kPlusTRESEquivExplicit`) to `TRESExplicit`,
   whose underlying set is `{(−∞, 0)} ∪ (0 × ℕ^+) ∪ (ℕ^+ × ℤ)` with coordinate operations
   `(a, b) + (c, d) = (max a c, b + d)` and `(a, b) * (c, d) = (a + c, b * d)`. On any definable
   subset `D ⊆ K^n`, the isomorphism records its dimension (`⊥` for the empty set) and o-minimal
   Euler characteristic.
3. Passing to the groupification drops the dimensional coordinate and yields the canonical ring
   isomorphism `L.eK : K TRES ≃+* ℤ`, whose inverse is integer casting. -/
theorem remark_4_4 (L : Section4Literature) :
    (letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux;
      letI := residueLinearOrder realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex;
      letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
        standardStructure (Residue realPuiseuxValuationRing);
      Subsemiring.closure (unaryPositiveResidueClasses realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase) =
        finiteValueFamilies realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          realPuiseuxSignedLabel) ∧
    ((∀ x y : TRESExplicit, (x + y).val = (max x.val.1 y.val.1, x.val.2 + y.val.2)) ∧
      (∀ x y : TRESExplicit, (x * y).val = (x.val.1 + y.val.1, x.val.2 * y.val.2))) ∧
    (∀ (chi : letI := PuiseuxEuler.realPuiseuxResidueUnivStructure;
          OrdinaryResidueEuler.{0} rcfUnivLanguage
            (Set.univ : Set (Residue realPuiseuxValuationRing)))
        (_hchi_ray : letI := PuiseuxEuler.realPuiseuxResidueUnivStructure;
          ∀ w : (Set.univ : Set (Residue realPuiseuxValuationRing)).Definable rcfUnivLanguage
            (residuePositiveRay realPuiseuxValuationRing
              realPuiseuxValuationRing_isOrderConvex),
            chi.weight _ w = -1)
        {n : ℕ} (D : Set (Fin n → Residue realPuiseuxValuationRing))
        (hD : letI := PuiseuxEuler.realPuiseuxResidueUnivStructure;
          (Set.univ : Set (Residue realPuiseuxValuationRing)).Definable rcfUnivLanguage D),
      letI := residueLinearOrder realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex;
      letI := Preorder.topology (Residue realPuiseuxValuationRing);
      letI := PuiseuxEuler.realPuiseuxResidueUnivStructure;
      ∃ (hD_ord : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (embeddedResidueSet realPuiseuxValuationRing D))
        (clsD : KPlusTRES),
        clsD.1 = RVFamily.cls
          (RVFamily.single (embeddedResidueSet realPuiseuxValuationRing D) hD_ord) ∧
        (kPlusTRESEquivExplicit L.hQE L.residueModel L.geometry' L.euler' L.mms44 L.mms47
            clsD).1 =
          (projectionDimensionWithBot D, chi.weight D hD)) ∧
    ((∀ a : KPlusTRES,
        L.eK (SemiringGroupification.of KPlusTRES a) =
          (kPlusTRESEquivExplicit L.hQE L.residueModel L.geometry' L.euler' L.mms44 L.mms47
            a).1.2) ∧
      (∀ n : ℤ, L.eK.symm n = (n : KTRES))) :=
  ⟨kPlusTRES_generated_by_posResidue L.hQE L.residueModel L.geometry',
   ⟨TRESExplicit.add_val, TRESExplicit.mul_val⟩,
   fun chi hchi {_} D hD =>
     ⟨_, _, rfl,
       kPlusTRESEquivExplicit_embedded L.hQE L.residueModel L.geometry' L.euler' L.mms44 L.mms47
         chi hchi D hD⟩,
   ⟨kTRESEquivInt_of L.hQE L.residueModel L.geometry' L.euler' L.mms44 L.mms47,
    kTRESEquivInt_symm L.hQE L.residueModel L.geometry' L.euler' L.mms44 L.mms47⟩⟩

/-! ### Proposition 4.5: the retractions `E^T_g` and `E^T_b` -/

/-- **Proposition 4.5 (retractions `E^T_g, E^T_b : K TRV[*] →+* K TRES ≃+* ℤ`)**:

There are two ring homomorphisms `E^T_g, E^T_b : K TRV[*] →+* K TRES` (packaged in
`T : RealPuiseuxTGammaAndPsiData`) such that:
1. Both kill `P - 1`.
2. For all `x ∈ K TRES[k]` and `y ∈ K TΓ[l]`,
   `E^T_g(Ψ^T(x ⊗ y)) = (-1)^k χ_g(y) x` and `E^T_b(Ψ^T(x ⊗ y)) = (-1)^l χ_b(y) x`,
   together with the unsimplified forms `χ_g(y) x (-1)^l (-1)^{-(k+l)}` and
   `χ_b(y) x (-1)^l 1^{-(k+l)}`.
3. Under `L.eK : K TRES ≃+* ℤ`, `E^T_g([1]) = -1` and `E^T_b([1]) = 1`.
4. The value-group Euler characteristics `χ_g, χ_b : K TΓ[*] →+* ℤ` take values `(1, 1)` on the
   unit singleton `{1}` and `(-2, 0)` on the signed values of the maximal ideal, and these two
   values uniquely determine any ring homomorphism `K TΓ[*] →+* ℤ`. -/
theorem proposition_4_5 (L : Section4Literature) :
    ∃ T : RealPuiseuxTGammaAndPsiData,
      T.ETg (tcvfClassP - 1) = 0 ∧
      T.ETb (tcvfClassP - 1) = 0 ∧
      (∀ {k l : ℕ} {x : KTRESStar} {y : KTGammaStar},
        x ∈ KTRESGraded k → y ∈ KTGamma l →
          T.ETg (T.psiT (x ⊗ₜ[KTGammaFinStar] y)) =
            ((-1 : ℤ) ^ k * T.tGammaChiG y) • forgetDegreeRingHom x ∧
          T.ETb (T.psiT (x ⊗ₜ[KTGammaFinStar] y)) =
            ((-1 : ℤ) ^ l * T.tGammaChiB y) • forgetDegreeRingHom x ∧
          T.ETg (T.psiT (x ⊗ₜ[KTGammaFinStar] y)) =
            (T.tGammaChiG y * (((-1 : ℤˣ) ^ (l : ℤ) : ℤˣ) : ℤ) *
              (((-1 : ℤˣ) ^ (-((k + l : ℕ) : ℤ)) : ℤˣ) : ℤ)) • forgetDegreeRingHom x ∧
          T.ETb (T.psiT (x ⊗ₜ[KTGammaFinStar] y)) =
            (T.tGammaChiB y * (((-1 : ℤˣ) ^ (l : ℤ) : ℤˣ) : ℤ) *
              (((1 : ℤˣ) ^ (-((k + l : ℕ) : ℤ)) : ℤˣ) : ℤ)) • forgetDegreeRingHom x) ∧
      L.eK (T.ETg tcvfPointClass) = -1 ∧
      L.eK (T.ETb tcvfPointClass) = 1 ∧
      T.tGammaChiG (SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
          (TConvexIntegral.tGammaDefinable_singleton _))) = 1 ∧
      T.tGammaChiB (SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
          (TConvexIntegral.tGammaDefinable_singleton _))) = 1 ∧
      T.tGammaChiG (SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass realPuiseuxIdealValues
          tGammaDefinable_realPuiseuxIdealValues)) = -2 ∧
      T.tGammaChiB (SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass realPuiseuxIdealValues
          tGammaDefinable_realPuiseuxIdealValues)) = 0 ∧
      (∀ f g : KTGammaStar →+* ℤ,
        f (SemiringGroupification.of KPlusTGammaStar
          (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
            (TConvexIntegral.tGammaDefinable_singleton _))) =
          g (SemiringGroupification.of KPlusTGammaStar
            (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
              (TConvexIntegral.tGammaDefinable_singleton _))) →
        f (SemiringGroupification.of KPlusTGammaStar
          (tGammaPieceClass realPuiseuxIdealValues
            tGammaDefinable_realPuiseuxIdealValues)) =
          g (SemiringGroupification.of KPlusTGammaStar
            (tGammaPieceClass realPuiseuxIdealValues
              tGammaDefinable_realPuiseuxIdealValues)) →
        f = g) := by
  obtain ⟨T, _, hPg, hPb, hTensor, _, _⟩ := proposition_4_5_retractions L.hQE L.hQEv
    L.residueModel L.pullback L.wilkie L.tyne L.geometry' L.vanDenDries L.euler'
    L.mms44 L.mms47 L.mms412
  exact ⟨T, hPg, hPb, hTensor,
    by rw [T.ETg_point, L.eK.map_neg, L.eK.map_one],
    by rw [T.ETb_point, L.eK.map_one],
    T.tGammaChiG_unit,
    T.tGammaChiB_unit,
    T.tGammaChiG_ideal,
    T.tGammaChiB_ideal,
    fun f g hu hi => tGammaChi_determined T f g hu hi⟩

/-! ### Theorem 4.6: positive `T`-convex motivic integration `∫^T_+` and its colimit -/

/-- **Theorem 4.6 (positive `T`-convex motivic integration and its colimit)**:

For each `k ≥ 0`, there is a canonical additive isomorphism
`∫^T_+ : K₊ TVF[k] ≃+ K₊ TRV[≤ k] / isp[k]` characterized on tagged and single objects by
`∫^T_+ [A] = [U] / isp ↔ [A] = [𝕃 U]`. These degreewise isomorphisms commute with the directed
transition maps `k ≤ m`, exhaust both `K₊ TVF_*` and `K₊ TRV[*] / isp`, and assemble uniquely in
the colimit into the canonical semiring isomorphism `∫^T_+ : K₊ TVF_* ≃+* K₊ TRV[*] / isp`. -/
theorem theorem_4_6 (L : Section4Literature) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    ∃ I : RealPuiseuxIntegrationAndEulerData,
      (∀ (k : ℕ) (A : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase) (hA : A.1 ≤ k)
          (U : RVTaggedObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase)
          (hU : U.DegreeAtMost k),
        I.positiveIntegralAtMost k
            ⟨fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A,
              fieldClass_mem_vfDimensionAtMost realPuiseuxOrdFullBase hA⟩ =
          ((⟨U.toClass, toClass_mem_rvDegreeAtMost realPuiseuxOrdFullBase hU⟩ :
            KPlusTRVAtMost k) : KPlusTRVAtMostModIsp k) ↔
          fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A =
            ∑ l, liftObjectClass (U.2 l)) ∧
      (∀ (k l : ℕ) (hl : l ≤ k)
          (A : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase) (hA : A.1 ≤ k)
          (U : RVObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase l),
        I.positiveIntegralAtMost k
            ⟨fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A,
              fieldClass_mem_vfDimensionAtMost realPuiseuxOrdFullBase hA⟩ =
          ((⟨objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase ⟨l, U⟩,
              AddSubmonoid.subset_closure ⟨⟨l, U⟩, hl, rfl⟩⟩ : KPlusTRVAtMost k) :
            KPlusTRVAtMostModIsp k) ↔
          fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A =
            liftObjectClass ⟨l, U⟩) ∧
      (∀ {k m : ℕ} (h : k ≤ m) (a : KPlusTVF k),
        I.positiveIntegralAtMost m (vfAtMostTransition h a) =
          rvAtMostModIspTransition h (I.positiveIntegralAtMost k a)) ∧
      (∀ x : KPlusTVFStar, ∃ k : ℕ, x ∈ KPlusTVF k) ∧
      (∀ y : KPlusTRVStarModIsp, ∃ (k : ℕ) (z : KPlusTRVAtMostModIsp k),
        rvAtMostInclusion realPuiseuxOrdFullBase realPuiseuxOrdNeg k z = y) ∧
      (∀ (k : ℕ) (a : KPlusTVF k),
        rvAtMostInclusion realPuiseuxOrdFullBase realPuiseuxOrdNeg k
            (I.positiveIntegralAtMost k a) =
          I.positiveIntegral a.1) ∧
      (∀ φ : KPlusTVFStar →+ KPlusTRVStarModIsp,
        (∀ (k : ℕ) (a : KPlusTVF k),
          φ a.1 = rvAtMostInclusion realPuiseuxOrdFullBase realPuiseuxOrdNeg k
            (I.positiveIntegralAtMost k a)) →
        φ = I.positiveIntegral.toAddMonoidHom) :=
  theorem_4_6_positive_integration L.hQE L.hQEv L.residueModel L.pullback L.wilkie L.tyne
    L.geometry' L.vanDenDries L.euler' L.mms44 L.mms47 L.mms412

/-! ### Theorem 4.7: the generalized Euler characteristic `∫^T` and `χ^T_g`, `χ^T_b` -/

private theorem ringEquiv_kTRES_unique (e₁ e₂ : KTRES ≃+* ℤ) : e₁ = e₂ := by
  apply RingEquiv.ext
  intro x
  have hcomp : e₁.toRingHom.comp e₂.symm.toRingHom = RingHom.id ℤ := RingHom.ext_int _ _
  have hx : e₁ (e₂.symm (e₂ x)) = e₂ x := DFunLike.congr_fun hcomp (e₂ x)
  rwa [e₂.symm_apply_apply] at hx

/-- **Theorem 4.7 (the generalized Euler characteristic `∫^T` and its two specializations
`χ^T_g`, `χ^T_b`)**:

Groupifying the positive integral yields the ring isomorphism
`ringIntegralT I : K TVF_* ≃+* K TRV[*] / (P - 1)` characterized on lifts by
`[𝕃 a] ↦ [a] / (P - 1)`. Composing with the descended retractions `E^T_g` and `E^T_b` gives two
distinct ring homomorphisms `χ^T_g, χ^T_b : K TVF_* →+* K TRES`, which correspond to `∫^R_g` and
`∫^R_b` under `L.eK : K TRES ≃+* ℤ` and are the only ring homomorphisms `K TVF_* →+* K TRES`. -/
theorem theorem_4_7 (L : Section4Literature) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    ∃ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData),
      (∀ a : KPlusTRVStar,
        ringIntegralT I (SemiringGroupification.of KPlusTVFStar (liftClassHom I.liftsRV a)) =
          Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar))
            (SemiringGroupification.of KPlusTRVStar a)) ∧
      (∀ x : KTRVStar,
        T.ETgQuot (Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) x) =
          T.ETg x) ∧
      (∀ x : KTRVStar,
        T.ETbQuot (Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) x) =
          T.ETb x) ∧
      chiTg I T = T.ETgQuot.comp (ringIntegralT I).toRingHom ∧
      chiTb I T = T.ETbQuot.comp (ringIntegralT I).toRingHom ∧
      L.eK.toRingHom.comp (chiTg I T) = I.integralRg ∧
      L.eK.toRingHom.comp (chiTb I T) = I.integralRb ∧
      chiTg I T ≠ chiTb I T ∧
      (∀ f : KTVFStar →+* KTRES, f = chiTg I T ∨ f = chiTb I T) := by
  obtain ⟨I, T, eK, h1, h2, h3, h4, h5, h6⟩ := theorem_4_7_euler_characteristics L.hQE L.hQEv
    L.residueModel L.pullback L.wilkie L.tyne L.geometry' L.vanDenDries L.euler'
    L.mms44 L.mms47 L.mms412
  have heK : eK = L.eK := ringEquiv_kTRES_unique eK L.eK
  subst heK
  exact ⟨I, T, ringIntegralT_lift I, T.ETgQuot_mk, T.ETbQuot_mk, h1, h2, h3, h4, h5, h6⟩

/-! ### Example 4.8: values of `χ^T_g` and `χ^T_b` on `𝓜`, `𝓜^+`, and `(0, a] \ 𝓜^+` -/

/-- **Example 4.8 (computation on `𝓜`, `𝓜^+`, and `(0, a] \ 𝓜^+`)**:

1. `∫^T [𝓜] = [1] / (P - 1)` in `K TRV[*] / (P - 1)`.
2. `[1] + [𝔸] = 0` in `K TRES[1]`.
3. Under the degree-zero localization identifications `(K TRES[*][[𝔸]⁻¹])₀ ≃+* K TRES` and
   `(K TRES[*][[1]⁻¹])₀ ≃+* K TRES`, `χ^T_g([𝓜]) = [1][𝔸]⁻¹ = -1` and
   `χ^T_b([𝓜]) = [1][1]⁻¹ = 1` (both in `K TRES` and in `ℤ` under `L.eK`).
4. For the positive maximal ideal `𝓜^+`, `χ^T_g([𝓜^+]) = -1` and `χ^T_b([𝓜^+]) = 0`.
5. For every positive real number `a`, `χ^T_g([(0, a] \ 𝓜^+]) = 1` and
   `χ^T_b([(0, a] \ 𝓜^+]) = 0`. -/
theorem example_4_8 (L : Section4Literature) :
    ∃ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
      (eLocA : kTRESStarLocAffineDegZero ≃+* KTRES)
      (eLoc1 : kTRESStarLocPointDegZero ≃+* KTRES),
      ringIntegralT I (kTVFClass maximalIdealTVF) =
        Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass ∧
      kTRESStarPointClass + kTRESStarAffineClass = 0 ∧
      (kTRESStarPointDivAffine = -1 ∧
        eLocA kTRESStarPointDivAffine = chiTg I T (kTVFClass maximalIdealTVF) ∧
        chiTg I T (kTVFClass maximalIdealTVF) = -1 ∧
        L.eK (chiTg I T (kTVFClass maximalIdealTVF)) = -1) ∧
      (kTRESStarPointDivPoint = 1 ∧
        eLoc1 kTRESStarPointDivPoint = chiTb I T (kTVFClass maximalIdealTVF) ∧
        chiTb I T (kTVFClass maximalIdealTVF) = 1 ∧
        L.eK (chiTb I T (kTVFClass maximalIdealTVF)) = 1) ∧
      (chiTg I T (kTVFClass posMaximalIdealTVF) = -1 ∧
        L.eK (chiTg I T (kTVFClass posMaximalIdealTVF)) = -1 ∧
        chiTb I T (kTVFClass posMaximalIdealTVF) = 0 ∧
        L.eK (chiTb I T (kTVFClass posMaximalIdealTVF)) = 0) ∧
      (∀ (a : ℝ), 0 < a →
        chiTg I T (kTVFClass (halfOpenDiffPosMaximalIdealTVF a)) = 1 ∧
        L.eK (chiTg I T (kTVFClass (halfOpenDiffPosMaximalIdealTVF a))) = 1 ∧
        chiTb I T (kTVFClass (halfOpenDiffPosMaximalIdealTVF a)) = 0 ∧
        L.eK (chiTb I T (kTVFClass (halfOpenDiffPosMaximalIdealTVF a))) = 0) := by
  obtain ⟨I, T, eK, eLocA, eLoc1, h1, h2, h3, h4, h5, h6⟩ := example_4_8_maximal_ideal L.hQE
    L.hQEv L.residueModel L.pullback L.wilkie L.tyne L.geometry' L.vanDenDries L.euler'
    L.mms44 L.mms47 L.mms412
  have heK : eK = L.eK := ringEquiv_kTRES_unique eK L.eK
  subst heK
  exact ⟨I, T, eLocA, eLoc1, h1, h2, h3, h4, h5, h6⟩

/-! ### Remark 4.9: comparison between algebraic trace integrals and `T`-convex integrals -/

/-- **Remark 4.9 (diagram (4.1), extending diagram (3.1) for `M = ℝ⟨⟨t⟩⟩`)**:

1. **Vertical homomorphisms and class formulas**: the subcategory functors on `M₀ = ℝ⟨⟨t⟩⟩` induce
   ring homomorphisms `traceVFToTVF : K VF_{M₀} →+* K TVF_*`,
   `traceRVToTRV : K RV_{M₀}[*] →+* K TRV[*]` (sending `P ↦ P`, hence descending to
   `traceRVQuotToTRVQuot`), `traceRESToTRES : K RES_{M₀}[*] →+* K TRES[*]` (compatible with
   `reducedRESTraceToTRES : !K RES_{M₀} →+* K TRES`), and
   `gammaTraceToTGamma : K Γ_{M₀}[*] →+* K TΓ[*]` (sending `[I] ↦ [I_T]`), each acting by the
   corresponding functor on object classes.
2. **Values on `[G_m]` and `[𝔸]`**: in `K TRES` (and in `ℤ` via `L.eK`), `reducedRESTraceToTRES`
   sends `[G_m]` to `-2` and `[𝔸]` to `-1`, so it extends to `reducedRESTraceAffineLocToTRES` on
   `!K RES_{M₀}[[𝔸]⁻¹]` sending `[𝔸]⁻¹` to `-1`.
3. **Compatibility with `Ψ_M` and double-cover value-group identities**:
   `RealPuiseuxIntegrationAndEulerData` and `RealPuiseuxTGammaAndPsiData` are nonempty (from `L`),
   and for every such pair `(I, T)`:
   * `traceRVToTRV` carries `Ψ_{M₀}(x ⊗ y)` to `Ψ^T(traceRESToTRES x ⊗ gammaTraceToTGamma y)`;
   * on every degree-`l` value-group object `J ∈ Γ_{M₀}[l]` (and every class in degree `l`),
     `χ_b(J_T) = 2^l χ_b(J)` and `χ_g(J_T) = 2^l χ_g(J)`.
4. **Diagram (4.1) and its pasting with diagram (3.1)**: for every `(I, T)`, the left square
   (`∫^T ∘ traceVFToTVF = traceRVQuotToTRVQuot ∘ ∫_{M₀}`), both unconditional right squares
   (for `E^T_b` and `E^T_g`), the outer composites (`χ^T_b` and `χ^T_g`), and their pasting below
   diagram (3.1) from `K VF_*` over `ℝ((t))` all commute. -/
theorem remark_4_9 (L : Section4Literature) :
    ((∀ X : TraceVFObj M₀,
        letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
          Preorder.topology RealPuiseux
        traceVFToTVF (Algebra.GrothendieckAddGroup.of (traceVFSemiringClass X)) =
          SemiringGroupification.of KPlusTVFStar
            (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              (traceVFObjToTVF X).obj)) ∧
      (∀ {k : ℕ} (U : TraceRVObj M₀ k),
        traceRVToTRV (Algebra.GrothendieckAddGroup.of (traceRVSemiringClass U)) =
          SemiringGroupification.of KPlusTRVStar
            (objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              ⟨k, (traceRVObjToTRV U).obj⟩)) ∧
      traceRVToTRV (rvPrincipalPM M₀) = tcvfClassP ∧
      (∀ z : TraceRVGrothendieckRing M₀,
        traceRVQuotToTRVQuot (Ideal.Quotient.mk (ispIdealM M₀) z) =
          Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar))
            (traceRVToTRV z)) ∧
      (∀ {k : ℕ} (U : TraceRESObj M₀ k),
        traceRESToTRES (Algebra.GrothendieckAddGroup.of (traceRESSemiringClass U)) =
          SemiringGroupification.of KPlusTRESStar
            (residueClass (traceRESObjToTRES U).obj (traceRESObjToTRES U).isResidue)) ∧
      reducedRESTraceToTRES.comp (resTraceToReducedRESTrace M₀) =
        forgetDegreeRingHom.comp traceRESToTRES ∧
      (∀ {l : ℕ} (J : TraceGammaObj M₀ l),
        gammaTraceToTGamma (Algebra.GrothendieckAddGroup.of (traceGammaSemiringClass J)) =
          SemiringGroupification.of KPlusTGammaStar
            (tGammaClass (traceGammaObjToTGamma J)))) ∧
    (reducedRESTraceToTRES (reducedRESTraceTorusClass M₀) = (-2 : KTRES) ∧
      L.eK (reducedRESTraceToTRES (reducedRESTraceTorusClass M₀)) = -2 ∧
      reducedRESTraceToTRES (reducedRESTraceAffineClass M₀) = (-1 : KTRES) ∧
      L.eK (reducedRESTraceToTRES (reducedRESTraceAffineClass M₀)) = -1 ∧
      reducedRESTraceAffineLocToTRES (reducedRESTraceAffineInv M₀) = (-1 : KTRES)) ∧
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData),
      (∀ (x : TraceRESGrothendieckRing M₀) (y : TraceGammaGrothendieckRing M₀),
        traceRVToTRV (psiMTensorGroup M₀ (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M₀] y)) =
          T.psiT (traceRESToTRES x ⊗ₜ[KTGammaFinStar] gammaTraceToTGamma y)) ∧
      (∀ {l : ℕ} (J : TraceGammaObj M₀ l),
        T.tGammaChiB (SemiringGroupification.of KPlusTGammaStar
            (tGammaClass (traceGammaObjToTGamma J))) =
          2 ^ l * chiBM M₀ hdiv₀
            (Algebra.GrothendieckAddGroup.of (traceGammaSemiringClass J)) ∧
        T.tGammaChiG (SemiringGroupification.of KPlusTGammaStar
            (tGammaClass (traceGammaObjToTGamma J))) =
          2 ^ l * chiGM M₀ hdiv₀
            (Algebra.GrothendieckAddGroup.of (traceGammaSemiringClass J))) ∧
      (∀ {l : ℕ} {y : TraceGammaGrothendieckRing M₀},
        y ∈ traceGammaDegreeSubgroup M₀ l →
          T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y ∧
          T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y) ∧
      ((ringIntegralT I).toRingHom.comp traceVFToTVF =
          traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom ∧
        T.ETbQuot.comp traceRVQuotToTRVQuot =
          reducedRESTraceToTRES.comp (retractionBM M₀ hdiv₀) ∧
        (chiTb I T).comp traceVFToTVF =
          reducedRESTraceToTRES.comp
            ((retractionBM M₀ hdiv₀).comp (traceVFIntegral M₀).toRingHom)) ∧
      (T.ETgQuot.comp traceRVQuotToTRVQuot =
          reducedRESTraceAffineLocToTRES.comp (retractionGM M₀ hdiv₀) ∧
        (chiTg I T).comp traceVFToTVF =
          reducedRESTraceAffineLocToTRES.comp
            ((retractionGM M₀ hdiv₀).comp (traceVFIntegral M₀).toRingHom)) ∧
      ((ringIntegralT I).toRingHom.comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
          (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)).comp
            (theorem_2_4_vfIntegral remark49Ground).toRingHom ∧
        T.ETbQuot.comp (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)) =
          (reducedRESTraceToTRES.comp (reducedRESTraceQuotient M₀)).comp
            (retractionBOnQuotient remark49Ground) ∧
        (chiTb I T).comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
          (reducedRESTraceToTRES.comp (reducedRESTraceQuotient M₀)).comp
            ((retractionBOnQuotient remark49Ground).comp
              (theorem_2_4_vfIntegral remark49Ground).toRingHom)) ∧
      (T.ETgQuot.comp (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)) =
          (reducedRESTraceAffineLocToTRES.comp (reducedRESAffineLocTraceHom M₀)).comp
            (retractionGOnQuotient remark49Ground) ∧
        (chiTg I T).comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
          (reducedRESTraceAffineLocToTRES.comp (reducedRESAffineLocTraceHom M₀)).comp
            ((retractionGOnQuotient remark49Ground).comp
              (theorem_2_4_vfIntegral remark49Ground).toRingHom)) :=
  ⟨⟨traceVFToTVF_class,
    traceRVToTRV_class,
    traceRVToTRV_rvPrincipalPM,
    traceRVQuotToTRVQuot_mk,
    traceRESToTRES_class,
    reducedRESTraceToTRES_comp_resTraceToReducedRESTrace,
    gammaTraceToTGamma_class⟩,
   ⟨reducedRESTraceToTRES_torus,
    reducedRESTraceToTRES_torus_int L.eK,
    reducedRESTraceToTRES_affine,
    reducedRESTraceToTRES_affine_int L.eK,
    reducedRESTraceAffineLocToTRES_inv⟩,
   L.nonempty_integrationAndEulerData,
   L.nonempty_tGammaAndPsiData,
   fun I T =>
     ⟨traceRVToTRV_psiMTensorGroup T,
      remark_4_9_values T,
      tGammaChi_signedPullback_of_mem_degree T,
      remark_4_9_diagram_bounded' I T,
      (remark_4_9_diagram_geometric' I T).2,
      remark_4_9_extends_diagram_3_1_bounded' I T,
      (remark_4_9_extends_diagram_3_1_geometric' I T).2⟩⟩

end MotivicMilnor.Section4.Paper
