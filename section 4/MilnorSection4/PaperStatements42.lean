import MilnorSection4.Literature
import MilnorSection4.SemialgebraicEuler
import MilnorSection4.DefT
import MilnorSection4.Trivialization
import MilnorSection4.TopologicalMilnor
import MilnorSection4.MilnorFiberT
import MilnorSection4.Remark417
import MilnorSection4.Example419Puiseux
import MilnorSection4.Example419
import MilnorSection4.RealVarietyEuler
import MilnorSection4.ThetaCompatibility
import MilnorSection4.TopologicalZeta
import MilnorSection4.ComplexPairs
import MilnorSection4.ComplexResidue
import MilnorSection4.Lemma422
import MilnorSection4.ComplexMilnorFiber
import MilnorSection4.HLComparison
import MilnorSection4.SingularEuler
import MilnorSection4.InfinitesimalFiber

/-!
# Paper statements for Section 4.2 (Link with the topological Milnor fiber)

This module collects the paper statements of Subsection 4.2 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin) in paper order, proved by direct reference to the supporting modules
of `MilnorSection4`. All published literature inputs enter through `L : Section4Literature`
(`MilnorSection4/Literature.lean`), except the comparison of Euler characteristics for complex varieties
in Remark 4.10, which is a hypothesis of that statement only.

## Conventions and scope

* **Borel–Moore homology**: the expository opening of Subsection 4.2.1, which recalls Borel–Moore
  homology of locally compact semialgebraic sets, is not formalized, as nothing later in Section 4
  uses it; throughout, `χ` is the o-minimal Euler characteristic `ominimalEuler` constructed in
  `MilnorSection4/SemialgebraicEuler.lean`. The Euler characteristic of singular cohomology in
  Remark 4.10 is `SingularEuler.singularEuler` (`MilnorSection4/SingularEuler.lean`).
* **Local order topology**: the order topology on `RealPuiseux` is installed locally via
  `letI := Preorder.topology RealPuiseux` rather than as a global instance, and
  `MotivicMilnor.Section3.RealPuiseuxClosed` is not opened here.
* **Polynomial germ charts and Euclidean norm**: smooth real germs are presented by polynomial
  charts `GermChart` (`MilnorSection3/Milnor/Germ.lean`), and smooth complex germs by
  `ComplexGermChart` (`MilnorSection4/ComplexMilnorFiber.lean`), centered at the origin `z = 0`.
  Conditions `‖x - z‖ ≤ r`, `‖x - z‖ < r`, and `‖x - z‖ = r` are written without square roots using
  the squared Euclidean norm `sqNorm x ≤ r ^ 2`, `sqNorm x < r ^ 2`, and `sqNorm x = r ^ 2`. The
  fixed positive infinitesimal `t ∈ 𝓜^+` is `puiseuxUniformizer = puiseuxRoot 1`.
* **Additive versus multiplicative valuations**: in the `ComplexPairs` comparison between `ℂ⟨⟨t⟩⟩`
  and `ℝ⟨⟨t⟩⟩²`, the additive Puiseux valuation `v` is `HahnSeries.orderTop` taking values in
  `WithTop ℚ` (with `∞ = ⊤` for `0`), while the multiplicative Krull valuations `puiseuxValuation ℂ`
  and `realPuiseuxValuation` reverse the order. In `RV`, `∞` is `none` in `PuiseuxOriginal.RV` and
  `0` in `RealPuiseuxRV0 = WithZero RealPuiseuxRV`.
* **Integration data**: statements involving `∫^T`, `χ^T_g`, and `χ^T_b` record both the
  nonemptiness of `RealPuiseuxIntegrationAndEulerData` and `RealPuiseuxTGammaAndPsiData` (from
  `Section4Literature`) and the assertion for all such data.

## Definitions recorded by reference

* **Opening of Section 4.2 (`Def_T`, `i`, and o-minimal Euler characteristic `χ`)**:
  `semialgebraicProd`, `semialgebraicGraph`, `defUnitObject`, `defEmptyObject`, `defProdObject`,
  `openBox`, `openBoxObject`, `SemialgebraicBij`, `SemialgebraicEquiv`, `DefCat`, `KDefPlus`,
  `KDef`, `SemialgebraicCellDecomposition`, `IsSemialgebraicEuler`, `SemialgebraicEulerExistence`,
  `ominimalEuler`, `setBaseChange`, `objectBaseChange`, `KDef.baseChange`,
  `realToRealPuiseuxBaseChange` (`MilnorSection4/SemialgebraicEuler.lean`);
  `semialgebraicVFCarrier`, `semialgebraicFieldObject`, `semialgebraicVFObject`,
  `semialgebraicTVFStar`, `semialgebraicBijToMixedDefBij`, `DefT`, `defTFunctor`,
  `defTInclusionPlus`, `defTInclusion` (`MilnorSection4/DefT.lean`);
  `Section4Literature.ominimalEuler` (`MilnorSection4/Literature.lean`).
* **Notation 4.11, Proposition 4.12, and Lemmas 4.13–4.14**: `SemialgebraicTrivialization`,
  `familyFiber`, `openPartitionInterval`, `familyProd`, `familyRestrict`,
  `fiberBijOfTrivialization`, `ominimalEuler_family_real_eq_realPuiseux`
  (`MilnorSection4/Trivialization.lean`); `sqNorm`, `sqNormPoly`, `puiseuxUniformizer`,
  `posMaximalIdeal`, `posValuationUnits`, `closedRealMilnorFiber`, `openRealMilnorFiber`,
  `closedRealMilnorFiberClass`, `openRealMilnorFiberClass`, `closedPuiseuxMilnorFiber`,
  `openPuiseuxMilnorFiber`, `boundaryPuiseuxMilnorFiber`, `closedPuiseuxMilnorFiberClass`,
  `openPuiseuxMilnorFiberClass`, `boundaryPuiseuxMilnorFiberClass`, `infinitesimalMilnorFiber`,
  `infinitesimalMilnorFiberVF`, `infinitesimalMilnorFiberClass`, `IocDiffPosMaximalIdeal`,
  `IooDiffPosMaximalIdeal`, `IocDiffPosMaximalIdealVF`, `IooDiffPosMaximalIdealVF`
  (`MilnorSection4/TopologicalMilnor.lean`).
* **Theorem 4.15, Lemma 4.16, Remark 4.17, and Corollary 4.18**: `realNonarchimedeanMilnorFiber`,
  `realNonarchimedeanMilnorFiberVF`, `realNonarchimedeanMilnorFiberClass`,
  `MilnorFiberT.chartMilnorBijection` (`MilnorSection4/MilnorFiberT.lean`); `Remark417`
  (`MilnorSection4/Remark417.lean`).
* **Example 4.19 (`f(x, y) = x^p y^q`)**: `example419Poly`, `example419GermChart`,
  `example419GermChart_etale`, `example419RealMilnorObj`, `example419TargetSet`,
  `example419TargetVFObj`, `example419TargetTraceObj`, `example419Bijection`, `example419VFIso`,
  `example419TraceHom`, `example419TraceResObj`, `example419TraceGammaObj`, `example419TorusSet`,
  `example419TorusClass`, `example419RootsSet`, `example419RootsClass`
  (`MilnorSection4/Example419Puiseux.lean`); `example419TSet`, `example419TVFObj`,
  `example419TTargetSet`, `example419TTargetVFObj`, `example419MonomialEquiv`,
  `example419TRESCarrier`, `example419TRESObj`, `example419TRESClass`, `example419TGammaSet`,
  `example419TGammaClass` (`MilnorSection4/Example419.lean`).
* **Real variety Euler characteristic and Proposition 4.20 (`Z^{top}(T)`)**:
  `piecewiseBiregularToSemialgebraic`, `constructibleToKDef`, `kRVarEuler`, `positiveHalfline`,
  `kRVarEulerLoc` (`MilnorSection4/RealVarietyEuler.lean`); `krVarAffineLocEquiv`
  (`MilnorSection4/ThetaCompatibility.lean`); `unitArcs`, `positiveArcs`, `positiveArcScalingBij`,
  `zetaTop` (`MilnorSection4/TopologicalZeta.lean`).
* **Opening of Section 4.2.2, Example 4.21, and `D_VF`**: `GaussianPair`, `complexPuiseuxRe`,
  `complexPuiseuxIm`, `pairToComplexPuiseux`, `complexPuiseuxEquivPair`,
  `complexPuiseuxRingEquivGaussian`, `complexPuiseuxRingEquivGaussianOfSqNegOne`,
  `complexLaurentRe`, `complexLaurentIm`, `complexLaurentEquivPair`,
  `complexLaurentRingEquivGaussian`, `rvComplexToRealPair`, `rvCalcComplexToRealPair`,
  `vfTupleEquiv`, `mvPolyRe`, `mvPolyIm`, `evalComplexPoly`, `evalRealPoly`, `interpMixedSet`,
  `complexBijection_to_realDefBij`, `complexVFGradedFunctor`, `complexVFFunctor`,
  `complexVFGradedKPlusHom`, `D_VF_positive`, `D_VF`, `closedComplexVFGradedFunctor`,
  `closedComplexVFFunctor`, `closedComplexVFGradedKPlusHom`, `closedD_VF_positive`, `closedD_VF`
  (`MilnorSection4/ComplexPairs.lean`).
* **Complex residue homomorphism `D_RES`, Lemma 4.22, and `χ_ℂ`**: `ComplexResidue.interpRVSet`,
  `ComplexResidue.tresSingle`, `ComplexResidue.positiveClass`, `ComplexResidue.classOf`,
  `complexRESObject` (`MilnorSection4/ComplexResidueObjects.lean`); `D_RES`
  (`MilnorSection4/ComplexResidueMap.lean`); `ComplexResidue.realResidueTorus`
  (`MilnorSection4/ComplexResidueEuler.lean`); `D_RES_affineLoc`
  (`MilnorSection4/ComplexResidue.lean`); `chiComplex`, `Lemma422.chiComplexGeometric`
  (`MilnorSection4/Lemma422.lean`).
* **Theorem 4.23 and Hrushovski–Loeser comparison**: `ComplexGermChart`,
  `ComplexGermChart.EtaleAtOrigin`, `complexTupleEquiv`, `complexPuiseuxUniformizer`,
  `closedComplexRealMilnorFiber`, `openComplexRealMilnorFiber`, `boundaryComplexRealMilnorFiber`,
  `closedComplexRealMilnorFiberClass`, `openComplexRealMilnorFiberClass`,
  `boundaryComplexRealMilnorFiberClass`, `ComplexMilnorBoundaryEuler`,
  `closedComplexPuiseuxMilnorFiber`, `openComplexPuiseuxMilnorFiber`,
  `boundaryComplexPuiseuxMilnorFiber`, `closedComplexPuiseuxMilnorFiberClass`,
  `openComplexPuiseuxMilnorFiberClass`, `boundaryComplexPuiseuxMilnorFiberClass`,
  `complexInfinitesimalMilnorFiber`, `complexInfinitesimalMilnorFiberClass`,
  `complexNonarchimedeanMilnorFiberVFObj`, `complexPointFiberVFObj`,
  `complexUniformizerDiscVFObj`, `complexNonarchimedeanMilnorFiberClass`,
  `complexPointFiberClass`, `complexUniformizerDiscClass`
  (`MilnorSection4/ComplexMilnorFiber.lean`); `thetaComplex`, `complexRealCarrier`,
  `complexPointEuler`, `complexAffineRelation`, `complexPointEulerQuot`, `realResiduePoint`,
  `realResidueCarrier`, `realResidueInclusion` (`MilnorSection4/HLComparison.lean`).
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

/-! ### Opening of Section 4.2: `Def_T`, `defTInclusion`, `ominimalEuler`, and `χ` -/

/-- **Opening of Section 4.2 (`Def_T`, `i : K Def_T → K TVF_*`, and o-minimal Euler
characteristic)**:

1. Under `L : Section4Literature`, the inclusion functor `defTFunctor : DefT ⥤ TVFStar` of
   semialgebraic sets and bijections over `RealPuiseux` into `TVF_*` is faithful, and the induced
   ring homomorphism `defTInclusion : KDef RealPuiseux →+* KTVFStar` sends the class of each
   semialgebraic object `X` to `kTVFClass (semialgebraicVFObject X)`.
2. For every real closed field `R`, `L.ominimalEuler R : KDef R ≃+* ℤ` is a ring isomorphism that
   agrees with every Euler characteristic function on semialgebraic sets, sends the unit point to
   `1` and the `d`-dimensional open unit box to `(-1)^d`, and is the unique ring homomorphism
   `KDef R →+* ℤ`. In particular `KDef RealPuiseux ≃+* KTRES` canonically compatibly with `L.eK`.
3. `RealPuiseuxIntegrationAndEulerData` and `RealPuiseuxTGammaAndPsiData` are nonempty, and for
   all such data `(I, T)`, both `L.eK ∘ χ^T_g ∘ defTInclusion` and `L.eK ∘ χ^T_b ∘ defTInclusion`
   equal `L.ominimalEuler RealPuiseux` (hence `χ^T_g ∘ defTInclusion = χ^T_b ∘ defTInclusion`). -/
theorem section_4_2_opening (L : Section4Literature) :
    (letI := L.section3.tarskiSeidenberg RealPuiseux;
      defTFunctor.Faithful) ∧
    (∀ X : Semialgebraic.Object RealPuiseux,
      defTInclusion (KDef.cls X) = kTVFClass (semialgebraicVFObject X)) ∧
    (∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
      (∀ {χ : (n : ℕ) → Set (Fin n → R) → ℤ}, IsSemialgebraicEuler R χ →
        ∀ X : Semialgebraic.Object R, L.ominimalEuler R (KDef.cls X) = χ X.arity X.domain) ∧
      L.ominimalEuler R (KDef.cls (defUnitObject R)) = 1 ∧
      (∀ d : ℕ, L.ominimalEuler R (KDef.cls (openBoxObject R d)) = (-1 : ℤ) ^ d) ∧
      (∀ f : KDef R →+* ℤ, f = (L.ominimalEuler R).toRingHom)) ∧
    (∃ e : KDef RealPuiseux ≃+* KTRES,
      L.eK.toRingHom.comp e.toRingHom = (L.ominimalEuler RealPuiseux).toRingHom) ∧
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData),
      L.eK.toRingHom.comp ((chiTg I T).comp defTInclusion) =
        (L.ominimalEuler RealPuiseux).toRingHom ∧
      L.eK.toRingHom.comp ((chiTb I T).comp defTInclusion) =
        (L.ominimalEuler RealPuiseux).toRingHom ∧
      (chiTg I T).comp defTInclusion = (chiTb I T).comp defTInclusion := by
  let _ := L.section3.tarskiSeidenberg RealPuiseux
  refine ⟨defTFunctor_faithful, defTInclusion_cls, fun R _ _ _ _ => ?_, ?_,
    L.nonempty_integrationAndEulerData, L.nonempty_tGammaAndPsiData, fun I T => ?_⟩
  · exact ⟨fun hχ X => ominimalEuler_class L.cellDecomposition L.eulerExistence R hχ X,
      ominimalEuler_unit L.cellDecomposition L.eulerExistence R,
      fun d => ominimalEuler_openBox L.cellDecomposition L.eulerExistence R d,
      fun f => ominimalEuler_unique L.cellDecomposition L.eulerExistence R f⟩
  · refine ⟨(L.ominimalEuler RealPuiseux).trans L.eK.symm, ?_⟩
    apply RingHom.ext
    intro x
    change L.eK (L.eK.symm (L.ominimalEuler RealPuiseux x)) = L.ominimalEuler RealPuiseux x
    exact L.eK.apply_symm_apply _
  · have hopen :=
      MotivicMilnor.Section4.section_4_2_opening L.cellDecomposition L.eulerExistence I T L.eK
    exact ⟨hopen.1, hopen.2,
      chiTg_comp_defTInclusion_eq_chiTb_comp_defTInclusion
        L.cellDecomposition L.eulerExistence I T L.eK⟩

/-! ### Remark 4.10: the singular Euler characteristic on semialgebraic sets -/

/-- **Remark 4.10 (Euler characteristic of singular cohomology)**:

1. The Euler characteristic of singular cohomology is not additive on semialgebraic sets: there are
   disjoint semialgebraic subsets `A`, `B` of the line such that `A`, `B`, and `A ∪ B` have finite Betti
   numbers and `singularEuler (A ∪ B) ≠ singularEuler A + singularEuler B`. For example, the values for
   the origin, its complement, and the whole line are `1`, `2`, and `1`.
2. On complex varieties it coincides with the o-minimal Euler characteristic, which is the Euler
   characteristic `χ^BM` of Borel–Moore homology, and is therefore additive on disjoint unions.

Lean form: Betti numbers are those of singular homology modulo two. Part 2 is stated for locally closed
algebraic subsets of `ℂ^n` in real coordinates, whose union is also assumed to be locally closed; its
first claim is the classical comparison
`SingularEuler.ComplexVarietyEulerComparison`, taken as a hypothesis, and additivity is deduced from
it. -/
theorem remark_4_10 (L : Section4Literature) :
    ((∃ (A B : Set (Fin 1 → ℝ)), Semialgebraic.IsSemialgebraic A ∧
        Semialgebraic.IsSemialgebraic B ∧ Disjoint A B ∧ SingularEuler.HasFiniteBetti A ∧
        SingularEuler.HasFiniteBetti B ∧ SingularEuler.HasFiniteBetti (A ∪ B) ∧
        SingularEuler.singularEuler (A ∪ B) ≠
          SingularEuler.singularEuler A + SingularEuler.singularEuler B) ∧
      SingularEuler.singularEuler ({0} : Set (Fin 1 → ℝ)) = 1 ∧
      SingularEuler.singularEuler {x : Fin 1 → ℝ | x ≠ 0} = 2 ∧
      SingularEuler.singularEuler (Set.univ : Set (Fin 1 → ℝ)) = 1) ∧
    (SingularEuler.ComplexVarietyEulerComparison L →
      ∀ {n : ℕ} {V V₁ V₂ : Set (Fin n → ℂ)},
        SingularEuler.IsLocallyClosedComplexAlgebraic V →
        SingularEuler.IsLocallyClosedComplexAlgebraic V₁ →
        SingularEuler.IsLocallyClosedComplexAlgebraic V₂ →
        V = V₁ ∪ V₂ → V₁ ∩ V₂ = ∅ →
          SingularEuler.singularEuler (SingularEuler.realification V) =
            SingularEuler.singularEuler (SingularEuler.realification V₁) +
              SingularEuler.singularEuler (SingularEuler.realification V₂)) :=
  ⟨⟨SingularEuler.singularEuler_not_additive,
    SingularEuler.finiteBetti_and_singularEuler_zero.2,
    SingularEuler.finiteBetti_and_singularEuler_punctured_line.2,
    SingularEuler.finiteBetti_and_singularEuler_univ.2⟩,
   fun hcmp _ _ _ _ hV hV₁ hV₂ hu hd =>
     SingularEuler.singularEuler_realification_additive hcmp hV hV₁ hV₂ hu hd⟩

/-! ### Notation 4.11: real, Puiseux, boundary, and infinitesimal Milnor fibres -/

/-- **Notation 4.11**:

1. The fixed element `t = puiseuxUniformizer` lies in `𝓜^+`.
2. For every polynomial germ chart `C`, the closed and open real Milnor fibres `F̄_{a, r}` and
   `F_{a, r}` are semialgebraic over `ℝ`, and for every `r ∈ RealPuiseux`, `𝓕̄_r`, `𝓕_r`, and
   `∂𝓕̄_r` are semialgebraic over `RealPuiseux`.
3. The boundary satisfies `∂𝓕̄_r = 𝓕̄_r \ 𝓕_r`, is disjoint from `𝓕_r` with union `𝓕̄_r`, and
   `[𝓕̄_r] = [𝓕_r] + [∂𝓕̄_r]` in `KDef RealPuiseux`.
4. The infinitesimal Milnor fibre `𝓕` equals `{x ∈ X(O) | ‖x‖² ∈ 𝓜 ∧ f(x) = t}` as well as each of
   the four intersections `⋂_{r ∈ 𝓤^+} 𝓕̄_r`, `⋂_{r ∈ 𝓤^+} 𝓕_r`, `⋂_{r ∈ ℝ^+} 𝓕̄_r`, and
   `⋂_{r ∈ ℝ^+} 𝓕_r`, and is definable in `realPuiseuxTCVFStructure` over
   `realPuiseuxOrdFullBase`.
5. In general `𝓕` is not definable in the language of `T`: for the first coordinate function on the
   plane (`coordinateChart`), `𝓕` is `{t} × 𝓜`, which is not semialgebraic and, by quantifier elimination
   for real closed fields, not definable with parameters in the language of ordered rings, in the
   language of ordered fields, or in its universal expansion used in this section.

Everything except the definability statements in 5 is unconditional. -/
theorem notation_4_11 :
    (0 < puiseuxUniformizer ∧ puiseuxUniformizer ∈ realPuiseuxValuationRing.nonunits) ∧
    (∀ C : GermChart,
      (∀ a r : ℝ,
        Semialgebraic.IsSemialgebraic (closedRealMilnorFiber C a r) ∧
        Semialgebraic.IsSemialgebraic (openRealMilnorFiber C a r)) ∧
      (∀ r : RealPuiseux,
        Semialgebraic.IsSemialgebraic (closedPuiseuxMilnorFiber C r) ∧
        Semialgebraic.IsSemialgebraic (openPuiseuxMilnorFiber C r) ∧
        Semialgebraic.IsSemialgebraic (boundaryPuiseuxMilnorFiber C r) ∧
        boundaryPuiseuxMilnorFiber C r =
          closedPuiseuxMilnorFiber C r \ openPuiseuxMilnorFiber C r ∧
        Disjoint (openPuiseuxMilnorFiber C r) (boundaryPuiseuxMilnorFiber C r) ∧
        openPuiseuxMilnorFiber C r ∪ boundaryPuiseuxMilnorFiber C r =
          closedPuiseuxMilnorFiber C r ∧
        closedPuiseuxMilnorFiberClass C r =
          openPuiseuxMilnorFiberClass C r + boundaryPuiseuxMilnorFiberClass C r) ∧
      ((∀ x : Fin C.ambient → RealPuiseux,
          x ∈ infinitesimalMilnorFiber C ↔
            (∀ j : Fin C.equations,
              MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
            sqNorm x ∈ realPuiseuxValuationRing.nonunits ∧
            MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f) = puiseuxUniformizer) ∧
        infinitesimalMilnorFiber C =
          ⋂ r ∈ posValuationUnits, closedPuiseuxMilnorFiber C r ∧
        infinitesimalMilnorFiber C =
          ⋂ r ∈ posValuationUnits, openPuiseuxMilnorFiber C r ∧
        infinitesimalMilnorFiber C =
          ⋂ (r : ℝ) (_ : 0 < r), closedPuiseuxMilnorFiber C (realToRealPuiseux r) ∧
        infinitesimalMilnorFiber C =
          ⋂ (r : ℝ) (_ : 0 < r), openPuiseuxMilnorFiber C (realToRealPuiseux r) ∧
        SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
          (semialgebraicVFCarrier (infinitesimalMilnorFiber C)))) ∧
    (coordinateChart.EtaleAtOrigin ∧
      infinitesimalMilnorFiber coordinateChart =
        {x : Fin 2 → RealPuiseux | x 0 = puiseuxUniformizer ∧
          x 1 ∈ realPuiseuxValuationRing.nonunits} ∧
      ¬ Semialgebraic.IsSemialgebraic (infinitesimalMilnorFiber coordinateChart) ∧
      (RealClosedQuantifierElimination →
        ¬ (Set.univ : Set RealPuiseux).Definable orderedRingLanguage
          (infinitesimalMilnorFiber coordinateChart) ∧
        (letI := standardStructure RealPuiseux;
          ¬ (Set.univ : Set RealPuiseux).Definable orderedFieldLanguage
            (infinitesimalMilnorFiber coordinateChart)) ∧
        (letI := rcfUnivStandardStructure RealPuiseux;
          ¬ (Set.univ : Set RealPuiseux).Definable rcfUnivLanguage
            (infinitesimalMilnorFiber coordinateChart)))) :=
  ⟨⟨puiseuxUniformizer_pos, puiseuxUniformizer_mem_nonunits⟩,
   fun C =>
     ⟨fun a r => ⟨isSemialgebraic_closedRealMilnorFiber C a r,
        isSemialgebraic_openRealMilnorFiber C a r⟩,
      fun r => ⟨isSemialgebraic_closedPuiseuxMilnorFiber C r,
        isSemialgebraic_openPuiseuxMilnorFiber C r,
        isSemialgebraic_boundaryPuiseuxMilnorFiber C r,
        boundaryPuiseuxMilnorFiber_eq_sdiff C r,
        openPuiseuxMilnorFiber_disjoint_boundary C r,
        openPuiseuxMilnorFiber_union_boundary C r,
        closedPuiseuxMilnorFiberClass_eq_add C r⟩,
      ⟨mem_infinitesimalMilnorFiber_iff_sqNorm C,
        infinitesimalMilnorFiber_eq_iInter_closed_units C,
        infinitesimalMilnorFiber_eq_iInter_open_units C,
        infinitesimalMilnorFiber_eq_iInter_closed_real C,
        infinitesimalMilnorFiber_eq_iInter_open_real C,
        infinitesimalMilnorFiber_definable C⟩⟩,
   ⟨coordinateChart_etaleAtOrigin,
    infinitesimalMilnorFiber_coordinateChart,
    infinitesimalMilnorFiber_coordinateChart_not_isSemialgebraic,
    fun hQE => ⟨infinitesimalMilnorFiber_coordinateChart_not_definable_orderedRing hQE,
      infinitesimalMilnorFiber_coordinateChart_not_definable_orderedField hQE,
      infinitesimalMilnorFiber_coordinateChart_not_definable_rcfUniv hQE⟩⟩⟩

/-! ### Proposition 4.12, Lemma 4.13, and Lemma 4.14 -/

/-- **Proposition 4.12 (Euler characteristics of closed and open topological Milnor fibres from
`𝓕`)**:

For every integration package `(I, T)` (which exists by `L : Section4Literature`) and every
polynomial germ chart `C`, for all sufficiently small `r > 0` and all sufficiently small `a > 0`
depending on `r`, `χ([F̄_{a, r}]) = χ^T_b([𝓕])` and `χ([F_{a, r}]) = χ^T_g([𝓕])` (read in `ℤ`
via `L.eK`). -/
theorem proposition_4_12 (L : Section4Literature) :
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
      (C : GermChart),
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
          L.eK (chiTb I T (infinitesimalMilnorFiberClass C)) =
            L.ominimalEuler ℝ (closedRealMilnorFiberClass C a r) ∧
          L.eK (chiTg I T (infinitesimalMilnorFiberClass C)) =
            L.ominimalEuler ℝ (openRealMilnorFiberClass C a r) :=
  ⟨L.nonempty_integrationAndEulerData,
   L.nonempty_tGammaAndPsiData,
   fun I T C =>
     MotivicMilnor.Section4.proposition_4_12 L.realClosedQE L.cellDecomposition L.eulerExistence
       L.trivialization I T L.eK C⟩

/-- **Lemma 4.13 (excising the collar from `𝓕̄_r` and `𝓕_r` in `K TVF_*`)**:

For every polynomial germ chart `C`, there is a positive real threshold `s` such that for every
positive non-infinitesimal `r < realToRealPuiseux s` (in particular every sufficiently small
`r ∈ 𝓤^+`), in `K TVF_*`,
`[𝓕] = [𝓕̄_r] - [(0, r] \ 𝓜^+] · [∂𝓕̄_r] = [𝓕_r] - [(0, r) \ 𝓜^+] · [∂𝓕̄_r]`. -/
theorem lemma_4_13 (L : Section4Literature) :
    ∀ C : GermChart,
      ∃ s : ℝ, 0 < s ∧
        ∀ r : RealPuiseux, 0 < r → r ∉ realPuiseuxValuationRing.nonunits →
          r < realToRealPuiseux s →
          infinitesimalMilnorFiberClass C =
            defTInclusion (closedPuiseuxMilnorFiberClass C r) -
              kTVFClass (IocDiffPosMaximalIdealVF r) *
                defTInclusion (boundaryPuiseuxMilnorFiberClass C r) ∧
          infinitesimalMilnorFiberClass C =
            defTInclusion (openPuiseuxMilnorFiberClass C r) -
              kTVFClass (IooDiffPosMaximalIdealVF r) *
                defTInclusion (boundaryPuiseuxMilnorFiberClass C r) :=
  fun C => MotivicMilnor.Section4.lemma_4_13 L.trivialization C

/-- **Lemma 4.14 (comparison of o-minimal Euler characteristics between `ℝ` and `ℝ⟨⟨t⟩⟩`)**:

For every polynomial germ chart `C` and real `r > 0`, for all sufficiently small real `a > 0`,
the o-minimal Euler characteristics of `F̄_{a, r}` and `F_{a, r}` over `ℝ` agree with those of
`𝓕̄_r` and `𝓕_r` over `RealPuiseux`. -/
theorem lemma_4_14 (L : Section4Literature) :
    ∀ (C : GermChart) (r : ℝ), 0 < r →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        L.ominimalEuler ℝ (closedRealMilnorFiberClass C a r) =
          L.ominimalEuler RealPuiseux (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r)) ∧
        L.ominimalEuler ℝ (openRealMilnorFiberClass C a r) =
          L.ominimalEuler RealPuiseux (openPuiseuxMilnorFiberClass C (realToRealPuiseux r)) :=
  fun C r hr =>
    MotivicMilnor.Section4.lemma_4_14 L.realClosedQE L.cellDecomposition L.eulerExistence
      L.trivialization C r hr

/-! ### Theorem 4.15, Lemma 4.16, Remark 4.17, and Corollary 4.18 -/

/-- **Theorem 4.15 (recovering the topological Milnor fibre Euler characteristics from `𝒳¹`)**:

1. The real nonarchimedean Milnor fibre `𝒳¹` is described using the squared Euclidean norm by
   `{x ∈ X(O) | ‖x‖² ∈ 𝓜 ∧ rv(f(x)) = rv(t)}`, and for an étale germ chart `C` its `K TVF_*` class
   coincides with the image under `traceVFToTVF` of Section 3's `realMilnorVFObject C hC`.
2. For all integration data `(I, T)` (nonempty by `L : Section4Literature`) and every germ chart
   `C`, `χ^T_b([𝒳¹]) = χ^T_b([𝓕])` and `χ^T_g([𝒳¹]) = -χ^T_g([𝓕])`, and for `0 < a ≪ r ≪ 1`,
   `χ^T_b([𝒳¹]) = χ([F̄_{a, r}])` and `χ^T_g([𝒳¹]) = -χ([F_{a, r}])`. -/
theorem theorem_4_15 (L : Section4Literature) :
    (∀ (C : GermChart) (x : Fin C.ambient → RealPuiseux),
      x ∈ realNonarchimedeanMilnorFiber C ↔
        (∀ j : Fin C.equations,
          MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
        sqNorm x ∈ realPuiseuxValuationRing.nonunits ∧
        rv realPuiseuxValuationRing
          (MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f)) =
          rv realPuiseuxValuationRing puiseuxUniformizer) ∧
    (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
      traceVFToTVF
          (Algebra.GrothendieckAddGroup.of (traceVFSemiringClass (realMilnorVFObject C hC))) =
        realNonarchimedeanMilnorFiberClass C) ∧
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
      (C : GermChart),
      chiTb I T (realNonarchimedeanMilnorFiberClass C) =
        chiTb I T (infinitesimalMilnorFiberClass C) ∧
      chiTg I T (realNonarchimedeanMilnorFiberClass C) =
        -chiTg I T (infinitesimalMilnorFiberClass C) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
          L.eK (chiTb I T (realNonarchimedeanMilnorFiberClass C)) =
            L.ominimalEuler ℝ (closedRealMilnorFiberClass C a r) ∧
          L.eK (chiTg I T (realNonarchimedeanMilnorFiberClass C)) =
            -L.ominimalEuler ℝ (openRealMilnorFiberClass C a r) :=
  ⟨mem_realNonarchimedeanMilnorFiber_iff_sqNorm,
   traceVFToTVF_realMilnorVFObject,
   L.nonempty_integrationAndEulerData,
   L.nonempty_tGammaAndPsiData,
   fun I T C =>
     ⟨chiTb_realNonarchimedeanMilnorFiber I T C,
      chiTg_realNonarchimedeanMilnorFiber I T C,
      MotivicMilnor.Section4.theorem_4_15 L.realClosedQE L.cellDecomposition L.eulerExistence
        L.trivialization I T L.eK C⟩⟩

/-- **Lemma 4.16 (`∫^T [𝒳¹] = [1] · ∫^T [𝓕]` in `K TRV[*] / (P - 1)`)**:

1. For every polynomial germ chart `C`, `[𝒳¹] = [𝓜] · [𝓕]` in `K TVF_*`.
2. `RealPuiseuxIntegrationAndEulerData` is nonempty (from `L`), and for every `I` and `C`,
   `∫^T [𝒳¹] = [1] · ∫^T [𝓕]` in `K TRV[*] / (P - 1)`. -/
theorem lemma_4_16 (L : Section4Literature) :
    (∀ C : GermChart,
      realNonarchimedeanMilnorFiberClass C =
        kTVFClass maximalIdealTVF * infinitesimalMilnorFiberClass C) ∧
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (C : GermChart),
      ringIntegralT I (realNonarchimedeanMilnorFiberClass C) =
        Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass *
          ringIntegralT I (infinitesimalMilnorFiberClass C) :=
  ⟨realNonarchimedeanMilnorFiberClass_eq_mul,
   L.nonempty_integrationAndEulerData,
   fun I C => MotivicMilnor.Section4.lemma_4_16 I C⟩

/-- **Remark 4.17 (composing diagrams (3.1) and (4.1) with Theorem 4.15)**:

For all integration data `(I, T)` (nonempty by `L : Section4Literature`) and every étale germ
chart `C`:
1. **Bounded part**: the real motivic Milnor fibre `𝒮¹` equals `Vol_puR([𝒳¹])`, and its
   semialgebraic Euler characteristic `χ(𝒮¹)` equals `χ^T_b([𝒳¹])`.
2. **Geometric part**: the localized Euler characteristic of the geometric real volume
   `Vol_{puR, g}([𝒳¹])` equals `χ^T_g([𝒳¹])`.
3. **Combined with Theorem 4.15**: for `0 < a ≪ r ≪ 1`, `χ(𝒮¹) = χ([F̄_{a, r}])` and
   `χ(Vol_{puR, g}([𝒳¹])) = -χ([F_{a, r}])`. -/
theorem remark_4_17 (L : Section4Literature) :
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
      (C : GermChart) (hC : C.EtaleAtOrigin),
      (positiveMotivicMilnorClass C hC =
          VolPuR (Algebra.GrothendieckAddGroup.of
            (traceVFSemiringClass (realMilnorVFObject C hC))) ∧
        kRVarEuler L.cellDecomposition L.eulerExistence (positiveMotivicMilnorClass C hC) =
          L.eK (chiTb I T (realNonarchimedeanMilnorFiberClass C))) ∧
      kRVarEulerLoc L.cellDecomposition L.eulerExistence (krVarAffineLocEquiv
          (VolPuRG (Algebra.GrothendieckAddGroup.of
            (traceVFSemiringClass (realMilnorVFObject C hC))))) =
        L.eK (chiTg I T (realNonarchimedeanMilnorFiberClass C)) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
          kRVarEuler L.cellDecomposition L.eulerExistence (positiveMotivicMilnorClass C hC) =
            L.ominimalEuler ℝ (closedRealMilnorFiberClass C a r) ∧
          kRVarEulerLoc L.cellDecomposition L.eulerExistence (krVarAffineLocEquiv
              (VolPuRG (Algebra.GrothendieckAddGroup.of
                (traceVFSemiringClass (realMilnorVFObject C hC))))) =
            -L.ominimalEuler ℝ (openRealMilnorFiberClass C a r) :=
  ⟨L.nonempty_integrationAndEulerData,
   L.nonempty_tGammaAndPsiData,
   fun I T C hC =>
     ⟨remark_4_17_bounded L.cellDecomposition L.eulerExistence I T L.eK C hC,
      remark_4_17_geometric L.cellDecomposition L.eulerExistence I T L.eK C hC,
      MotivicMilnor.Section4.remark_4_17 L.realClosedQE L.cellDecomposition L.eulerExistence
        L.trivialization I T L.eK C hC⟩⟩

/-- **Corollary 4.18 (`χ([F̄_{a, r}]) = (-1)^(d - 1) χ([F_{a, r}])`)**:

1. For every étale polynomial germ chart `C` of dimension `d`, for `0 < a ≪ r ≪ 1`,
   `χ([F̄_{a, r}]) = (-1)^(d - 1) χ([F_{a, r}])`.
2. For all integration data `(I, T)` (nonempty by `L`), the underlying `T`-convex comparison
   `χ^T_g([𝒳¹]) = (-1)^d χ^T_b([𝒳¹])` holds in `ℤ`. -/
theorem corollary_4_18 (L : Section4Literature) :
    (∀ (C : GermChart) (_hC : C.EtaleAtOrigin),
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
          L.ominimalEuler ℝ (closedRealMilnorFiberClass C a r) =
            (-1 : ℤ) ^ (C.dim - 1) * L.ominimalEuler ℝ (openRealMilnorFiberClass C a r)) ∧
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData)
      (C : GermChart) (_hC : C.EtaleAtOrigin),
      L.eK (chiTg I T (realNonarchimedeanMilnorFiberClass C)) =
        (-1 : ℤ) ^ C.dim * L.eK (chiTb I T (realNonarchimedeanMilnorFiberClass C)) := by
  obtain ⟨I₀⟩ := L.nonempty_integrationAndEulerData
  obtain ⟨T₀⟩ := L.nonempty_tGammaAndPsiData
  exact ⟨fun C hC =>
      MotivicMilnor.Section4.corollary_4_18 L.realClosedQE L.cellDecomposition L.eulerExistence
        L.trivialization I₀ T₀ L.eK C hC,
    ⟨I₀⟩, ⟨T₀⟩,
    fun I T C hC => eK_chiTg_realNonarchimedeanMilnorFiber_eq I T L.eK C hC⟩

/-! ### Example 4.19: `f(x, y) = x^p y^q` on `𝔸²` at the origin -/

private theorem realNonarchimedeanMilnorFiber_example419 (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    realNonarchimedeanMilnorFiber (example419GermChart p q hp hq) = example419TSet p q := by
  ext x
  change Fin 2 → RealPuiseux at x
  have hev : MvPolynomial.eval x
      (MvPolynomial.map realToRealPuiseux (example419Poly p q)) = x 0 ^ p * x 1 ^ q := by
    simp only [example419Poly, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X]
  simp only [realNonarchimedeanMilnorFiber, example419TSet, example419GermChart,
    Set.mem_ofPred_eq, IsEmpty.forall_iff, true_and, Fin.forall_fin_two, hev,
    puiseuxUniformizer, and_assoc]

private theorem realNonarchimedeanMilnorFiberClass_example419 (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    realNonarchimedeanMilnorFiberClass (example419GermChart p q hp hq) =
      kTVFClass (example419TVFObj p q) := by
  let _ : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  unfold realNonarchimedeanMilnorFiberClass kTVFClass
  apply congrArg (SemiringGroupification.of KPlusTVFStar)
  apply fieldClass_of_iso
  have hcarrier :
      (realNonarchimedeanMilnorFiberVF (example419GermChart p q hp hq)).2.carrier =
        (example419TVFObj p q).2.carrier := by
    change semialgebraicVFCarrier (realNonarchimedeanMilnorFiber (example419GermChart p q hp hq)) =
      Example419.binaryVFCarrier (example419TSet p q)
    rw [realNonarchimedeanMilnorFiber_example419 p q hp hq]
    rfl
  rw [hcarrier]
  exact MixedDefinablyEquivalent.refl (example419TSet_definable p q)

/-- **Example 4.19 (`f(x, y) = x^p y^q` on `𝔸²` at the origin, `p, q > 0`)**:

Let `m = gcd(p, q)`, `p' = p / m`, `q' = q / m`, and `m' = 2` if `m` is even and `1` if `m` is odd.
1. **Monomial bijection**: for any `c, d ∈ ℤ` satisfying `p' d - q' c = 1`, the map sending
   `(x, y)` to `(x^{p'} y^{q'}, x^c y^d)` and its inverse sending `(u, w)` to
   `(u^d w^{-q'}, u^{-c} w^{p'})` witness a definable bijection from `𝒳¹` onto
   `{(u, w) ∈ (VFˣ)² | rv(u^m) = rv(t) ∧ c/(mp') < v(w) < d/(mq')}`, both in `VF_puR` and in
   `TVF_*`.
2. **Real-Puiseux integral and motivic volumes**: in `K RV_puR[*] / (P - 1)`,
   `∫_puR [𝒳¹] = [{u^m = rv(t)}] ⊗ [(c/(mp'), d/(mq'))]`; in `K RVar` and `K RVar[[𝔸]⁻¹]`,
   `Vol_{puR, b}([𝒳¹]) = -[𝔾_m][{x^m = 1}]` and
   `Vol_{puR, g}([𝒳¹]) = -[𝔾_m][{x^m = 1}][𝔸]^{-2}`.
3. **`T`-convex integral and Euler characteristics**: for all integration data `(I, T)` (nonempty by
   `L`), `∫^T [𝒳¹_T] = Ψ^T([{u^m = rv(t)}] ⊗ [(c/(mp'), d/(mq'))_T]) mod (P - 1)` and
   `χ^T_b([𝒳¹_T]) = χ^T_g([𝒳¹_T]) = 2 m'`.
4. **Topological Milnor fibre Euler characteristics**: through `realNonarchimedeanMilnorFiberClass`
   and Theorem 4.15 applied to `example419GermChart p q hp hq`, for `0 < a ≪ r ≪ 1`, the closed
   topological Milnor fibre of `x^p y^q` has Euler characteristic `2 m'` and the open one has Euler
   characteristic `-2 m'`. -/
theorem example_4_19 (L : Section4Literature) :
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (p q : ℕ) (hp : 0 < p) (hq : 0 < q),
      let m' : ℤ := if Even (Nat.gcd p q) then 2 else 1
      (∃ c d : ℤ,
        ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1) ∧
      (∀ (c d : ℤ)
          (hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1),
        (∀ r : (example419RealMilnorObj p q hp hq).carrier,
          let x : Fin 2 → VF Example419Puiseux.N₀ := r.val.1
          ((example419TraceHom p q hp hq c d hcd).toEquiv r).val =
            (![(x 0) ^ (p / Nat.gcd p q) * (x 1) ^ (q / Nat.gcd p q),
                (x 0) ^ c * (x 1) ^ d], r.val.2)) ∧
        (∀ r : (example419TargetTraceObj p q hp hq c d).carrier,
          let z : Fin 2 → VF Example419Puiseux.N₀ := r.val.1
          ((example419TraceHom p q hp hq c d hcd).toEquiv.symm r).val =
            (![(z 0) ^ d * (z 1) ^ (-((q / Nat.gcd p q : ℕ) : ℤ)),
                (z 0) ^ (-c) * (z 1) ^ (p / Nat.gcd p q)], r.val.2)) ∧
        (∀ a : Example419.binaryVFCarrier (example419TSet p q),
          (example419MonomialEquiv p q hp hq c d hcd a).val .vf =
            ![a.val .vf 0 ^ (p / Nat.gcd p q) * a.val .vf 1 ^ (q / Nat.gcd p q),
              a.val .vf 0 ^ c * a.val .vf 1 ^ d]) ∧
        (∀ b : Example419.binaryVFCarrier (example419TTargetSet p q c d),
          ((example419MonomialEquiv p q hp hq c d hcd).symm b).val .vf =
            ![b.val .vf 0 ^ d * b.val .vf 1 ^ (-((q / Nat.gcd p q : ℕ) : ℤ)),
              b.val .vf 0 ^ (-c) * b.val .vf 1 ^ (p / Nat.gcd p q)]) ∧
        MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (Example419.binaryVFCarrier (example419TSet p q))
          (Example419.binaryVFCarrier (example419TTargetSet p q c d)) ∧
        traceVFIntegral Example419Puiseux.M₀
            (Algebra.GrothendieckAddGroup.of
              (traceVFSemiringClass (example419RealMilnorObj p q hp hq))) =
          Ideal.Quotient.mk (ispIdealM Example419Puiseux.M₀)
            (psiMTensorGroup Example419Puiseux.M₀
              (Algebra.GrothendieckAddGroup.of
                  (traceRESSemiringClass
                    (example419TraceResObj (Nat.gcd p q) (Example419Puiseux.gcd_pos hp)))
                ⊗ₜ[TraceFiniteGammaGrothendieckRing Example419Puiseux.M₀]
                Algebra.GrothendieckAddGroup.of
                  (traceGammaSemiringClass (example419TraceGammaObj p q hp hq c d))))) ∧
      (VolPuR (Algebra.GrothendieckAddGroup.of
            (traceVFSemiringClass (example419RealMilnorObj p q hp hq))) =
          -(example419TorusClass * example419RootsClass (Nat.gcd p q)) ∧
        VolPuRG (Algebra.GrothendieckAddGroup.of
            (traceVFSemiringClass (example419RealMilnorObj p q hp hq))) =
          -(algebraMap KRVar KRVarAffineLoc example419TorusClass *
              algebraMap KRVar KRVarAffineLoc (example419RootsClass (Nat.gcd p q))) *
            krVarAffineInv ^ 2) ∧
      (∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData),
        (∀ (c d : ℤ)
            (_hcd : ((p / Nat.gcd p q : ℕ) : ℤ) * d - ((q / Nat.gcd p q : ℕ) : ℤ) * c = 1),
          ringIntegralT I (kTVFClass (example419TVFObj p q)) =
            Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar))
              (T.psiT (example419TRESClass (Nat.gcd p q) (Example419Puiseux.gcd_pos hp)
                ⊗ₜ[KTGammaFinStar] example419TGammaClass p q c d))) ∧
        L.eK (chiTb I T (kTVFClass (example419TVFObj p q))) = 2 * m' ∧
        L.eK (chiTg I T (kTVFClass (example419TVFObj p q))) = 2 * m') ∧
      (realNonarchimedeanMilnorFiberClass (example419GermChart p q hp hq) =
          kTVFClass (example419TVFObj p q) ∧
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
          ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
            L.ominimalEuler ℝ
                (closedRealMilnorFiberClass (example419GermChart p q hp hq) a r) = 2 * m' ∧
            L.ominimalEuler ℝ
                (openRealMilnorFiberClass (example419GermChart p q hp hq) a r) = -(2 * m')) := by
  obtain ⟨I₀⟩ := L.nonempty_integrationAndEulerData
  obtain ⟨T₀⟩ := L.nonempty_tGammaAndPsiData
  refine ⟨⟨I₀⟩, ⟨T₀⟩, fun p q hp hq => ?_⟩
  dsimp only
  refine ⟨Example419Puiseux.exists_bezout p q hp,
    fun c d hcd =>
      ⟨example419TraceHom_apply p q hp hq c d hcd,
       example419TraceHom_symm_apply p q hp hq c d hcd,
       example419MonomialEquiv_apply p q hp hq c d hcd,
       example419MonomialEquiv_symm_apply p q hp hq c d hcd,
       example419_monomial_definable_bijection p q hp hq c d hcd,
       example419_integral p q hp hq c d hcd⟩,
    ⟨example_4_19_volume_bounded p q hp hq, example_4_19_volume_geometric p q hp hq⟩,
    fun I T =>
      ⟨fun c d hcd => example419_ringIntegralT I T p q hp hq c d hcd,
       MotivicMilnor.Section4.example_4_19 p q hp hq I T L.eK⟩,
    realNonarchimedeanMilnorFiberClass_example419 p q hp hq, ?_⟩
  obtain ⟨r₀, hr₀, h415⟩ :=
    MotivicMilnor.Section4.theorem_4_15 L.realClosedQE L.cellDecomposition L.eulerExistence
      L.trivialization I₀ T₀ L.eK (example419GermChart p q hp hq)
  have hval := MotivicMilnor.Section4.example_4_19 p q hp hq I₀ T₀ L.eK
  have hcls := realNonarchimedeanMilnorFiberClass_example419 p q hp hq
  refine ⟨r₀, hr₀, fun r hr hrl => ?_⟩
  obtain ⟨a₀, ha₀, h⟩ := h415 r hr hrl
  refine ⟨a₀, ha₀, fun a ha hal => ?_⟩
  obtain ⟨hb, hg⟩ := h a ha hal
  rw [hcls] at hb hg
  exact ⟨hb.symm.trans hval.1,
    by
      have hneg := hg.symm.trans hval.2
      exact neg_eq_iff_eq_neg.mp hneg⟩

/-! ### Topological zeta function and Proposition 4.20 -/

/-- **Section 4.2.1 (semialgebraic Euler characteristic on `K RVar[[𝔸]⁻¹]`, compatibility with
equation (4.1), and `Z^{top}(T)`)**:

1. `kRVarEuler : KRVar →+* ℤ` computes the o-minimal Euler characteristic of real points of affine
   varieties and algebraically constructible sets, and sends `[𝔸]` to `-1`.
2. It extends uniquely to `kRVarEulerLoc : RealAffineLocalization →+* ℤ` sending the inverted
   affine-line class `realAffineUnit` to `-1`.
3. It is compatible with the right vertical residue arrow of equation (4.1):
   `kRVarEuler ∘ Θ_puR = L.eK ∘ reducedRESTraceToTRES` and, after inverting `[𝔸]`,
   `kRVarEulerLoc ∘ krVarAffineLocEquiv ∘ Θ_puR = L.eK ∘ reducedRESTraceAffineLocToTRES` (sending
   `[𝔸]⁻¹` to `-1`).
4. Applying `kRVarEulerLoc` termwise to the positive motivic zeta series defines the topological
   zeta series `zetaTop : PowerSeries ℤ`. -/
theorem section_4_2_1_topological_zeta (L : Section4Literature) :
    ((∀ (X : Variety.AffineObject ℝ)
          (P : Variety.RealPointComparison.AffineCoordPresentation X),
        kRVarEuler L.cellDecomposition L.eulerExistence (XiR (Variety.cls X.val)) =
          L.ominimalEuler ℝ (KDef.clsSet P.object.domain
            (Semialgebraic.IsSemialgebraic.of_isAlgConstructible P.object.constructible))) ∧
      (∀ {n : ℕ} (S : Set (Fin n → ℝ)) (hS : RealConstructible.IsAlgConstructible S),
        kRVarEuler L.cellDecomposition L.eulerExistence (realConstructibleClass S hS) =
          L.ominimalEuler ℝ
            (KDef.clsSet S (Semialgebraic.IsSemialgebraic.of_isAlgConstructible hS))) ∧
      kRVarEuler L.cellDecomposition L.eulerExistence realAffineClass = -1) ∧
    ((∀ x : KRVar,
        kRVarEulerLoc L.cellDecomposition L.eulerExistence
            (algebraMap KRVar RealAffineLocalization x) =
          kRVarEuler L.cellDecomposition L.eulerExistence x) ∧
      kRVarEulerLoc L.cellDecomposition L.eulerExistence
          (realAffineUnit : RealAffineLocalization) = -1) ∧
    ((kRVarEuler L.cellDecomposition L.eulerExistence).comp ThetaPuR =
        L.eK.toRingHom.comp reducedRESTraceToTRES ∧
      (kRVarEulerLoc L.cellDecomposition L.eulerExistence).comp
          (krVarAffineLocEquiv.toRingHom.comp ThetaPuRAffineLoc) =
        L.eK.toRingHom.comp reducedRESTraceAffineLocToTRES ∧
      ((kRVarEulerLoc L.cellDecomposition L.eulerExistence).comp
          (krVarAffineLocEquiv.toRingHom.comp ThetaPuRAffineLoc))
          (reducedRESTraceAffineInv M₀) = -1) ∧
    (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
      zetaTop L.cellDecomposition L.eulerExistence C hC =
        PowerSeries.map (kRVarEulerLoc L.cellDecomposition L.eulerExistence)
          (positiveZetaTheta C hC)) :=
  ⟨⟨fun X P => kRVarEuler_cls_affine L.cellDecomposition L.eulerExistence X P,
    fun S hS => kRVarEuler_realConstructibleClass L.cellDecomposition L.eulerExistence S hS,
    kRVarEuler_realAffineClass L.cellDecomposition L.eulerExistence⟩,
   ⟨fun x => kRVarEulerLoc_algebraMap L.cellDecomposition L.eulerExistence x,
    kRVarEulerLoc_realAffineUnit L.cellDecomposition L.eulerExistence⟩,
   ⟨kRVarEuler_comp_ThetaPuR L.cellDecomposition L.eulerExistence L.eK,
    kRVarEulerLoc_comp_ThetaPuRAffineLoc L.cellDecomposition L.eulerExistence L.eK,
    (kRVarEulerLoc_comp_ThetaPuRAffineLoc_on_classes L.cellDecomposition L.eulerExistence L.eK).2⟩,
   fun _ _ => rfl⟩

/-- **Proposition 4.20 (explicit coefficients of `Z^{top}(T)` via scaling of truncated arcs)**:

1. For every polynomial germ chart `C` and `m : ℕ+`, the unit-leading-coefficient and
   positive-leading-coefficient truncated arcs `unitArcs C m` and `positiveArcs C m` are
   semialgebraic, and rescaling jet coordinates gives a semialgebraic bijection
   `positiveArcScalingBij C m : ℝ^+ × 𝒳_m^1 ≃ 𝒳_m^+` multiplying degree-`k` coefficients by `λ^k`.
2. Since `χ(ℝ^+) = -1`, `χ(𝒳_m^+) = -χ(𝒳_m^1)` and `kRVarEuler([𝒳_m^1]) = χ(unitArcs C m)`.
3. For every étale germ chart `C` of dimension `d`,
   `Z^{top}(T) = -∑_{m ≥ 1} (-1)^{m d} χ(𝒳_m^+) T^m ∈ ℤ[[T]]`. -/
theorem proposition_4_20 (L : Section4Literature) :
    L.ominimalEuler ℝ (KDef.clsSet positiveHalfline isSemialgebraic_positiveHalfline) = -1 ∧
    (∀ (C : GermChart) (m : ℕ+),
      Semialgebraic.IsSemialgebraic (unitArcs C m) ∧
      Semialgebraic.IsSemialgebraic (positiveArcs C m) ∧
      (∀ (z : semialgebraicProd positiveHalfline (unitArcs C m)) (u : Fin (jetCoordDim C m)),
        ((positiveArcScalingBij C m).equiv z).val u =
          z.val (Fin.castAdd (jetCoordDim C m) 0) ^ (((jetCoordEquiv C m).symm u).2 : ℕ) *
            z.val (Fin.natAdd 1 u)) ∧
      kRVarEuler L.cellDecomposition L.eulerExistence
          (XiR (Variety.cls (positiveJetVarietyReal C m))) =
        L.ominimalEuler ℝ (KDef.clsSet (unitArcs C m) (isSemialgebraic_unitArcs C m)) ∧
      L.ominimalEuler ℝ (KDef.clsSet (positiveArcs C m) (isSemialgebraic_positiveArcs C m)) =
        -(L.ominimalEuler ℝ (KDef.clsSet (unitArcs C m) (isSemialgebraic_unitArcs C m)))) ∧
    (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
      zetaTop L.cellDecomposition L.eulerExistence C hC = PowerSeries.mk (fun n =>
        if h : 0 < n then
          -((-1 : ℤ) ^ (n * C.dim) * L.ominimalEuler ℝ
            (KDef.clsSet (positiveArcs C ⟨n, h⟩) (isSemialgebraic_positiveArcs C ⟨n, h⟩)))
        else 0)) :=
  ⟨ominimalEuler_positiveHalfline L.cellDecomposition L.eulerExistence,
   fun C m =>
     ⟨isSemialgebraic_unitArcs C m,
      isSemialgebraic_positiveArcs C m,
      positiveArcScalingBij_apply C m,
      kRVarEuler_positiveJetVarietyReal L.cellDecomposition L.eulerExistence C m,
      ominimalEuler_positiveArcs L.cellDecomposition L.eulerExistence C m⟩,
   fun C hC => MotivicMilnor.Section4.proposition_4_20 L.cellDecomposition L.eulerExistence C hC⟩

/-! ### Opening of Section 4.2.2 and Example 4.21 -/

/-- **Opening of Section 4.2.2 (interpreting `ℂ⟨⟨t⟩⟩` in `ℝ⟨⟨t⟩⟩`, `ι`, functors to `TVF_*`, and
`D_VF`; unconditional)**:

1. Fixing a square root of `-1` identifies `ℂ⟨⟨t⟩⟩` with `ℝ⟨⟨t⟩⟩²` (as sets via
   `complexPuiseuxEquivPair`, and as fields via `complexPuiseuxRingEquivGaussian` and
   `complexPuiseuxRingEquivGaussianOfSqNegOne`), sending `ℂ((t))`, `O(ℂ⟨⟨t⟩⟩)`, and `𝓜(ℂ⟨⟨t⟩⟩)` to
   `ℝ((t))²`, `O(ℝ⟨⟨t⟩⟩)²`, and `𝓜(ℝ⟨⟨t⟩⟩)²`.
2. The additive Puiseux valuation satisfies `v(a + i b) = min{v(a), v(b)}` (equivalently, the
   multiplicative Krull valuation satisfies `puiseuxValuation ℂ (a + i b) = max (v a) (v b)`).
3. When `v(a) < v(b)`, `rv(a + i b) = rv(a)` does not determine `rv(b)`: no map
   `RV_∞(ℂ⟨⟨t⟩⟩) → RV_∞(ℝ⟨⟨t⟩⟩)` recovers `rv(b)` from `rv(a + i b)` for nonzero `a, b` with
   `v(a) < v(b)`.
4. The map `ι = rvComplexToRealPair : RV_∞(ℂ⟨⟨t⟩⟩) → RV_∞(ℝ⟨⟨t⟩⟩)²` satisfies `ι(∞) = (∞, ∞)`,
   obeys the three-case formula on `rv(a + i b)`, is well defined on `rv`-classes and injective,
   has `0`-definable composition with `rv` and `0`-definable image consisting precisely of pairs
   `(r, s)` with `r = 0`, `s = 0`, or equal unsigned valuations.
5. For every Puiseux ambient `P` (and specifically for `closedPuiseuxPaperGround`), real-pair
   interpretation yields faithful functors `VF[k] ⥤ TVF[2k]` and `VF_* ⥤ TVF_*` and ring
   homomorphisms `D_VF_positive : K₊ VF_* →+* K₊ TVF_*` and `D_VF : K VF_* →+* K TVF_*` acting by
   the functor on object classes. -/
theorem section_4_2_2_opening :
    ((∀ c : ComplexPuiseux,
        c = pairToComplexPuiseux (complexPuiseuxRe c, complexPuiseuxIm c)) ∧
      (∀ (j : ComplexPuiseux) (hj : j ^ 2 = -1) (a b : RealPuiseux),
        (complexPuiseuxRingEquivGaussianOfSqNegOne j hj).symm ⟨a, b⟩ =
          realPuiseuxToComplexPuiseux a + j * realPuiseuxToComplexPuiseux b) ∧
      (∀ c : ComplexPuiseux,
        c ∈ complexLaurentInPuiseux ↔
          complexPuiseuxRe c ∈ realLaurentToRealPuiseux.fieldRange ∧
          complexPuiseuxIm c ∈ realLaurentToRealPuiseux.fieldRange) ∧
      (∀ c : ComplexPuiseux,
        puiseuxValuation ℂ c ≤ 1 ↔
          complexPuiseuxRe c ∈ realPuiseuxValuationRing ∧
          complexPuiseuxIm c ∈ realPuiseuxValuationRing) ∧
      (∀ c : ComplexPuiseux,
        puiseuxValuation ℂ c < 1 ↔
          complexPuiseuxRe c ∈ realPuiseuxValuationRing.nonunits ∧
          complexPuiseuxIm c ∈ realPuiseuxValuationRing.nonunits)) ∧
    ((∀ a b : RealPuiseux,
        ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
          min (a : HahnSeries ℚ ℝ).orderTop (b : HahnSeries ℚ ℝ).orderTop) ∧
      (∀ a b : RealPuiseux,
        puiseuxValuation ℂ (pairToComplexPuiseux (a, b)) =
          max (realPuiseuxValuation a) (realPuiseuxValuation b))) ∧
    ((∀ {a b : RealPuiseux},
        (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop →
          rvOfField (pairToComplexPuiseux (a, b)) = rvOfField (realPuiseuxToComplexPuiseux a)) ∧
      ¬ ∃ g : PuiseuxOriginal.RV → RealPuiseuxRV0,
        ∀ a b : RealPuiseux, a ≠ 0 → b ≠ 0 →
          (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop →
          g (rvOfField (pairToComplexPuiseux (a, b))) = rv realPuiseuxValuationRing b) ∧
    (rvComplexToRealPair none = (0, 0) ∧
      (∀ a b : RealPuiseux,
        rvComplexToRealPair (rvOfField (pairToComplexPuiseux (a, b))) =
          if (a : HahnSeries ℚ ℝ).orderTop < (b : HahnSeries ℚ ℝ).orderTop then
            (rv realPuiseuxValuationRing a, 0)
          else if (b : HahnSeries ℚ ℝ).orderTop < (a : HahnSeries ℚ ℝ).orderTop then
            (0, rv realPuiseuxValuationRing b)
          else
            (rv realPuiseuxValuationRing a, rv realPuiseuxValuationRing b)) ∧
      (∀ {a₁ b₁ a₂ b₂ : RealPuiseux},
        rvOfField (pairToComplexPuiseux (a₁, b₁)) = rvOfField (pairToComplexPuiseux (a₂, b₂)) →
          (if (a₁ : HahnSeries ℚ ℝ).orderTop < (b₁ : HahnSeries ℚ ℝ).orderTop then
            (rv realPuiseuxValuationRing a₁, (0 : RealPuiseuxRV0))
          else if (b₁ : HahnSeries ℚ ℝ).orderTop < (a₁ : HahnSeries ℚ ℝ).orderTop then
            ((0 : RealPuiseuxRV0), rv realPuiseuxValuationRing b₁)
          else (rv realPuiseuxValuationRing a₁, rv realPuiseuxValuationRing b₁)) =
          (if (a₂ : HahnSeries ℚ ℝ).orderTop < (b₂ : HahnSeries ℚ ℝ).orderTop then
            (rv realPuiseuxValuationRing a₂, (0 : RealPuiseuxRV0))
          else if (b₂ : HahnSeries ℚ ℝ).orderTop < (a₂ : HahnSeries ℚ ℝ).orderTop then
            ((0 : RealPuiseuxRV0), rv realPuiseuxValuationRing b₂)
          else (rv realPuiseuxValuationRing a₂, rv realPuiseuxValuationRing b₂))) ∧
      Function.Injective rvComplexToRealPair ∧
      Function.Injective rvCalcComplexToRealPair ∧
      SortedDefinableOver realPuiseuxTCVFStructure (fun _ => (∅ : Set _))
        {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables 2 (Fin 2)) |
          rvComplexToRealPair (rvOfField (pairToComplexPuiseux (x .vf 0, x .vf 1))) =
            (x .rv 0, x .rv 1)} ∧
      SortedDefinableOver realPuiseuxTCVFStructure (fun _ => (∅ : Set _))
        {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (RVVariables (Fin 2)) |
          (x .rv 0, x .rv 1) ∈ Set.range rvComplexToRealPair} ∧
      (∀ p : RealPuiseuxRV0 × RealPuiseuxRV0,
        p ∈ Set.range rvComplexToRealPair ↔
          p.1 = 0 ∨ p.2 = 0 ∨
            unsignedValue realPuiseuxValuationRing p.1 =
              unsignedValue realPuiseuxValuationRing p.2)) ∧
    ((∀ P : PuiseuxAmbient,
        (∀ k : ℕ, (complexVFGradedFunctor P k).Faithful) ∧
        (complexVFFunctor P).Faithful ∧
        (∀ U : GammaGroundFiniteVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
            (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ,
          letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
            Preorder.topology RealPuiseux
          D_VF_positive P (gammaGroundVFSemiringClass U) =
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              ((complexVFFunctor P).obj U).obj) ∧
        (∀ U : GammaGroundFiniteVFObject (MotivicMilnor.Section2.puiseuxPaperGround P).hc
            (MotivicMilnor.Section2.puiseuxPaperGround P).B_Γ,
          letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
            Preorder.topology RealPuiseux
          D_VF P (Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass U)) =
            SemiringGroupification.of KPlusTVFStar
              (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
                ((complexVFFunctor P).obj U).obj))) ∧
      closedComplexVFFunctor.Faithful ∧
      closedD_VF = D_VF DiamondIntegral.Section8.Closed.ambient) :=
  ⟨⟨complexPuiseux_eq_re_add_I_mul_im,
    complexPuiseuxRingEquivGaussianOfSqNegOne_symm,
    mem_complexLaurentInPuiseux_iff_pair,
    mem_complexPuiseuxValuationRing_iff_pair,
    mem_complexPuiseuxMaximalIdeal_iff_pair⟩,
   ⟨complexPuiseux_orderTop_pair, complexPuiseux_valuation_pair⟩,
   ⟨fun h => complexPuiseux_rv_eq_of_orderTop_lt h, complexPuiseux_rv_not_determine_im_rv⟩,
   ⟨rvComplexToRealPair_zero,
    rvComplexToRealPair_rv_eq,
    fun h => rvComplexToRealPair_wellDefined h,
    rvComplexToRealPair_injective,
    rvCalcComplexToRealPair_injective,
    rvComplexToRealPair_comp_rv_definable_empty,
    range_rvComplexToRealPair_definable_empty,
    mem_range_rvComplexToRealPair_iff⟩,
   ⟨fun P =>
      ⟨fun k => complexVFGradedFunctor_faithful P k,
       complexVFFunctor_faithful P,
       D_VF_positive_class P,
       D_VF_class P⟩,
    closedComplexVFFunctor_faithful,
    rfl⟩⟩

/-- **Example 4.21 (unconditional)**:

For complex polynomials `f, g ∈ ℂ[x₁, …, xₙ]`, the locus `{c ∈ ℂ⟨⟨t⟩⟩ⁿ | v f(c) ≤ v g(c)}`,
transferred to `ℝ⟨⟨t⟩⟩^{2n}` via `vfTupleEquiv`, equals the union of
`{v Re f ≤ v Re g} ∩ {v Re f ≤ v Im g}` and `{v Im f ≤ v Re g} ∩ {v Im f ≤ v Im g}` (stated both
for additive `orderTop` and for the multiplicative Krull valuation), and is quantifier-free
definable in `realPuiseuxTCVFStructure` over `realPuiseuxOrdFullBase`. -/
theorem example_4_21 :
    ∀ {n : ℕ} (f g : MvPolynomial (Fin n) ℂ),
      {p : Fin (2 * n) → RealPuiseux |
        (evalComplexPoly f ((vfTupleEquiv n).symm p) : HahnSeries ℚ ℂ).orderTop ≤
          (evalComplexPoly g ((vfTupleEquiv n).symm p) : HahnSeries ℚ ℂ).orderTop} =
      ({p : Fin (2 * n) → RealPuiseux |
          (evalRealPoly (mvPolyRe f) p : HahnSeries ℚ ℝ).orderTop ≤
            (evalRealPoly (mvPolyRe g) p : HahnSeries ℚ ℝ).orderTop} ∩
       {p : Fin (2 * n) → RealPuiseux |
          (evalRealPoly (mvPolyRe f) p : HahnSeries ℚ ℝ).orderTop ≤
            (evalRealPoly (mvPolyIm g) p : HahnSeries ℚ ℝ).orderTop}) ∪
      ({p : Fin (2 * n) → RealPuiseux |
          (evalRealPoly (mvPolyIm f) p : HahnSeries ℚ ℝ).orderTop ≤
            (evalRealPoly (mvPolyRe g) p : HahnSeries ℚ ℝ).orderTop} ∩
       {p : Fin (2 * n) → RealPuiseux |
          (evalRealPoly (mvPolyIm f) p : HahnSeries ℚ ℝ).orderTop ≤
            (evalRealPoly (mvPolyIm g) p : HahnSeries ℚ ℝ).orderTop}) ∧
      {p : Fin (2 * n) → RealPuiseux |
        puiseuxValuation ℂ (evalComplexPoly g ((vfTupleEquiv n).symm p)) ≤
          puiseuxValuation ℂ (evalComplexPoly f ((vfTupleEquiv n).symm p))} =
      ({p : Fin (2 * n) → RealPuiseux |
          realPuiseuxValuation (evalRealPoly (mvPolyRe g) p) ≤
            realPuiseuxValuation (evalRealPoly (mvPolyRe f) p)} ∩
       {p : Fin (2 * n) → RealPuiseux |
          realPuiseuxValuation (evalRealPoly (mvPolyIm g) p) ≤
            realPuiseuxValuation (evalRealPoly (mvPolyRe f) p)}) ∪
      ({p : Fin (2 * n) → RealPuiseux |
          realPuiseuxValuation (evalRealPoly (mvPolyRe g) p) ≤
            realPuiseuxValuation (evalRealPoly (mvPolyIm f) p)} ∩
       {p : Fin (2 * n) → RealPuiseux |
          realPuiseuxValuation (evalRealPoly (mvPolyIm g) p) ≤
            realPuiseuxValuation (evalRealPoly (mvPolyIm f) p)}) ∧
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
            (MixedVariables (2 * n) (Fin 0)) |
          (evalComplexPoly f ((vfTupleEquiv n).symm (x .vf)) : HahnSeries ℚ ℂ).orderTop ≤
            (evalComplexPoly g ((vfTupleEquiv n).symm (x .vf)) : HahnSeries ℚ ℂ).orderTop} :=
  fun f g =>
    ⟨MotivicMilnor.Section4.example_4_21 f g,
     example_4_21_valuation f g,
     example_4_21_definable f g⟩

/-! ### Complex residue homomorphism `D_RES`, Lemma 4.22, and `χ_ℂ` -/

/-- **Section 4.2.2 (`D_RES : !K RES →+* K TRES ≃+* ℤ` and its values on `[𝔾_m]` and `[𝔸]`)**:

1. `D_RES` sends the reduced residue class of any object `U ∈ RES[k]` to the `K TRES` class of its
   coordinatewise `ι`-image `complexRESObject`.
2. On the complex torus `[𝔾_m]`, `D_RES` decomposes as `u + u + u ^ 2` where `u` is the class of
   `K(ℝ⟨⟨t⟩⟩)ˣ` with Euler characteristic `-2`.
3. Under `L.eK : K TRES ≃+* ℤ`, `D_RES([𝔾_m]) = 0` and `D_RES([𝔸]) = 1`, so `L.eK ∘ D_RES` extends
   to `D_RES_affineLoc L.eK` on `!K RES[[𝔸]⁻¹]` sending `[𝔸]` to `1`. -/
theorem section_4_2_2_D_RES (L : Section4Literature) :
    (∀ {k : ℕ}
        (U : GammaGroundRESObject closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ k),
      D_RES (Retraction.resToReducedRES closedPuiseuxPaperGround
          (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass U))) =
        ComplexResidue.classOf
          (complexRESObject DiamondIntegral.Section8.Closed.ambient U)) ∧
    (let u := ComplexResidue.classOf (ComplexResidue.tresSingle ComplexResidue.realResidueTorus
        ComplexResidue.realResidueTorus_definable ComplexResidue.realResidueTorus_finite);
      D_RES (Retraction.reducedRESTorusClass closedPuiseuxPaperGround) = u + u + u ^ 2 ∧
      L.eK u = -2) ∧
    L.eK (D_RES (Retraction.reducedRESTorusClass closedPuiseuxPaperGround)) = 0 ∧
    L.eK (D_RES (Retraction.reducedRESAffineClass closedPuiseuxPaperGround)) = 1 ∧
    (∀ x : ReducedRESRing closedPuiseuxPaperGround,
      D_RES_affineLoc L.eK (algebraMap _ (ReducedRESAffineLoc closedPuiseuxPaperGround) x) =
        L.eK (D_RES x)) ∧
    D_RES_affineLoc L.eK (algebraMap _ (ReducedRESAffineLoc closedPuiseuxPaperGround)
      (Retraction.reducedRESAffineClass closedPuiseuxPaperGround)) = 1 :=
  ⟨fun U => D_RES_class U,
   ⟨D_RES_torus_class ComplexResidue.realResidueTorus rfl
      ComplexResidue.realResidueTorus_definable ComplexResidue.realResidueTorus_finite,
    ComplexResidue.realResidueTorus_euler L.eK⟩,
   D_RES_torus L.eK,
   D_RES_affine L.eK,
   D_RES_affineLoc_algebraMap L.eK,
   D_RES_affineLoc_affine L.eK⟩

/-- **Lemma 4.22 (equality of the four complex Euler characteristics and definition of `χ_ℂ`)**:

For all integration data `(I, T)` (nonempty by `L : Section4Literature`), the four ring
homomorphisms `χ^T_b ∘ D_VF`, `χ^T_g ∘ D_VF`, `D_RES ∘ E_b ∘ ∫`, and `D_RES ∘ E_g ∘ ∫` from
`K VF_*` (over `ℂ((t))`) to `ℤ` are all equal to `chiComplex L.eK`, where in the fourth one
`D_RES` is extended to `!K RES[[𝔸]⁻¹]` by `[𝔸] ↦ 1`. -/
theorem lemma_4_22 (L : Section4Literature) :
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData),
      L.eK.toRingHom.comp ((chiTb I T).comp closedD_VF) = chiComplex L.eK ∧
      L.eK.toRingHom.comp ((chiTg I T).comp closedD_VF) = chiComplex L.eK ∧
      L.eK.toRingHom.comp (D_RES.comp
        ((retractionBOnQuotient closedPuiseuxPaperGround).comp
          (theorem_2_4_vfIntegral closedPuiseuxPaperGround).toRingHom)) = chiComplex L.eK ∧
      (D_RES_affineLoc L.eK).comp
        ((retractionGOnQuotient closedPuiseuxPaperGround).comp
          (theorem_2_4_vfIntegral closedPuiseuxPaperGround).toRingHom) = chiComplex L.eK :=
  ⟨L.nonempty_integrationAndEulerData,
   L.nonempty_tGammaAndPsiData,
   fun I T => chiComplex_eq I T L.eK⟩

/-! ### Theorem 4.23 and comparison with Hrushovski–Loeser -/

/-- **Theorem 4.23 (complex topological Milnor fibre Euler characteristic via `χ^T_b`, `χ^T_g`, and
`χ_ℂ`)**:

1. For every complex polynomial germ chart `C`, the complex collar identity holds in `K TVF_*` for
   all sufficiently small positive non-infinitesimal `r`, and in `K VF_*` the nonarchimedean Milnor
   fibre factors as `[𝒳] = [rv(t)^♯] · [𝓕]`.
2. For all integration data `(I, T)` (nonempty by `L : Section4Literature`) and every complex germ
   chart `C`, `∫^T (D_VF [𝒳]) = [1]^2 · ∫^T [𝓕]` in `K TRV[*] / (P - 1)`, so
   `χ^T_b([𝓕]) = χ^T_g([𝓕]) = χ_ℂ([𝒳])`.
3. When `C` is étale at the origin and `0 < a ≪ r ≪ 1`, both the closed and open complex
   topological Milnor fibres have the same o-minimal Euler characteristic, which equals
   `χ^T_b([𝓕])`, `χ^T_g([𝓕])`, and `χ_ℂ([𝒳])`. -/
theorem theorem_4_23 (L : Section4Literature) :
    (∀ C : ComplexGermChart,
      (∃ s : ℝ, 0 < s ∧
        ∀ r : RealPuiseux, 0 < r → r ∉ realPuiseuxValuationRing.nonunits →
          r < realToRealPuiseux s →
          complexInfinitesimalMilnorFiberClass C =
            defTInclusion (closedComplexPuiseuxMilnorFiberClass C r) -
              kTVFClass (IocDiffPosMaximalIdealVF r) *
                defTInclusion (boundaryComplexPuiseuxMilnorFiberClass C r) ∧
          complexInfinitesimalMilnorFiberClass C =
            defTInclusion (openComplexPuiseuxMilnorFiberClass C r) -
              kTVFClass (IooDiffPosMaximalIdealVF r) *
                defTInclusion (boundaryComplexPuiseuxMilnorFiberClass C r)) ∧
      complexNonarchimedeanMilnorFiberClass C =
        complexUniformizerDiscClass * complexPointFiberClass C) ∧
    Nonempty RealPuiseuxIntegrationAndEulerData ∧
    Nonempty RealPuiseuxTGammaAndPsiData ∧
    ∀ (I : RealPuiseuxIntegrationAndEulerData) (T : RealPuiseuxTGammaAndPsiData),
      (∀ C : ComplexGermChart,
        ringIntegralT I (closedD_VF (complexNonarchimedeanMilnorFiberClass C)) =
          Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass ^ 2 *
            ringIntegralT I (complexInfinitesimalMilnorFiberClass C) ∧
        L.eK (chiTb I T (complexInfinitesimalMilnorFiberClass C)) =
          chiComplex L.eK (complexNonarchimedeanMilnorFiberClass C) ∧
        L.eK (chiTg I T (complexInfinitesimalMilnorFiberClass C)) =
          chiComplex L.eK (complexNonarchimedeanMilnorFiberClass C)) ∧
      (∀ (C : ComplexGermChart) (_hC : C.EtaleAtOrigin),
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
          ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
            L.ominimalEuler ℝ (closedComplexRealMilnorFiberClass C a r) =
              L.eK (chiTb I T (complexInfinitesimalMilnorFiberClass C)) ∧
            L.ominimalEuler ℝ (closedComplexRealMilnorFiberClass C a r) =
              L.eK (chiTg I T (complexInfinitesimalMilnorFiberClass C)) ∧
            L.ominimalEuler ℝ (openComplexRealMilnorFiberClass C a r) =
              L.ominimalEuler ℝ (closedComplexRealMilnorFiberClass C a r) ∧
            L.eK (chiTb I T (complexInfinitesimalMilnorFiberClass C)) =
              chiComplex L.eK (complexNonarchimedeanMilnorFiberClass C)) :=
  ⟨fun C => ⟨complex_lemma_4_13 L.trivialization C, complex_milnor_fiber_factorization C⟩,
   L.nonempty_integrationAndEulerData,
   L.nonempty_tGammaAndPsiData,
   fun I T =>
     ⟨fun C =>
        ⟨ringIntegralT_closedD_VF_complexNonarchimedeanMilnorFiber I C,
         chiComplex_complexNonarchimedeanMilnorFiber I T L.eK C⟩,
      fun C hC =>
        MotivicMilnor.Section4.theorem_4_23 L.realClosedQE L.cellDecomposition L.eulerExistence
          L.trivialization L.complexMilnorBoundary I T L.eK C hC⟩⟩

/-- **Comparison with Hrushovski–Loeser (closing paragraph of Section 4.2.2)**:

1. The compactly supported Euler characteristic `χ_c = complexPointEuler` sends the complex affine
   line to `1` and factors as `M_ℂ^μ̂ → K Var_ℂ → K Var_ℂ / ([𝔸] - 1) → ℤ`.
2. On reduced complex residue classes, `χ_c ∘ Θ = L.eK ∘ D_RES`.
3. For every class `x ∈ K VF_*`, setting `𝒮 = (Θ ∘ E_b ∘ ∫)(x)`,
   `χ_ℂ(x) = (D_RES ∘ Θ⁻¹)(𝒮) = χ_c(𝒮)`.
4. In particular, for an étale complex germ chart `C` with motivic Milnor fibre
   `𝒮 = (Θ ∘ E_b ∘ ∫)([𝒳])`, for `0 < a ≪ r ≪ 1`, the Euler characteristic of both the closed and
   open complex topological Milnor fibres equals `χ_c(𝒮)`. -/
theorem theorem_4_23_hl_comparison (L : Section4Literature) :
    (complexPointEuler L.cellDecomposition L.eulerExistence modifiedAffineLineClass = 1 ∧
      complexPointEuler L.cellDecomposition L.eulerExistence =
        (complexPointEulerQuot L.cellDecomposition L.eulerExistence).comp
          ((Ideal.Quotient.mk complexAffineRelation).comp forgetMu)) ∧
    (complexPointEuler L.cellDecomposition L.eulerExistence).comp thetaComplex.toRingHom =
      L.eK.toRingHom.comp D_RES ∧
    (∀ x : GammaGroundVFGrothendieckRing closedPuiseuxPaperGround.hc
        closedPuiseuxPaperGround.B_Γ,
      let 𝒮 := thetaComplex (retractionBOnQuotient closedPuiseuxPaperGround
        (theorem_2_4_vfIntegral closedPuiseuxPaperGround x))
      chiComplex L.eK x = L.eK (D_RES (thetaComplex.symm 𝒮)) ∧
      chiComplex L.eK x = complexPointEuler L.cellDecomposition L.eulerExistence 𝒮) ∧
    (∀ (C : ComplexGermChart) (_hC : C.EtaleAtOrigin),
      let 𝒮 := thetaComplex (retractionBOnQuotient closedPuiseuxPaperGround
        (theorem_2_4_vfIntegral closedPuiseuxPaperGround
          (complexNonarchimedeanMilnorFiberClass C)))
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
          L.ominimalEuler ℝ (closedComplexRealMilnorFiberClass C a r) =
            complexPointEuler L.cellDecomposition L.eulerExistence 𝒮 ∧
          L.ominimalEuler ℝ (openComplexRealMilnorFiberClass C a r) =
            complexPointEuler L.cellDecomposition L.eulerExistence 𝒮) := by
  obtain ⟨I₀⟩ := L.nonempty_integrationAndEulerData
  obtain ⟨T₀⟩ := L.nonempty_tGammaAndPsiData
  refine ⟨⟨complexPointEuler_affineLine L.cellDecomposition L.eulerExistence,
      complexPointEuler_factorization L.cellDecomposition L.eulerExistence⟩,
    hl_comparison L.cellDecomposition L.eulerExistence L.eK,
    fun x => MotivicMilnor.Section4.theorem_4_23_hl_comparison
      L.cellDecomposition L.eulerExistence L.eK x,
    fun C hC => ?_⟩
  obtain ⟨r₀, hr₀, h423⟩ :=
    MotivicMilnor.Section4.theorem_4_23 L.realClosedQE L.cellDecomposition L.eulerExistence
      L.trivialization L.complexMilnorBoundary I₀ T₀ L.eK C hC
  have hhl := MotivicMilnor.Section4.theorem_4_23_hl_comparison
    L.cellDecomposition L.eulerExistence L.eK (complexNonarchimedeanMilnorFiberClass C)
  refine ⟨r₀, hr₀, fun r hr hrl => ?_⟩
  obtain ⟨a₀, ha₀, h⟩ := h423 r hr hrl
  refine ⟨a₀, ha₀, fun a ha hal => ?_⟩
  obtain ⟨hclosed, _, hopen, hchi⟩ := h a ha hal
  have hcl : L.ominimalEuler ℝ (closedComplexRealMilnorFiberClass C a r) =
      complexPointEuler L.cellDecomposition L.eulerExistence
        (thetaComplex (retractionBOnQuotient closedPuiseuxPaperGround
          (theorem_2_4_vfIntegral closedPuiseuxPaperGround
            (complexNonarchimedeanMilnorFiberClass C)))) :=
    (hclosed.trans hchi).trans hhl.2
  exact ⟨hcl, hopen.trans hcl⟩

end MotivicMilnor.Section4.Paper
