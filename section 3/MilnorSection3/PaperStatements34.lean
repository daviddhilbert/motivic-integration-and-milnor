import MilnorSection3.Literature
import MilnorSection3.Milnor.ChartIndependence
import MilnorSection3.Milnor.JetRemark317
import MilnorSection3.Poincare.Example322Beta
import MilnorSection3.Poincare.OMinimality
import MilnorSection3.Zeta.EquivariantZeta
import MilnorSection3.Examples.Example328

/-!
# Paper statements for Section 3.4 (Motivic zeta function and motivic Milnor fiber)

This module collects the paper statements of Subsection 3.4 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin), in the numbering of the revised text, proved by direct reference to
existing declarations in `MilnorSection3`.

## Conventions and literature inputs

* Following `MilnorSection2`, the paper's additive value group `Γ` is written multiplicatively as
  `Values.Gamma`, so `v(t) = 1 > 0` corresponds to `1 < uniformizerValue P`, the condition `β ≥ 1`
  is `uniformizerValue P ≤ β`, and the constant volume form `0` is `1`.
* In `DihedralVariety.Object` (complexified `ℝ`-varieties equipped with good `δ̂`-actions), affine
  neighbourhoods of `δ̂`-orbits replace quasi-projectivity, and `K RVar` is presented as the
  quotient `KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ`.
* For the `[𝔸]`-localizations: `DihedralAffineLocalization` (`Zeta/ThetaLocalization.lean`) and
  `KDeltaHatVarRLoc` (`Milnor/NegativeJets.lean`) are both `Localization.Away dihedralAffineClass`;
  `RealAffineLocalization` (`Zeta/ThetaLocalization.lean`) and `KRVarLoc` (`Milnor/NegativeJets.lean`)
  are both `Localization.Away realAffineClass` (`realAffineClass = XiR [𝔸¹_ℝ]`); and
  `KRVarAffineLoc` (`Theta/Volumes.lean`, used in Remark 3.21) localizes at
  `krVarAffineClass = Xi dihedralAffineClass`, which equals `realAffineClass` by
  `Xi_dihedralAffineClass`.
* Notation 3.18, the positive zeta series, and Theorem 3.19 are established in
  `MilnorSection3/Zeta/` and `MilnorSection3/Milnor/MilnorFiber.lean` for an arbitrary coefficient
  ring homomorphism `θ : !K RES →+* R` with a distinguished unit `L = θ([𝔸])` (`DaggerRing`,
  `daggerExpansion`, `DaggerFinite`, `limitAtInfinity`, `daggerMap`, `realZeta`, `realZetaQuotient`,
  `positiveZeta`, `theorem_3_19`, `theorem_3_19_quotient`, `theorem_3_19_vf`). The statements below
  present the paper's specializations with `Θ` and `Ξ ∘ Θ` (`Theorem319Theta.lean`,
  `Proposition316.lean`, `ChartIndependence.lean`).
* Literature results (the mod-two singular homology of the circle in Example 3.22, and the inputs of
  the virtual Poincaré polynomial) are supplied through the single structure `Section3Literature`
  (`Literature.lean`).
* In Remark 3.17, the coefficients of the zeta function `Z^G(T)` with `μ_2`-actions are taken in the
  Grothendieck ring `RealConstructible.Involutive.KInv ℝ` of real algebraically constructible sets with
  a regular involution (`Variety/InvolutionRing.lean`), localized at the class of the affine line. Fichou's
  rationality theorem is about the equivariant virtual Poincaré series, one realization of this ring; it
  is not proved or used here, and rationality in the ring itself is not claimed for a general germ.

## Definitions recorded by reference

* **Smooth real germs, polynomial charts, and presentations**: `affineLine`, `affinePoint`,
  `affineOrigin`, `SmoothGerm`, `SmoothGerm.pointScheme`, `GermChart`, `GermChart.combined`,
  `GermChart.jacobianAtOrigin`, `GermChart.squareJacobian`, `GermChart.EtaleAtOrigin`,
  `PresentsGerm` (`MilnorSection3/Milnor/Germ.lean`).
* **Formal power-series inverse and chart power series**: `GermChart.squareCombined`,
  `GermChart.chartZeroInj`, `GermChart.chartInverseSeries`, `GermChart.chartFunctionSeries`
  (`MilnorSection3/Milnor/PowerSeriesHensel.lean`).
* **Étale charts, Hensel bijection, reduction map, and scheme-theoretic Milnor fiber (3.12)**:
  `realMaxBall`, `realTube`, `realChartMap`, `GermChart.tubeEquivMaxBall`, `ambientValuationRing`,
  `ambientResidueField`, `ValuationRingPoint`, `ResidueFieldPoint`, `valuationRingPointMap`,
  `reductionMap`, `residuePointOfReal`, `reductionFiber`, `evalMorphismAtPoint`,
  `schemeMilnorFiber`, `PresentsGerm.reductionFiberEquivTube`,
  `PresentsGerm.hensel_reductionFiber_equiv` (`MilnorSection3/Milnor/EtaleChart.lean`).
* **Coordinate Milnor fiber, diamond object, and positive zeta function (3.13)**: `milnorSetReal`,
  `milnorVFSet`, `milnorDefSetReal`, `PresentsGerm.schemeMilnorFiber_equiv_milnorVFSet`,
  `chartFunction`, `milnorVFObject`, `milnorDiamondIntegral`, `positiveZetaCoeff`, `positiveZeta`,
  `positiveZetaOfGerm` (`MilnorSection3/Milnor/MilnorFiber.lean`), `positiveZetaTheta`
  (`MilnorSection3/Zeta/Theorem319Theta.lean`).
* **Truncated arcs, jet varieties `𝒳_m` and `𝒳_m^1`, and scheme-theoretic arcs**: `JetTuple`,
  `jetArcPoly`, `evalJetPoly`, `scaleJet`, `IsJetAt`, `IsRealJet`, `IsComplexJet`, `jetCoordDim`,
  `jetCoordEquiv`, `jetTupleEquivFun`, `jetWeights`, `jetIdealReal`, `jetIdealComplex`,
  `jetCoordRingReal`, `jetCoordRingComplex`, `jetVarietyReal`, `positiveJetVarietyReal`,
  `negativeJetVarietyReal`, `jetVarietyRealPointEquiv`, `jetDihedralVariety`, `positiveJetVariety`,
  `negativeJetVariety`, `jetDihedralInclusion`, `jetClosedSet`, `jetDihedralVarietyIsoClosedObject`,
  `jetDihedralComplexPointEquiv`, `jetVarietyRealComplexifyIso`, `jetDihedralRealPointEquiv`,
  `jetConstructible`, `TruncArcRing`, `truncArcVar`, `truncArcEvalZero`, `TruncatedArc`,
  `truncatedArcMap`, `truncatedArcOrigin`, `evalTruncatedArc`, `SchemeTruncatedArcs`,
  `truncArcScaleEquiv`, `truncArcConjEquiv`, `schemeTruncatedArcScale`, `schemeTruncatedArcConj`,
  `PresentsGerm.schemeTruncatedArcsEquiv`, `PresentsGerm.schemeTruncatedArcsRealEquiv`,
  `PresentsGerm.schemeTruncatedArcsComplexEquiv` (`MilnorSection3/Milnor/Jets.lean`).
* **Proposition 3.16, truncated-arc zeta series, and chart independence**: `milnorTruncRES`,
  `dihedralJetZeta`, `realJetZeta`, `negativeZetaTheta`, `negativeRealJetZeta`
  (`MilnorSection3/Milnor/Proposition316.lean`), `jetVarietyRealChartIso`,
  `jetDihedralVarietyChartIso`, `SmoothGerm.dihedralZeta`, `SmoothGerm.positiveZeta`,
  `SmoothGerm.negativeZeta` (`MilnorSection3/Milnor/ChartIndependence.lean`).
* **Remark 3.17 examples and `μ_2`-action on `𝒳_m^1`**: `negSquareChart`, `squareChart`,
  `squareRealJetsEvenEquiv`, `squarePositiveJetRealPointsEvenEquiv`,
  `squareRealJetVarietyPointsEvenEquiv`, `complexNegOneRootOfUnity`, `negOneMuHatLift`,
  `realJetNegInvolution`, `realJetPointNegInvolution`, `realJetMu2Action`
  (`MilnorSection3/Milnor/JetRemark317.lean`).
* **Twisted real form, negative arcs, and `Z^{-1}(T)`**: `halfWindingRoot`, `twistedJetNegativeIso`,
  `twistedJetRealPointsEquiv`, `schemeTruncatedArcNegScale`, `schemeTruncatedArcPosToNeg`,
  `dihedralAffineLineClass`, `realAffineLineClass`, `KDeltaHatVarRLoc`, `KRVarLoc`,
  `dihedralAffineLineUnit`, `realAffineLineUnit`, `XiLoc`, `remark_3_5_involutionLoc`,
  `dihedralZetaCoeff`, `dihedralZeta`, `negativeZetaCoeff`, `negativeZeta`, `negativeZetaOfGerm`
  (`MilnorSection3/Milnor/NegativeJets.lean`).
* **Notation 3.18, Theorem 3.19, and unlocalized motivic Milnor class `𝒮^1`**: `DaggerRing`,
  `daggerExpansion`, `DaggerFinite`, `limitAtInfinity`, `daggerMap`, `daggerFiniteMap`
  (`MilnorSection3/Zeta/RealDagger.lean`), `realZeta`, `realZetaQuotient`
  (`MilnorSection3/Zeta/RealZeta.lean`), `RealGraphSeries.chi`
  (`MilnorSection3/Zeta/RealGraphSeries.lean`), `RealTheorem319.eulerOnQuotient`
  (`MilnorSection3/Zeta/RealTheorem319.lean`), `positiveZetaVFTheta`, `RealZetaDaggerRing`,
  `localizedXiDaggerFinite` (`MilnorSection3/Zeta/Theorem319Theta.lean`), `realMotivicVolume`,
  `positiveMotivicMilnorClass` (`MilnorSection3/Zeta/MilnorClassComparison.lean`).
* **Remarks 3.20–3.21 (real nonarchimedean Milnor fiber and its geometric volume)**:
  `RealMilnorFiber.ordinaryObject`, `RealMilnorFiber.ordinaryClass`, `RealMilnorFiber.affineUnit`,
  `realMilnorVFObject` (`MilnorSection3/Milnor/RealMilnorFiber.lean`).
* **Example 3.22 (curves, classes, partition, integrals, volumes, and virtual Poincaré polynomial
  values)**: `unitCircle`, `twoPointSet`, `gmVariety`, `unitCircleClass`, `affineLineClass`,
  `gmClass`, `twoPointClass`, `RealCircleHomologyHypothesis`
  (`MilnorSection3/Poincare/CircleValues.lean`), `example322Curve`, `example322CompactCurve`,
  `example322CurveClass`, `example322CompactCurveClass`, `example322Class`
  (`MilnorSection3/Poincare/Example322Beta.lean`), `example322Poly`, `example322GermChart`,
  `example322MilnorVFObj`, `example322RealMilnorFiberObj`, `example322SetA`, `example322SetA'`,
  `example322SetB`, `example322SetB'`, `example322SetC`, `example322SetC'`, `example322SetD`,
  `example322PieceA`, `example322PieceA'`, `example322PieceB`, `example322PieceB'`,
  `example322PieceC`, `example322PieceC'`, `example322PieceD`, `example322SymmetryA`,
  `example322SymmetryB`, `example322SymmetryC` (`MilnorSection3/Examples/Example322Partition.lean`),
  `example322ResA`, `example322TraceResA`, `example322ResC`, `example322TraceResC`,
  `example322ResD`, `example322TraceResD`, `example322GammaObjB`, `example322TraceGammaB`,
  `example322GammaObjD`, `example322TraceGammaD`, `example322PieceDTarget`,
  `example322TraceBijectionD` (`MilnorSection3/Examples/Example322Integrals.lean`),
  `krVarTorusClass`, `example322SixRootsClass`, `example322TwoRootsClass`,
  `example322CurveRealClass`, `example322CurveTorusClass`
  (`MilnorSection3/Examples/Example322.lean`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory FirstOrder FirstOrder.Language
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section9
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section6
open DiamondIntegral.Section8 DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.RationalSeries
open DiamondIntegral.Section8.Truncation DiamondIntegral.Section8.Milnor
open MotivicMilnor.Section2
open MotivicMilnor.Section3
open scoped TensorProduct

namespace MotivicMilnor.Section3.Paper

/-! ### Opening of Section 3.4: étale charts, Hensel's lemma, `𝒳` (3.12), and `Z^1(T)` (3.13) -/

/-- **Opening of Section 3.4 and equations (3.12)–(3.13) (the nonarchimedean Milnor fiber in an
étale chart and the positive motivic zeta function `Z^1(T)`)**:

1. Every smooth connected real variety `X` of dimension `d` with a nonconstant morphism
   `f : X → 𝔸^1_ℝ` and an `ℝ`-rational zero `z` (`SmoothGerm`) admits a certified polynomial étale
   chart `C` (`PresentsGerm g C`) and an étale morphism `q : W → 𝔸^d_ℝ` on a Zariski affine open
   neighborhood `W` of `z` with `q(z) = 0`.
2. Formally over `ℝ`, every chart `C` with invertible Jacobian at the origin (`C.EtaleAtOrigin`)
   has a zero-constant-term formal power-series inverse `ψ` satisfying `F(ψ) = 0` and `q(ψ) = X`,
   and a real zero-constant-term power series `f̃ = f(ψ) ∈ ℝ⟦X_1, …, X_d⟧`; over `K⟨⟨t⟩⟩`
   (`K = ℂ` or `ℝ`), every `x ∈ ℳ(K⟨⟨t⟩⟩)^d` lies in `(t^{1/n} K⟦t^{1/n}⟧)^d` for some `n > 0`
   and lifts via convergent substitution in `ψ` and `f̃`.
3. In any saturated `PuiseuxAmbient P`, multivariate Hensel's lemma holds for `(F, q)` on `ℳ^N`:
   `(F, q)` is `1`-Lipschitz and injective on `ℳ^N`, `q` maps the tube `realTube P C` bijectively
   onto `ℳ^d`, and for any certified chart `hP : PresentsGerm g C`, `q` identifies the reduction
   fiber `{x ∈ X(𝒪) | π(x) = z}` with `ℳ^d` and restricts to a bijection between the
   scheme-theoretic nonarchimedean Milnor fiber `𝒳 = {x ∈ X(𝒪) | rv(f(x)) = rv(t), π(x) = z}` of
   equation (3.12) and its coordinate image `milnorVFSet P C ⊆ ℳ^d`.
4. The coordinate image `𝒳 ⊆ ℳ^d` is quantifier-free definable over `ℝ((t))` by quantifier
   elimination; in chart coordinates `f(0) = 0`, `f` agrees on `ℳ(ℂ⟨⟨t⟩⟩)^d` with the real power
   series `chartFunctionSeries C hC`, satisfies `f(x') − f(x) ∈ ℳ_β` whenever `x' − x ∈ ℳ_β^d` (in
   particular for `β = 1`), and takes valuation `v(f(x)) = 1` on `𝒳`. Consequently `𝒳` is
   `β`-invariant for every `β ≥ 1`, properly invariant, and forms an object `milnorVFObject P C hC`
   of `μVF^◇[d]` with constant volume form `0` (multiplicative `1`).
5. Over the fixed closed real Laurent ambient, `∫^◇[𝒳]` lies in the image of the natural subring
   modulo `J_var`, making each coefficient `(Ξ ∘ η ∘ h_m ∘ ∫^◇)([𝒳])` uniquely well-defined, and
   the positive motivic zeta function `Z^1(T)` of equation (3.13) (`positiveZetaTheta C hC`) starts
   in degree `1` with `m`-th coefficient `(Ξ ∘ η ∘ h_m ∘ ∫^◇)([𝒳])`, coinciding with the series
   computed directly from `Ξ ∘ Θ`.

Lean form: stated with `Θ` and `Ξ ∘ Θ` for equation (3.13); the general-`θ` series `positiveZeta`
and its coefficient naturality `positiveZeta_map` are in `MilnorSection3/Milnor/MilnorFiber.lean`. -/
theorem section_3_4_milnor_fiber :
    (∀ g : SmoothGerm,
      Smooth g.X.toBase ∧
      g.f.hom ≠ g.X.toBase ≫ (affineOrigin ℝ 1).val ∧
      (∃ C : GermChart, Nonempty (PresentsGerm g C)) ∧
      (∃ (V : g.X.scheme.Opens) (_ : IsAffineOpen V)
        (zV : Variety.Point (Variety.openObject g.X V))
        (q : Variety.Morphism (Variety.openObject g.X V)
          (Variety.RealPointComparison.affineSpace ℝ g.dim)),
        Variety.pointMap (Variety.openInclusion g.X V) zV = g.z ∧
        AlgebraicGeometry.Etale q.hom ∧
        Variety.pointMap q zV = affineOrigin ℝ g.dim)) ∧
    (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
      (∀ l : Fin C.ambient, MvPowerSeries.constantCoeff (C.chartInverseSeries hC l) = 0) ∧
      (∀ j : Fin C.equations, MvPolynomial.aeval (C.chartInverseSeries hC) (C.F j) = 0) ∧
      (∀ r : Fin C.dim, MvPolynomial.aeval (C.chartInverseSeries hC) (C.q r) = MvPowerSeries.X r) ∧
      MvPowerSeries.constantCoeff (C.chartFunctionSeries hC) = 0 ∧
      (∀ {K : Type} [Field K] [Algebra ℝ K]
        (x : Fin C.dim → DiamondIntegral.Section5.PuiseuxSeries K),
        (∀ i, (0 : WithTop ℚ) < (x i : HahnSeries ℚ K).orderTop) →
        ∃ (n : ℕ) (hn : 0 < n) (u : Fin C.dim → PowerSeries K)
          (y : Fin C.ambient → DiamondIntegral.Section5.PuiseuxSeries K),
          (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
          (∀ i, PowerSeriesHensel.powerSeriesToPuiseux hn (u i) = x i) ∧
          (∀ l, (0 : WithTop ℚ) < (y l : HahnSeries ℚ K).orderTop) ∧
          (∀ j, MvPolynomial.eval y
            (MvPolynomial.map (puiseuxConstant.comp (algebraMap ℝ K)) (C.F j)) = 0) ∧
          (∀ i, MvPolynomial.eval y
            (MvPolynomial.map (puiseuxConstant.comp (algebraMap ℝ K)) (C.q i)) = x i) ∧
          MvPolynomial.eval y
              (MvPolynomial.map (puiseuxConstant.comp (algebraMap ℝ K)) C.f) =
            PowerSeriesHensel.powerSeriesToPuiseux hn
              (MvPowerSeries.subst u (C.chartFunctionSeries hC)))) ∧
    ((∀ (P : PuiseuxAmbient) (C : GermChart), C.EtaleAtOrigin →
        (∀ {y y' : Fin C.ambient → VFType (M := P.N)},
          (∀ l, 1 < Values.vfValueHom (y l)) →
          (∀ l, 1 < Values.vfValueHom (y' l)) →
          ∀ γ : Values.Gamma (M := P.N),
          (∀ j, γ.val < Values.vfValueHom
            (MvPolynomial.eval y (EtaleChart.realPolyN P (C.F j)) -
              MvPolynomial.eval y' (EtaleChart.realPolyN P (C.F j)))) →
          (∀ i, γ.val < Values.vfValueHom (realChartMap P C y i - realChartMap P C y' i)) →
          ∀ l, γ.val < Values.vfValueHom (y l - y' l)) ∧
        (∀ {y y' : Fin C.ambient → VFType (M := P.N)},
          (∀ l, 1 < Values.vfValueHom (y l)) →
          (∀ l, 1 < Values.vfValueHom (y' l)) →
          (∀ j, MvPolynomial.eval y (EtaleChart.realPolyN P (C.F j)) =
            MvPolynomial.eval y' (EtaleChart.realPolyN P (C.F j))) →
          realChartMap P C y = realChartMap P C y' → y = y') ∧
        (∀ x : Fin C.dim → VFType (M := P.N), x ∈ realMaxBall P C.dim →
          ∃ y ∈ realTube P C, realChartMap P C y = x) ∧
        Nonempty (realTube P C ≃ realMaxBall P C.dim)) ∧
      (∀ (P : PuiseuxAmbient) {g : SmoothGerm} {C : GermChart} (hP : PresentsGerm g C),
        Nonempty (reductionFiber P g.X g.z ≃ realMaxBall P C.dim) ∧
        (∀ x : reductionFiber P g.X g.z,
          x.val ∈ schemeMilnorFiber P g ↔
            ∃ y ∈ realTube P C,
              rv P.N (MvPolynomial.eval y (EtaleChart.realPolyN P C.f)) = rv P.N (tN P) ∧
              realChartMap P C y = (hP.hensel_reductionFiber_equiv P x).val) ∧
        Nonempty ({x : reductionFiber P g.X g.z // x.val ∈ schemeMilnorFiber P g} ≃
          milnorVFSet P C))) ∧
    (∀ (P : PuiseuxAmbient) (C : GermChart) (hC : C.EtaleAtOrigin),
      milnorVFSet P C ⊆ realMaxBall P C.dim ∧
      (∃ (k : ℕ) (p : Fin k → P.N) (ψ : LRV.BoundedFormula (Fin k) C.dim),
        ψ.IsQF ∧
        (∀ i, p i ∈ (realLaurentKummerGround P).S) ∧
        ∀ x : Fin C.dim → VFType (M := P.N),
          x ∈ milnorVFSet P C ↔ ψ.Realize p (fun i => (x i).val)) ∧
      chartFunction P C hC
          ⟨0, fun _ => by simp only [Pi.zero_apply]; exact gamma_lt_value_zero 1⟩ = 0 ∧
      (∀ (x₀ : Fin C.dim → DiamondIntegral.Section5.PuiseuxSeries ℂ)
        (hx₀ : ∀ i, (0 : WithTop ℚ) < (x₀ i : HahnSeries ℚ ℂ).orderTop),
        ∃ (n : ℕ) (hn : 0 < n) (u : Fin C.dim → PowerSeries ℂ),
          (∀ i, PowerSeries.constantCoeff (u i) = 0) ∧
          (∀ i, PowerSeriesHensel.powerSeriesToPuiseux hn (u i) = x₀ i) ∧
          chartFunction P C hC
            ⟨fun i => eVF P (x₀ i),
              fun i => (one_lt_value_eVF_iff P (x₀ i)).mpr (hx₀ i)⟩ =
            eVF P (PowerSeriesHensel.powerSeriesToPuiseux hn
              (MvPowerSeries.subst u (C.chartFunctionSeries hC)))) ∧
      (∀ {x x' : realMaxBall P C.dim} {β : Values.Gamma (M := P.N)},
        (∀ i, β.val < Values.vfValueHom (x.val i - x'.val i)) →
        β.val < Values.vfValueHom (chartFunction P C hC x' - chartFunction P C hC x)) ∧
      (∀ {x x' : realMaxBall P C.dim},
        (fun i => x'.val i - x.val i) ∈
          openPolydiscZero (realLaurentKummerGround P).toPaperGround (fun _ => uniformizerValue P) →
        chartFunction P C hC x' - chartFunction P C hC x ∈
          openBallZero (realLaurentKummerGround P).toPaperGround (uniformizerValue P)) ∧
      (∀ x : Fin C.dim → VFType (M := P.N),
        x ∈ milnorVFSet P C ↔
          ∃ hx : x ∈ realMaxBall P C.dim,
            rv P.N (chartFunction P C hC ⟨x, hx⟩) = rv P.N (tN P)) ∧
      (∀ {x : Fin C.dim → VFType (M := P.N)} (hx : x ∈ milnorVFSet P C),
        Values.vfValueHom (chartFunction P C hC ⟨x, milnorVFSet_subset_maxBall P C hx⟩) =
          (uniformizerValue P).val) ∧
      (∀ (β : Fin C.dim → Values.Gamma (M := P.N)),
        (∀ i, uniformizerValue P ≤ β i) →
        IsGammaInvariant (realLaurentKummerGround P).toPaperGround β (milnorVFSet P C)) ∧
      IsProperInvariant (realLaurentKummerGround P).toPaperGround (milnorSetReal P C) ∧
      (milnorVFObject P C hC).carrier.carrier = milnorSetReal P C ∧
      (∀ p : (milnorVFObject P C hC).carrier,
        gammaMapValue (milnorVFObject P C hC).form p = 1)) ∧
    (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
      milnorDiamondIntegral C hC ∈
        (naturalRingAll thetaToDihedralLocalization).map
          (Ideal.Quotient.mk (relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround)) ∧
      (∀ m : ℕ+,
        ∃! r : DihedralAffineLocalization,
          (∃ x : naturalRingTheta m,
            Ideal.Quotient.mk (relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround)
                (x : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround) =
              milnorDiamondIntegral C hC) ∧
          ∀ x : naturalRingTheta m,
            Ideal.Quotient.mk (relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround)
                (x : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround) =
              milnorDiamondIntegral C hC → etaHmTheta m x = r) ∧
      PowerSeries.coeff 0 (positiveZetaTheta C hC) = 0 ∧
      (∀ m : ℕ+,
        PowerSeries.coeff (m : ℕ) (positiveZetaTheta C hC) =
          localizedXi (integralAtZeroTheta m
            (milnorVFObject DiamondIntegral.Section8.Closed.ambient C hC)
            (milnorVFObject_form_eq_one DiamondIntegral.Section8.Closed.ambient C hC))) ∧
      positiveZetaTheta C hC =
        positiveZeta thetaToRealLocalization realAffineUnit realAffineUnit_eq C hC) :=
  ⟨fun g => ⟨g.isSmooth, (g.nonconstant_iff_ne_zero).mp g.nonconstant, g.exists_presentsGerm,
     g.exists_etale_neighborhood⟩,
   fun C hC => ⟨C.chartInverseSeries_constantCoeff hC, C.aeval_chartInverseSeries_F hC,
     C.aeval_chartInverseSeries_q hC, C.chartFunctionSeries_constantCoeff hC,
     fun x hx => C.puiseux_hensel_and_powerSeries hC x hx⟩,
   ⟨fun P C hC => ⟨fun hy hy' γ hF hq => C.etale_lipschitz P hC hy hy' γ hF hq,
      fun hy hy' hF hq => C.etale_inj P hC hy hy' hF hq,
      C.etale_surj P hC,
      ⟨C.tubeEquivMaxBall P hC⟩⟩,
    fun P {_ _} hP => ⟨⟨hP.hensel_reductionFiber_equiv P⟩,
      hP.mem_schemeMilnorFiber_iff P,
      ⟨hP.schemeMilnorFiber_equiv_milnorVFSet P⟩⟩⟩,
   fun P C hC => ⟨milnorVFSet_subset_maxBall P C,
     milnorVFSet_qf_definable P C,
     chartFunction_zero P C hC,
     chartFunction_eq_powerSeries P C hC,
     fun hxx => chartFunction_lipschitz P C hC hxx,
     fun hxx => chartFunction_sub_mem_M1 P C hC hxx,
     mem_milnorVFSet_iff_chartFunction P C hC,
     fun hx => milnorVFSet_value_eq_one P C hC hx,
     fun β hβ => milnorVFSet_isGammaInvariant_ge_one P C hC β hβ,
     milnorSetReal_isProperInvariant P C hC,
     milnorVFObject_carrier P C hC,
     milnorVFObject_form_eq_one P C hC⟩,
   fun C hC => ⟨milnorDiamondIntegral_mem_natural_image thetaToDihedralLocalization C hC,
     fun m => milnorDiamondIntegral_coeff_wellDefined thetaToDihedralLocalization m
       dihedralAffineUnit dihedralAffineUnit_eq C hC,
     positiveZetaTheta_coeff_zero C hC,
     positiveZetaTheta_coeff_pos C hC,
     positiveZetaTheta_eq_specialization C hC⟩⟩

/-! ### Section 3.4: truncated-arc varieties `𝒳_m` and `𝒳_m^1` -/

/-- **Section 3.4 (truncated-arc varieties `𝒳_m` and `𝒳_m^1`, complexification, and `Ξ([𝒳_m]) = [𝒳_m^1]`)**:

1. For every polynomial chart `C`, level `m ∈ ℤ^+`, and sign `ε ∈ ℝ` (`ε = 1` for `𝒳_m` and
   `ε = -1` for the negative arcs), the reduced real jet variety `jetVarietyReal C m ε` is affine
   with `ℝ`-points in canonical bijection with the real jet tuples `IsRealJet C m ε`, and the
   dihedral jet variety `jetDihedralVariety C m ε` carries a good `δ̂`-action factoring through
   `δ_m`, with complex points in canonical bijection with complex jet tuples `IsComplexJet C m ε`
   on which `σ ∈ μ̂` acts by `a_{i,k} ↦ σ_m^k a_{i,k}` and `c` acts by coefficientwise conjugation.
2. The underlying real form of `jetDihedralVariety C m ε` is canonically isomorphic to the
   complexification `complexify (jetVarietyReal C m ε)`, and its real points are in canonical
   bijection with the real jet tuples; hence `Φ([𝒳_m]) = [jetVarietyReal C m 1]` in `K Var_ℝ` and
   `Ξ([𝒳_m]) = [𝒳_m^1]` in `K RVar`.
3. For any smooth real germ `g` with certified chart `hP : PresentsGerm g C`, the scheme-theoretic
   truncated arcs `Spec (K[t]/t^{m+1}) ⟶ X` with `f(φ) ≡ ε t^m mod t^{m+1}` and `φ(0) = z` are in
   canonical bijection with chart jet tuples over any field `K` over `ℝ`, identifying real
   scheme-theoretic truncated arcs with real points of `jetDihedralVariety C m ε` and complex ones
   with complex points equivariantly for `μ̂` and complex conjugation.
4. `𝒳_m^1` may be empty while `𝒳_m` is nonempty: for `f(x) = -x^2` on `𝔸^1` at `0` and `m = 2`
   (`negSquareChart`), `𝒳_2^1` is empty (hence `Ξ([𝒳_2]) = 0`) while `𝒳_2` has complex points and
   is nonempty.

Lean form: in the quotient presentation `KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ`, the
class `[𝒳_m^1]` is `XiR (Variety.cls (positiveJetVarietyReal C m))`. -/
theorem section_3_4_truncated_arcs :
    (∀ (C : GermChart) (m : ℕ+) (ε : ℝ),
      IsAffine (jetVarietyReal C m ε).scheme ∧
      Nonempty (Variety.Point (jetVarietyReal C m ε) ≃
        {a : JetTuple ℝ C.ambient m // IsRealJet C m ε a}) ∧
      (∃ ρ : deltaN m →* Aut (jetDihedralVariety C m ε).rot.scheme,
        (jetDihedralVariety C m ε).action = ρ.comp (deltaHatProj m)) ∧
      Nonempty ((jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ) ≃
        {a : JetTuple ℂ C.ambient m // IsComplexJet C m ε a}) ∧
      (∀ (σ : muHat) (p : (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ)),
        (jetDihedralComplexPointEquiv C m ε
            ((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p)).val =
          scaleJet ((muHatProj m σ).val : ℂ) (jetDihedralComplexPointEquiv C m ε p).val) ∧
      (∀ p : (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ),
        (jetDihedralComplexPointEquiv C m ε
            ((jetDihedralVariety C m ε).actionPoint deltaHatConj p)).val =
          fun i k => Complex.conjAe ((jetDihedralComplexPointEquiv C m ε p).val i k))) ∧
    (∀ (C : GermChart) (m : ℕ+) (ε : ℝ),
      Nonempty (RealForm.Iso (complexify (jetVarietyReal C m ε))
        (jetDihedralVariety C m ε).toRealForm) ∧
      Nonempty (RealForm.Point (jetDihedralVariety C m ε).toRealForm ≃
        {a : JetTuple ℝ C.ambient m // IsRealJet C m ε a}) ∧
      Phi (DihedralVariety.clsK (jetDihedralVariety C m ε)) =
        Variety.cls (jetVarietyReal C m ε) ∧
      Xi (DihedralVariety.clsK (jetDihedralVariety C m ε)) =
        XiR (Variety.cls (jetVarietyReal C m ε))) ∧
    (∀ {g : SmoothGerm} {C : GermChart} (hP : PresentsGerm g C) (m : ℕ+) (ε : ℝ),
      (∀ (K : Type) [Field K] [Algebra ℝ K],
        Nonempty (SchemeTruncatedArcs g K m ε ≃
          {a : JetTuple K C.ambient m // IsJetAt C m ε a})) ∧
      Nonempty (SchemeTruncatedArcs g ℝ m ε ≃
        RealForm.Point (jetDihedralVariety C m ε).toRealForm) ∧
      Nonempty (SchemeTruncatedArcs g ℂ m ε ≃
        (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ)) ∧
      (∀ (σ : muHat) (φ : SchemeTruncatedArcs g ℂ m ε),
        hP.schemeTruncatedArcsComplexEquiv m ε
            (schemeTruncatedArcScale g ℂ m ε (muHatProj m σ).val
              (by
                have h := (muHatProj m σ).property
                rw [mem_rootsOfUnity] at h
                rw [← Units.val_pow_eq_pow_val, h, Units.val_one]) φ) =
          (jetDihedralVariety C m ε).actionPoint (deltaHatInl σ)
            (hP.schemeTruncatedArcsComplexEquiv m ε φ)) ∧
      (∀ φ : SchemeTruncatedArcs g ℂ m ε,
        hP.schemeTruncatedArcsComplexEquiv m ε (schemeTruncatedArcConj g m ε φ) =
          (jetDihedralVariety C m ε).actionPoint deltaHatConj
            (hP.schemeTruncatedArcsComplexEquiv m ε φ))) ∧
    (negSquareChart.EtaleAtOrigin ∧
      IsEmpty {a : JetTuple ℝ 1 2 // IsRealJet negSquareChart 2 1 a} ∧
      IsEmpty (Variety.Point (positiveJetVarietyReal negSquareChart 2)) ∧
      IsEmpty (RealForm.Point (positiveJetVariety negSquareChart 2).toRealForm) ∧
      Xi (DihedralVariety.clsK (positiveJetVariety negSquareChart 2)) = 0 ∧
      Nonempty {a : JetTuple ℂ 1 2 // IsComplexJet negSquareChart 2 1 a} ∧
      Nonempty ((positiveJetVariety negSquareChart 2).toRealForm.X.Point (K := ℂ)) ∧
      Nonempty (positiveJetVariety negSquareChart 2).rot.scheme) :=
  ⟨fun C m ε => ⟨jetVarietyReal_isAffine C m ε,
     ⟨jetVarietyRealPointEquiv C m ε⟩,
     jetDihedralVariety_action_level_m C m ε,
     ⟨jetDihedralComplexPointEquiv C m ε⟩,
     jetDihedralComplexPointEquiv_actionPoint_inl C m ε,
     jetDihedralComplexPointEquiv_actionPoint_conj C m ε⟩,
   fun C m ε => ⟨⟨jetVarietyRealComplexifyIso C m ε⟩,
     ⟨jetDihedralRealPointEquiv C m ε⟩,
     jetDihedralVariety_Phi_clsK C m ε,
     jetDihedralVariety_Xi_clsK C m ε⟩,
   fun hP m ε => ⟨fun K _ _ => ⟨hP.schemeTruncatedArcsEquiv K m ε⟩,
     ⟨hP.schemeTruncatedArcsRealEquiv m ε⟩,
     ⟨hP.schemeTruncatedArcsComplexEquiv m ε⟩,
     hP.schemeTruncatedArcsComplexEquiv_muHat m ε,
     hP.schemeTruncatedArcsComplexEquiv_conj m ε⟩,
   ⟨negSquareChart_etaleAtOrigin,
    negSquareChart_realJets_two_isEmpty,
    negSquareChart_positiveJetReal_two_isEmpty,
    negSquareChart_positiveJet_two_realPoints_isEmpty,
    negSquareChart_positiveJet_two_Xi_eq_zero,
    negSquareChart_complexJets_two_nonempty,
    negSquareChart_positiveJet_two_complexPoints_nonempty,
    negSquareChart_positiveJet_two_nonempty⟩⟩

/-! ### Proposition 3.16, equation (3.14), `Z^{-1}(T)`, and chart independence -/

/-- **Proposition 3.16, equation (3.14), the negative series `Z^{-1}(T)`, and chart independence**:

1. Realization of the truncation: for an étale chart `(C, hC)` and `m ∈ ℤ^+`, the truncation
   `𝒳[m; 1]` maps under `Θ` to `[𝒳_m]` in `K^{δ̂} Var_ℝ`, the normalized truncation `𝒳̃[m]` maps
   under localized `Θ` to `[𝒳_m] [𝔸]^{-md}`, and hence `(η ∘ h_m ∘ ∫^◇)([𝒳]) = [𝒳_m] [𝔸]^{-md}`
   in `K^{δ̂} Var_ℝ[[𝔸]^{-1}]`, identifying the dihedral zeta series with `dihedralJetZeta C`.
2. Proposition 3.16 and equation (3.14): for every `m ∈ ℤ^+`, the `m`-th coefficient of `Z^1(T)`
   in `K RVar[[𝔸]^{-1}]` is `[𝒳_m^1] [𝔸]^{-md}`; as a power series, `Z^1(T)` equals
   `∑_{m ≥ 1} [𝒳_m^1] [𝔸]^{-md} T^m` (`realJetZeta C`) and is obtained from the dihedral
   truncated-arc series `∑_{m ≥ 1} [𝒳_m] [𝔸]^{-md} T^m` (`dihedralJetZeta C`) by applying
   `localizedXi` termwise (stated both for a chart and for a certified smooth germ).
3. Negative motivic zeta function `Z^{-1}(T)`: its `m`-th coefficient in `K RVar[[𝔸]^{-1}]` is
   `[𝒳_m^{-1}] [𝔸]^{-md}`, and as a power series `Z^{-1}(T)` equals `negativeRealJetZeta C` and is
   obtained from `dihedralJetZeta C` by applying the localized Remark 3.5 involution before `Ξ`
   termwise (both for a chart and for a certified smooth germ).
4. Chart independence: for any two certified charts `hP₁ : PresentsGerm g C₁` and
   `hP₂ : PresentsGerm g C₂` presenting the same smooth real germ `g`, the real and dihedral jet
   varieties are canonically isomorphic over `ℝ` and as `δ̂`-varieties respectively, their classes
   coincide, and all three motivic zeta series (dihedral, positive, negative) together with all
   their coefficients are independent of the chart. Consequently the intrinsic series
   `g.dihedralZeta`, `g.positiveZeta`, and `g.negativeZeta` on `SmoothGerm` agree with every
   certified chart presentation and satisfy Proposition 3.16 and the negative-series identity. -/
theorem proposition_3_16 :
    (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
      (∀ m : ℕ+,
        (∀ x : Fin (Kt (Proposition316.bNat C m) 0) → ℂ,
          x ∈ kummerCoordComplexImage m (Proposition316.milnorTruncWeights C m)
              (milnorTruncRES C hC m).obj.domain.carrier ↔
            (∀ i : Fin C.dim, x (Proposition316.truncIndexEquiv C m (i, 0)) = 0) ∧
            (∀ k : Fin (m : ℕ), PowerSeries.coeff (k : ℕ)
              (MvPowerSeries.subst
                (fun i => (jetArcPoly (fun i' r =>
                    x (Proposition316.truncIndexEquiv C m (i', r))) i : PowerSeries ℂ))
                (C.chartFunctionSeries hC)) = 0) ∧
            PowerSeries.coeff (m : ℕ)
              (MvPowerSeries.subst
                (fun i => (jetArcPoly (fun i' r =>
                    x (Proposition316.truncIndexEquiv C m (i', r))) i : PowerSeries ℂ))
                (C.chartFunctionSeries hC)) = 1) ∧
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (milnorTruncRES C hC m)) =
          DihedralVariety.clsK (positiveJetVariety C m) ∧
        localizedTheta
            (Atilde m (milnorDefSetReal DiamondIntegral.Section8.Closed.ambient C)
              (Proposition316.milnor_integral C) (Proposition316.milnor_rvBounded C)
              ⟨Proposition316.bInt C m, Proposition316.milnor_ambInvariant C hC m⟩) =
          algebraMap DihedralVariety.K DihedralAffineLocalization
              (DihedralVariety.clsK (positiveJetVariety C m)) *
            ((dihedralAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
              DihedralAffineLocalization) ∧
        integralAtZeroTheta m (milnorVFObject DiamondIntegral.Section8.Closed.ambient C hC)
            (milnorVFObject_form_eq_one DiamondIntegral.Section8.Closed.ambient C hC) =
          algebraMap DihedralVariety.K DihedralAffineLocalization
              (DihedralVariety.clsK (positiveJetVariety C m)) *
            ((dihedralAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
              DihedralAffineLocalization) ∧
        dihedralZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C hC m =
          algebraMap KDeltaHatVarR KDeltaHatVarRLoc
              (DihedralVariety.clsK (positiveJetVariety C m)) *
            ((dihedralAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KDeltaHatVarRLocˣ) :
              KDeltaHatVarRLoc)) ∧
      dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hC = dihedralJetZeta C) ∧
    ((∀ (C : GermChart) (hC : C.EtaleAtOrigin),
        (∀ m : ℕ+,
          localizedXi
              (algebraMap DihedralVariety.K DihedralAffineLocalization
                  (DihedralVariety.clsK (positiveJetVariety C m)) *
                ((dihedralAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
                  DihedralAffineLocalization)) =
            algebraMap KRVar RealAffineLocalization
                (XiR (Variety.cls (positiveJetVarietyReal C m))) *
              ((realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : RealAffineLocalizationˣ) :
                RealAffineLocalization) ∧
          PowerSeries.coeff (m : ℕ) (positiveZetaTheta C hC) =
            algebraMap KRVar RealAffineLocalization
                (XiR (Variety.cls (positiveJetVarietyReal C m))) *
              ((realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : RealAffineLocalizationˣ) :
                RealAffineLocalization)) ∧
        positiveZetaTheta C hC = realJetZeta C ∧
        positiveZetaTheta C hC = PowerSeries.map localizedXi (dihedralJetZeta C)) ∧
      (∀ {g : SmoothGerm} {C : GermChart} (hP : PresentsGerm g C),
        (∀ m : ℕ+,
          PowerSeries.coeff (m : ℕ) (positiveZetaTheta C hP.etaleAtOrigin) =
            algebraMap KRVar RealAffineLocalization
                (XiR (Variety.cls (positiveJetVarietyReal C m))) *
              ((realAffineUnit ^ (-((m : ℕ) * g.dim : ℤ)) : RealAffineLocalizationˣ) :
                RealAffineLocalization)) ∧
        positiveZetaTheta C hP.etaleAtOrigin = realJetZeta C ∧
        positiveZetaTheta C hP.etaleAtOrigin = PowerSeries.map localizedXi (dihedralJetZeta C))) ∧
    ((∀ (C : GermChart) (hC : C.EtaleAtOrigin),
        PowerSeries.coeff 0 (negativeZetaTheta C hC) = 0 ∧
        (∀ m : ℕ+,
          PowerSeries.coeff (m : ℕ) (negativeZetaTheta C hC) =
            algebraMap KRVar RealAffineLocalization
                (XiR (Variety.cls (negativeJetVarietyReal C m))) *
              ((realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : RealAffineLocalizationˣ) :
                RealAffineLocalization)) ∧
        negativeZetaTheta C hC = negativeRealJetZeta C ∧
        negativeZetaTheta C hC =
          PowerSeries.map (localizedXi.comp remark_3_5_involutionLoc.toRingHom)
            (dihedralJetZeta C)) ∧
      (∀ {g : SmoothGerm} {C : GermChart} (hP : PresentsGerm g C),
        (∀ m : ℕ+,
          PowerSeries.coeff (m : ℕ) (negativeZetaTheta C hP.etaleAtOrigin) =
            algebraMap KRVar RealAffineLocalization
                (XiR (Variety.cls (negativeJetVarietyReal C m))) *
              ((realAffineUnit ^ (-((m : ℕ) * g.dim : ℤ)) : RealAffineLocalizationˣ) :
                RealAffineLocalization)) ∧
        negativeZetaTheta C hP.etaleAtOrigin = negativeRealJetZeta C ∧
        negativeZetaTheta C hP.etaleAtOrigin =
          PowerSeries.map (localizedXi.comp remark_3_5_involutionLoc.toRingHom)
            (dihedralJetZeta C))) ∧
    ((∀ {g : SmoothGerm} {C₁ C₂ : GermChart}
        (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂),
        (∀ (m : ℕ+) (ε : ℝ),
          Nonempty (Variety.Iso (jetVarietyReal C₁ m ε) (jetVarietyReal C₂ m ε)) ∧
          Nonempty (DihedralVariety.Iso (jetDihedralVariety C₁ m ε) (jetDihedralVariety C₂ m ε)) ∧
          DihedralVariety.clsK (jetDihedralVariety C₁ m ε) =
            DihedralVariety.clsK (jetDihedralVariety C₂ m ε) ∧
          Variety.cls (jetVarietyReal C₁ m ε) = Variety.cls (jetVarietyReal C₂ m ε)) ∧
        dihedralJetZeta C₁ = dihedralJetZeta C₂ ∧
        (∀ m : ℕ+,
          dihedralZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C₁ hP₁.etaleAtOrigin m =
            dihedralZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C₂ hP₂.etaleAtOrigin m) ∧
        dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C₁ hP₁.etaleAtOrigin =
          dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C₂ hP₂.etaleAtOrigin ∧
        (∀ m : ℕ+,
          PowerSeries.coeff (m : ℕ) (positiveZetaTheta C₁ hP₁.etaleAtOrigin) =
            PowerSeries.coeff (m : ℕ) (positiveZetaTheta C₂ hP₂.etaleAtOrigin)) ∧
        positiveZetaTheta C₁ hP₁.etaleAtOrigin = positiveZetaTheta C₂ hP₂.etaleAtOrigin ∧
        (∀ m : ℕ+,
          PowerSeries.coeff (m : ℕ) (negativeZetaTheta C₁ hP₁.etaleAtOrigin) =
            PowerSeries.coeff (m : ℕ) (negativeZetaTheta C₂ hP₂.etaleAtOrigin)) ∧
        negativeZetaTheta C₁ hP₁.etaleAtOrigin = negativeZetaTheta C₂ hP₂.etaleAtOrigin) ∧
      (∀ g : SmoothGerm,
        (∀ {C : GermChart} (hP : PresentsGerm g C),
          g.dihedralZeta = dihedralJetZeta C ∧
          g.dihedralZeta =
            dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hP.etaleAtOrigin ∧
          g.positiveZeta = positiveZetaTheta C hP.etaleAtOrigin ∧
          g.negativeZeta = negativeZetaTheta C hP.etaleAtOrigin) ∧
        (g.positiveZeta = PowerSeries.map localizedXi g.dihedralZeta ∧
          ∀ {C : GermChart} (_hP : PresentsGerm g C) (m : ℕ+),
            PowerSeries.coeff (m : ℕ) g.positiveZeta =
              algebraMap KRVar RealAffineLocalization
                  (XiR (Variety.cls (positiveJetVarietyReal C m))) *
                ((realAffineUnit ^ (-((m : ℕ) * g.dim : ℤ)) : RealAffineLocalizationˣ) :
                  RealAffineLocalization)) ∧
        (g.negativeZeta =
            PowerSeries.map (localizedXi.comp remark_3_5_involutionLoc.toRingHom) g.dihedralZeta ∧
          ∀ {C : GermChart} (_hP : PresentsGerm g C) (m : ℕ+),
            PowerSeries.coeff (m : ℕ) g.negativeZeta =
              algebraMap KRVar RealAffineLocalization
                  (XiR (Variety.cls (negativeJetVarietyReal C m))) *
                ((realAffineUnit ^ (-((m : ℕ) * g.dim : ℤ)) : RealAffineLocalizationˣ) :
                  RealAffineLocalization)))) :=
  ⟨fun C hC => ⟨fun m => ⟨mem_kummerCoordComplexImage_milnorTrunc_iff C hC m,
      Theta_milnorTruncRES C hC m,
      localizedTheta_Atilde_milnor C hC m,
      integralAtZeroTheta_milnor C hC m,
      dihedralZetaCoeff_Theta C hC m⟩,
     dihedralZeta_Theta_eq_dihedralJetZeta C hC⟩,
   ⟨fun C hC => ⟨fun m => ⟨localizedXi_positiveJet_coeff C m, proposition_3_16_coeff C hC m⟩,
      (MotivicMilnor.Section3.proposition_3_16 C hC).1,
      (MotivicMilnor.Section3.proposition_3_16 C hC).2⟩,
    fun hP => ⟨hP.proposition_3_16_coeff, hP.proposition_3_16.1, hP.proposition_3_16.2⟩⟩,
   ⟨fun C hC => ⟨negativeZetaTheta_coeff_zero C hC,
      negativeZetaTheta_coeff_eq_jet C hC,
      (negativeZetaTheta_eq_negativeRealJetZeta C hC).1,
      (negativeZetaTheta_eq_negativeRealJetZeta C hC).2⟩,
    fun hP => ⟨hP.negativeZetaTheta_coeff_eq_jet,
      hP.negativeZetaTheta_eq_negativeRealJetZeta.1,
      hP.negativeZetaTheta_eq_negativeRealJetZeta.2⟩⟩,
   ⟨fun hP₁ hP₂ => ⟨fun m ε => ⟨⟨jetVarietyRealChartIso hP₁ hP₂ m ε⟩,
        ⟨jetDihedralVarietyChartIso hP₁ hP₂ m ε⟩,
        jetDihedralVariety_clsK_indep_chart hP₁ hP₂ m ε,
        jetVarietyReal_cls_indep_chart hP₁ hP₂ m ε⟩,
      dihedralJetZeta_indep_chart hP₁ hP₂,
      dihedralZetaCoeff_Theta_indep_chart hP₁ hP₂,
      dihedralZeta_Theta_indep_chart hP₁ hP₂,
      positiveZetaTheta_coeff_indep_chart hP₁ hP₂,
      positiveZetaTheta_indep_chart hP₁ hP₂,
      negativeZetaTheta_coeff_indep_chart hP₁ hP₂,
      negativeZetaTheta_indep_chart hP₁ hP₂⟩,
    fun g => ⟨fun hP => ⟨(g.dihedralZeta_eq_of_presentsGerm hP).1,
        (g.dihedralZeta_eq_of_presentsGerm hP).2,
        g.positiveZeta_eq_of_presentsGerm hP,
        g.negativeZeta_eq_of_presentsGerm hP⟩,
      g.proposition_3_16,
      g.negativeZeta_eq_jet⟩⟩⟩

/-! ### Remark 3.17 (the `μ_2`-action on `𝒳_m^1`, forgetting `μ̂`-actions, and `f = x^2`) -/

/-- **Remark 3.17 (the `μ_2`-action on `𝒳_m^1` for even `m`, forgetting `μ̂`-actions under `Ξ`, and
the example `f = x^2`)**:

1. For every even `m ∈ ℤ^+`, `-1` is the unique element of order `2` in `μ_m` and lifts to
   `negOneMuHatLift m hm ∈ μ̂`. Scaling `t ↦ -t` defines an involution `a_{i,k} ↦ (-1)^k a_{i,k}`
   and hence a `μ_2`-action on the real arc space `𝒳_m^1` (matching scheme-theoretic `t ↦ -t` on
   real truncated arcs), which coincides with the restriction of the action of any `σ ∈ μ̂` whose
   image in `μ_m` has order `2` (in particular `negOneMuHatLift m hm`).
2. However, `Ξ : K^{δ̂} Var_ℝ →+* K RVar` forgets the `μ̂`-action: for every dihedral variety `𝐗`
   (and in particular `𝒳_m`), `Ξ([𝐗])` depends only on the underlying real form and equals `Ξ` of
   `𝐗` equipped with the trivial `μ̂`-action.
3. For the example `f(x) = x^2` on `𝔸^1` at `0` (`squareChart`), there are no truncated arcs for
   odd `m` over any integral domain over `ℝ` (so `𝒳_m^1 = ∅`), whereas for even `m = 2k`, the real
   arc space `𝒳_{2k}^1` is in explicit bijection with `{±1} × ℝ^k`, on which the `t ↦ -t`
   involution acts by `(s, v) ↦ ((-1)^k s, j ↦ (-1)^{k + 1 + j} v_j)`.
4. The zeta function `Z^G(T)` with the `μ_2`-actions (`EquivariantZeta.equivariantZeta`) has `m`-th
   coefficient `[𝒳_m^1] [𝔸]^{-md}`, where `𝒳_m^1` carries `t ↦ -t` for even `m` and the identity for
   odd `m`. Its coefficients are classes of real algebraically constructible sets with an involution; as
   in the equivariant virtual Poincaré series, a linear action on a trivial bundle counts as the trivial
   action. Forgetting the involutions gives `Z^1(T)`.
5. For `f = x^2`, the coefficient of `T^2` in `Z^G(T)` is `[𝔸]^{-1}` times the class of two points that
   are exchanged, `Z^G(T) (1 - [𝔸]^{-2} T^4)` is a polynomial, and `-lim_{T → ∞} Z^G(T)` is the class of
   two points with the trivial involution.

Lean form: the statements in 5 are proved for every additive realization of these classes in which
the affine line acts by a unit, and then for the localized Grothendieck ring itself. For a general germ,
Fichou proves rationality for the equivariant virtual Poincaré series, which is one such realization; this
is not proved or used here, and nothing is claimed for the Grothendieck ring. The property that every
such series is rational with a finite limit is written as `EquivariantZeta.RationalWithLimit`. It is not
proved here that the two classes of two points in 5 are different. -/
theorem remark_3_17 :
    (∀ (m : ℕ+) (hm : Even (m : ℕ)),
      orderOf (complexNegOneRootOfUnity m hm) = 2 ∧
      (∀ {ζ : rootsOfUnity (m : ℕ) ℂ}, orderOf ζ = 2 → ζ = complexNegOneRootOfUnity m hm) ∧
      muHatProj m (negOneMuHatLift m hm) = complexNegOneRootOfUnity m hm ∧
      (∀ (C : GermChart) (ε : ℝ),
        realJetNegInvolution C m hm ε ^ 2 = 1 ∧
        realJetPointNegInvolution C m hm ε ^ 2 = 1 ∧
        realJetMu2Action C m hm ε (complexNegOneRootOfUnity 2 ⟨1, rfl⟩) =
          realJetPointNegInvolution C m hm ε ∧
        (∀ (σ : muHat), orderOf (muHatProj m σ) = 2 →
          ∀ p : RealForm.Point (jetDihedralVariety C m ε).toRealForm,
            (jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p.val =
              (realJetPointNegInvolution C m hm ε p).val) ∧
        (∀ p : RealForm.Point (jetDihedralVariety C m ε).toRealForm,
          (jetDihedralVariety C m ε).actionPoint (deltaHatInl (negOneMuHatLift m hm)) p.val =
            (realJetPointNegInvolution C m hm ε p).val)) ∧
      (∀ {g : SmoothGerm} {C : GermChart} (hP : PresentsGerm g C) (ε : ℝ)
        (φ : SchemeTruncatedArcs g ℝ m ε),
        hP.schemeTruncatedArcsRealEquiv m ε
            (schemeTruncatedArcScale g ℝ m ε (-1 : ℝˣ)
              (by rw [Units.val_neg, Units.val_one]; exact hm.neg_one_pow) φ) =
          realJetPointNegInvolution C m hm ε (hP.schemeTruncatedArcsRealEquiv m ε φ))) ∧
    ((∀ X : DihedralVariety.Object,
        Xi (DihedralVariety.clsK X) =
          Xi (DihedralVariety.clsK (DihedralVariety.trivialAction X.toRealForm))) ∧
      (∀ {X Y : DihedralVariety.Object},
        RealForm.Iso X.toRealForm Y.toRealForm →
          Xi (DihedralVariety.clsK X) = Xi (DihedralVariety.clsK Y)) ∧
      (∀ (C : GermChart) (m : ℕ+),
        Xi (DihedralVariety.clsK (positiveJetVariety C m)) =
          Xi (DihedralVariety.clsK
            (DihedralVariety.trivialAction (positiveJetVariety C m).toRealForm)))) ∧
    (squareChart.EtaleAtOrigin ∧
      (∀ (m : ℕ+), Odd (m : ℕ) →
        (∀ {K : Type} [CommRing K] [IsDomain K] [Algebra ℝ K],
          IsEmpty {a : JetTuple K 1 m // IsJetAt squareChart m 1 a}) ∧
        IsEmpty (Variety.Point (positiveJetVarietyReal squareChart m)) ∧
        IsEmpty (RealForm.Point (positiveJetVariety squareChart m).toRealForm)) ∧
      (∀ k : ℕ+,
        Nonempty ({a : JetTuple ℝ 1 (2 * k) // IsRealJet squareChart (2 * k) 1 a} ≃
          ({s : ℝ // s = 1 ∨ s = -1} × (Fin (k : ℕ) → ℝ))) ∧
        Nonempty (RealForm.Point (positiveJetVariety squareChart (2 * k)).toRealForm ≃
          ({s : ℝ // s = 1 ∨ s = -1} × (Fin (k : ℕ) → ℝ))) ∧
        Nonempty (Variety.Point (positiveJetVarietyReal squareChart (2 * k)) ≃
          ({s : ℝ // s = 1 ∨ s = -1} × (Fin (k : ℕ) → ℝ))) ∧
        (∀ a : {a : JetTuple ℝ 1 (2 * k) // IsRealJet squareChart (2 * k) 1 a},
          let hm : Even ((2 * k : ℕ+) : ℕ) :=
            ⟨(k : ℕ), by change 2 * (k : ℕ) = (k : ℕ) + (k : ℕ); omega⟩
          let p := squareRealJetsEvenEquiv k a
          (squareRealJetsEvenEquiv k (realJetNegInvolution squareChart (2 * k) hm 1 a)).1.val =
              (-1 : ℝ) ^ (k : ℕ) * p.1.val ∧
            ∀ j : Fin (k : ℕ),
              (squareRealJetsEvenEquiv k (realJetNegInvolution squareChart (2 * k) hm 1 a)).2 j =
                (-1 : ℝ) ^ ((k : ℕ) + 1 + (j : ℕ)) * p.2 j))) ∧
    ((∀ (C : GermChart) (m : ℕ+),
        PowerSeries.coeff (m : ℕ) (EquivariantZeta.equivariantZeta C) =
          EquivariantZeta.tautological.β
              (RealConstructible.Involutive.cls (EquivariantZeta.jetObject C m)) *
            ↑(EquivariantZeta.tautological.u ^ (-((m : ℕ) * C.dim : ℕ) : ℤ)) ∧
        RealConstructible.Involutive.forget ℝ
            (RealConstructible.Involutive.cls (EquivariantZeta.jetObject C m)) =
          RealVariety.pointsBCRQuotGen ℝ (RealVariety.cls (positiveJetVarietyReal C m))) ∧
      (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
        EquivariantZeta.series EquivariantZeta.forgetful C =
          PowerSeries.map EquivariantZeta.comparison (positiveZetaTheta C hC))) ∧
    ((∀ {A : Type} [CommRing A] (β : EquivariantZeta.Realization A),
        EquivariantZeta.series β squareChart *
            (1 - PowerSeries.C (↑(β.u ^ (-2 : ℤ)) : A) * PowerSeries.X ^ 4) =
          PowerSeries.C (β.β (RealConstructible.Involutive.cls
              (RealConstructible.Involutive.twoPoints ℝ (-1))) * ↑(β.u ^ (-1 : ℤ))) *
              PowerSeries.X ^ 2 +
            PowerSeries.C (β.β 2 * ↑(β.u ^ (-2 : ℤ))) * PowerSeries.X ^ 4 ∧
        ∃ z : DaggerFinite β.u, daggerExpansion β.u z = EquivariantZeta.series β squareChart ∧
          -limitAtInfinity β.u z = β.β 2) ∧
      PowerSeries.coeff 2 (EquivariantZeta.equivariantZeta squareChart) =
        EquivariantZeta.tautological.β (RealConstructible.Involutive.cls
            (RealConstructible.Involutive.twoPoints ℝ (-1))) *
          ↑(EquivariantZeta.tautological.u⁻¹) ∧
      ∀ z : DaggerFinite EquivariantZeta.tautological.u,
        daggerExpansion EquivariantZeta.tautological.u z =
            EquivariantZeta.equivariantZeta squareChart →
          -limitAtInfinity EquivariantZeta.tautological.u z =
            EquivariantZeta.tautological.β (RealConstructible.Involutive.cls
              (RealConstructible.Involutive.twoPoints ℝ 1))) :=
  ⟨fun m hm => ⟨complexNegOneRootOfUnity_orderOf m hm,
     fun hζ => eq_complexNegOneRootOfUnity_of_orderOf_eq_two m hm hζ,
     muHatProj_negOneMuHatLift m hm,
     fun C ε => ⟨realJetNegInvolution_sq C m hm ε,
       realJetPointNegInvolution_sq C m hm ε,
       realJetMu2Action_negOne C m hm ε,
       fun σ hσ => remark_3_17_involution_eq_orderTwo_action C m hm ε σ hσ,
       remark_3_17_involution_eq_negOneMuHatLift_action C m hm ε⟩,
     fun hP ε φ => hP.schemeTruncatedArcsRealEquiv_neg m hm ε φ⟩,
   ⟨remark_3_17_Xi_eq_trivialAction,
    fun e => remark_3_17_Xi_eq_of_realFormIso e,
    remark_3_17_Xi_positiveJet_eq_trivialAction⟩,
   ⟨squareChart_etaleAtOrigin,
    fun m hm => ⟨fun {_ _ _ _} => squareChart_jets_odd_isEmpty m hm,
      squareChart_positiveJetReal_odd_isEmpty m hm,
      squareChart_positiveJet_odd_realPoints_isEmpty m hm⟩,
    fun k => ⟨⟨squareRealJetsEvenEquiv k⟩,
      ⟨squarePositiveJetRealPointsEvenEquiv k⟩,
      ⟨squareRealJetVarietyPointsEvenEquiv k⟩,
      squareRealJetsEvenEquiv_negInvolution k⟩⟩,
   ⟨fun C m => ⟨EquivariantZeta.series_coeff_pos _ C m, EquivariantZeta.forget_jetObject C m⟩,
    fun C hC => EquivariantZeta.series_forgetful C hC⟩,
   ⟨fun β => ⟨EquivariantZeta.series_square_mul β, EquivariantZeta.series_square_dagger β⟩,
    EquivariantZeta.equivariantZeta_square_coeff_two,
    fun z hz => EquivariantZeta.equivariantZeta_square_neg_limitAtInfinity z hz⟩⟩

/-! ### Section 3.4: twisted real form, negative truncated arcs, and `Z^{-1}(T)` -/

/-- **Section 3.4 (the twisted real form on `𝒳_m`, negative arcs, and the Remark 3.5 involution on
`Z^1(T)` and `Z^{-1}(T)`)**:

1. Taking the topological generator `ξ = windingRootSystem` (`ξ_m = exp(2πi/m)`), the twisted real
   structure `c ĥ(ξ)` on `𝒳_m` acts on complex jets by `a_{i,k} ↦ conj(ξ_m)^k conj(a_{i,k})`, so
   its real points are precisely the arcs `γ` satisfying `conj(γ)(ξ̄_m t) = γ(t)`.
2. The scaling `a_{i,k} ↦ exp(πi k / m) a_{i,k}` (`φ(t) = γ(e^{πi/m} t)`) defines an isomorphism of
   dihedral varieties `twist ξ (𝒳_m) ≅ 𝒳_m^{-}` intertwining `c ĥ(ξ)` with the standard real
   structure `c` and commuting with the `μ̂`-action, thereby mapping the twisted real points of
   `𝒳_m` bijectively onto the negative real arcs `f(φ) ≡ -t^m mod t^{m+1}`, `φ(0) = z`. The same
   bijection and conjugation-intertwining identity hold scheme-theoretically on `SchemeTruncatedArcs`.
3. Consequently the Remark 3.5 involution sends `[𝒳_m]` to `[𝒳_m^{-}]` in `K^{♭,δ̂} Var_ℝ` and in
   `K^{δ̂} Var_ℝ`, fixes `[𝔸]`, localizes to a ring involution `remark_3_5_involutionLoc` of
   `K^{δ̂} Var_ℝ[[𝔸]^{-1}]`, and after composing with `Ξ` sends `[𝒳_m]` to `[𝒳_m^{-1}]` in `K RVar`
   and `[𝒳_m] [𝔸]^{-md}` to `[𝒳_m^{-1}] [𝔸]^{-md}` in `K RVar[[𝔸]^{-1}]`.
4. At the level of zeta series (with `Θ`), applying `remark_3_5_involutionLoc` before `Ξ` yields
   `Z^{-1}(T)`, coincides with replacing `Θ` by `remark_3_5_involution ∘ Θ`, and applying the
   involution twice recovers the dihedral zeta series (and hence `Z^1(T)` after `Ξ`).

Lean form: the negative-zeta exchange identities in `MilnorSection3/Milnor/NegativeJets.lean` hold
for any ring homomorphism `Θ : !K RES →+* K^{δ̂} Var_ℝ` preserving `[𝔸]`, specialized below to the
canonical realization `Theta`. -/
theorem section_3_4_negative_arcs :
    (∀ (C : GermChart) (m : ℕ+),
      (∀ p : (positiveJetVariety C m).toRealForm.X.Point (K := ℂ),
        (jetDihedralComplexPointEquiv C m 1
            (RealForm.conjPoint
              (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).toRealForm p)).val =
          fun (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) =>
            (Complex.conjAe ((muHatProj m windingRootSystem).val : ℂ)) ^ (k : ℕ) *
              Complex.conjAe ((jetDihedralComplexPointEquiv C m 1 p).val i k)) ∧
      (∀ p : (positiveJetVariety C m).toRealForm.X.Point (K := ℂ),
        RealForm.conjPoint
            (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).toRealForm p = p ↔
          ∀ (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)),
            (Complex.conjAe ((muHatProj m windingRootSystem).val : ℂ)) ^ (k : ℕ) *
                Complex.conjAe ((jetDihedralComplexPointEquiv C m 1 p).val i k) =
              (jetDihedralComplexPointEquiv C m 1 p).val i k) ∧
      Nonempty (DihedralVariety.Iso
        (DihedralVariety.twist windingRootSystem (positiveJetVariety C m))
        (negativeJetVariety C m)) ∧
      (∀ p : (positiveJetVariety C m).toRealForm.X.Point (K := ℂ),
        (jetDihedralComplexPointEquiv C m (-1)
            ⟨p.val ≫ (twistedJetNegativeIso C m).rot.iso.hom, by
              change (p.val ≫ (twistedJetNegativeIso C m).rot.iso.hom) ≫
                  (negativeJetVariety C m).rot.toC = _
              rw [Category.assoc, (twistedJetNegativeIso C m).rot.overC]
              exact p.property⟩).val =
          scaleJet (halfWindingRoot m) (jetDihedralComplexPointEquiv C m 1 p).val) ∧
      Nonempty
        (RealForm.Point
            (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).toRealForm ≃
          {a : JetTuple ℝ C.ambient m // IsRealJet C m (-1) a})) ∧
    (∀ (g : SmoothGerm) (m : ℕ+),
      Nonempty (SchemeTruncatedArcs g ℂ m 1 ≃ SchemeTruncatedArcs g ℂ m (-1)) ∧
      (∀ γ : SchemeTruncatedArcs g ℂ m 1,
        schemeTruncatedArcPosToNeg g m
            (schemeTruncatedArcConj g m 1
              (schemeTruncatedArcScale g ℂ m 1 (muHatProj m windingRootSystem).val
                (by
                  have h := (muHatProj m windingRootSystem).property
                  rw [mem_rootsOfUnity] at h
                  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]) γ)) =
          schemeTruncatedArcConj g m (-1) (schemeTruncatedArcPosToNeg g m γ)) ∧
      (∀ {C : GermChart} (hP : PresentsGerm g C) (φ : SchemeTruncatedArcs g ℂ m 1),
        (hP.schemeTruncatedArcsEquiv ℂ m (-1) (schemeTruncatedArcPosToNeg g m φ)).val =
          scaleJet (halfWindingRoot m) (hP.schemeTruncatedArcsEquiv ℂ m 1 φ).val ∧
        hP.schemeTruncatedArcsComplexEquiv m (-1) (schemeTruncatedArcPosToNeg g m φ) =
          ⟨(hP.schemeTruncatedArcsComplexEquiv m 1 φ).val ≫ (twistedJetNegativeIso C m).rot.iso.hom,
            by
              change ((hP.schemeTruncatedArcsComplexEquiv m 1 φ).val ≫
                  (twistedJetNegativeIso C m).rot.iso.hom) ≫ (negativeJetVariety C m).rot.toC = _
              rw [Category.assoc, (twistedJetNegativeIso C m).rot.overC]
              exact (hP.schemeTruncatedArcsComplexEquiv m 1 φ).property⟩)) ∧
    (remark_3_5_involution dihedralAffineLineClass = dihedralAffineLineClass ∧
      Function.Involutive remark_3_5_involutionLoc ∧
      (∀ (C : GermChart) (m : ℕ+),
        remark_3_5_involutionRaw (DihedralVariety.cls (positiveJetVariety C m)) =
          DihedralVariety.cls (negativeJetVariety C m) ∧
        remark_3_5_involution (DihedralVariety.clsK (positiveJetVariety C m)) =
          DihedralVariety.clsK (negativeJetVariety C m) ∧
        Xi (remark_3_5_involution (DihedralVariety.clsK (positiveJetVariety C m))) =
          XiR (Variety.cls (negativeJetVarietyReal C m)) ∧
        XiLoc (remark_3_5_involutionLoc
            (algebraMap KDeltaHatVarR KDeltaHatVarRLoc
                (DihedralVariety.clsK (positiveJetVariety C m)) *
              ((dihedralAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KDeltaHatVarRLocˣ) :
                KDeltaHatVarRLoc))) =
          algebraMap KRVar KRVarLoc (XiR (Variety.cls (negativeJetVarietyReal C m))) *
            ((realAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KRVarLocˣ) : KRVarLoc))) ∧
    (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
      negativeZetaTheta C hC =
        positiveZeta
          ((algebraMap KRVar KRVarLoc).comp
            (Xi.comp (remark_3_5_involution.toRingHom.comp Theta.toRingHom)))
          realAffineLineUnit
          (by
            simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              Theta_reducedRESAffineClass]
            change (realAffineLineUnit : KRVarLoc) =
              algebraMap KRVar KRVarLoc (Xi (remark_3_5_involution dihedralAffineLineClass))
            rw [remark_3_5_involution_dihedralAffineLineClass,
              Xi_dihedralAffineLineClass_eq_realAffineLineClass, realAffineLineUnit_val])
          C hC ∧
      PowerSeries.map remark_3_5_involutionLoc.toRingHom
          (PowerSeries.map remark_3_5_involutionLoc.toRingHom
            (dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hC)) =
        dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hC) :=
  ⟨fun C m => ⟨jetDihedralComplexPointEquiv_twistedConj C m,
     mem_twistedJet_realPoint_iff C m,
     ⟨twistedJetNegativeIso C m⟩,
     twistedJetNegativeIso_complexPoint C m,
     ⟨twistedJetRealPointsEquiv C m⟩⟩,
   fun g m => ⟨⟨schemeTruncatedArcPosToNeg g m⟩,
     schemeTruncatedArcPosToNeg_intertwine_conj g m,
     fun hP φ => ⟨hP.schemeTruncatedArcsEquiv_posToNeg m φ,
       hP.schemeTruncatedArcsComplexEquiv_posToNeg m φ⟩⟩,
   ⟨remark_3_5_involution_dihedralAffineLineClass,
    remark_3_5_involutionLoc_involutive,
    fun C m => ⟨remark_3_5_involutionRaw_positiveJet C m,
      remark_3_5_involution_positiveJet C m,
      Xi_remark_3_5_involution_positiveJet C m,
      XiLoc_remark_3_5_involutionLoc_jet_coeff C m⟩⟩,
   fun C hC => ⟨negativeZeta_eq_positiveZeta_twisted Theta.toRingHom
      Theta_reducedRESAffineClass C hC,
     remark_3_5_involutionLoc_twice_dihedralZeta Theta.toRingHom
       Theta_reducedRESAffineClass C hC⟩⟩

/-! ### Notation 3.18 (the dagger localization `K RVar[[𝔸]^{-1}][T]_†` and limit at infinity) -/

/-- **Notation 3.18 (the dagger subring `K RVar[[𝔸]^{-1}][T]_†` and limit at infinity)**:

1. The localization `RealZetaDaggerRing = DaggerRing realAffineUnit` of `K RVar[[𝔸]^{-1}][T]` at
   the multiplicative submonoid generated by `1 − [𝔸]^a T^b` (`a ∈ ℤ`, `b ∈ ℤ^+`) embeds
   injectively as a subring of `K RVar[[𝔸]^{-1}]⟦T⟧` via `daggerExpansion realAffineUnit`,
   extending the polynomial inclusion, representing fractions `p / q` by `q · φ = p`, and having
   range precisely the `IsDagger` series.
2. The subring `DaggerFinite realAffineUnit` of dagger fractions admitting a finite limit as
   `T → ∞` consists precisely of the fractions `p / q` with `deg p ≤ deg q`, and the limit
   homomorphism `limitAtInfinity realAffineUnit : DaggerFinite realAffineUnit →+* K RVar[[𝔸]^{-1}]`
   evaluates `(p / q) ↦ p.coeff (deg q) / q.leadingCoeff`.
3. The localized real-point homomorphism `localizedXi : K^{δ̂} Var_ℝ[[𝔸]^{-1}] →+* K RVar[[𝔸]^{-1}]`
   induces a ring homomorphism `localizedXiDaggerFinite` on finite-limit dagger fractions that acts
   termwise on power-series expansions and commutes with `limitAtInfinity`.

Lean form: stated for the paper's rings `K^{δ̂} Var_ℝ[[𝔸]^{-1}]` and `K RVar[[𝔸]^{-1}]`; the
general-`(R, L)` localization, expansion, finite-limit subring, limit map, and change-of-coefficients
compatibility are proved in `MilnorSection3/Zeta/RealDagger.lean`. -/
theorem notation_3_18 :
    (Function.Injective (daggerExpansion realAffineUnit) ∧
      (∀ p : Polynomial RealAffineLocalization,
        daggerExpansion realAffineUnit (algebraMap _ RealZetaDaggerRing p) =
          (p : PowerSeries RealAffineLocalization)) ∧
      (∀ (p : Polynomial RealAffineLocalization) (q : daggerDenominators realAffineUnit)
        (φ : PowerSeries RealAffineLocalization),
        daggerExpansion realAffineUnit (IsLocalization.mk' RealZetaDaggerRing p q) = φ ↔
          ((q : Polynomial RealAffineLocalization) : PowerSeries RealAffineLocalization) * φ =
            (p : PowerSeries RealAffineLocalization)) ∧
      (∀ φ : PowerSeries RealAffineLocalization,
        φ ∈ (daggerExpansion realAffineUnit).range ↔ IsDagger realAffineUnit φ)) ∧
    ((∀ (p : Polynomial RealAffineLocalization) (q : daggerDenominators realAffineUnit),
        IsLocalization.mk' RealZetaDaggerRing p q ∈ DaggerFinite realAffineUnit ↔
          p.natDegree ≤ q.val.natDegree) ∧
      (∀ (p : Polynomial RealAffineLocalization) (q : daggerDenominators realAffineUnit)
        (hdeg : p.natDegree ≤ q.val.natDegree),
        limitAtInfinity realAffineUnit
            ⟨IsLocalization.mk' RealZetaDaggerRing p q,
              (RealDagger.mk'_mem_daggerFinite_iff realAffineUnit p q).mpr hdeg⟩ *
            q.val.leadingCoeff =
          p.coeff q.val.natDegree)) ∧
    ((∀ z : DaggerFinite dihedralAffineUnit,
        daggerExpansion realAffineUnit (localizedXiDaggerFinite z) =
          PowerSeries.map localizedXi (daggerExpansion dihedralAffineUnit z)) ∧
      (∀ z : DaggerFinite dihedralAffineUnit,
        limitAtInfinity realAffineUnit (localizedXiDaggerFinite z) =
          localizedXi (limitAtInfinity dihedralAffineUnit z))) :=
  ⟨⟨daggerExpansion_injective realAffineUnit,
    RealDagger.expansion_algebraMap realAffineUnit,
    RealDagger.expansion_mk'_iff realAffineUnit,
    mem_range_daggerExpansion_iff realAffineUnit⟩,
   ⟨RealDagger.mk'_mem_daggerFinite_iff realAffineUnit,
    RealDagger.limitAtInfinity_mk' realAffineUnit⟩,
   ⟨localizedXiDaggerFinite_expansion, localizedXiDaggerFinite_limit⟩⟩

/-! ### Theorem 3.19, equations (3.15)–(3.16), and the motivic Milnor fibre class `𝒮^1` -/

/-- **Theorem 3.19, equations (3.15)–(3.16), and the real motivic Milnor fibre class `𝒮^1`**:

1. Compatibility of RV and VF zeta series with `localizedXi`: applying `localizedXi` termwise to
   the `Θ`-series on `K μRV^db[*]` or on a `DiamondVFObject` coincides with forming the series
   directly with `Ξ ∘ Θ`, and for any zero-form `DiamondVFObject A` its `m`-th coefficient is
   `(Ξ ∘ η ∘ h_m ∘ ∫^◇)([A])`.
2. Rationality and limit at the RV and zero-form VF levels (the reduction in the proof of Theorem
   3.19): for every `x` in the natural subring (and every class modulo `J_var`), the series
   `Z(x)(T)` belongs to `K RVar[[𝔸]^{-1}][T]_†` with a finite limit at infinity whose negative is
   `(Ξ ∘ Θ ∘ 𝔼^◇)(x)`; for every zero-form `DiamondVFObject A`, `positiveZetaVFTheta A` belongs to
   `K RVar[[𝔸]^{-1}][T]_†` with `-lim_{T → ∞} Z([A])(T) = (Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇)([A])`.
3. Theorem 3.19 and equation (3.16) for the Milnor fiber: for every étale chart `(C, hC)` (and
   every smooth real germ `g` with certified chart `hP : PresentsGerm g C`), `Z^1(T)` belongs to
   `K RVar[[𝔸]^{-1}][T]_†` and `-lim_{T → ∞} Z^1(T) = (Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇)([𝒳])` in
   `K RVar[[𝔸]^{-1}]`.
4. Equation (3.15) and the unlocalized class `𝒮^1` in `K RVar` (paragraph after Theorem 3.19):
   the real motivic volume `Vol^ℝ = Ξ ∘ Θ ∘ 𝔼_b ∘ ∫` agrees on every diamond VF class with
   `Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇` already in `K RVar`; hence `𝒮^1 = positiveMotivicMilnorClass C hC` in
   `K RVar` satisfies `𝒮^1 = Vol^ℝ([𝒳]) = (Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇)([𝒳])` and maps in
   `K RVar[[𝔸]^{-1}]` to `-lim_{T → ∞} Z^1(T)`.

Lean form: stated in the paper's form with `Θ` and `Ξ ∘ Θ` (`Zeta/Theorem319Theta.lean`,
`Zeta/MilnorClassComparison.lean`). The general-`θ` forms over an arbitrary coefficient ring `R`
with unit `L = θ([𝔸])` (together with the lattice-point graph series `RealGraphSeries.graph_hasLimit`
and bounded-chart limit `RealTheorem319RV.hasLimit_proper`) are proved in
`MilnorSection3/Zeta/RealZeta.lean`, `RealGraphSeries.lean`, `RealTheorem319RV.lean`, and
`RealTheorem319.lean`. -/
theorem theorem_3_19 :
    ((∀ x : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround,
        PowerSeries.map localizedXi
            (realZeta thetaToDihedralLocalization dihedralAffineUnit x) =
          realZeta thetaToRealLocalization realAffineUnit x) ∧
      (∀ {d : ℕ} (A : DiamondVFObject closedRealLaurentKummerGround.toPaperGround d),
        positiveZetaVFTheta A =
          realZetaQuotient thetaToRealLocalization realAffineUnit realAffineUnit_eq
            (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround
              (diamondKVFClass closedRealLaurentKummerGround.toPaperGround A))) ∧
      (∀ {d : ℕ} (A : DiamondVFObject closedRealLaurentKummerGround.toPaperGround d)
        (hA : ∀ p, gammaMapValue A.form p = 1) (m : ℕ+),
        PowerSeries.coeff (m : ℕ) (positiveZetaVFTheta A) =
          localizedXi (integralAtZeroTheta m A hA))) ∧
    ((∀ x : naturalRingAll thetaToRealLocalization,
        ∃ z : DaggerFinite realAffineUnit,
          daggerExpansion realAffineUnit z =
            realZeta thetaToRealLocalization realAffineUnit x ∧
          -limitAtInfinity realAffineUnit z =
            thetaToRealLocalization
              (diamondRetraction closedRealLaurentKummerGround.toPaperGround x)) ∧
      (∀ q : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround ⧸
          relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround,
        ∃ z : DaggerFinite realAffineUnit,
          daggerExpansion realAffineUnit z =
            realZetaQuotient thetaToRealLocalization realAffineUnit realAffineUnit_eq q ∧
          -limitAtInfinity realAffineUnit z =
            thetaToRealLocalization (RealTheorem319.eulerOnQuotient q)) ∧
      (∀ {d : ℕ} (A : DiamondVFObject closedRealLaurentKummerGround.toPaperGround d)
        (_ : ∀ p, gammaMapValue A.form p = 1),
        ∃ z : DaggerFinite realAffineUnit,
          daggerExpansion realAffineUnit z = positiveZetaVFTheta A ∧
          -limitAtInfinity realAffineUnit z =
            localizedXi (thetaToDihedralLocalization
              (RealTheorem319.eulerOnQuotient
                (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround
                  (diamondKVFClass closedRealLaurentKummerGround.toPaperGround A)))))) ∧
    ((∀ (C : GermChart) (hC : C.EtaleAtOrigin),
        ∃ z : DaggerFinite realAffineUnit,
          daggerExpansion realAffineUnit z = positiveZetaTheta C hC ∧
          -limitAtInfinity realAffineUnit z =
            localizedXi (thetaToDihedralLocalization
              (RealTheorem319.eulerOnQuotient (milnorDiamondIntegral C hC)))) ∧
      (∀ (g : SmoothGerm) {C : GermChart} (hP : PresentsGerm g C),
        ∃ z : DaggerFinite realAffineUnit,
          daggerExpansion realAffineUnit z = positiveZetaTheta C hP.etaleAtOrigin ∧
          -limitAtInfinity realAffineUnit z =
            localizedXi (thetaToDihedralLocalization
              (RealTheorem319.eulerOnQuotient (milnorDiamondIntegral C hP.etaleAtOrigin))))) ∧
    (RealTheorem319.eulerOnQuotient =
        (retractionBOnQuotient closedRealLaurentKummerGround.toPaperGround).comp
          (diamondRVQuotientToOrdinary closedRealLaurentKummerGround.toPaperGround) ∧
      (∀ x : DiamondKVFRing closedRealLaurentKummerGround.toPaperGround,
        realMotivicVolume (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround x) =
          Xi (Theta (RealTheorem319.eulerOnQuotient
            (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround x)))) ∧
      (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
        positiveMotivicMilnorClass C hC =
          Xi (Theta (RealTheorem319.eulerOnQuotient (milnorDiamondIntegral C hC))) ∧
        ∀ (z : DaggerFinite realAffineUnit),
          daggerExpansion realAffineUnit z = positiveZetaTheta C hC →
          -limitAtInfinity realAffineUnit z =
            algebraMap KRVar RealAffineLocalization (positiveMotivicMilnorClass C hC))) :=
  ⟨⟨realZetaTheta_eq_specialization,
    fun A => positiveZetaVFTheta_eq_specialization A,
    fun A hA m => positiveZetaVFTheta_coeff_pos A hA m⟩,
   ⟨MotivicMilnor.Section3.theorem_3_19 thetaToRealLocalization realAffineUnit realAffineUnit_eq,
    theorem_3_19_quotient thetaToRealLocalization realAffineUnit realAffineUnit_eq,
    fun A hA => theorem_3_19_Theta_vf A hA⟩,
   ⟨theorem_3_19_Theta,
    fun g {_} hP => theorem_3_19_Theta_ofGerm g hP⟩,
   ⟨MilnorClassComparison.eulerOnQuotient_eq_bounded,
    realMotivicVolume_eq_diamond,
    fun C hC => ⟨positiveMotivicMilnorClass_eq_diamond C hC,
      positiveMotivicMilnorClass_eq_zetaLimit C hC⟩⟩⟩

/-! ### Remark 3.20 (real nonarchimedean Milnor fiber `𝒳^1` and `𝒮^1 = Vol_puR([𝒳^1])`) -/

/-- **Remark 3.20 (the real nonarchimedean Milnor fiber `𝒳^1 = 𝒳(puR)` and `𝒮^1 = Vol_puR([𝒳^1])`)**:

1. The real nonarchimedean Milnor fiber `𝒳^1` (`realMilnorVFObject C hC`) consists of the points of
   `𝒳` whose chart coordinates lie in `ℝ⟨⟨t⟩⟩` (`ambientRealPuiseuxSubfield`).
2. The unlocalized real motivic Milnor fibre class `𝒮^1` in `K RVar` can be computed directly as
   `Vol_puR([𝒳^1])`.
3. `RealPuiseux` (`ℝ⟨⟨t⟩⟩`) is a real closed field.
4. By quantifier elimination for real closed fields, `RealPuiseux` is o-minimal: every subset of the
   line definable with parameters in the language of ordered rings is a finite union of points and
   open intervals with endpoints in `RealPuiseux ∪ {±∞}`. -/
theorem remark_3_20 :
    (∀ (C : GermChart) (hC : C.EtaleAtOrigin),
      (realMilnorVFObject C hC).carrier =
        {x | x.1 ∈ milnorVFSet DiamondIntegral.Section8.Closed.ambient C ∧
          ∀ i, x.1 i ∈ ambientRealPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient} ∧
      positiveMotivicMilnorClass C hC =
        VolPuR (of (traceVFSemiringClass (realMilnorVFObject C hC)))) ∧
    IsRealClosed RealPuiseux ∧
    (RealClosedQuantifierElimination → IsOMinimalOrderedField RealPuiseux) :=
  ⟨fun C hC => ⟨realMilnorVFObject_carrier C hC, MotivicMilnor.Section3.remark_3_20 C hC⟩,
   realPuiseuxIsRealClosed,
   realPuiseux_isOMinimal⟩

/-! ### Remark 3.21 (geometric volume `Vol^ℝ_g([𝒳])`) -/

/-- **Remark 3.21 (geometric volume `Vol^ℝ_g([𝒳])`)**:

1. Replacing `𝔼_b` by `𝔼_g` scales the real motivic volume of the nonarchimedean Milnor fiber by
   `[𝔸]^{-d}`: `Vol^ℝ_g([𝒳]) = Vol^ℝ([𝒳]) [𝔸]^{-d}` in `K RVar[[𝔸]^{-1}]` (for a chart of
   dimension `C.dim` and for a smooth germ `g` of dimension `g.dim`).
2. Consequently `Vol^ℝ_g([𝒳]) [𝔸] = 𝒮^1 [𝔸]^{1-d}` for a smooth germ of dimension `d`.

Lean form: the localization used in `VolRealG` is `KRVarAffineLoc = Localization.Away krVarAffineClass`
(where `krVarAffineClass = Xi dihedralAffineClass = realAffineClass`). No literature input is used. -/
theorem remark_3_21 :
    ((∀ (C : GermChart) (hC : C.EtaleAtOrigin),
        VolRealG (RealMilnorFiber.ordinaryClass C hC) =
          algebraMap KRVar KRVarAffineLoc (VolReal (RealMilnorFiber.ordinaryClass C hC)) *
            krVarAffineInv ^ C.dim) ∧
      (∀ (g : SmoothGerm) {C : GermChart} (hP : PresentsGerm g C),
        VolRealG (RealMilnorFiber.ordinaryClass C hP.etaleAtOrigin) =
          algebraMap KRVar KRVarAffineLoc
            (VolReal (RealMilnorFiber.ordinaryClass C hP.etaleAtOrigin)) *
            krVarAffineInv ^ g.dim)) ∧
    (∀ (g : SmoothGerm) {C : GermChart} (hP : PresentsGerm g C),
      VolRealG (RealMilnorFiber.ordinaryClass C hP.etaleAtOrigin) *
          algebraMap KRVar KRVarAffineLoc krVarAffineClass =
        algebraMap KRVar KRVarAffineLoc (positiveMotivicMilnorClass C hP.etaleAtOrigin) *
          (↑(RealMilnorFiber.affineUnit ^ (1 - (g.dim : ℤ))) : KRVarAffineLoc)) :=
  ⟨⟨remark_3_21_geometricVolume,
    fun g {_} hP => remark_3_21_geometricVolume_ofGerm g hP⟩,
   fun g {_} hP => MotivicMilnor.Section3.remark_3_21 g hP⟩

/-! ### Example 3.22 (virtual Poincaré polynomial of the real Milnor fibre class) -/

/-- **Example 3.22 (virtual Poincaré polynomial evaluation, under `Section3Literature`)**:

For the class `2[{x^6 + x^2 y^2 = 1}] − [𝔾_m][{x^2 = 1}]` appearing in Example 3.22:
1. In `K RVar` (presented as `KRVar`), `[S^1] = [𝔸^1] + 1`, `[𝔸^1] = [𝔾_m] + 1`, `[{x^2 = 1}] = 2`,
   and `2[{x^6 + x^2 y^2 = 1}] − [𝔾_m][{x^2 = 1}] = 2[{x^6 + x^2 y^2 = 1}] − 2[𝔾_m]`.
2. Using `L.beta` (from `L.mccroryParusinski`) and `L.circleSingular`:
   `β(1) = 1`, `β([{a}]) = 1`, `β([S^1]) = 1 + u`, `β([𝔸^1]) = u`, `β([𝔾_m]) = u − 1`, and
   `β([{x^2 = 1}]) = 2` (writing `Polynomial.X` for `u`).
3. The compact curve `C'' = {x^6 + w^2 = 1}` is a compact nonsingular real algebraic set
   homeomorphic to `S^1`, satisfies `[C''] = [{x^2 = 1}] + [{x^6 + x^2 y^2 = 1}]` in `K RVar`,
   and hence gives `β([C'']) = 1 + u` and `β([{x^6 + x^2 y^2 = 1}]) = u − 1` (the value of the
   unit circle minus two points).
4. Consequently `β(2[{x^6 + x^2 y^2 = 1}] − [𝔾_m][{x^2 = 1}]) = β(2[{x^6 + x^2 y^2 = 1}] − 2[𝔾_m]) = 0`.

Lean form: only the virtual Poincaré polynomial evaluation of the class is recorded here; the
computation of `Vol_puR([𝒳^1])` for `f(x, y) = x^6 + x^2 y^2 + y^6` is `example_3_22` below. -/
theorem example_3_22_beta (L : Section3Literature) :
    (unitCircleClass = affineLineClass + 1 ∧
      affineLineClass = gmClass + 1 ∧
      twoPointClass = 2 ∧
      2 * example322CurveClass - gmClass * twoPointClass =
        2 * example322CurveClass - 2 * gmClass) ∧
    (L.beta 1 = 1 ∧
      (∀ {n : ℕ} (a : Fin n → ℝ),
        L.beta (VirtualPoincare.algebraicSetClass ({a} : Set (Fin n → ℝ))) = 1) ∧
      L.beta unitCircleClass = 1 + Polynomial.X ∧
      L.beta affineLineClass = Polynomial.X ∧
      L.beta gmClass = Polynomial.X - 1 ∧
      L.beta twoPointClass = 2) ∧
    (VirtualPoincare.IsCompactNonsingularAlgebraicSet example322CompactCurve ∧
      Nonempty (example322CompactCurve ≃ₜ unitCircle ℝ) ∧
      example322CompactCurveClass = twoPointClass + example322CurveClass ∧
      L.beta example322CompactCurveClass = 1 + Polynomial.X ∧
      L.beta example322CurveClass = Polynomial.X - 1) ∧
    (L.beta (2 * example322CurveClass - gmClass * twoPointClass) = 0 ∧
      L.beta (2 * example322CurveClass - 2 * gmClass) = 0) :=
  ⟨⟨unitCircleClass_eq_affineLineClass_add_one,
    affineLineClass_eq_gmClass_add_one,
    twoPointClass_eq_two,
    example322_class_eq⟩,
   ⟨beta_point L.mccroryParusinski,
    fun a => beta_singleton L.mccroryParusinski a,
    beta_unitCircle L.mccroryParusinski L.circleSingular,
    beta_affineLine L.mccroryParusinski L.circleSingular,
    beta_gm L.mccroryParusinski L.circleSingular,
    beta_twoPointSet L.mccroryParusinski⟩,
   ⟨Example322Beta.compactCurve_isCompactNonsingular,
    ⟨Example322Beta.compactCurveHomeoCircle⟩,
    Example322Beta.compactCurveClass_eq_twoPoint_add_curve,
    beta_example322CompactCurve L.mccroryParusinski L.circleSingular,
    beta_example322Curve L.mccroryParusinski L.circleSingular⟩,
   ⟨example322_beta_eq_zero L.mccroryParusinski L.circleSingular,
    example322_beta_eq_zero' L.mccroryParusinski L.circleSingular⟩⟩

/-- **Example 3.22 (full computation of the real motivic Milnor fiber `𝒮^1` and `β(𝒮^1) = 0`, under
`Section3Literature`)**:

For `f(x, y) = x^6 + x^2 y^2 + y^6` on `𝔸^2` at the origin (presented by `example322GermChart`):
1. The seven `ℝ((t))`-definable sets `A, A', B, B', C, C', D` are pairwise disjoint subsets of
   `𝒳` whose `puR`-traces partition `𝒳^1 = 𝒳(puR)`; by symmetry `[A] = [A']`, `[B] = [B']`,
   `[C] = [C']`, so `[𝒳^1] = [A] + [A'] + [B] + [B'] + [C] + [C'] + [D] = 2[A] + 2[B] + 2[C] + [D]`
   in `K VF_puR`.
2. In `K RV_puR[*]/(P − 1)` (written via `Ψ_puR` from `K RES_puR[*] ⊗ K Γ_puR[*]`), the four
   integrals are `∫_puR [A] = [{x^6 = rv(t)}]`, `∫_puR [B] = [{x^6 = rv(t)}] ⊗ [(1/3, ∞)]`,
   `∫_puR [C] = [{(x, y) ∈ (1/6)^♯ × (1/3)^♯ | x^6 + x^2 y^2 = rv(t)}]`, and (using the definable
   bijection `(x, y) ↦ (xy, y)` from `D` onto `{(x, y) ∈ ℳ^2 | rv(x^2) = rv(t), 1/6 < v(y) < 1/3}`)
   `∫_puR [D] = [{x^2 = rv(t)}] ⊗ [(1/6, 1/3)]`, with bounded Euler characteristics
   `χ_b((1/3, ∞)) = 0` and `χ_b((1/6, 1/3)) = −1`.
3. Applying `Vol_puR` gives `Vol_puR([A]) = [{x^6 = 1}]`, `Vol_puR([B]) = 0`,
   `Vol_puR([C]) = [{x^6 + x^2 y^2 = 1} ∩ 𝔾_m^2]`, and
   `Vol_puR([D]) = −[𝔾_m][{x^2 = 1}] = −2[𝔾_m]` in `K RVar`.
4. Equation (3.17) holds in `K RVar`:
   `Vol_puR([𝒳^1]) = 2 Vol_puR([A]) + 2 Vol_puR([B]) + 2 Vol_puR([C]) + Vol_puR([D])`
   `= 2[{x^6 = 1}] + 2[{x^6 + x^2 y^2 = 1} ∩ 𝔾_m^2] − [𝔾_m][{x^2 = 1}]`
   `= 2[{x^6 + x^2 y^2 = 1}] − [𝔾_m][{x^2 = 1}]`
   `= 2[{x^6 + x^2 y^2 = 1}] − 2[𝔾_m]`.
5. The real motivic Milnor class `𝒮^1` (`positiveMotivicMilnorClass`) equals `Vol_puR([𝒳^1])`, the
   constructible classes agree with the algebraic-set classes (`example322CurveRealClass =
   example322CurveClass`, `krVarTorusClass = gmClass`, `example322TwoRootsClass = twoPointClass`),
   hence `𝒮^1 = 2[{x^6 + x^2 y^2 = 1}] − 2[𝔾_m]` and `β(𝒮^1) = 0`. -/
theorem example_3_22 (L : Section3Literature) :
    (example322GermChart.EtaleAtOrigin ∧
      milnorVFSet DiamondIntegral.Section8.Closed.ambient example322GermChart =
        example328MilnorFiber closedRealLaurentKummerGround ∧
      ((∀ i : Fin 7, Examples.Example322Partition.sevenSets i ⊆
          example328MilnorFiber closedRealLaurentKummerGround) ∧
        Pairwise (fun i j => Disjoint (Examples.Example322Partition.sevenSets i)
          (Examples.Example322Partition.sevenSets j)) ∧
        (∀ q : Mixed DiamondIntegral.Section8.Closed.ambient.N 2 0,
          q ∈ example322RealMilnorFiberObj.carrier ↔
            q ∈ example322PieceA.carrier ∨ q ∈ example322PieceA'.carrier ∨
            q ∈ example322PieceB.carrier ∨ q ∈ example322PieceB'.carrier ∨
            q ∈ example322PieceC.carrier ∨ q ∈ example322PieceC'.carrier ∨
            q ∈ example322PieceD.carrier)) ∧
      (of (traceVFSemiringClass example322PieceA) = of (traceVFSemiringClass example322PieceA') ∧
        of (traceVFSemiringClass example322PieceB) = of (traceVFSemiringClass example322PieceB') ∧
        of (traceVFSemiringClass example322PieceC) = of (traceVFSemiringClass example322PieceC')) ∧
      (of (traceVFSemiringClass example322RealMilnorFiberObj) =
          of (traceVFSemiringClass example322PieceA) + of (traceVFSemiringClass example322PieceA') +
          of (traceVFSemiringClass example322PieceB) + of (traceVFSemiringClass example322PieceB') +
          of (traceVFSemiringClass example322PieceC) + of (traceVFSemiringClass example322PieceC') +
          of (traceVFSemiringClass example322PieceD) ∧
        of (traceVFSemiringClass example322RealMilnorFiberObj) =
          2 * of (traceVFSemiringClass example322PieceA) +
          2 * of (traceVFSemiringClass example322PieceB) +
          2 * of (traceVFSemiringClass example322PieceC) +
          of (traceVFSemiringClass example322PieceD))) ∧
    ((traceVFIntegral Examples.Example322Partition.M₀
          (of (traceVFSemiringClass example322PieceA)) =
          Ideal.Quotient.mk (ispIdealM Examples.Example322Partition.M₀)
            (of (traceRVSemiringClass
              (Examples.Example322Partition.M₀.rvTraceObj example322ResA.obj))) ∧
        traceVFIntegral Examples.Example322Partition.M₀
          (of (traceVFSemiringClass example322PieceA)) =
          Ideal.Quotient.mk (ispIdealM Examples.Example322Partition.M₀)
            (psiMTensorGroup Examples.Example322Partition.M₀
              (of (traceRESSemiringClass example322TraceResA) ⊗ₜ[TraceFiniteGammaGrothendieckRing
                Examples.Example322Partition.M₀]
                (1 : TraceGammaGrothendieckRing Examples.Example322Partition.M₀)))) ∧
      traceVFIntegral Examples.Example322Partition.M₀
          (of (traceVFSemiringClass example322PieceB)) =
        Ideal.Quotient.mk (ispIdealM Examples.Example322Partition.M₀)
          (psiMTensorGroup Examples.Example322Partition.M₀
            (of (traceRESSemiringClass example322TraceResA) ⊗ₜ[TraceFiniteGammaGrothendieckRing
              Examples.Example322Partition.M₀]
              of (traceGammaSemiringClass example322TraceGammaB))) ∧
      (traceVFIntegral Examples.Example322Partition.M₀
          (of (traceVFSemiringClass example322PieceC)) =
          Ideal.Quotient.mk (ispIdealM Examples.Example322Partition.M₀)
            (of (traceRVSemiringClass
              (Examples.Example322Partition.M₀.rvTraceObj example322ResC.obj))) ∧
        traceVFIntegral Examples.Example322Partition.M₀
          (of (traceVFSemiringClass example322PieceC)) =
          Ideal.Quotient.mk (ispIdealM Examples.Example322Partition.M₀)
            (psiMTensorGroup Examples.Example322Partition.M₀
              (of (traceRESSemiringClass example322TraceResC) ⊗ₜ[TraceFiniteGammaGrothendieckRing
                Examples.Example322Partition.M₀]
                (1 : TraceGammaGrothendieckRing Examples.Example322Partition.M₀)))) ∧
      Nonempty (example322PieceD ≅ example322PieceDTarget) ∧
      traceVFIntegral Examples.Example322Partition.M₀
          (of (traceVFSemiringClass example322PieceD)) =
        Ideal.Quotient.mk (ispIdealM Examples.Example322Partition.M₀)
          (psiMTensorGroup Examples.Example322Partition.M₀
            (of (traceRESSemiringClass example322TraceResD) ⊗ₜ[TraceFiniteGammaGrothendieckRing
              Examples.Example322Partition.M₀]
              of (traceGammaSemiringClass example322TraceGammaD))) ∧
      chiBM Examples.Example322Partition.M₀
          closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
          (of (traceGammaSemiringClass example322TraceGammaB)) = 0 ∧
      chiBM Examples.Example322Partition.M₀
          closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
          (of (traceGammaSemiringClass example322TraceGammaD)) = -1) ∧
    (VolPuR (of (traceVFSemiringClass example322PieceA)) = example322SixRootsClass ∧
      VolPuR (of (traceVFSemiringClass example322PieceB)) = 0 ∧
      VolPuR (of (traceVFSemiringClass example322PieceC)) = example322CurveTorusClass ∧
      VolPuR (of (traceVFSemiringClass example322PieceD)) =
        -(krVarTorusClass * example322TwoRootsClass) ∧
      VolPuR (of (traceVFSemiringClass example322PieceD)) = -(2 * krVarTorusClass)) ∧
    (VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
        2 * VolPuR (of (traceVFSemiringClass example322PieceA)) +
        2 * VolPuR (of (traceVFSemiringClass example322PieceB)) +
        2 * VolPuR (of (traceVFSemiringClass example322PieceC)) +
        VolPuR (of (traceVFSemiringClass example322PieceD)) ∧
      VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
        2 * example322SixRootsClass + 2 * example322CurveTorusClass -
          krVarTorusClass * example322TwoRootsClass ∧
      VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
        2 * example322CurveRealClass - krVarTorusClass * example322TwoRootsClass ∧
      VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
        2 * example322CurveRealClass - 2 * krVarTorusClass) ∧
    ((positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
          VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) ∧
        positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
          2 * example322CurveRealClass - krVarTorusClass * example322TwoRootsClass ∧
        positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
          2 * example322CurveRealClass - 2 * krVarTorusClass) ∧
      (example322CurveRealClass = example322CurveClass ∧
        krVarTorusClass = gmClass ∧
        example322TwoRootsClass = twoPointClass) ∧
      (positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
          2 * example322CurveClass - 2 * gmClass ∧
        L.beta (positiveMotivicMilnorClass example322GermChart example322GermChart_etale) = 0)) :=
  ⟨⟨example322GermChart_etale,
    example322MilnorVFSet_eq,
    example322_partition_realMilnor,
    example322_symmetry_classes,
    example322_realMilnor_class_decomp⟩,
   ⟨example322_integral_A,
    example322_integral_B,
    example322_integral_C,
    ⟨example322TraceBijectionD⟩,
    example322_integral_D,
    example322_chiBM_B,
    example322_chiBM_D⟩,
   ⟨example322_VolPuR_A,
    example322_VolPuR_B,
    example322_VolPuR_C,
    example322_VolPuR_D.1,
    example322_VolPuR_D.2⟩,
   example322_volPuR_eq_3_17,
   ⟨example322_positiveMotivicMilnorClass,
    ⟨example322CurveRealClass_eq_example322CurveClass,
     krVarTorusClass_eq_gmClass,
     example322TwoRootsClass_eq_twoPointClass⟩,
    MotivicMilnor.Section3.example_3_22 L⟩⟩

end MotivicMilnor.Section3.Paper
