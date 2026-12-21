import MilnorSection3.RealGround
import MilnorSection3.Trace
import MilnorSection3.TraceRetraction

/-!
# Paper statements for Section 3.1 (Specialization to henselian subfields)

This module collects the paper statements of Subsection 3.1 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin), in the numbering of the revised text, proved by direct reference to
the supporting modules `RealGround`, `Trace`, and `TraceRetraction` of `MilnorSection3`.

## Conventions

* Following `MilnorSection2`, the paper's additive value group `Γ` is written multiplicatively as
  `Values.Gamma`, so `v(t) = 1 > 0` corresponds to `1 < tGamma`, the divisible hull `ℚ ⊗ Γ(M)` is
  `{γ | ∃ d : ℕ, d ≠ 0 ∧ γ ^ d ∈ M.gamma}`, and divisibility of `Γ(M)` is written as existence of
  `n`-th roots for all `n ≠ 0`.
* In the paragraph on traces of `Γ`-valued definable maps, the paper also remarks that a piecewise
  `GL_k(ℤ)`-transformation on a set in `Γ` with constant `Γ(M)`-terms sends `M`-points into `Γ(M)`.
  In this formalization, preservation of `M`-traces under morphisms of `Γ[k]` is established
  directly for every `Γ[k]`-morphism (`HenselianSubstructure.gammaHom_mem_trace`) via functional
  closedness on `RV`-code contraction lifts, rather than through a separate piecewise
  `GL_k(ℤ)`-transformation predicate.

## Definitions recorded by reference

* **Real parameter space `S = ℝ((t))` inside the Puiseux ambient**: `RealLaurent`,
  `ComplexLaurent`, `RealPuiseux`, `ComplexPuiseux`, the inclusions
  `realLaurentToComplexLaurent`, `realLaurentToRealPuiseux`, `complexLaurentToComplexPuiseux`,
  `realPuiseuxToComplexPuiseux`, `realLaurentToComplexPuiseux`, the subfields
  `realLaurentInPuiseux`, `complexLaurentInPuiseux`, `realPuiseuxInPuiseux`, the transported
  subfields `ambientRealLaurentSubfield`, `ambientComplexLaurentSubfield`,
  `ambientRealPuiseuxSubfield`, `ambientComplexPuiseuxSubfield`, coefficientwise complex
  conjugation `puiseuxConj`, `puiseuxConjRVUnit`, `puiseuxConjRV`, `puiseuxConjLanguageEquiv`,
  `ambientPuiseuxConj`, `ambientPuiseuxRVConj`, and the real parameter grounds
  `realLaurentPaperGround`, `realLaurentKummerGround`, `closedRealLaurentPaperGround`,
  `closedRealLaurentKummerGround` (`MilnorSection3/RealGround.lean`).
* **The element `t^{1/2} ∈ ℝ⟨⟨t⟩⟩`**: `ambientRealPuiseuxHalf` (`MilnorSection3/Trace.lean`).
* **Substructures `M ⊇ S` with `rv` surjective, and henselian substructures**:
  `TraceSubstructure`, `HenselianSubstructure`, `PaperGround.selfHenselianSubstructure`,
  `realPuiseuxTraceSubstructure`, `realPuiseuxHenselianSubstructure`,
  `closedRealPuiseuxHenselianSubstructure`, `complexLaurentTraceSubstructure`,
  `complexLaurentHenselianSubstructure`, `closedComplexLaurentHenselianSubstructure`,
  `closedPuiseuxSelfHenselianSubstructure` (`MilnorSection3/Trace.lean`).
* **Traces `X(M)` and divisible hull `ℚ ⊗ Γ(M)`**: `TraceSubstructure.vfPoints`,
  `TraceSubstructure.rvPoints`, `TraceSubstructure.mixedPoints`, `TraceSubstructure.gammaPoints`,
  `TraceSubstructure.trace`, `TraceSubstructure.vfTrace`, `TraceSubstructure.rvTrace`,
  `TraceSubstructure.gammaTrace`, `TraceSubstructure.divisibleHull` (`MilnorSection3/Trace.lean`).
* **Definition 3.1 (`M`-constructible categories)**: `TraceRVObj`, `TraceRVHom`,
  `HenselianSubstructure.rvTraceObj`, `HenselianSubstructure.rvTraceFunctor`, `TraceVFObj`,
  `TraceVFHom`, `traceVFDimProperty`, `TraceVFDimObj`, `HenselianSubstructure.vfTraceObj`,
  `HenselianSubstructure.vfTraceFunctor`, `traceResProperty`, `TraceRESObj`,
  `HenselianSubstructure.resTraceObj`, `HenselianSubstructure.resTraceFunctor`, `TraceGammaObj`,
  `TraceGammaHom`, `HenselianSubstructure.gammaTraceObj`, `HenselianSubstructure.gammaTraceFunctor`
  (`MilnorSection3/Trace.lean`), together with `TraceFiniteGammaObj`,
  `HenselianSubstructure.finiteGammaTraceObj`, `HenselianSubstructure.finiteGammaTraceFunctor`
  (`MilnorSection3/TraceRetraction.lean`).
* **`M`-constructible Grothendieck semirings, rings, and congruences `F_M`, `R_M`, `G_M`**:
  `TraceVFPositiveSemiring`, `TraceVFGrothendieckRing`, `traceVFSemiringClass`, `vfTraceHom`,
  `vfTraceRingHom`, `vfTraceCongruence`, `vfTraceQuotientEquiv`, `vfTraceRingQuotientEquiv`,
  `TraceRVPositiveSemiring`, `TraceRVGrothendieckRing`, `traceRVSemiringClass`, `rvTraceHom`,
  `rvTraceRingHom`, `rvTraceCongruence`, `rvTraceQuotientEquiv`, `rvTraceRingQuotientEquiv`,
  `TraceGammaPositiveSemiring`, `TraceGammaGrothendieckRing`, `traceGammaSemiringClass`,
  `gammaTraceHom`, `gammaTraceRingHom`, `gammaTraceCongruence`, `gammaTraceQuotientEquiv`,
  `gammaTraceRingQuotientEquiv`, `TraceRESPositiveSemiring`, `TraceRESGrothendieckRing`,
  `traceRESSemiringClass`, `resToRVSemiring`, `resTraceToRV`, `resTraceHom`, `resTraceCongruence`,
  `resTraceQuotientEquiv`, `reducedRESTraceIdeal`, `ReducedRESTraceRing`
  (`MilnorSection3/Trace.lean`), and `TraceFiniteGammaPositiveSemiring`,
  `TraceFiniteGammaGrothendieckRing`, `finiteGammaTraceHom`, `resTraceRingHom`,
  `reducedRESTraceQuotient`, `ReducedRESTraceAffineLoc`, `ReducedRESTracePointLoc`,
  `reducedRESAffineLocTraceHom`, `reducedRESTracePointLocEquiv`
  (`MilnorSection3/TraceRetraction.lean`).
* **Descended lifting, special congruence, and motivic integral `∫_M`**: `liftMapM`, `rvOneClassM`,
  `rvPositiveClassM`, `ispM`, `rvPrincipalPM`, `ispIdealM`, `rvQuotientPositiveTraceHom`,
  `rvQuotientTraceRingHom`, `traceVFPositiveIntegral`, `traceVFIntegral`
  (`MilnorSection3/Trace.lean`).
* **Tensor congruence `R_M ⊗ G_M`, map `Ψ_M`, divisible `Γ(M)`, and retractions `χ_{b,M}`, `χ_{g,M}`,
  `𝔼_{b,M}`, `𝔼_{g,M}`**: `TraceUnmeasuredPositiveTensor`, `TraceUnmeasuredGroupTensor`,
  `tensorTraceCongruence`, `tensorTraceQuotientEquiv`, `psiMTensor`, `psiM`, `psiMQuotient`,
  `psiMGroup`, `psiMTensorGroup`, `TraceSubstructure.HasDivisibleGamma`,
  `HenselianSubstructure.HasDivisibleGamma`, `chiBM`, `chiGM`, `retractionBM_ring`,
  `retractionGM_ring`, `retractionBM`, `retractionBMPointLoc`, `retractionGM`,
  `traceRESDegreeSubgroup`, `traceGammaDegreeSubgroup` (`MilnorSection3/TraceRetraction.lean`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2
open MotivicMilnor.Section3

namespace MotivicMilnor.Section3.Paper

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]

/-! ### Opening of Section 3.1: `S = ℝ((t))` inside `ℂ⟨⟨t⟩⟩` and `U` -/

/-- **Opening of Section 3.1 (the real parameter space `S = ℝ((t))` inside `ℂ⟨⟨t⟩⟩` and `U`)**:

For any saturated Puiseux ambient `A` (and in particular the fixed closed ambient
`DiamondIntegral.Section8.Closed.ambient`), the four formal series fields satisfy the strict
inclusions `ℝ((t)) ⊊ ℂ((t)) ⊊ ℂ⟨⟨t⟩⟩` and `ℝ((t)) ⊊ ℝ⟨⟨t⟩⟩ ⊊ ℂ⟨⟨t⟩⟩` with intersection
`ℝ((t)) = ℂ((t)) ∩ ℝ⟨⟨t⟩⟩`, both inside `ℂ⟨⟨t⟩⟩` and transported into `VF(U)`. Coefficientwise
complex conjugation on `ℂ⟨⟨t⟩⟩` is a valuation-preserving field automorphism of order `2` whose
fixed field is `ℝ⟨⟨t⟩⟩`, inducing an order-`2` action on `RV(ℂ⟨⟨t⟩⟩)` compatible with `rv`. The
real parameter substructure `ℝ((t))` gives a `KummerGround` strictly contained in the `ℂ((t))`
ground, with the same value group `ℤ` and with every `ℝ((t))`-definable set also
`ℂ((t))`-definable.

Lean form: the value group `Γ` is written multiplicatively, and the ambient saturated model `U` is
instantiated by an arbitrary `PuiseuxAmbient A` together with the concrete closed instance
`closedRealLaurentKummerGround`. -/
theorem section_3_1_real_ground (A : PuiseuxAmbient) :
    (realLaurentInPuiseux < complexLaurentInPuiseux ∧
      complexLaurentInPuiseux < (⊤ : Subfield ComplexPuiseux) ∧
      realLaurentInPuiseux < realPuiseuxInPuiseux ∧
      realPuiseuxInPuiseux < (⊤ : Subfield ComplexPuiseux) ∧
      realLaurentInPuiseux = complexLaurentInPuiseux ⊓ realPuiseuxInPuiseux) ∧
    (ambientRealLaurentSubfield A < ambientComplexLaurentSubfield A ∧
      ambientComplexLaurentSubfield A < ambientComplexPuiseuxSubfield A ∧
      ambientRealLaurentSubfield A < ambientRealPuiseuxSubfield A ∧
      ambientRealPuiseuxSubfield A < ambientComplexPuiseuxSubfield A ∧
      ambientRealLaurentSubfield A =
        ambientComplexLaurentSubfield A ⊓ ambientRealPuiseuxSubfield A) ∧
    (orderOf (puiseuxConj : RingAut ComplexPuiseux) = 2 ∧
      (∀ f : ComplexPuiseux, puiseuxConj f = f ↔ f ∈ realPuiseuxInPuiseux) ∧
      (∀ f : ComplexPuiseux, puiseuxValuation ℂ (puiseuxConj f) = puiseuxValuation ℂ f) ∧
      (∀ f : ComplexPuiseux,
        puiseuxConjRV (RVCalc.rv (puiseuxValuation ℂ) f) =
          RVCalc.rv (puiseuxValuation ℂ) (puiseuxConj f))) ∧
    ((realLaurentKummerGround A).S < (puiseuxPaperGround A).S ∧
      (realLaurentKummerGround A).gamma = (puiseuxPaperGround A).gamma ∧
      (∀ {α : Type} {X : Set (α → A.N)},
        ((realLaurentKummerGround A).S : Set A.N).Definable LRV X →
        ((puiseuxPaperGround A).S : Set A.N).Definable LRV X) ∧
      closedRealLaurentKummerGround.S < closedPuiseuxPaperGround.S) :=
  ⟨⟨realLaurentInPuiseux_lt_complexLaurentInPuiseux,
    complexLaurentInPuiseux_lt_top,
    realLaurentInPuiseux_lt_realPuiseuxInPuiseux,
    realPuiseuxInPuiseux_lt_top,
    realLaurentInPuiseux_eq_inf⟩,
   ⟨ambientRealLaurentSubfield_lt_complexLaurent A,
    ambientComplexLaurentSubfield_lt_complexPuiseux A,
    ambientRealLaurentSubfield_lt_realPuiseux A,
    ambientRealPuiseuxSubfield_lt_complexPuiseux A,
    ambientRealLaurentSubfield_eq_inf A⟩,
   ⟨puiseuxConj_orderOf,
    puiseuxConj_fixed_iff,
    puiseuxConj_valuation,
    puiseuxConjRV_rv⟩,
   ⟨realLaurentKummerGround_S_lt_puiseux A,
    realLaurentKummerGround_gamma_eq_complex A,
    fun hX => realDefinable_to_complexDefinable A hX,
    closedRealLaurent_S_lt_closedPuiseux⟩⟩

/-! ### Opening remark of Section 3.1: why `S` cannot be taken to be `ℝ⟨⟨t⟩⟩` -/

/-- **Opening remark of Section 3.1 (elements of `ℝ⟨⟨t⟩⟩` are not definable in `U` over `ℝ((t))`)**:

Although every element of `ℝ⟨⟨t⟩⟩` is definable over `ℝ((t))` inside `ℝ⟨⟨t⟩⟩` (using the ordering,
which is definable via squares), elements of `ℝ⟨⟨t⟩⟩ \ ℝ((t))` are in general not definable over
`ℝ((t))` in the ambient ACVF model `U` and not quantifier-free definable over `ℝ((t))` in `ℝ⟨⟨t⟩⟩`.
Explicitly, the positive square root `t^{1/2}` lies in `ℝ⟨⟨t⟩⟩ \ ℝ((t))`, is cut out in `ℝ⟨⟨t⟩⟩` by
the first-order condition `x² = t ∧ ∃ y ∈ ℝ⟨⟨t⟩⟩, y² = x`, does not belong to `dcl(ℝ((t)))` in `U`,
and is not defined in `ℝ⟨⟨t⟩⟩` by any quantifier-free `LRV`-formula with parameters in `ℝ((t))`.

Lean form: stated uniformly for any `PuiseuxAmbient A` using `ambientRealPuiseuxHalf A`. -/
theorem section_3_1_puR_not_base (A : PuiseuxAmbient) :
    ambientRealPuiseuxHalf A ∈ ambientRealPuiseuxSubfield A ∧
    ambientRealPuiseuxHalf A ∉ ambientRealLaurentSubfield A ∧
    (∀ x : ambientRealPuiseuxSubfield A,
      (x.val ^ 2 = (realLaurentKummerGround A).uniformizer.val ∧
        ∃ y : ambientRealPuiseuxSubfield A, y.val ^ 2 = x.val) ↔
        x.val = ambientRealPuiseuxHalf A) ∧
    (ambientRealPuiseuxHalf A).val ∉
      definableClosure ((realLaurentKummerGround A).S : Set A.N) ∧
    (∀ (φ : LRV.BoundedFormula ((realLaurentKummerGround A).S : Set A.N) 1),
      φ.IsQF →
      ¬ (∀ x : (realPuiseuxHenselianSubstructure A).sub,
          φ.Realize (fun p => ⟨p.val, (realPuiseuxHenselianSubstructure A).S_subset p.property⟩) ![x] ↔
            x.val = (ambientRealPuiseuxHalf A).val)) :=
  ⟨ambientRealPuiseuxHalf_mem_realPuiseux A,
   ambientRealPuiseuxHalf_not_mem_realLaurent A,
   realPuiseux_half_definable_in_realPuiseux A,
   realPuiseux_half_not_definable_in_U A,
   realPuiseux_half_not_qf_definable_in_realPuiseux A⟩

/-! ### Opening of Section 3.1: traces `X(M)` and definable functions into `Γ` -/

/-- **Opening of Section 3.1 (traces, quantifier-free definability in `M`, and maps into `Γ`)**:

For any substructure `M ⊇ S` of `U` in which `rv` is surjective:
1. The trace `X(M) = X ∩ (VF(M)^n × RV(M)^m)` of any `S`-definable set `X ⊆ VF^n × RV^m` is
   quantifier-free definable in `M` with parameters from `S`.
2. For any `S`-definable function `f : X → Γ`, the image of `X(M)` lies in the divisible hull
   `ℚ ⊗ Γ(M)` of `Γ(M)`.
3. In the example `M = ℂ((t))`, an element `γ ∈ Γ` is `ℂ((t))`-definable if and only if it belongs
   to `ℚ ⊗ Γ(ℂ((t))) = ℚ`, and over `S = ℝ((t))` there exists a definable function `f : X → Γ`
   taking a point of `X(ℂ((t)))` outside `Γ(ℂ((t)))`.

Lean form: `Γ` is written multiplicatively, so `ℚ ⊗ Γ(M)` is `M.divisibleHull`. The remark on
piecewise `GL_k(ℤ)`-transformations with constant `Γ(M)`-terms is replaced at the category level
by `HenselianSubstructure.gammaHom_mem_trace` (included in
`section_3_1_henselian_and_functional_closedness`). -/
theorem section_3_1_traces (P : PaperGround U) (M : TraceSubstructure P) :
    (∀ {n m : ℕ} (X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n m)),
      ∃ (k : ℕ) (p : Fin k → M.sub) (ψ : LRV.BoundedFormula (Fin k) (n + m)),
        ψ.IsQF ∧
        (∀ i, (p i).val ∈ P.S) ∧
        ∀ (x : Fin n → VF U) (t : Fin m → CanonicalRV.RVSort U)
          (hx : ∀ i, (x i).val ∈ M.sub) (ht : ∀ j, (t j).val ∈ M.sub),
          (x, t) ∈ M.trace X.carrier ↔
            ψ.Realize p (Fin.append (fun i => ⟨(x i).val, hx i⟩) (fun j => ⟨(t j).val, ht j⟩))) ∧
    (∀ {n m : ℕ} (X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n m))
      (f : GammaGroundMap X (GammaGroundDefSet.univ P.hc P.B_Γ (volumeGammaSpace P.hc)))
      (a : X), a.val ∈ M.mixedPoints n m → (f a).val ∈ M.divisibleHull) ∧
    (∀ γ : Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N),
      GammaDefinableClosureAtBase closedPuiseuxPaperGround.BT γ ↔
        ∃ q : ℚ, γ = Trace.ambientPuiseuxGamma DiamondIntegral.Section8.Closed.ambient q) ∧
    (let P₀ := closedRealLaurentKummerGround.toPaperGround
     let M₀ := closedComplexLaurentHenselianSubstructure.toTraceSubstructure
     ∃ (X : GammaGroundDefSet P₀.hc P₀.B_Γ
          (rawMixedSpace (M := DiamondIntegral.Section8.Closed.ambient.N) 1 0))
       (f : GammaGroundMap X (GammaGroundDefSet.univ P₀.hc P₀.B_Γ (volumeGammaSpace P₀.hc)))
       (a : X),
       a.val ∈ M₀.mixedPoints 1 0 ∧ (f a).val ∉ M₀.gamma) :=
  ⟨fun X => trace_isQF_definable_in_sub M X,
   fun X f a ha => gammaMap_image_trace_subset_divisibleHull M X f a ha,
   complexLaurent_gamma_definable_iff_rational,
   exists_gammaMap_image_trace_not_subset_gamma⟩

/-! ### Opening of Section 3.1: henselianity, functional closedness, and `x ↦ x²` -/

/-- **Opening of Section 3.1 (henselianity, functional closedness, and non-constructible images)**:

1. For a VF-generated substructure `M` (with nontrivial value group, automatic when `M ⊇ S`),
   henselianity of `(VF(M), O(M))` is equivalent to definable closedness (`dcl M = M`) together
   with nontriviality of `Γ(M)`.
2. Every henselian substructure `M ⊇ S` is functionally closed: any definable function `f : X → Y`
   without `Γ`-coordinates satisfies `f(X(M)) ⊆ Y(M)`, every definable bijection restricts to a
   bijection `X(M) ≃ Y(M)`, and every `Γ[k]`-morphism preserves `M`-traces.
3. By C-minimality, on a punctured valuation ball around `0`, every definable subset of `VF` is
   either disjoint from it or contains all of it.
4. For `M = ℝ⟨⟨t⟩⟩`, squaring `x ↦ x²` on `VF(ℝ⟨⟨t⟩⟩)` has image `{x ∈ ℝ⟨⟨t⟩⟩ | 0 ≤ x}`, which
   fails to be constructible (it is not the `M`-trace of any definable subset of `VF`).

Lean form: in clause (1), Mathlib's `HenselianLocalRing` holds vacuously for trivially valued
fields, so nontriviality of `Γ` is stated explicitly for general substructures and holds
automatically for `TraceSubstructure P`. -/
theorem section_3_1_henselian_and_functional_closedness (P : PaperGround U) :
    (∀ (sub : LRV.Substructure U) (B : VFGeneratedFieldBase sub),
      (HenselianLocalRing (P.v.comap B.field.subtype).valuationSubring ∧
        Nontrivial (vfFieldGamma B.field)) ↔
      (definableClosure (sub : Set U) = (sub : Set U) ∧
        Nontrivial (vfFieldGamma B.field))) ∧
    (∀ M : TraceSubstructure P,
      HenselianLocalRing (P.v.comap M.field.subtype).valuationSubring ↔
        definableClosure (M.sub : Set U) = (M.sub : Set U) ∧ Nontrivial M.gamma) ∧
    (∀ M : HenselianSubstructure P,
      SpecialTransformations.Section6.FunctionallyClosed (L := LRV) (M.sub : Set U) ∧
      (∀ {n₁ m₁ n₂ m₂ : ℕ}
        {X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₁ m₁)}
        {Y : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₂ m₂)}
        (f : GammaGroundMap X Y),
        (fun a : X => (f a).val) '' {a : X | a.val ∈ M.trace X.carrier} ⊆ M.trace Y.carrier) ∧
      (∀ {n₁ m₁ n₂ m₂ : ℕ}
        {X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₁ m₁)}
        {Y : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₂ m₂)}
        (_ : GammaGroundBijection X Y),
        Nonempty (M.trace X.carrier ≃ M.trace Y.carrier)) ∧
      (∀ {k : ℕ} {A B : GammaGroundGammaObject P.hc P.B_Γ k}
        (F : GammaGroundGammaHom A B) (a : A.Carrier),
        a.2.val ∈ M.gammaPoints k → (F.bijection.equiv a).2.val ∈ M.gammaPoints k)) ∧
    (∀ (A : Set U) (D : Set (VF U)), A.Definable₁ LRV (Subtype.val '' D) →
      ∃ γ : P.G, 0 < γ ∧
        ((∀ x : VF U, x ≠ 0 → P.v x < γ → x ∈ D) ∨
          (∀ x : VF U, x ≠ 0 → P.v x < γ → x ∉ D))) ∧
    (∀ (A : PuiseuxAmbient) (y : RealPuiseux),
      (∃ x : ambientRealPuiseuxSubfield A, (x.val ^ 2 : VF A.N) = ambientRealPuiseuxHom A y) ↔
        Trace.realPuiseuxNonneg y) ∧
    (let A := DiamondIntegral.Section8.Closed.ambient
     let P₀ := closedRealLaurentKummerGround.toPaperGround
     let M₀ := closedRealPuiseuxHenselianSubstructure
     ∃ f : GammaGroundMap (GammaGroundDefSet.univ P₀.hc P₀.B_Γ (rawVFSpace (M := A.N) 1))
         (GammaGroundDefSet.univ P₀.hc P₀.B_Γ (rawVFSpace (M := A.N) 1)),
       (∀ x, (f x).val 0 = (x.val 0) ^ 2) ∧
       ¬ ∃ D : GammaGroundDefSet P₀.hc P₀.B_Γ (rawVFSpace (M := A.N) 1),
           M₀.vfTrace D.carrier = (fun x : Fin 1 → VF A.N => fun _ => (x 0) ^ 2) '' M₀.vfPoints 1) :=
  ⟨henselian_and_nontrivial_gamma_iff_dcl_closed P,
   henselian_iff_dcl_closed_and_nontrivial_gamma,
   fun M => ⟨M.functionallyClosed,
     fun f => M.map_trace_subset f,
     fun F => ⟨M.traceEquivOfMixedBijection F⟩,
     fun F a ha => M.gammaHom_mem_trace F a ha⟩,
   definable_vf_contains_or_omits_near_zero P,
   realPuiseux_sq_image_eq_nonneg,
   realPuiseux_sq_image_not_constructible⟩

/-! ### Definition 3.1 (`M`-constructible categories) -/

/-- **Definition 3.1 (`M`-constructible categories `RV_M[k]`, `VF_M = ⋃_k VF_M[k]`, `RES_M[k]`,
`Γ_M[k]`)**:

For a henselian substructure `M ⊇ S`:
1. Every object of `RV_M[k]`, `VF_M`, or `Γ_M[k]` is the `M`-trace of an object of `RV[k]`, `VF_*`,
   or `Γ[k]` respectively; the subcategories `VF_M[k]` are nested and exhaust `VF_M`.
2. In each of `RV_M[k]`, `VF_M`, `VF_M[k]`, `RES_M[k]`, and `Γ_M[k]`, a bijection between traces
   `U(M) ≃ V(M)` is a morphism if and only if it is the restriction to `U(M)` of an ambient morphism
   `F : U' ⟶ V'` between definable subsets `U(M) ⊆ U' ⊆ U` and `V(M) ⊆ V' ⊆ V`.
3. There need not be any ambient morphism between `U` and `V` themselves: for `S = ℝ((t))` and
   `M = ℝ⟨⟨t⟩⟩`, there exist objects of `RV[1]` (and of `VF_*`) with isomorphic traces in `M` that
   are not isomorphic in `RV[1]` (respectively `VF_*`). -/
theorem definition_3_1 (P : PaperGround U) (M : HenselianSubstructure P) :
    (∀ (k : ℕ) (T : TraceRVObj M k), ∃ V : GammaGroundRVObject P.hc P.B_Γ k, M.rvTraceObj V = T) ∧
    (∀ T : TraceVFObj M, ∃ A : GammaGroundFiniteVFObject P.hc P.B_Γ, M.vfTraceObj A = T) ∧
    (∀ (k l : ℕ), k ≤ l → traceVFDimProperty M k ≤ traceVFDimProperty M l) ∧
    (∀ T : TraceVFObj M, traceVFDimProperty M T.vfArity T) ∧
    (∀ (k : ℕ) (T : TraceGammaObj M k),
      ∃ A : GammaGroundGammaObject P.hc P.B_Γ k, M.gammaTraceObj A = T) ∧
    (∀ {k : ℕ} (V₁ V₂ : GammaGroundRVObject P.hc P.B_Γ k)
      (e : (M.rvTraceObj V₁).carrier ≃ (M.rvTraceObj V₂).carrier),
      (∃ f : M.rvTraceObj V₁ ⟶ M.rvTraceObj V₂, f.toEquiv = e) ↔
        ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V₁.arity))
          (V' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V₂.arity))
          (hU'_sub : U'.carrier ⊆ V₁.domain.carrier) (hV'_sub : V'.carrier ⊆ V₂.domain.carrier)
          (hU'_tr : M.rvTrace V₁.domain.carrier ⊆ U'.carrier)
          (_ : M.rvTrace V₂.domain.carrier ⊆ V'.carrier)
          (F : V₁.restrict U' hU'_sub ⟶ V₂.restrict V' hV'_sub),
          ∀ a : (M.rvTraceObj V₁).carrier, (F.map ⟨a.val, hU'_tr a.property⟩).val = (e a).val) ∧
    (∀ (A B : GammaGroundFiniteVFObject P.hc P.B_Γ)
      (e : (M.vfTraceObj A).carrier ≃ (M.vfTraceObj B).carrier),
      (∃ f : M.vfTraceObj A ⟶ M.vfTraceObj B, f.toEquiv = e) ↔
        ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) A.vfArity A.rvArity))
          (V' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) B.vfArity B.rvArity))
          (hU'_sub : U'.carrier ⊆ A.domain.carrier) (hV'_sub : V'.carrier ⊆ B.domain.carrier)
          (hU'_tr : M.trace A.domain.carrier ⊆ U'.carrier)
          (_ : M.trace B.domain.carrier ⊆ V'.carrier)
          (F : A.restrict U' hU'_sub ⟶ B.restrict V' hV'_sub),
          ∀ a : (M.vfTraceObj A).carrier, (F.map ⟨a.val, hU'_tr a.property⟩).val = (e a).val) ∧
    (∀ k : ℕ,
      letI := P.valued
      ∀ (A B : GammaGroundVFObject P.hc P.B_Γ k)
        (e : (M.vfTraceObj (GammaGroundFiniteVFObject.ofBound A)).carrier ≃
          (M.vfTraceObj (GammaGroundFiniteVFObject.ofBound B)).carrier),
        (∃ f : (⟨M.vfTraceObj (GammaGroundFiniteVFObject.ofBound A), ⟨A, rfl⟩⟩ :
            TraceVFDimObj M k) ⟶
            ⟨M.vfTraceObj (GammaGroundFiniteVFObject.ofBound B), ⟨B, rfl⟩⟩, f.hom.toEquiv = e) ↔
          ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) A.vfArity A.rvArity))
            (V' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) B.vfArity B.rvArity))
            (hU'_sub : U'.carrier ⊆ A.domain.carrier) (hV'_sub : V'.carrier ⊆ B.domain.carrier)
            (hU'_tr : M.trace A.domain.carrier ⊆ U'.carrier)
            (_ : M.trace B.domain.carrier ⊆ V'.carrier)
            (F : A.restrict U' hU'_sub ⟶ B.restrict V' hV'_sub),
            ∀ a : (M.vfTraceObj (GammaGroundFiniteVFObject.ofBound A)).carrier,
              (F.map ⟨a.val, hU'_tr a.property⟩).val = (e a).val) ∧
    (∀ {k : ℕ} (V₁ V₂ : GammaGroundRESObject P.hc P.B_Γ k)
      (e : (M.resTraceObj V₁).obj.carrier ≃ (M.resTraceObj V₂).obj.carrier),
      (∃ f : M.resTraceObj V₁ ⟶ M.resTraceObj V₂, f.hom.toEquiv = e) ↔
        ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V₁.obj.arity))
          (V' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V₂.obj.arity))
          (hU'_sub : U'.carrier ⊆ V₁.obj.domain.carrier)
          (hV'_sub : V'.carrier ⊆ V₂.obj.domain.carrier)
          (hU'_tr : M.rvTrace V₁.obj.domain.carrier ⊆ U'.carrier)
          (_ : M.rvTrace V₂.obj.domain.carrier ⊆ V'.carrier)
          (F : V₁.restrict U' hU'_sub ⟶ V₂.restrict V' hV'_sub),
          ∀ a : (M.resTraceObj V₁).obj.carrier,
            (F.hom.map ⟨a.val, hU'_tr a.property⟩).val = (e a).val) ∧
    (∀ {k : ℕ} (A B : GammaGroundGammaObject P.hc P.B_Γ k)
      (e : (M.gammaTraceObj A).Carrier ≃ (M.gammaTraceObj B).Carrier),
      (∃ f : M.gammaTraceObj A ⟶ M.gammaTraceObj B, f.toEquiv = e) ↔
        ∃ (X : Fin A.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
          (Y : Fin B.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
          (_ : ∀ i, (X i).carrier ⊆ (A.piece i).carrier)
          (_ : ∀ j, (Y j).carrier ⊆ (B.piece j).carrier)
          (hX_tr : ∀ i, M.gammaTrace (A.piece i).carrier ⊆ (X i).carrier)
          (_ : ∀ j, M.gammaTrace (B.piece j).carrier ⊆ (Y j).carrier)
          (F : A.restrict X ⟶ B.restrict Y),
          ∀ a : (M.gammaTraceObj A).Carrier,
            let fa := F.bijection.equiv ⟨a.1, ⟨a.2.val, hX_tr a.1 a.2.property⟩⟩
            fa.1 = (e a).1 ∧ fa.2.val = (e a).2.val) ∧
    (let P₀ := closedRealLaurentKummerGround.toPaperGround
     let M₀ := closedRealPuiseuxHenselianSubstructure
     (∃ U₀ V₀ : GammaGroundRVObject P₀.hc P₀.B_Γ 1,
        Nonempty (M₀.rvTraceObj U₀ ≅ M₀.rvTraceObj V₀) ∧ IsEmpty (U₀ ≅ V₀)) ∧
     (∃ A₀ B₀ : GammaGroundFiniteVFObject P₀.hc P₀.B_Γ,
        Nonempty (M₀.vfTraceObj A₀ ≅ M₀.vfTraceObj B₀) ∧ IsEmpty (A₀ ≅ B₀))) :=
  ⟨fun _ T => T.exists_lift,
   fun T => T.exists_lift,
   fun _ _ hkl => traceVFDimProperty_mono M hkl,
   traceVFObj_mem_dim M,
   fun _ T => T.exists_lift,
   fun V₁ V₂ e => traceRVHom_iff_exists_restriction M V₁ V₂ e,
   traceVFHom_iff_exists_restriction M,
   traceVFDimHom_iff_exists_restriction M,
   fun V₁ V₂ e => traceRESHom_iff_exists_restriction M V₁ V₂ e,
   fun A B e => traceGammaHom_iff_exists_restriction M A B e,
   ⟨exists_iso_traceRV_not_iso_RV, exists_iso_traceVF_not_iso_VF⟩⟩

/-! ### Congruences `F_M`, `R_M`, `G_M` and quotient isomorphisms -/

/-- **Congruences `F_M`, `R_M`, `G_M` and quotient isomorphisms (paragraph after Definition 3.1)**:

Because `M` is functionally closed, taking `M`-traces induces surjective semiring homomorphisms
from `K₊VF_*`, `K₊RV[*]`, `K₊Γ[*]`, and `K₊RES[*]` onto their `M`-constructible counterparts, with
kernel congruences `F_M`, `R_M`, `G_M`, and the restriction of `R_M` to `K₊RES[*]`. In particular,
`F_M` relates `[A]` and `[B]` precisely when `[A(M)] = [B(M)]` in `K₊VF_M`, the congruence on
`K₊RES[*]` is the pullback of `R_M` along `K₊RES[*] ↪ K₊RV[*]`, and passing to quotients gives
semiring isomorphisms `K₊VF_M ≃+* K₊VF_* / F_M`, `K₊RV_M[*] ≃+* K₊RV[*] / R_M`,
`K₊Γ_M[*] ≃+* K₊Γ[*] / G_M`, and `K₊RES_M[*] ≃+* K₊RES[*] / R_M` (together with their groupified
ring-quotient versions). -/
theorem section_3_1_trace_congruences (P : PaperGround U) (M : HenselianSubstructure P) :
    (∀ A B : GammaGroundFiniteVFObject P.hc P.B_Γ,
      vfTraceCongruence M (gammaGroundVFSemiringClass A) (gammaGroundVFSemiringClass B) ↔
        traceVFSemiringClass (M.vfTraceObj A) = traceVFSemiringClass (M.vfTraceObj B)) ∧
    Function.Surjective (vfTraceHom M) ∧
    Nonempty (TraceVFPositiveSemiring M ≃+* (vfTraceCongruence M).Quotient) ∧
    Nonempty (TraceVFGrothendieckRing M ≃+*
      GammaGroundVFGrothendieckRing P.hc P.B_Γ ⧸
        relationIdeal (fun x y => vfTraceCongruence M x y)) ∧
    Function.Surjective (rvTraceHom M) ∧
    Nonempty (TraceRVPositiveSemiring M ≃+* (rvTraceCongruence M).Quotient) ∧
    Nonempty (TraceRVGrothendieckRing M ≃+*
      GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸
        relationIdeal (fun x y => rvTraceCongruence M x y)) ∧
    Function.Surjective (gammaTraceHom M) ∧
    Nonempty (TraceGammaPositiveSemiring M ≃+* (gammaTraceCongruence M).Quotient) ∧
    Nonempty (TraceGammaGrothendieckRing M ≃+*
      GammaGroundGammaGrothendieckRing P.hc P.B_Γ ⧸
        relationIdeal (fun x y => gammaTraceCongruence M x y)) ∧
    (∀ x y : GammaGroundRESDirectSum P.hc P.B_Γ,
      resTraceCongruence M x y ↔
        rvTraceCongruence M (resToRVSemiring P x) (resToRVSemiring P y)) ∧
    Function.Surjective (resTraceHom M) ∧
    Nonempty (TraceRESPositiveSemiring M ≃+* (resTraceCongruence M).Quotient) :=
  ⟨vfTraceCongruence_class_iff M,
   vfTraceHom_surjective M,
   ⟨vfTraceQuotientEquiv M⟩,
   ⟨vfTraceRingQuotientEquiv M⟩,
   rvTraceHom_surjective M,
   ⟨rvTraceQuotientEquiv M⟩,
   ⟨rvTraceRingQuotientEquiv M⟩,
   gammaTraceHom_surjective M,
   ⟨gammaTraceQuotientEquiv M⟩,
   ⟨gammaTraceRingQuotientEquiv M⟩,
   resTraceCongruence_eq_comap_rvTraceCongruence M,
   resTraceHom_surjective M,
   ⟨resTraceQuotientEquiv M⟩⟩

/-! ### Descent of the integral to `∫_M` and the left square of diagram (3.1) -/

/-- **Descent of the motivic integral to `∫_M` (second paragraph after Definition 3.1)**:

1. By functional closedness, if `U(M) ≠ ∅` then `(𝕃 U)(M) ≠ ∅`, and `([A], [B]) ∈ F_M` implies
   `∫₊[A] = ∫₊[B]` modulo `R_M`.
2. Conversely, `([U], [V]) ∈ R_M` implies `([𝕃 U], [𝕃 V]) ∈ F_M`, and for objects `U, V ∈ RV[*]`
   it yields an isomorphism `(𝕃 U)(M) ≅ (𝕃 V)(M)` in `VF_M`.
3. The descended lifting map `𝕃_M : K₊RV_M[*] →+* K₊VF_M` has exact kernel `isp_M`, inducing the
   positive integral `∫₊_M : K₊VF_M ≃+* K₊RV_M[*] / isp_M` and the groupified ring isomorphism
   `∫_M : K VF_M ≃+* K RV_M[*] / (P − 1)`, uniquely determined by commuting with `∫` in the left
   square of diagram (3.1). -/
theorem section_3_1_integral_descent (P : PaperGround U) (M : HenselianSubstructure P) :
    (∀ {k : ℕ} (V : GammaGroundRVObject P.hc P.B_Γ k),
      (M.rvTrace V.domain.carrier).Nonempty →
        (M.trace (gammaGroundObjectLift V).carrier).Nonempty) ∧
    (∀ {x y : GammaGroundVFPositiveSemiring P.hc P.B_Γ},
      vfTraceCongruence M x y →
      rvQuotientPositiveTraceHom M
          (gammaGroundUnmeasuredPositiveIntegral
            (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc) x) =
        rvQuotientPositiveTraceHom M
          (gammaGroundUnmeasuredPositiveIntegral
            (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc) y)) ∧
    (∀ {u v : GammaGroundRVPositiveSemiring P.hc P.B_Γ},
      rvTraceCongruence M u v →
      vfTraceCongruence M (liftMap P u) (liftMap P v)) ∧
    (∀ {k l : ℕ} (U₁ : GammaGroundRVObject P.hc P.B_Γ k) (U₂ : GammaGroundRVObject P.hc P.B_Γ l),
      rvTraceCongruence M (gammaGroundRVSemiringClass U₁) (gammaGroundRVSemiringClass U₂) →
      Nonempty (M.vfTraceObj (gammaGroundObjectLiftFinite U₁) ≅
        M.vfTraceObj (gammaGroundObjectLiftFinite U₂))) ∧
    (ispM M = RingCon.ker (liftMapM M)) ∧
    (∀ {k : ℕ} (T : TraceVFObj M) (W : TraceRVObj M k),
      traceVFPositiveIntegral M (traceVFSemiringClass T) =
        (ispM M).mk' (traceRVSemiringClass W) ↔
        traceVFSemiringClass T = liftMapM M (traceRVSemiringClass W)) ∧
    Nonempty (TraceVFGrothendieckRing M ≃+* TraceRVGrothendieckRing M ⧸ ispIdealM M) ∧
    ((traceVFIntegral M).toRingHom.comp (vfTraceRingHom M) =
      (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom) ∧
    (∀ f : TraceVFGrothendieckRing M →+* TraceRVGrothendieckRing M ⧸ ispIdealM M,
      f.comp (vfTraceRingHom M) =
        (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom →
      f = (traceVFIntegral M).toRingHom) :=
  ⟨fun V hV => trace_lift_nonempty_of_rvTrace_nonempty M V hV,
   fun h => vfTraceCongruence_implies_positiveIntegral_eq_mod_R_M M h,
   fun h => rvTraceCongruence_implies_lift_vfTraceCongruence M h,
   fun U₁ U₂ h => rvTraceCongruence_class_implies_lift_iso M U₁ U₂ h,
   Trace.ker_liftMapM_eq_ispM M,
   fun T W => traceVFPositiveIntegral_characterization M T W,
   ⟨traceVFIntegral M⟩,
   traceVFIntegral_commutes_with_vfIntegral M,
   traceVFIntegral_unique M⟩

/-! ### Tensor congruence `R_M ⊗ G_M` and the surjection `Ψ_M` -/

/-- **Tensor congruence `R_M ⊗ G_M` and the surjection `Ψ_M` (third paragraph after Definition 3.1)**:

1. Quotienting `K₊RES[*] ⊗_{K₊Γ^fin[*]} K₊Γ[*]` by the congruence `R_M ⊗ G_M` generated by `R_M`
   and `G_M` yields a canonical `K₊Γ^fin_M[*]`-algebra isomorphism onto
   `K₊RES_M[*] ⊗_{K₊Γ^fin_M[*]} K₊Γ_M[*]`, sending `[a ⊗ b]` to `[a(M)] ⊗ [b(M)]`.
2. The tensor map `Ψ` descends to a surjective `K₊Γ^fin_M[*]`-linear semiring homomorphism
   `Ψ_M` into `K₊RV[*] / R_M ≅ K₊RV_M[*]`, acting on generators by
   `[U(M)] ⊗ [I(M)] ↦ [(U × I^♯)(M)]`.
3. Groupifying, `Ψ_M` induces a surjective ring homomorphism onto `K RV_M[*]`. -/
theorem section_3_1_tensor_psi_M (P : PaperGround U) (M : HenselianSubstructure P) :
    Nonempty ((tensorTraceCongruence M).Quotient ≃ₐ[TraceFiniteGammaPositiveSemiring M]
      TraceUnmeasuredPositiveTensor M) ∧
    (∀ (a : GammaGroundRESDirectSum P.hc P.B_Γ) (b : GammaGroundGammaPositiveSemiring P.hc P.B_Γ),
      tensorTraceQuotientEquiv M
          ((tensorTraceCongruence M).mk'
            (a ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b)) =
        (resTraceHom M a) ⊗ₜ[TraceFiniteGammaPositiveSemiring M] (gammaTraceHom M b)) ∧
    (∀ {k l : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k) (I : GammaGroundGammaObject P.hc P.B_Γ l),
      psiMTensor M
          (traceRESSemiringClass (M.resTraceObj A) ⊗ₜ[TraceFiniteGammaPositiveSemiring M]
            traceGammaSemiringClass (M.gammaTraceObj I)) =
        traceRVSemiringClass (M.rvTraceObj (A.obj.product I.rvLift))) ∧
    (∀ t : GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ,
      psiM M ((tensorTraceCongruence M).mk' t) = rvTraceHom M (psi P t)) ∧
    ((rvTraceQuotientEquiv M).symm.toRingHom.comp (psiMQuotient M).toRingHom =
      (psiM M).toRingHom) ∧
    Function.Surjective (psiM M) ∧
    Function.Surjective (psiMQuotient M) ∧
    Function.Surjective (psiMGroup M) ∧
    Function.Surjective (psiMTensorGroup M) :=
  ⟨⟨tensorTraceQuotientEquiv M⟩,
   tensorTraceQuotientEquiv_mk_tmul M,
   fun A I => psiMTensor_objects M A I,
   psiM_mk M,
   rvTraceQuotientEquiv_symm_comp_psiMQuotient M,
   psiM_surjective M,
   psiMQuotient_surjective M,
   psiMGroup_surjective M,
   psiMTensorGroup_surjective M⟩

/-! ### Divisible `Γ(M)`, Euler characteristics on `K Γ_M[*]`, and retractions `𝔼_{b,M}`, `𝔼_{g,M}` -/

/-- **Divisible `Γ(M)` and descended retractions `𝔼_{b,M}`, `𝔼_{g,M}` (final paragraph of §3.1)**:

Suppose `Γ(M)` is divisible (which holds in particular for `M = ℝ⟨⟨t⟩⟩`):
1. Whenever `I, J ∈ Γ[*]` have the same `M`-trace (or more generally `([I], [J]) ∈ G_M`), their
   Euler characteristics agree: `χ_b(I) = χ_b(J)` and `χ_g(I) = χ_g(J)`. Consequently `K Γ_M[*]`
   inherits two ring homomorphisms `χ_{b,M}, χ_{g,M} : K Γ_M[*] →+* ℤ` compatible with `χ_b, χ_g`.
2. The kernel of `K RV[*] → K RV_M[*]` is the ideal generated by the classes `[U]` of objects with
   empty `M`-trace `U(M) = ∅`.
3. Both `𝔼_b` and `𝔼_g` send this kernel into the ideal `R_M` (respectively its extension to
   `!K RES[[𝔸]^{-1}]`), and therefore descend to ring homomorphisms
   `𝔼_{b,M} : K RV_M[*] / (P − 1) →+* !K RES_M` (identifying `!K RES_M[[1]^{-1}] ≃+* !K RES_M`) and
   `𝔼_{g,M} : K RV_M[*] / (P − 1) →+* !K RES_M[[𝔸]^{-1}]`.
4. On elements `Ψ_M(x ⊗ y)` with `x ∈ K RES_M[k]` and `y ∈ K Γ_M[l]`, `𝔼_{b,M}` and `𝔼_{g,M}` are
   given by the Proposition 2.7 formulas:
   `𝔼_{b,M}(Ψ_M(x ⊗ y)) = χ_{b,M}(y) · x · [𝔾_m]^l · [1]^{-(k+l)}` and
   `𝔼_{g,M}(Ψ_M(x ⊗ y)) = χ_{g,M}(y) · x · [𝔾_m]^l · [𝔸]^{-(k+l)}`.

Lean form: divisibility of `Γ(M)` is passed explicitly as `hdiv : M.HasDivisibleGamma`, and
instantiated for `M = ℝ⟨⟨t⟩⟩` in both any `PuiseuxAmbient` and the concrete closed ambient. -/
theorem section_3_1_retractions (P : PaperGround U) (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    ((∀ A : PuiseuxAmbient, (realPuiseuxHenselianSubstructure A).HasDivisibleGamma) ∧
      closedRealPuiseuxHenselianSubstructure.HasDivisibleGamma) ∧
    (∀ {ℓ : ℕ} {I J : GammaGroundGammaObject P.hc P.B_Γ ℓ},
      M.gammaTraceObj I = M.gammaTraceObj J →
      chiB P (of (gammaGroundGammaSemiringClass I)) =
          chiB P (of (gammaGroundGammaSemiringClass J)) ∧
        chiG P (of (gammaGroundGammaSemiringClass I)) =
          chiG P (of (gammaGroundGammaSemiringClass J))) ∧
    (∀ {x y : GammaGroundGammaPositiveSemiring P.hc P.B_Γ},
      gammaTraceCongruence M x y →
      chiB P (of x) = chiB P (of y) ∧ chiG P (of x) = chiG P (of y)) ∧
    ((chiBM M hdiv).comp (gammaTraceRingHom M) = chiB P ∧
      (chiGM M hdiv).comp (gammaTraceRingHom M) = chiG P) ∧
    (RingHom.ker (rvTraceRingHom M) =
      Ideal.span {z : GammaGroundRVGrothendieckRing P.hc P.B_Γ |
        ∃ (k : ℕ) (V : GammaGroundRVObject P.hc P.B_Γ k),
          M.rvTrace V.domain.carrier = ∅ ∧ z = of (gammaGroundRVSemiringClass V)}) ∧
    (RingHom.ker (rvTraceRingHom M) ≤ Ideal.comap (retractionB P) (reducedRESTraceIdeal M) ∧
      RingHom.ker (rvTraceRingHom M) ≤
        Ideal.comap (retractionG P) (reducedRESAffineLocTraceIdeal M)) ∧
    Nonempty (ReducedRESTracePointLoc M ≃+* ReducedRESTraceRing M) ∧
    (∀ {k l : ℕ} {x : TraceRESGrothendieckRing M}, x ∈ traceRESDegreeSubgroup M k →
      ∀ {y : TraceGammaGrothendieckRing M}, y ∈ traceGammaDegreeSubgroup M l →
        retractionBM M hdiv
            (Ideal.Quotient.mk (ispIdealM M)
              (psiMTensorGroup M (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M] y))) =
          (chiBM M hdiv y : ReducedRESTraceRing M) *
            resTraceToReducedRESTrace M x *
            (reducedRESTraceTorusClass M) ^ l ∧
        retractionBMPointLoc M hdiv
            (Ideal.Quotient.mk (ispIdealM M)
              (psiMTensorGroup M (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M] y))) =
          (chiBM M hdiv y : ReducedRESTracePointLoc M) *
            resTraceToReducedRESTracePointLoc M x *
            (algebraMap (ReducedRESTraceRing M) (ReducedRESTracePointLoc M)
              (reducedRESTraceTorusClass M)) ^ l *
            (reducedRESTracePointInv M) ^ (k + l) ∧
        retractionGM M hdiv
            (Ideal.Quotient.mk (ispIdealM M)
              (psiMTensorGroup M (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M] y))) =
          (chiGM M hdiv y : ReducedRESTraceAffineLoc M) *
            resTraceToReducedRESTraceAffineLoc M x *
            (algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)
              (reducedRESTraceTorusClass M)) ^ l *
            (reducedRESTraceAffineInv M) ^ (k + l)) :=
  ⟨⟨realPuiseuxHenselianSubstructure_hasDivisibleGamma,
    closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma⟩,
   fun h => chiB_and_chiG_eq_of_gammaTraceObj_eq M hdiv h,
   fun h => ⟨chiB_eq_of_gammaTraceCongruence M hdiv h, chiG_eq_of_gammaTraceCongruence M hdiv h⟩,
   ⟨chiBM_comp_gammaTraceRingHom M hdiv, chiGM_comp_gammaTraceRingHom M hdiv⟩,
   ker_rvTraceRingHom_eq_span_empty_trace M,
   ⟨ker_rvTraceRingHom_le_comap_retractionB M hdiv,
    ker_rvTraceRingHom_le_comap_retractionG M hdiv⟩,
   ⟨reducedRESTracePointLocEquiv M⟩,
   fun {_ _ _} hx {_} hy => ⟨retractionBM_psiMTensorGroup M hdiv hx hy,
     retractionBMPointLoc_psiMTensorGroup M hdiv hx hy,
     retractionGM_psiMTensorGroup M hdiv hx hy⟩⟩

/-! ### Diagram (3.1) in both bounded and `[𝔸]`-inverted versions -/

/-- **Diagram (3.1) in both bounded (`𝔼_b`, `𝔼_{b,M}`) and geometric (`𝔼_g`, `𝔼_{g,M}`) versions**:

For any henselian substructure `M ⊇ S` with divisible value group `Γ(M)`, both versions of the
two-square diagram (3.1) commute:
* the bounded version connecting `K VF_* —∫→ K RV[*]/(P − 1) —𝔼_b→ !K RES` vertically via
  `−/F_M`, `−/R_M`, `−/R_M` to `K VF_M —∫_M→ K RV_M[*]/(P − 1) —𝔼_{b,M}→ !K RES_M`;
* the geometric version with `[𝔸]` inverted in the right column, replacing `𝔼_b`, `𝔼_{b,M}` by
  `𝔼_g`, `𝔼_{g,M}` and `!K RES`, `!K RES_M` by `!K RES[[𝔸]^{-1}]`, `!K RES_M[[𝔸]^{-1}]`.

Moreover, `∫_M`, `𝔼_{b,M}`, and `𝔼_{g,M}` are uniquely determined by the commutativity of their
respective squares. -/
theorem diagram_3_1 (P : PaperGround U) (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    ((traceVFIntegral M).toRingHom.comp (vfTraceRingHom M) =
        (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom ∧
      (retractionBM M hdiv).comp (rvQuotientTraceRingHom M) =
        (reducedRESTraceQuotient M).comp (retractionBOnQuotient P) ∧
      ((retractionBM M hdiv).comp (traceVFIntegral M).toRingHom).comp (vfTraceRingHom M) =
        (reducedRESTraceQuotient M).comp
          ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom)) ∧
    ((traceVFIntegral M).toRingHom.comp (vfTraceRingHom M) =
        (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom ∧
      (retractionGM M hdiv).comp (rvQuotientTraceRingHom M) =
        (reducedRESAffineLocTraceHom M).comp (retractionGOnQuotient P) ∧
      ((retractionGM M hdiv).comp (traceVFIntegral M).toRingHom).comp (vfTraceRingHom M) =
        (reducedRESAffineLocTraceHom M).comp
          ((retractionGOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom)) ∧
    (∀ f : TraceVFGrothendieckRing M →+* TraceRVGrothendieckRing M ⧸ ispIdealM M,
      f.comp (vfTraceRingHom M) =
        (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom →
      f = (traceVFIntegral M).toRingHom) ∧
    (∀ f : (TraceRVGrothendieckRing M ⧸ ispIdealM M) →+* ReducedRESTraceRing M,
      f.comp (rvQuotientTraceRingHom M) =
        (reducedRESTraceQuotient M).comp (retractionBOnQuotient P) →
      f = retractionBM M hdiv) ∧
    (∀ f : (TraceRVGrothendieckRing M ⧸ ispIdealM M) →+* ReducedRESTraceAffineLoc M,
      f.comp (rvQuotientTraceRingHom M) =
        (reducedRESAffineLocTraceHom M).comp (retractionGOnQuotient P) →
      f = retractionGM M hdiv) :=
  ⟨diagram_3_1_bounded M hdiv,
   diagram_3_1_geometric M hdiv,
   traceVFIntegral_unique M,
   retractionBM_unique M hdiv,
   retractionGM_unique M hdiv⟩

end MotivicMilnor.Section3.Paper
