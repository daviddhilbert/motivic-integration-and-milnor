import MilnorSection3.Literature
import MilnorSection3.FiberDisc
import MilnorSection3.Poincare.Example328Beta
import MilnorSection3.Examples.Example328
import MilnorSection3.Poincare.LimitRealizations

/-!
# Paper statements for Section 3.5 (Concerning the virtual Poincaré polynomial)

This module collects the paper statements of Subsection 3.5 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin), in the numbering of the revised text (including Lemma 3.27A),
proved by direct reference to existing declarations in `MilnorSection3`.

## Conventions and literature inputs

* Following `MilnorSection2`, the paper's additive value group `Γ` is written multiplicatively as
  `Values.Gamma`: `v(a₀) ≠ 0` is `P.v a₀ ≠ 1`, `v(t) > 0` is `1 < Values.vfValueHom t`, and
  membership in the maximal ideal `𝓜` (`v(x) > 0`) is `P.v x < 1` (or `puiseuxValuation ℝ x < 1`
  over `RealPuiseux`).
* For any field `R` (in particular any real closed field), the Grothendieck ring of `R`-varieties
  is used in its real-point quotient presentation
  `RealVariety.K R = Variety.K R ⧸ RealVariety.emptyPointIdeal R`. The normalization of the virtual
  Poincaré polynomial in Theorem 3.23 and Remark 3.24 uses closed and coordinate-bounded
  pure-dimensional nonsingular affine algebraic sets
  (`AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet`), where closedness and boundedness in the
  order topology replace compactness.
* In Lemma 3.26, `DihedralVariety.Object` (complexified `ℝ`-varieties equipped with good
  `δ̂`-actions) uses affine neighbourhoods of `δ̂`-orbits instead of quasi-projectivity.
* The category `tRVar_S` of real Puiseux varieties and isomorphisms defined over `S = ℝ((t))` is
  presented by constructible Boolean polynomial formulas and local rational charts over `ℝ((t))`
  (`PuiseuxVariety.PuiseuxObject`, `PuiseuxVariety.Iso`, `PuiseuxVariety.KPuiseux`).
* All literature inputs used in Subsection 3.5 are supplied through the single structure
  `Section3Literature` (`MilnorSection3/Literature.lean`), which derives `tarskiSeidenberg`,
  `realClosedFieldTransfer`, `beta`, `betaR`, `betaLim`, `betaPuR`, `beta_affineClass`,
  `betaAffineLoc`, `betaLimG`, `remark_3_24`, and `corollary_3_27`.
* In Remark 3.25, the first paragraph recalls a comparison with limit mixed Hodge structures over
  the algebraic closure of a henselian discretely valued field, which is not stated, and raises an open
  question in the real setting. Both the analogue of `β^lim` for an arbitrary realization of complex
  varieties over `ℝ((t))` and the second paragraph (`β` extended to `K RVar[[𝔸]⁻¹] → ℤ[u, u⁻¹]` and
  `β^lim_g`) are recorded below.
* For Example 3.28, Lemma 3.27A, the fiber and integral identities for `f(x, y) = x⁶ + x²y² + y⁶`,
  the geometric properties of `X = {x⁶ + x²y² + y⁶ = t} ⊆ ℝ⟨⟨t⟩⟩²`, and `β^{ℝ⟨⟨t⟩⟩}([X]) = 1 + u`
  (evaluated on `AlgebraicSets.algebraicSetClass example328PuiseuxCurve`) are recorded here, and
  `example_3_28` records Vol_puR([X]) = 𝒮¹, `β^lim([X]) = 0` and the inequality `β^lim ≠ β^puR`
  (from `Examples/Example328.lean`).

## Definitions recorded by reference

* **`R`-varieties, semialgebraic sets, and semialgebraic homology**: `RealVariety.K`,
  `RealVariety.realPoints`, `RealVariety.cls`, `RealVariety.emptyPointIdeal`
  (`MilnorSection3/Variety/RealPointQuotient.lean`), `RealVariety.pointsBCRGen`,
  `RealVariety.pointsBCRQuotGen` (`MilnorSection3/Variety/RealPointComparison.lean`),
  `Semialgebraic.Formula`, `Semialgebraic.IsSemialgebraic`, `Semialgebraic.TarskiSeidenberg`,
  `Semialgebraic.Object`, `Semialgebraic.graph`, `Semialgebraic.ContinuousMap`,
  `Semialgebraic.Homeomorph` (`MilnorSection3/Poincare/Semialgebraic.lean`),
  `SemialgebraicHomology.simplex`, `SemialgebraicHomology.SingularSimplex`,
  `SemialgebraicHomology.singularSet`, `SemialgebraicHomology.chainComplex`,
  `SemialgebraicHomology.homologyF2`, `SemialgebraicHomology.bettiF2`,
  `SemialgebraicHomology.singularSetFunctor`, `SemialgebraicHomology.homologyFunctor`,
  `SemialgebraicHomology.homologyIso`, `SemialgebraicHomology.comparisonF2`
  (`MilnorSection3/Poincare/SemialgebraicHomology.lean`), `AlgebraicSets.vanishingIdeal`,
  `AlgebraicSets.IsAlgebraicSet`, `AlgebraicSets.coordinateRing`, `AlgebraicSets.dim`,
  `AlgebraicSets.gradient`, `AlgebraicSets.jacobianRank`, `AlgebraicSets.specVarietyOfAlgebra`,
  `AlgebraicSets.algebraicSetVariety`, `AlgebraicSets.algebraicSetPointEquiv`,
  `AlgebraicSets.algebraicSetClass`, `AlgebraicSets.IsCoordinateBounded`,
  `AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet`
  (`MilnorSection3/Poincare/AlgebraicSets.lean`), `orderedRingLanguage`,
  `RealClosedQuantifierElimination` (`MilnorSection3/Poincare/RealClosedQELanguage.lean`),
  `SemialgebraicHomology.homologyFunctor_of_realClosedQE`,
  `SemialgebraicHomology.homologyIso_of_realClosedQE` (`MilnorSection3/Poincare/RealClosedQE.lean`).
* **Theorem 3.23 (`β^R` and `β^ℝ = β`)**: `Theorem323.poincareF2`, `Theorem323.Normalizes`,
  `Theorem323Statement`, `betaR`, `RealSemialgebraicHomologyComparison`
  (`MilnorSection3/Poincare/Theorem323.lean`), `Section3Literature.beta`, `Section3Literature.betaR`
  (`MilnorSection3/Literature.lean`).
* **Remark 3.24 (base change along extensions of real closed fields)**: `Variety.baseChange`,
  `Variety.baseChangeFst`, `Variety.baseChangePointEquiv`, `Variety.baseChangeMap`,
  `Variety.baseChangeIso`, `Variety.baseChangeProductIso`
  (`MilnorSection3/Poincare/BaseChangeGeometry.lean`), `Variety.baseChangeHom`
  (`MilnorSection3/Poincare/BaseChange.lean`), `Semialgebraic.Formula.baseChange`,
  `Semialgebraic.RealClosedFieldTransfer`, `RealVariety.baseChange`
  (`MilnorSection3/Poincare/BaseChangeReal.lean`), `BaseChangeEquations.extendIdeal`,
  `BaseChangeEquations.equationsVariety`, `Variety.baseChange_equations`, `AlgebraicSets.extend`,
  `AlgebraicSets.baseChange_algebraicSetIso` (`MilnorSection3/Poincare/BaseChangeEquations.lean`),
  `ClosedBoundedNonsingularGeneration`, `SemialgebraicBettiBaseChange`
  (`MilnorSection3/Poincare/Remark324.lean`), `Section3Literature.realClosedFieldTransfer`,
  `Section3Literature.remark_3_24` (`MilnorSection3/Literature.lean`).
* **Real Puiseux varieties `tRVar_S`, `β^lim`, `β^puR`, and Remark 3.25 (`β^lim_g`)**:
  `realPuiseuxIsRealClosed` (`MilnorSection3/Poincare/RealPuiseuxClosed.lean`),
  `PuiseuxVarieties.RegularOver`, `PuiseuxVariety.Object`, `PuiseuxVariety.Iso`,
  `PuiseuxVariety.ConstructibleCut`, `PuiseuxVariety.presentation`, `PuiseuxVariety.KRing`,
  `PuiseuxVariety.cls`, `PuiseuxVariety.forgetConstructible`,
  `PuiseuxVariety.RealPointComparison`, `PuiseuxVariety.forget`, `PuiseuxVariety.PuiseuxObject`,
  `PuiseuxVariety.KPuiseux` (`MilnorSection3/Poincare/PuiseuxVarieties.lean`),
  `PuiseuxVariety.Iso.complexRestrictionGraph`, `PuiseuxVariety.Iso.complexRestrictionFormula`,
  `PuiseuxVariety.Iso.complexRestriction`, `PuiseuxVariety.traceVFObject`,
  `PuiseuxVariety.traceVFPoints`, `PuiseuxVariety.Iso.traceVFMorphism`,
  `PuiseuxVariety.traceVFFunctor`, `PuiseuxVariety.vfTraceHom`
  (`MilnorSection3/Poincare/PuiseuxVarietyTrace.lean`), `betaLim`, `betaPuR`, `betaAffineLoc`,
  `betaLimG` (`MilnorSection3/Poincare/LimitPoincare.lean`), `Section3Literature.betaLim`,
  `Section3Literature.betaPuR`, `Section3Literature.betaAffineLoc`, `Section3Literature.betaLimG`
  (`MilnorSection3/Literature.lean`).
* **Lemma 3.26 and Corollary 3.27 (smooth projective real varieties and constant Puiseux
  varieties)**: `SmoothProjectiveRealVariety`, `SmoothProjectiveRealVariety.valuationPointEquiv`,
  `EtaleValuationRingLifting` (`MilnorSection3/Poincare/SmoothProjectiveGeometry.lean`),
  `AffineChartPoints.PolynomialModel`, `AffineChartPoints.defaultModel`
  (`MilnorSection3/Poincare/AffineChartPoints.lean`), `ConstantPuiseuxPoints.realObject`,
  `ConstantPuiseuxPoints.constantObject`, `ConstantPuiseuxPoints.constantHom`
  (`MilnorSection3/Poincare/ConstantPuiseuxPoints.lean`), `SmoothProjectiveVolumePresentation`
  (`MilnorSection3/Poincare/SmoothProjectiveVolume.lean`), `smoothProjectiveVolumePresentation`
  (`MilnorSection3/Poincare/SmoothProjectiveConstruction.lean`), `Corollary327.puiseuxPoints`,
  `Corollary327.puiseuxObject`, `Corollary327.puiseuxObjectEquiv`,
  `SmoothProjectiveRealPointGeneration` (`MilnorSection3/Poincare/Corollary327.lean`),
  `Section3Literature.corollary_3_27` (`MilnorSection3/Literature.lean`).
* **Lemma 3.27A and Example 3.28**: `rvDisc`, `fiberOver`, `fiberOverSet`, `VFSetDefinableOver`,
  `VFFunDefinableOver`, `FiberDiscConditionII`, `rvDiscVFObj`, `fiberPointVFObj`,
  `fiberDiscVFObj`, `ambientRealFieldHom`, `ambientRealSubfield`, `ambientComplexSubfield`,
  `example328Poly`, `maximalIdealSq`, `example328Map`, `example328MilnorFiber`, `example328Curve`,
  `example328CurveInMaximal`, `example328MilnorFiberVFObj`, `example328CurveInMaximalVFObj`,
  `example328CurveVFObj` (`MilnorSection3/FiberDisc.lean`),
  `SemialgebraicCircleHomologyHypothesis`, `unitCircle` (`MilnorSection3/Poincare/CircleValues.lean`),
  `realPuiseuxUniformizer`, `realPuiseuxMaximalIdeal`, `example328PuiseuxCurve`,
  `example328_homeomorph_unitCircle` (`MilnorSection3/Poincare/Example328Beta.lean`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory FirstOrder FirstOrder.Language
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2
open MotivicMilnor.Section3
open MotivicMilnor.Section3.RealPuiseuxClosed

open scoped MotivicMilnor.Section3.RealPuiseuxClosed

namespace MotivicMilnor.Section3.Paper

/-! ### Opening of Section 3.5: `R`-varieties, algebraic sets, and semialgebraic homology -/

/-- **Opening of Section 3.5 (`R`-varieties, `K RVar_R`, and semialgebraic/algebraic sets,
unconditional)**:

1. For every field `R` (in particular any real closed field), the real-point quotient presentation
   `RealVariety.K R = Variety.K R ⧸ RealVariety.emptyPointIdeal R` has surjective quotient map
   `RealVariety.realPoints R` with kernel generated by varieties over `R` without `R`-points; the
   constructible comparison map `RealVariety.pointsBCRGen R : Variety.K R →+* RealConstructible.K R`
   is surjective, kills all varieties without `R`-points, and descends to a surjection
   `RealVariety.pointsBCRQuotGen R : RealVariety.K R →+* RealConstructible.K R`.
2. Over any ordered field `R` with its order topology, every algebraic subset `V ⊆ R^n` is
   algebraically constructible, semialgebraic, and closed in the product order topology, and its
   associated affine variety `Spec R[x] / I(V)` has `R`-points in bijection with `V`; moreover, a
   subset of `R^n` is semialgebraic if and only if it is definable by a quantifier-free
   ordered-ring formula with parameters from `R`.
3. Over `ℝ` (which is real closed), coordinate boundedness is equivalent to metric boundedness, the
   closed bounded nonsingular algebraic sets coincide with the compact nonsingular real algebraic
   sets of Remark 3.11, and their classes in `K RVar` coincide. -/
theorem section_3_5_real_varieties_and_semialgebraic :
    (∀ (R : Type) [Field R],
      Function.Surjective (RealVariety.realPoints R) ∧
      RingHom.ker (RealVariety.realPoints R) = RealVariety.emptyPointIdeal R ∧
      (∀ X : Variety.Object R, IsEmpty (Variety.Point X) → RealVariety.cls X = 0) ∧
      Function.Surjective (RealVariety.pointsBCRGen R) ∧
      RealVariety.emptyPointIdeal R ≤ RingHom.ker (RealVariety.pointsBCRGen R) ∧
      Function.Surjective (RealVariety.pointsBCRQuotGen R)) ∧
    (∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
        [TopologicalSpace R] [OrderTopology R] {n : ℕ},
      (∀ {V : Set (Fin n → R)}, AlgebraicSets.IsAlgebraicSet V →
        RealConstructible.IsAlgConstructible V ∧
        Semialgebraic.IsSemialgebraic V ∧
        IsClosed V ∧
        Nonempty (Variety.Point (AlgebraicSets.algebraicSetVariety V) ≃ V)) ∧
      (∀ s : Set (Fin n → R),
        Semialgebraic.IsSemialgebraic s ↔
          ∃ φ : orderedRingLanguage.Formula (R ⊕ Fin n),
            φ.IsQF ∧ s = {x | φ.Realize (Sum.elim id x)})) ∧
    (IsRealClosed ℝ ∧
      ∀ {n : ℕ} (V : Set (Fin n → ℝ)),
        (AlgebraicSets.IsCoordinateBounded V ↔ Bornology.IsBounded V) ∧
        (AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet V ↔
          VirtualPoincare.IsCompactNonsingularAlgebraicSet V) ∧
        AlgebraicSets.algebraicSetClass V = VirtualPoincare.algebraicSetClass V) :=
  ⟨fun R => ⟨RealVariety.realPoints_surjective R,
     RealVariety.ker_realPoints R,
     RealVariety.cls_eq_zero_of_isEmpty_point,
     RealVariety.pointsBCRGen_surjective R,
     RealVariety.emptyPointIdeal_le_ker_pointsBCRGen R,
     RealVariety.pointsBCRQuotGen_surjective R⟩,
   fun _ => ⟨fun hV => ⟨hV.isAlgConstructible, hV.isSemialgebraic, hV.isClosed,
       ⟨AlgebraicSets.algebraicSetPointEquiv hV⟩⟩,
     Semialgebraic.isSemialgebraic_iff_exists_isQF⟩,
   ⟨Theorem323.real_isRealClosed,
    fun V => ⟨AlgebraicSets.isCoordinateBounded_real_iff V,
      AlgebraicSets.isClosedBoundedNonsingularAlgebraicSet_real_iff V,
      AlgebraicSets.algebraicSetClass_real V⟩⟩⟩

/-- **Opening of Section 3.5 (semialgebraic projection and homology invariance, under
`Section3Literature`)**:

Over every real closed field `R`, Tarski's quantifier elimination (`L.quantifierElimination`)
implies Tarski–Seidenberg projection closure of semialgebraic sets (`L.tarskiSeidenberg R`), making
continuous semialgebraic maps closed under composition and mod-two semialgebraic singular homology
`H_i^{sa}(-, 𝔽₂)` functorial (in the order topology); consequently, every semialgebraic
homeomorphism `X ≃ Y` induces an isomorphism on `H_i^{sa}(-, 𝔽₂)` and preserves all mod-two
semialgebraic Betti numbers. -/
theorem section_3_5_semialgebraic_homology (L : Section3Literature) :
    (∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        {n m : ℕ} {s : Set (Fin (n + m) → R)},
      Semialgebraic.IsSemialgebraic s →
      Semialgebraic.IsSemialgebraic {x : Fin n → R | ∃ y : Fin m → R, Fin.append x y ∈ s}) ∧
    (∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [TopologicalSpace R] [OrderTopology R]
        {X Y : Semialgebraic.Object R}, Semialgebraic.Homeomorph X Y → ∀ i : ℕ,
      Nonempty (SemialgebraicHomology.homologyF2 X i ≅ SemialgebraicHomology.homologyF2 Y i) ∧
      SemialgebraicHomology.bettiF2 X i = SemialgebraicHomology.bettiF2 Y i) :=
  ⟨fun R _ _ _ _ {_ _ _} hs => (L.tarskiSeidenberg R).project hs,
   fun _ _ _ _ _ _ _ {_ _} e i =>
     ⟨⟨SemialgebraicHomology.homologyIso_of_realClosedQE L.quantifierElimination e i⟩,
      SemialgebraicHomology.bettiF2_eq_of_homeomorph_of_realClosedQE L.quantifierElimination e i⟩⟩

/-! ### Theorem 3.23 -/

/-- **Theorem 3.23 (existence and uniqueness of `β^R`, and specialization `β^ℝ = β`)**:

1. For every real closed field `R` (with its order topology) there exists a unique ring
   homomorphism `β^R : K RVar_R →+* ℤ[u]` (`L.betaR R`) that sends each closed bounded nonsingular
   algebraic set `V ⊆ R^n` of pure dimension to its mod-two semialgebraic Poincaré polynomial
   `∑_i dim_{𝔽₂} H_i^{sa}(V, 𝔽₂) u^i` (with finite-dimensional semialgebraic homology vanishing
   above the ambient dimension, so the finite sum `Theorem323.poincareF2` has the exact mod-two
   Betti numbers as coefficients in every degree). The same value holds for nonsingular sets whose
   components have different dimensions, as finite disjoint unions of sets of pure dimension.
2. Over `ℝ`, the inclusion of semialgebraic into singular simplices induces an isomorphism on
   mod-two homology on every closed bounded semialgebraic set (`L.singularComparison`), identifying
   the semialgebraic and singular mod-two Betti numbers, whence `β^ℝ = β` coincides with the
   virtual Poincaré polynomial of Remark 3.11 (`L.beta`).

The theorem is proved (`theorem323_of_presentation`, `MilnorSection3/Poincare/Theorem323Proof.lean`)
from published results that are fields of `L`: the presentation of the Grothendieck group of varieties
by smooth projective varieties and blow-ups, resolution of singularities, the theorems on
semialgebraic homology with Poincaré duality, the closedness of images of closed bounded sets, and
quantifier elimination (for Tarski–Seidenberg). The comparison in 2 is a field of `L` as well.

Lean form: the normalizing sets are closed coordinate-bounded pure-dimensional nonsingular affine
algebraic sets (`AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet`). The ring `K RVar_R` is in its
quotient presentation `RealVariety.K R`, the Grothendieck ring of varieties over `R` modulo the
classes of varieties without `R`-points. It maps onto the Grothendieck ring of sets of `R`-points
(`RealVariety.pointsBCRQuotGen`). That this map is an isomorphism is a field of `L` for `ℝ` and for the
real Puiseux series; it is not stated for other fields. -/
theorem theorem_3_23 (L : Section3Literature) :
    (∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [TopologicalSpace R] [OrderTopology R],
      (∃! β : RealVariety.K R →+* Polynomial ℤ,
        ∀ (n : ℕ) (V : Set (Fin n → R)) (hV : AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet V),
          β (AlgebraicSets.algebraicSetClass V) =
            Theorem323.poincareF2 hV.algebraic.toSemialgebraic) ∧
      Theorem323.Normalizes (L.betaR R) ∧
      (∀ (n : ℕ) (V : Set (Fin n → R)) (hV : AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet V),
        L.betaR R (AlgebraicSets.algebraicSetClass V) =
          Theorem323.poincareF2 hV.algebraic.toSemialgebraic) ∧
      (∀ (n s : ℕ) (V : Set (Fin n → R)) (hV : AlgebraicSets.IsAlgebraicSet V)
          (C : Fin s → Set (Fin n → R)), AlgebraicSets.IsCoordinateBounded V →
        (∀ j, AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet (C j)) →
        (Pairwise fun j k => Disjoint (C j) (C k)) → (⋃ j, C j) = V →
          L.betaR R (AlgebraicSets.algebraicSetClass V) =
            Theorem323.poincareF2 hV.toSemialgebraic) ∧
      (∀ β : RealVariety.K R →+* Polynomial ℤ, Theorem323.Normalizes β → β = L.betaR R) ∧
      (∀ (n : ℕ) (V : Set (Fin n → R)) (hV : AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet V)
          (i : ℕ),
        Module.Finite (ZMod 2) (SemialgebraicHomology.homologyF2 hV.algebraic.toSemialgebraic i) ∧
        (Theorem323.poincareF2 hV.algebraic.toSemialgebraic).coeff i =
          (SemialgebraicHomology.bettiF2 hV.algebraic.toSemialgebraic i : ℤ))) ∧
    (∀ (X : Semialgebraic.Object ℝ), IsClosed X.domain →
      AlgebraicSets.IsCoordinateBounded X.domain → ∀ i : ℕ,
      IsIso (SemialgebraicHomology.comparisonF2 X i) ∧
      SemialgebraicHomology.bettiF2 X i = VirtualPoincare.bettiF2 X.domain i) ∧
    L.betaR ℝ = L.beta :=
  ⟨fun R => ⟨MotivicMilnor.Section3.theorem_3_23 (L.theorem323 R),
     betaR_normalizes (L.theorem323 R),
     fun _ V hV => betaR_poincare (L.theorem323 R) V hV,
     fun _ _ _ hV C hb hC hdisj hUnion => L.betaR_iUnion R hV hb C hC hdisj hUnion,
     fun _ hβ => betaR_unique (L.theorem323 R) hβ,
     fun n V hV i => ⟨(L.theorem323 R).finiteHomology n V hV i,
       Theorem323.coeff_poincareF2_of_nonsingular (L.theorem323 R) V hV i⟩⟩,
   fun X hc hb i => ⟨L.singularComparison.isIso_comparison X hc hb i,
     Theorem323.bettiF2_real L.singularComparison X hc hb i⟩,
   betaR_real_eq_beta (L.theorem323 ℝ) L.mccroryParusinski L.singularComparison⟩

/-! ### Remark 3.24 -/

/-- **Remark 3.24 (invariance of the virtual Poincaré polynomial under extensions of real closed
fields)**:

1. Base change along any field extension `k → K` (implemented as reduced pullback
   `Variety.baseChange K`): `K`-points of `Variety.baseChange K X` correspond to `K`-valued points
   of `X`, base change preserves closed-open decompositions and induces a ring homomorphism
   `Variety.baseChangeHom K : Variety.K k →+* Variety.K K`, on reduced affine varieties it extends
   the coefficients of the defining polynomial ideal (`Variety.baseChange_equations`), and for an
   affine algebraic set `V ⊆ k^n` the extended zero locus `AlgebraicSets.extend K V ⊆ K^n` is
   algebraic with vanishing ideal equal to the extended ideal, has the same Krull dimension, and
   realizes the base change of `algebraicSetVariety V`.
2. For any extension `R → R'` of real closed fields (with order topologies), quantifier elimination
   (`L.quantifierElimination`) gives the transfer principle (`L.realClosedFieldTransfer R R'`):
   existence of `R'`-points implies existence of `R`-points, so base change descends to a ring
   homomorphism `RealVariety.baseChange R' : RealVariety.K R →+* RealVariety.K R'` compatible with
   `RealVariety.realPoints` and with affine algebraic-set extension, and preserves the class of
   closed bounded nonsingular algebraic sets.
3. Combining Betti-number invariance under extension (`L.bettiBaseChange R R'`) with additive
   generation by closed bounded nonsingular algebraic sets (`L.closedBoundedGeneration R`), the
   virtual Poincaré polynomial commutes with scalar extension:
   `β^{R'} ∘ baseChange = β^R`, and for every variety `X` over `R`,
   `β^{R'}([X ⊗_R R']) = β^R([X])`. -/
theorem remark_3_24 (L : Section3Literature) :
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K],
      (∀ X : Variety.Object k,
        Nonempty (Variety.Point (Variety.baseChange K X) ≃ Variety.FieldPoint X K) ∧
        Variety.baseChangeHom K (Variety.cls X) = Variety.cls (Variety.baseChange K X)) ∧
      (∀ {X Y Z : Variety.Object k}, Variety.ClosedOpen X Y Z →
        Variety.ClosedOpen (Variety.baseChange K X) (Variety.baseChange K Y)
          (Variety.baseChange K Z)) ∧
      (∀ {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k)),
        Nonempty (Variety.Iso (Variety.baseChange K (BaseChangeEquations.equationsVariety I))
          (BaseChangeEquations.equationsVariety (BaseChangeEquations.extendIdeal K I)))) ∧
      (∀ {n : ℕ} (V : Set (Fin n → k)),
        AlgebraicSets.IsAlgebraicSet (AlgebraicSets.extend K V) ∧
        AlgebraicSets.vanishingIdeal (AlgebraicSets.extend K V) =
          BaseChangeEquations.extendIdeal K (AlgebraicSets.vanishingIdeal V) ∧
        AlgebraicSets.dim (AlgebraicSets.extend K V) = AlgebraicSets.dim V ∧
        Nonempty (Variety.Iso (Variety.baseChange K (AlgebraicSets.algebraicSetVariety V))
          (AlgebraicSets.algebraicSetVariety (AlgebraicSets.extend K V))))) ∧
    (∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        [TopologicalSpace R] [OrderTopology R]
       (R' : Type) [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R']
        [TopologicalSpace R'] [OrderTopology R'] [Algebra R R'],
      letI := L.realClosedFieldTransfer R R'
      (∀ {α : Type} (φ : orderedRingLanguage.Formula α) (v : α → R),
        φ.Realize (algebraMap R R' ∘ v) ↔ φ.Realize v) ∧
      (∀ {n : ℕ} (φ : Semialgebraic.Formula R n),
        (∃ x, (φ.baseChange R').holds x) ↔ ∃ x, φ.holds x) ∧
      (∀ X : Variety.Object R,
        (Variety.FieldPoint X R' → Nonempty (Variety.Point X)) ∧
        (IsEmpty (Variety.Point X) → IsEmpty (Variety.Point (Variety.baseChange R' X)))) ∧
      (RealVariety.baseChange R').comp (RealVariety.realPoints R) =
        (RealVariety.realPoints R').comp (Variety.baseChangeHom R') ∧
      (∀ X : Variety.Object R,
        RealVariety.baseChange R' (RealVariety.cls X) =
          RealVariety.cls (Variety.baseChange R' X)) ∧
      (∀ {n : ℕ} (V : Set (Fin n → R)),
        RealVariety.baseChange R' (AlgebraicSets.algebraicSetClass V) =
          AlgebraicSets.algebraicSetClass (AlgebraicSets.extend R' V) ∧
        (AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet V →
          AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet (AlgebraicSets.extend R' V))) ∧
      (L.betaR R').comp (RealVariety.baseChange R') = L.betaR R ∧
      (∀ X : Variety.Object R,
        L.betaR R' (RealVariety.cls (Variety.baseChange R' X)) =
          L.betaR R (RealVariety.cls X))) :=
  ⟨fun _ K _ _ _ => ⟨fun X => ⟨⟨Variety.baseChangePointEquiv K X⟩, Variety.baseChangeHom_cls K X⟩,
     fun h => Variety.baseChange_closedOpen K h,
     fun I => ⟨Variety.baseChange_equations K I⟩,
     fun V => ⟨AlgebraicSets.extend_isAlgebraic K V,
       AlgebraicSets.vanishingIdeal_extend K V,
       AlgebraicSets.extend_dim K V,
       ⟨AlgebraicSets.baseChange_algebraicSetIso K V⟩⟩⟩,
   fun R _ _ _ _ _ _ R' _ _ _ _ _ _ _ =>
     letI := L.realClosedFieldTransfer R R'
     ⟨fun φ v => L.quantifierElimination.realize_algebraMap (S := R') φ v,
      fun φ => L.quantifierElimination.baseChange_nonempty_iff (S := R') φ,
      fun X => ⟨Variety.nonempty_point_of_fieldPoint X, Variety.isEmpty_point_baseChange X⟩,
      RealVariety.baseChange_comp_realPoints R',
      RealVariety.baseChange_cls R',
      fun V => ⟨RealVariety.baseChange_algebraicSetClass R' V,
        AlgebraicSets.extend_closedBoundedNonsingular⟩,
      L.remark_3_24 R R',
      fun X => remark_3_24_variety_of_realClosedQE L.quantifierElimination
        (L.theorem323 R) (L.theorem323 R') (L.bettiBaseChange R R')
        (L.closedBoundedGeneration R) X⟩⟩

/-! ### Before Remark 3.25: the category `tRVar_S`, `β^lim`, and `β^puR` -/

/-- **Section 3.5 before Remark 3.25 (the category `tRVar_S` and its embedding into `VF_puR`,
unconditional)**:

1. The real Puiseux field `ℝ⟨⟨t⟩⟩` (`RealPuiseux`) is real closed.
2. Every isomorphism `e : X ⟶ Y` in `tRVar_S` (`PuiseuxVariety.Iso`, with local rational charts
   defined over `S = ℝ((t))`) restricts to an `S`-definable bijection (`e.complexRestriction`, whose
   graph is cut out by `e.complexRestrictionFormula`) between the locus of `ℂ⟨⟨t⟩⟩`-points where
   `e` and `e⁻¹` are mutually inverse and its image; this locus contains all `ℝ⟨⟨t⟩⟩`-points of `X`
   (where it agrees with `e`) and its image contains all `ℝ⟨⟨t⟩⟩`-points of `Y`.
3. Consequently, `tRVar_S` embeds faithfully into `VF_puR` (`PuiseuxVariety.traceVFFunctor`),
   identifying the `ℝ⟨⟨t⟩⟩`-points of each object `X` with the carrier of `traceVFObject X`, and
   induces a natural ring homomorphism `PuiseuxVariety.vfTraceHom : K tRVar_S →+* K VF_puR`.
4. Forgetting the field of definition `S = ℝ((t))` induces a ring homomorphism
   `PuiseuxVariety.forgetConstructible : K tRVar_S →+* RealConstructible.K ℝ⟨⟨t⟩⟩`.

Lean form: `tRVar_S` is presented by constructible Boolean polynomial formulas and local rational
isomorphisms over `ℝ((t))` (`PuiseuxVariety.PuiseuxObject`, `PuiseuxVariety.KPuiseux`). -/
theorem section_3_5_puiseux_varieties :
    IsRealClosed RealPuiseux ∧
    (∀ {X Y : PuiseuxVariety.PuiseuxObject} (e : PuiseuxVariety.Iso X Y),
      (∀ (x : Fin X.arity → ComplexPuiseux) (y : Fin Y.arity → ComplexPuiseux),
        e.complexRestrictionFormula.holdsIn (Fin.append x y) ↔ e.complexRestrictionGraph x y) ∧
      (∀ (x : {x | ∃ y, e.complexRestrictionGraph x y}) (y : Fin Y.arity → ComplexPuiseux),
        (e.complexRestriction x).val = y ↔ e.complexRestrictionGraph x.val y) ∧
      (∀ x : X.domain,
        e.complexRestrictionGraph (realPuiseuxToComplexPuiseux ∘ x.val)
          (realPuiseuxToComplexPuiseux ∘ (e.toEquiv x).val)) ∧
      (∀ y : Y.domain, ∃ x : X.domain,
        e.complexRestrictionGraph (realPuiseuxToComplexPuiseux ∘ x.val)
          (realPuiseuxToComplexPuiseux ∘ y.val))) ∧
    PuiseuxVariety.traceVFFunctor.Faithful ∧
    (∀ X : PuiseuxVariety.PuiseuxObject,
      Nonempty (X.domain ≃ (PuiseuxVariety.traceVFObject X).carrier) ∧
      PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls X) =
        PositiveGrothendieck.completionHom _
          (traceVFSemiringClass (PuiseuxVariety.traceVFObject X)) ∧
      PuiseuxVariety.forgetConstructible (PuiseuxVariety.cls X) =
        RealConstructible.cls X.forget) :=
  ⟨realPuiseuxIsRealClosed,
   fun e => ⟨e.holdsIn_complexRestrictionFormula,
     e.complexRestriction_apply_iff,
     e.complexRestriction_real_points.1,
     e.complexRestriction_real_points.2⟩,
   inferInstance,
   fun X => ⟨⟨PuiseuxVariety.traceVFPoints X⟩,
     PuiseuxVariety.vfTraceHom_cls X,
     PuiseuxVariety.forgetConstructible_cls X⟩⟩

/-- **Section 3.5 before Remark 3.25 (the two homomorphisms `β^lim` and `β^puR` from
`K tRVar_S` to `ℤ[u]`, under `Section3Literature`)**:

1. Composing `PuiseuxVariety.vfTraceHom : K tRVar_S →+* K VF_puR` with `Vol_puR` and the real
   virtual Poincaré polynomial `L.beta` gives `L.betaLim : K tRVar_S →+* ℤ[u]`.
2. Using the real-point comparison over `ℝ⟨⟨t⟩⟩` (`L.puiseuxPointKernel`), forgetting the
   `ℝ((t))`-field of definition yields a ring homomorphism
   `PuiseuxVariety.forget L.puiseuxPointKernel : K tRVar_S →+* RealVariety.K ℝ⟨⟨t⟩⟩` compatible
   with the constructible presentation, and composing it with `L.betaR RealPuiseux` gives
   `L.betaPuR : K tRVar_S →+* ℤ[u]`. -/
theorem section_3_5_betaLim_and_betaPuR (L : Section3Literature) :
    L.betaLim = L.beta.comp (VolPuR.comp PuiseuxVariety.vfTraceHom) ∧
    (∀ X : PuiseuxVariety.PuiseuxObject,
      RealVariety.pointsBCRQuotGen RealPuiseux
          (PuiseuxVariety.forget L.puiseuxPointKernel (PuiseuxVariety.cls X)) =
        RealConstructible.cls X.forget) ∧
    L.betaPuR = (L.betaR RealPuiseux).comp (PuiseuxVariety.forget L.puiseuxPointKernel) :=
  ⟨rfl,
   PuiseuxVariety.pointsBCRQuotGen_forget_cls L.puiseuxPointKernel,
   rfl⟩

/-! ### Remark 3.25 -/

/-- **Remark 3.25 (extension of `β` to `K RVar[[𝔸]⁻¹]` and the geometric limit homomorphism
`β^lim_g : K tRVar_S →+* ℤ[u, u⁻¹]`)**:

1. From the homology of the circle (`L.circleSingular`), the real affine line has virtual Poincaré
   polynomial `β([𝔸]) = u` (`L.beta_affineClass`), so `L.beta` extends to a ring homomorphism
   `L.betaAffineLoc : K RVar[[𝔸]⁻¹] →+* ℤ[u, u⁻¹]` agreeing with `L.beta` on `K RVar` and sending
   `[𝔸]⁻¹` to `u⁻¹` (`LaurentPolynomial.T (-1)`).
2. Replacing `𝔼_b` by `𝔼_g` (hence `VolPuR` by `VolPuRG : K VF_puR →+* K RVar[[𝔸]⁻¹]`) yields the
   homomorphism `L.betaLimG = L.betaAffineLoc ∘ VolPuRG ∘ vfTraceHom : K tRVar_S →+* ℤ[u, u⁻¹]`.

3. The construction of `β^lim` makes sense for any realization. For a ring homomorphism `h` out of
   the Grothendieck ring of complex varieties (for instance the Hodge–Deligne polynomial),
   `complexLimitRealization h` applies `h` to the complex motivic volume; for a ring homomorphism `b`
   out of `K RVar`, `realLimitRealization b` applies `b` to the real motivic volume, and
   `realLimitRealization β = β^lim`. For a set defined over `ℝ((t))` in the algebraically closed ambient
   field, the complex value and the real value of its trace on `ℝ⟨⟨t⟩⟩` are read off one class over `ℝ`
   (`limitClass`), by scalar extension to `ℂ` and by real points. Both return the realization of the
   variety itself on smooth projective varieties with constant coefficients.

Lean form: the theorem recalled in the first paragraph, that for the Hodge–Deligne polynomial the
complex construction computes the polynomial of the limit mixed Hodge structure, is not stated, since
Mathlib has no mixed Hodge structures; the question about the real setting is open. -/
theorem remark_3_25 (L : Section3Literature) :
    L.beta krVarAffineClass = Polynomial.X ∧
    (∀ x : KRVar,
      L.betaAffineLoc (algebraMap KRVar KRVarAffineLoc x) = Polynomial.toLaurent (L.beta x)) ∧
    L.betaAffineLoc krVarAffineInv = LaurentPolynomial.T (-1) ∧
    L.betaLimG = L.betaAffineLoc.comp (VolPuRG.comp PuiseuxVariety.vfTraceHom) ∧
    (∀ {A : Type} [CommRing A] (h : KVarC →+* A),
      complexLimitRealization h = (h.comp scalarExtension).comp limitClass ∧
      ∀ X : SmoothProjectiveRealVariety,
        complexLimitRealization h (nativeVFClass (PuiseuxVarietyTrace.formulaObject
            (Corollary327.puiseuxObject X.X).formula)) =
          h (Variety.cls (Variety.ofComplex (complexify X.X).X))) ∧
    (∀ {A : Type} [CommRing A] (b : KRVar →+* A),
      b.comp (VolPuR.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure)) =
          (b.comp XiR).comp limitClass ∧
      ∀ X : SmoothProjectiveRealVariety,
        realLimitRealization b (PuiseuxVariety.cls (Corollary327.puiseuxObject X.X)) =
          b (RealVariety.cls X.X)) ∧
    realLimitRealization L.beta = L.betaLim :=
  ⟨L.beta_affineClass,
   betaAffineLoc_algebraMap L.mccroryParusinski L.beta_affineClass,
   betaAffineLoc_inv L.mccroryParusinski L.beta_affineClass,
   rfl,
   fun h => ⟨complexLimitRealization_eq h, complexLimitRealization_constant h⟩,
   fun b => ⟨realVolume_eq_limitClass b, realLimitRealization_constant b⟩,
   rfl⟩

/-! ### Lemma 3.26 -/

/-- **Lemma 3.26 (motivic volume of a smooth projective variety over `ℝ`)**:

For every smooth projective variety `X` over `ℝ` (`SmoothProjectiveRealVariety`, unconditionally,
with no literature input):
1. `X` is proper over `Spec ℝ`, and its constant Puiseux object `Corollary327.puiseuxObject X.X`
   has points in bijection with `X(ℝ⟨⟨t⟩⟩)`.
2. `Vol^{δ̂}([X(ℂ⟨⟨t⟩⟩)]) = [X(ℂ)]` in `K^{δ̂} Var_ℝ`, where `X(ℂ)` carries its complexification
   real structure and the trivial `μ̂`-action.
3. Consequently `Vol_puR([X(ℝ⟨⟨t⟩⟩)]) = [X(ℝ)]` in `K RVar`, both on the trace of the ambient
   valued-field class and on the `K tRVar_S`-class via `PuiseuxVariety.vfTraceHom`.

Lean form: `X(ℂ⟨⟨t⟩⟩)` and `X(ℝ⟨⟨t⟩⟩)` are represented via the common constant-coefficient
polynomial model `Corollary327.puiseuxObject X.X` (from a finite affine stratification of `X`),
and the working dihedral category uses affine neighbourhoods of `δ̂`-orbits. -/
theorem lemma_3_26 (X : SmoothProjectiveRealVariety) :
    IsProper X.X.toBase ∧
    Nonempty ((Corollary327.puiseuxObject X.X).domain ≃ Variety.FieldPoint X.X RealPuiseux) ∧
    VolDelta (nativeVFClass (PuiseuxVarietyTrace.formulaObject
      (Corollary327.puiseuxObject X.X).formula)) =
        DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X.X)) ∧
    VolPuR (vfTraceRingHom closedRealPuiseuxHenselianSubstructure
      (nativeVFClass (PuiseuxVarietyTrace.formulaObject (Corollary327.puiseuxObject X.X).formula))) =
        RealVariety.cls X.X ∧
    VolPuR (PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls (Corollary327.puiseuxObject X.X))) =
      RealVariety.cls X.X :=
  ⟨X.isProper,
   ⟨Corollary327.puiseuxObjectEquiv X.X⟩,
   (lemma_3_26' X).1,
   (lemma_3_26' X).2,
   lemma_3_26_real_points' X⟩

/-! ### Corollary 3.27 -/

/-- **Corollary 3.27 (equality of `β^lim`, `β`, and `β^puR` on constant real varieties)**:

From Lemma 3.26, Remark 3.24, and generation of `K RVar` by real points of smooth projective real
varieties (`L.smoothProjectiveGeneration`):
1. At the Grothendieck-ring level, `Vol_puR ∘ vfTraceHom ∘ puiseuxPoints = id` on `K RVar`, and
   `β^puR ∘ puiseuxPoints = β`.
2. For every real algebraic variety `X` (`Variety.Object ℝ`), its constant Puiseux object
   `Corollary327.puiseuxObject X` has points `X(ℝ⟨⟨t⟩⟩)`, represents
   `puiseuxPoints (RealVariety.cls X)`, and satisfies
   `β^lim([X(ℝ⟨⟨t⟩⟩)]) = β([X]) = β^puR([X(ℝ⟨⟨t⟩⟩)])` (recorded in point-object form
   `L.corollary_3_27`, class form `corollary_3_27_class'`, and formula-presentation form
   `corollary_3_27_formula'`). -/
theorem corollary_3_27 (L : Section3Literature) :
    (VolPuR.comp PuiseuxVariety.vfTraceHom).comp
        (Corollary327.puiseuxPoints L.quantifierElimination) = RingHom.id KRVar ∧
    L.betaPuR.comp (Corollary327.puiseuxPoints L.quantifierElimination) = L.beta ∧
    (∀ X : Variety.Object ℝ,
      Nonempty ((Corollary327.puiseuxObject X).domain ≃ Variety.FieldPoint X RealPuiseux) ∧
      Corollary327.puiseuxPoints L.quantifierElimination (RealVariety.cls X) =
        PuiseuxVariety.cls (Corollary327.puiseuxObject X) ∧
      L.betaLim (PuiseuxVariety.cls (Corollary327.puiseuxObject X)) =
        L.beta (RealVariety.cls X) ∧
      L.beta (RealVariety.cls X) =
        L.betaPuR (PuiseuxVariety.cls (Corollary327.puiseuxObject X)) ∧
      L.betaLim (Corollary327.puiseuxPoints L.quantifierElimination (RealVariety.cls X)) =
        L.beta (RealVariety.cls X) ∧
      L.beta (RealVariety.cls X) =
        L.betaPuR (Corollary327.puiseuxPoints L.quantifierElimination (RealVariety.cls X))) ∧
    (∀ (X : Variety.Object ℝ) {n : ℕ} (φ : RealConstructible.AlgFormula ℝ n),
      RealVariety.pointsBCRQuotGen ℝ (RealVariety.cls X) =
        RealConstructible.cls (ConstantPuiseuxPoints.realObject φ) →
      L.betaLim (PuiseuxVariety.cls (ConstantPuiseuxPoints.constantObject φ)) =
        L.beta (RealVariety.cls X) ∧
      L.beta (RealVariety.cls X) =
        L.betaPuR (PuiseuxVariety.cls (ConstantPuiseuxPoints.constantObject φ))) :=
  ⟨Corollary327Unconditional.volume_puiseuxPoints L.quantifierElimination
     L.smoothProjectiveGeneration,
   Corollary327.betaPuR_puiseuxPoints L.quantifierElimination L.puiseuxPointKernel
     L.mccroryParusinski (L.theorem323 ℝ) (L.theorem323 RealPuiseux) L.singularComparison
     (L.bettiBaseChange ℝ RealPuiseux) (L.closedBoundedGeneration ℝ),
   fun X => ⟨⟨Corollary327.puiseuxObjectEquiv X⟩,
     Corollary327.puiseuxPoints_cls L.quantifierElimination X,
     (L.corollary_3_27 X).1,
     (L.corollary_3_27 X).2,
     (corollary_3_27_class' L.quantifierElimination L.smoothProjectiveGeneration
       L.puiseuxPointKernel L.mccroryParusinski (L.theorem323 ℝ) (L.theorem323 RealPuiseux)
       L.singularComparison (L.bettiBaseChange ℝ RealPuiseux) (L.closedBoundedGeneration ℝ) X).1,
     (corollary_3_27_class' L.quantifierElimination L.smoothProjectiveGeneration
       L.puiseuxPointKernel L.mccroryParusinski (L.theorem323 ℝ) (L.theorem323 RealPuiseux)
       L.singularComparison (L.bettiBaseChange ℝ RealPuiseux) (L.closedBoundedGeneration ℝ) X).2⟩,
   fun X {_} φ hφ => corollary_3_27_formula' L.quantifierElimination L.smoothProjectiveGeneration
     L.puiseuxPointKernel L.mccroryParusinski (L.theorem323 ℝ) (L.theorem323 RealPuiseux)
     L.singularComparison (L.bettiBaseChange ℝ RealPuiseux) (L.closedBoundedGeneration ℝ) X φ hφ⟩

/-! ### Lemma 3.27A -/

/-- **Lemma 3.27A (trivialization of the fiber over an `rv`-disc)**:

In any `PaperGround` `P`, given a subfield `B ⊆ VF(S)`, a nonzero `a₀ ∈ VF(S)` with nontrivial
valuation (`P.v a₀ ≠ 1`, corresponding to additive `v(a₀) ≠ 0`), `u = rv(a₀)`, and a function
`f : Y → VF` with `Y ⊆ VF^n` such that:
- `B`-parameters alone suffice to define `Y` and `f`, and
- any `(B ∪ RV)`-formula satisfied by `a₀` is also satisfied by each `a ∈ u^♯`
  (`FiberDiscConditionII B a₀`),

there exists an `S`-definable bijection `Φ : f⁻¹(u^♯) ≃ u^♯ × f⁻¹(a₀)` whose first coordinate is
`f` (stated both as a definable `Equiv` and as a `GammaGroundBijection`). Consequently,
`[f⁻¹(u^♯)] = [u^♯] [f⁻¹(a₀)]` in `K VF_*` and `∫ [f⁻¹(u^♯)] = [1] ∫ [f⁻¹(a₀)]` in
`K RV[*]/(P − 1)`.

Lean form: the value group is written multiplicatively, so additive `v(a₀) ≠ 0` is `P.v a₀ ≠ 1`. -/
theorem lemma_3_27A {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M)
    (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hY : VFSetDefinableOver (vfFieldNames B) Y)
    (hf : VFFunDefinableOver (vfFieldNames B) f)
    (hii : FiberDiscConditionII B a₀) :
    (∃ Φ : fiberOverSet f (rvDisc (rv M a₀)) ≃ (rvDisc (rv M a₀) × fiberOver f a₀),
      (∀ x, (Φ x).1.val = f ⟨x.val, x.property.1⟩) ∧
      (P.S : Set M).Definable LRV
        {w : Fin n ⊕ (Fin 1 ⊕ Fin n) → M |
          ∃ x : fiberOverSet f (rvDisc (rv M a₀)),
            (∀ i, (x.val i).val = w (.inl i)) ∧
            ((Φ x).1.val).val = w (.inr (.inl 0)) ∧
            (∀ i, ((Φ x).2.val i).val = w (.inr (.inr i)))}) ∧
    (∃ Φ : GammaGroundBijection
        (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain
        ((rvDiscVFObj P a₀ ha₀S).product (fiberPointVFObj P B hB a₀ ha₀S f hf)).domain,
      ∀ q : (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain,
        (Φ.map q).val.1 (Fin.castAdd n (0 : Fin 1)) = f ⟨q.val.1, q.property.1⟩) ∧
    of (gammaGroundVFSemiringClass (fiberDiscVFObj P B hB a₀ ha₀S f hf)) =
      of (gammaGroundVFSemiringClass (rvDiscVFObj P a₀ ha₀S)) *
        of (gammaGroundVFSemiringClass (fiberPointVFObj P B hB a₀ ha₀S f hf)) ∧
    theorem_2_4_vfIntegral P
        (of (gammaGroundVFSemiringClass (fiberDiscVFObj P B hB a₀ ha₀S f hf))) =
      Ideal.Quotient.mk (ispIdeal P) (of (rvOneClass P)) *
        theorem_2_4_vfIntegral P
          (of (gammaGroundVFSemiringClass (fiberPointVFObj P B hB a₀ ha₀S f hf))) :=
  ⟨(MotivicMilnor.Section3.lemma_3_27A P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii).1,
   lemma_3_27A_gammaGroundBijection P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii,
   (MotivicMilnor.Section3.lemma_3_27A P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii).2.1,
   (MotivicMilnor.Section3.lemma_3_27A P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii).2.2⟩

/-! ### Example 3.28 -/

/-- **Example 3.28 (Condition (ii), thickened-fibre bijection, and integral identities for
`f(x, y) = x⁶ + x²y² + y⁶`, unconditional)**:

For `f(x, y) = x⁶ + x²y² + y⁶`, the curve `X = {f(x, y) = t}`, and its Milnor fiber `𝒳` on `𝓜²`:
1. In every Puiseux ambient `P`, for every `a ∈ rv(t)^♯` and nonzero polynomial `p ∈ ℝ[y]` (resp.
   `ℂ[y]`) with lowest nonzero term `c_j y^j`, `rv(p(a)) = rv(c_j) rv(t)^j = rv(p(t))`; hence
   Condition (ii) of Lemma 3.27A holds for `B = ℝ`, `a₀ = t` over `ℝ((t))` and for `B = ℂ`,
   `a₀ = t` over `ℂ((t))`.
2. Over both `S = ℝ((t))` and `S = ℂ((t))` (for every Puiseux ambient `P`, and in particular the
   fixed closed ambient), Lemma 3.27A yields a definable bijection from `𝒳` onto
   `rv(t)^♯ × (X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²)` whose first coordinate is `f`, giving the class identity
   `[𝒳] = [rv(t)^♯] [X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²]` in `K VF_*` and equation (3.19):
   `∫ [𝒳] = [1] ∫ [X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²]` in `K RV[*]/(P − 1)`.
3. In contrast to the complex curve `X(ℂ⟨⟨t⟩⟩)` — which has a point over every `x ∈ VF` and is not
   contained in `𝓜²` — every `ℝ⟨⟨t⟩⟩`-point of `X` lies in `𝓜(ℝ⟨⟨t⟩⟩)²`, so the bijection restricts
   to a bijection from `𝒳¹` onto `rv(t)^♯(ℝ⟨⟨t⟩⟩) × X` and yields
   `∫_{ℝ⟨⟨t⟩⟩} [𝒳¹] = [1] ∫_{ℝ⟨⟨t⟩⟩} [X]`. -/
theorem example_3_28_fiber_identities :
    (∀ P : PuiseuxAmbient,
      (∀ {a : VF P.N}, a ∈ rvDisc (realLaurentKummerGround P).rvUniformizer →
        ∀ (p : Polynomial ℝ), p ≠ 0 →
          rv P.N (p.eval₂ (ambientRealFieldHom P) a) =
            rv P.N (ambientRealFieldHom P (p.coeff p.natTrailingDegree)) *
              (realLaurentKummerGround P).rvUniformizer ^ p.natTrailingDegree ∧
          rv P.N (p.eval₂ (ambientRealFieldHom P) a) =
            rv P.N (p.eval₂ (ambientRealFieldHom P) (realLaurentKummerGround P).uniformizer.val)) ∧
      FiberDiscConditionII (ambientRealSubfield P) (realLaurentKummerGround P).uniformizer.val ∧
      (∀ {a : VF P.N}, a ∈ rvDisc (puiseuxKummerGround P).rvUniformizer →
        ∀ (p : Polynomial ℂ), p ≠ 0 →
          rv P.N (p.eval₂ (ambientComplexFieldHom P.e) a) =
            rv P.N (ambientComplexFieldHom P.e (p.coeff p.natTrailingDegree)) *
              (puiseuxKummerGround P).rvUniformizer ^ p.natTrailingDegree ∧
          rv P.N (p.eval₂ (ambientComplexFieldHom P.e) a) =
            rv P.N (p.eval₂ (ambientComplexFieldHom P.e) (puiseuxKummerGround P).uniformizer.val)) ∧
      FiberDiscConditionII (ambientComplexSubfield P) (puiseuxKummerGround P).uniformizer.val) ∧
    (∀ P : PuiseuxAmbient,
      (∃ Φ : GammaGroundBijection
          (example328MilnorFiberVFObj (realLaurentKummerGround P)).domain
          ((rvDiscVFObj (realLaurentKummerGround P).toPaperGround
              (realLaurentKummerGround P).uniformizer.val
              (realLaurentKummerGround P).uniformizer.property).product
            (example328CurveInMaximalVFObj (realLaurentKummerGround P))).domain,
        ∀ q : (example328MilnorFiberVFObj (realLaurentKummerGround P)).domain,
          (Φ.map q).val.1 (Fin.castAdd 2 (0 : Fin 1)) = example328Poly q.val.1) ∧
      of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj (realLaurentKummerGround P))) =
        of (gammaGroundVFSemiringClass
          (rvDiscVFObj (realLaurentKummerGround P).toPaperGround
            (realLaurentKummerGround P).uniformizer.val
            (realLaurentKummerGround P).uniformizer.property)) *
        of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj (realLaurentKummerGround P))) ∧
      theorem_2_4_vfIntegral (realLaurentKummerGround P).toPaperGround
          (of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj (realLaurentKummerGround P)))) =
        Ideal.Quotient.mk (ispIdeal (realLaurentKummerGround P).toPaperGround)
            (of (rvOneClass (realLaurentKummerGround P).toPaperGround)) *
          theorem_2_4_vfIntegral (realLaurentKummerGround P).toPaperGround
            (of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj (realLaurentKummerGround P)))) ∧
      (∃ Φ : GammaGroundBijection
          (example328MilnorFiberVFObj (puiseuxKummerGround P)).domain
          ((rvDiscVFObj (puiseuxKummerGround P).toPaperGround
              (puiseuxKummerGround P).uniformizer.val
              (puiseuxKummerGround P).uniformizer.property).product
            (example328CurveInMaximalVFObj (puiseuxKummerGround P))).domain,
        ∀ q : (example328MilnorFiberVFObj (puiseuxKummerGround P)).domain,
          (Φ.map q).val.1 (Fin.castAdd 2 (0 : Fin 1)) = example328Poly q.val.1) ∧
      of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj (puiseuxKummerGround P))) =
        of (gammaGroundVFSemiringClass
          (rvDiscVFObj (puiseuxKummerGround P).toPaperGround
            (puiseuxKummerGround P).uniformizer.val
            (puiseuxKummerGround P).uniformizer.property)) *
        of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj (puiseuxKummerGround P))) ∧
      theorem_2_4_vfIntegral (puiseuxKummerGround P).toPaperGround
          (of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj (puiseuxKummerGround P)))) =
        Ideal.Quotient.mk (ispIdeal (puiseuxKummerGround P).toPaperGround)
            (of (rvOneClass (puiseuxKummerGround P).toPaperGround)) *
          theorem_2_4_vfIntegral (puiseuxKummerGround P).toPaperGround
            (of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj (puiseuxKummerGround P))))) ∧
    ((∀ {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (K : KummerGround M),
        (∀ x : VF M, ∃ y : VF M, ![x, y] ∈ example328Curve K) ∧
        ¬ example328Curve K ⊆ maximalIdealSq K.toPaperGround) ∧
      (∀ P : PuiseuxAmbient,
        (realPuiseuxHenselianSubstructure P).trace
            (example328CurveVFObj (realLaurentKummerGround P)).domain.carrier =
          (realPuiseuxHenselianSubstructure P).trace
            (example328CurveInMaximalVFObj (realLaurentKummerGround P)).domain.carrier) ∧
      Nonempty
        (closedRealPuiseuxHenselianSubstructure.trace
            (example328MilnorFiberVFObj closedRealLaurentKummerGround).domain.carrier ≃
          closedRealPuiseuxHenselianSubstructure.trace
            ((rvDiscVFObj closedRealLaurentKummerGround.toPaperGround
                closedRealLaurentKummerGround.uniformizer.val
                closedRealLaurentKummerGround.uniformizer.property).product
              (example328CurveVFObj closedRealLaurentKummerGround)).domain.carrier) ∧
      traceVFIntegral closedRealPuiseuxHenselianSubstructure
          (of (traceVFSemiringClass
            (closedRealPuiseuxHenselianSubstructure.vfTraceObj
              (example328MilnorFiberVFObj closedRealLaurentKummerGround)))) =
        Ideal.Quotient.mk (ispIdealM closedRealPuiseuxHenselianSubstructure)
            (of (rvOneClassM closedRealPuiseuxHenselianSubstructure)) *
          traceVFIntegral closedRealPuiseuxHenselianSubstructure
            (of (traceVFSemiringClass
              (closedRealPuiseuxHenselianSubstructure.vfTraceObj
                (example328CurveVFObj closedRealLaurentKummerGround))))) :=
  ⟨fun P => ⟨fun ha p hp => realLaurent_rv_poly_eq P ha p hp,
     realLaurent_conditionII P,
     fun ha p hp => complexLaurent_rv_poly_eq P ha p hp,
     complexLaurent_conditionII P⟩,
   fun P => ⟨example_3_28_real_bijection_ambient P,
     example_3_28_real_vfClass_ambient P,
     example_3_28_real_integral_ambient P,
     example_3_28_complex_bijection_ambient P,
     example_3_28_complex_vfClass_ambient P,
     example_3_28_complex_integral_ambient P⟩,
   ⟨fun K => example_3_28_complexCurve_not_subset_maximalIdealSq K,
    example_3_28_realCurve_subset_maximalIdealSq,
    example_3_28_realTrace_bijection,
    example_3_28_realTrace_integral⟩⟩

/-- **Example 3.28 (geometry of `X = {x⁶ + x²y² + y⁶ = t} ⊆ ℝ⟨⟨t⟩⟩²` and `β^{ℝ⟨⟨t⟩⟩}([X]) = 1 + u`,
under `Section3Literature`)**:

1. Every point `(x, y) ∈ X = example328PuiseuxCurve ⊆ ℝ⟨⟨t⟩⟩²` lies in `𝓜(ℝ⟨⟨t⟩⟩)²`; hence `X` is
   closed in the product order topology and coordinate-bounded.
2. The defining polynomial `x⁶ + x²y² + y⁶ − t` has nonvanishing gradient at every point of `X`,
   and `X` is a closed bounded nonsingular algebraic subset of `ℝ⟨⟨t⟩⟩²` of dimension `1`.
3. Radial projection gives an explicit semialgebraic homeomorphism from `X` onto the unit circle
   `S¹(ℝ⟨⟨t⟩⟩)`.
4. Using `L.theorem323 RealPuiseux`, `L.tarskiSeidenberg RealPuiseux`, and
   `L.circleSemialgebraic RealPuiseux`, we obtain `β^{ℝ⟨⟨t⟩⟩}([X]) = 1 + u` (with `Polynomial.X`
   for `u`).

Lean form: the value `1 + u` is stated for `L.betaR RealPuiseux` applied to
`AlgebraicSets.algebraicSetClass example328PuiseuxCurve` in `RealVariety.K RealPuiseux`; the value of
`β^lim` and the comparison of the two homomorphisms are in `example_3_28` below. -/
theorem example_3_28_betaPuR (L : Section3Literature) :
    (∀ p ∈ example328PuiseuxCurve, ∀ i : Fin 2, p i ∈ realPuiseuxMaximalIdeal) ∧
    IsClosed example328PuiseuxCurve ∧
    AlgebraicSets.IsCoordinateBounded example328PuiseuxCurve ∧
    (∀ p ∈ example328PuiseuxCurve, AlgebraicSets.gradient Example328Beta.curvePoly p ≠ 0) ∧
    AlgebraicSets.IsClosedBoundedNonsingularAlgebraicSet example328PuiseuxCurve ∧
    Nonempty (Semialgebraic.Homeomorph
      Example328Beta.curve_isAlgebraicSet.toSemialgebraic
      (CircleValues.unitCircle_isAlgebraicSet RealPuiseux).toSemialgebraic) ∧
    L.betaR RealPuiseux (AlgebraicSets.algebraicSetClass example328PuiseuxCurve) =
      1 + Polynomial.X :=
  letI := L.tarskiSeidenberg RealPuiseux
  ⟨example328_subset_maximalIdeal,
   example328_isClosed,
   example328_isCoordinateBounded,
   example328_gradient_ne_zero,
   example328_isClosedBoundedNonsingular,
   ⟨example328_homeomorph_unitCircle⟩,
   example328_betaPuR (L.theorem323 RealPuiseux) (L.circleSemialgebraic RealPuiseux)⟩

/-- **Example 3.28 (`β^lim` and `β^puR` differ)**: let `X` be the `puR`-variety given by
`x⁶ + x²y² + y⁶ = t`, as an object of `K tRVar_S`.

(a) The motivic volume over `puR` of the trace of `X` is the real motivic Milnor fibre `𝒮¹` of the
    polynomial of Example 3.22 (by Lemma 3.27A and the real trace bijection of the example).
(b) Hence `β^lim([X]) = β(𝒮¹) = 0`.
(c) `β^puR([X]) = 1 + u`, since `X` is closed, bounded, nonsingular and semialgebraically a circle.
(d) So the two homomorphisms `β^lim` and `β^puR` are different.

Lean form: `X` is `example328PuiseuxObject`, defined by the polynomial with Laurent coefficients;
the literature inputs come from `L`. -/
theorem example_3_28 (L : Section3Literature) :
    VolPuR (PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls example328PuiseuxObject)) =
        positiveMotivicMilnorClass example322GermChart example322GermChart_etale ∧
      L.betaLim (PuiseuxVariety.cls example328PuiseuxObject) = 0 ∧
      L.betaPuR (PuiseuxVariety.cls example328PuiseuxObject) = 1 + Polynomial.X ∧
      L.betaLim ≠ L.betaPuR :=
  ⟨example328_volPuR_eq_positiveMotivicMilnorClass, MotivicMilnor.Section3.example_3_28 L⟩

end MotivicMilnor.Section3.Paper
