import MilnorSection3.Examples.Example322
import MilnorSection3.Poincare.Example322Beta
import MilnorSection3.Poincare.Example328Beta
import MilnorSection3.Literature

/-!
# Section 3 · Examples 3.22 and 3.28: virtual Poincaré polynomials of `𝒮¹` and `{x⁶ + x²y² + y⁶ = t}`

This module completes Examples 3.22 and 3.28 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin) by joining the real motivic Milnor fiber computation for
`f(x, y) = x⁶ + x²y² + y⁶` (`Examples/Example322.lean`), the real virtual Poincaré polynomial
computation (`Poincare/Example322Beta.lean`), the fiber-disc trace integral identity
(`FiberDisc.lean`), the Laurent-defined Puiseux variety category (`Poincare/PuiseuxVarieties.lean`,
`Poincare/PuiseuxVarietyTrace.lean`, `Poincare/LimitPoincare.lean`), and the real-Puiseux virtual
Poincaré polynomial computation (`Poincare/Example328Beta.lean`):

* **Class identities in `K RVar`**: the real constructible classes `example322CurveRealClass`,
  `krVarTorusClass`, and `example322TwoRootsClass` coincide with the algebraic-set and variety
  classes `example322CurveClass`, `gmClass`, and `twoPointClass`.
* **Example 3.22 (virtual Poincaré polynomial of `𝒮¹`)**: `𝒮¹ = 2[{x⁶ + x²y² = 1}] − 2[𝔾_m]` in
  `K RVar`, and `β(𝒮¹) = 0` (`example322_beta_positiveMotivicMilnorClass`, `example_3_22`).
* **The `puR`-variety `X = {x⁶ + x²y² + y⁶ = t}` in `KPuiseux`**: presented as a Laurent-defined
  object `example328PuiseuxObject : PuiseuxVariety.PuiseuxObject`, whose trace under
  `PuiseuxVariety.vfTraceHom` is the `puR`-trace of `example328CurveVFObj` and whose image under
  `PuiseuxVariety.forget` is `AlgebraicSets.algebraicSetClass example328PuiseuxCurve`.
* **Motivic volume comparison (`Vol_puR([X]) = Vol_puR([𝒳¹]) = 𝒮¹`)**: deduced from the trace
  integral identity `∫_puR [𝒳¹] = [1] · ∫_puR [X]`, the factorization of `Vol_puR` through
  `traceVFIntegral`, and the fact that the bounded trace retraction sends `[1]` to `1`.
* **Example 3.28 (`β^lim([X]) ≠ β^puR([X])`)**: `β^lim([X]) = 0`, `β^puR([X]) = 1 + u`, and hence
  `β^lim ≠ β^puR` (`example328_betaLim`, `example328_betaPuR_cls`, `example328_betaLim_ne_betaPuR`,
  `example_3_28`).

Conventions: the value group `Γ` is written multiplicatively, `K RVar` and `RealVariety.K RealPuiseux`
are presented as real-point quotients of `K Var`, `KPuiseux` uses the affine constructible
presentation over `ℝ((t))`, and literature inputs are supplied through their named propositions or
`Section3Literature`.

## Namespace conventions

* Auxiliary variety-presentation, uniformizer, and trace-retraction lemmas live in
  `MotivicMilnor.Section3.Examples.Example328`.
* Paper-level objects, class comparisons, and the statements of Examples 3.22 and 3.28 live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

open scoped MotivicMilnor.Section3.RealPuiseuxClosed

namespace MotivicMilnor.Section3

namespace Examples.Example328

open Examples.Example322Partition (A₀ N₀ K₀ P₀ M₀)

/-! ### Part 1 · Comparing `realConstructibleClass` with `VirtualPoincare.algebraicSetClass` -/

/-- Closed immersion `Spec (ℝ[x]/I(V)) ⟶ 𝔸^n_ℝ` associated to a subset `V ⊆ ℝ^n`. -/
def algebraicSetInclusion {n : ℕ} (V : Set (Fin n → ℝ)) :
    Variety.Morphism (VirtualPoincare.algebraicSetVariety V)
      (Variety.RealPointComparison.affineSpace ℝ n) where
  hom := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (VirtualPoincare.vanishingIdealR V)))
  overBase := by
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (VirtualPoincare.vanishingIdealR V))) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℝ (VirtualPoincare.coordinateRing V)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl

/-- `algebraicSetInclusion V` is a closed immersion (hence an immersion). -/
theorem algebraicSetInclusion_isClosedImmersion {n : ℕ} (V : Set (Fin n → ℝ)) :
    IsClosedImmersion (algebraicSetInclusion V).hom :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- Prime-spectrum range of `algebraicSetInclusion V`: the primes containing `I(V)`. -/
theorem algebraicSetInclusion_range_mem {n : ℕ} (V : Set (Fin n → ℝ))
    (𝔭 : PrimeSpectrum (MvPolynomial (Fin n) ℝ)) :
    𝔭 ∈ Set.range (algebraicSetInclusion V).hom ↔
      VirtualPoincare.vanishingIdealR V ≤ 𝔭.asIdeal := by
  let I := VirtualPoincare.vanishingIdealR V
  change 𝔭 ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) ↔ I ≤ 𝔭.asIdeal
  constructor
  · rintro ⟨𝔮, rfl⟩ p hp
    change Ideal.Quotient.mk I p ∈ 𝔮.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact 𝔮.asIdeal.zero_mem
  · intro hle
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ 𝔭.asIdeal := by
      simpa only [Ideal.mk_ker] using hle
    let 𝔮 : PrimeSpectrum (MvPolynomial (Fin n) ℝ ⧸ I) :=
      ⟨Ideal.map (Ideal.Quotient.mk I) 𝔭.asIdeal,
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker⟩
    refine ⟨𝔮, PrimeSpectrum.ext ?_⟩
    change Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) 𝔭.asIdeal) = 𝔭.asIdeal
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr hle

/-- For every real algebraic set `V ⊆ ℝ^n`, its constructible class `realConstructibleClass V`
coincides with `VirtualPoincare.algebraicSetClass V` in `KRVar`. -/
theorem realConstructibleClass_eq_algebraicSetClass {n : ℕ} (V : Set (Fin n → ℝ))
    (hV : VirtualPoincare.IsAlgebraicSet V) (hVc : RealConstructible.IsAlgConstructible V) :
    realConstructibleClass V hVc = VirtualPoincare.algebraicSetClass V := by
  let f := algebraicSetInclusion V
  have : IsClosedImmersion f.hom := algebraicSetInclusion_isClosedImmersion V
  have hD : IsConstructible (Set.range f.hom) := by
    let _ := (Variety.RealPointComparison.affineSpace ℝ n).noetherian
    exact locallyClosed_constructible_of_noetherian f.hom.isLocallyClosed_range
  have hbot : (default : PrimeSpectrum ℝ).asIdeal = ⊥ :=
    Ideal.eq_bot_of_prime (default : PrimeSpectrum ℝ).asIdeal
  rw [realConstructibleClass_eq_locus V hVc (Set.range f.hom) hD (fun p => by
    let x : Fin n → ℝ :=
      (Variety.RealPointComparison.affinePointLocusEquiv
        (Variety.RealPointComparison.affineSpaceAffine ℝ n)
        (Variety.RealPointComparison.affineSpacePresentation ℝ n) p).val
    have hp_eq : p.val = Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) :=
      Variety.RealPointComparison.affineSpace_point_val_eq n p
    have hp_pt : p.val (default : PrimeSpectrum ℝ) =
        PrimeSpectrum.comap (MvPolynomial.eval x) (default : PrimeSpectrum ℝ) :=
      congrArg (fun m : Spec (.of ℝ) ⟶ (Variety.RealPointComparison.affineSpace ℝ n).scheme =>
        m (default : PrimeSpectrum ℝ)) hp_eq
    rw [hp_pt, algebraicSetInclusion_range_mem]
    change VirtualPoincare.vanishingIdealR V ≤
        Ideal.comap (MvPolynomial.eval x) (default : PrimeSpectrum ℝ).asIdeal ↔ x ∈ V
    have hzero : VirtualPoincare.vanishingIdealR V ≤
        Ideal.comap (MvPolynomial.eval x) (default : PrimeSpectrum ℝ).asIdeal ↔
        x ∈ MvPolynomial.zeroLocus ℝ (VirtualPoincare.vanishingIdealR V) := by
      simp only [IsConcreteLE.le_iff, Ideal.mem_comap, hbot, Ideal.mem_bot,
        MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    exact hzero.trans (by rw [hV]))]
  exact congrArg XiR (Variety.constructibleClass_of_immersion f)

/-! ### Part 2 · Comparing `RealVariety.pointsBCRQuotGen` with `AlgebraicSets.algebraicSetClass` -/

attribute [local instance] Variety.RealPointComparison.coordinateAlgebra

/-- Coordinate-ring identification `K[x]/I(V) ≃ₐ[K] Γ(Spec (K[x]/I(V)), ⊤)`. -/
def algebraicSetCoordEquiv {K : Type} [Field K] {n : ℕ} (V : Set (Fin n → K)) :
    AlgebraicSets.coordinateRing V ≃ₐ[K] Γ((AlgebraicSets.algebraicSetVariety V).scheme, ⊤) := by
  let A : CommRingCat := .of (AlgebraicSets.coordinateRing V)
  let e := Variety.AffineRealDescent.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso A).symm
  refine { e with commutes' := fun c => ?_ }
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap K (AlgebraicSets.coordinateRing V)))
  exact congrArg (fun f : CommRingCat.of K ⟶ Γ(Spec A, ⊤) => f c) hnat

/-- For every algebraic set `V ⊆ K^n`, the comparison map `RealVariety.pointsBCRQuotGen K` sends
`AlgebraicSets.algebraicSetClass V` to the constructible class of `V`. -/
theorem pointsBCRQuotGen_algebraicSetClass {K : Type} [Field K] {n : ℕ}
    (V : Set (Fin n → K)) (hV : AlgebraicSets.IsAlgebraicSet V) :
    RealVariety.pointsBCRQuotGen K (AlgebraicSets.algebraicSetClass V) =
      RealConstructible.cls ⟨n, V, hV.isAlgConstructible⟩ := by
  obtain ⟨s, hs⟩ := (AlgebraicSets.vanishingIdeal V).fg_of_isNoetherianRing
  let A : Variety.AffineObject K :=
    ⟨AlgebraicSets.algebraicSetVariety V,
      inferInstanceAs (IsAffine (Spec (.of (AlgebraicSets.coordinateRing V))))⟩
  let e := algebraicSetCoordEquiv V
  let P : Variety.RealPointComparison.AffineCoordPresentation A :=
    { arity := n
      quotient := e.toAlgHom.comp (Ideal.Quotient.mkₐ K (AlgebraicSets.vanishingIdeal V))
      surjective := e.surjective.comp Ideal.Quotient.mk_surjective
      equations := s
      kernel := by
        rw [hs]
        ext p
        change e (Ideal.Quotient.mkₐ K (AlgebraicSets.vanishingIdeal V) p) = 0 ↔
          p ∈ AlgebraicSets.vanishingIdeal V
        rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] }
  rw [AlgebraicSets.algebraicSetClass, RealVariety.pointsBCRQuotGen_cls]
  change RealVariety.pointsBCRGen K (Variety.cls A.val) = _
  rw [RealVariety.pointsBCRGen_cls_affine A P]
  apply RealConstructible.cls_biregular
  apply RealConstructible.BiregularIso.ofEqDomain
  ext x
  change (∀ p ∈ s, MvPolynomial.eval x p = 0) ↔ x ∈ V
  have hspan : (∀ p ∈ s, MvPolynomial.eval x p = 0) ↔
      x ∈ MvPolynomial.zeroLocus K (Ideal.span (s : Set (MvPolynomial (Fin n) K))) := by
    simp only [MvPolynomial.zeroLocus_span, SetLike.mem_coe, MvPolynomial.aeval_eq_eval]
    rfl
  rw [hspan, hs, hV]

/-! ### Part 3 · Uniformizer compatibility across `ℝ((t))`, `ℝ⟨⟨t⟩⟩`, and `VF` -/

/-- `realLaurentToRealPuiseux` maps `HahnSeries.single 1 1` to `realPuiseuxUniformizer`. -/
theorem realLaurentToRealPuiseux_single_one :
    realLaurentToRealPuiseux (HahnSeries.single (1 : ℤ) (1 : ℝ)) = realPuiseuxUniformizer :=
  rfl

/-- `ambientRealLaurentHom` maps `HahnSeries.single 1 1` to the ambient uniformizer `t`. -/
theorem ambientRealLaurentHom_single_one :
    ambientRealLaurentHom A₀ (HahnSeries.single (1 : ℤ) (1 : ℝ)) = K₀.uniformizer.val :=
  rfl

/-! ### Part 4 · Value of the bounded trace retraction `𝔼_{b, M}` on `[1(M)]` -/

/-- The bounded trace retraction `𝔼_{b, M}` sends the singleton class `[1(M)]` in
`K RV_M[*]/(P − 1)` to `1` in `!K RES_M`. -/
theorem retractionBM_rvOneClassM {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {P : PaperGround U} (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    retractionBM M hdiv (Ideal.Quotient.mk (ispIdealM M) (of (rvOneClassM M))) = 1 := by
  have h1 : Ideal.Quotient.mk (ispIdealM M) (of (rvOneClassM M)) =
      rvQuotientTraceRingHom M (Ideal.Quotient.mk (ispIdeal P) (of (rvOneClass P))) := by
    rw [rvQuotientTraceRingHom_mk, rvTraceRingHom_of, rvTraceHom_class]
  rw [h1]
  have hcomm := RingHom.congr_fun (retractionBM_commutes_with_retractionB M hdiv)
    (Ideal.Quotient.mk (ispIdeal P) (of (rvOneClass P)))
  simp only [RingHom.comp_apply, retractionBOnQuotient_mk, remark_2_11_retractionB_one P,
    map_one] at hcomm
  exact hcomm

end Examples.Example328

open Examples.Example322Partition (A₀ N₀ K₀ P₀ M₀)
open Examples.Example328

/-! ### Part 1 · Class identities in `K RVar` for Example 3.22 -/

/-- **Example 3.22 (curve class comparison in `K RVar`)**:
the constructible-point class `example322CurveRealClass` of `{x⁶ + x²y² = 1}` equals the
algebraic-set class `example322CurveClass` in `KRVar`. -/
theorem example322CurveRealClass_eq_example322CurveClass :
    example322CurveRealClass = example322CurveClass :=
  realConstructibleClass_eq_algebraicSetClass example322Curve Example322Beta.curve_isAlgebraicSet
    example322CurveSet_isAlgConstructible

/-- **Example 3.22 (torus class comparison in `K RVar`)**:
the dihedral-forgetful torus class `krVarTorusClass` equals `gmClass` in `KRVar`. -/
theorem krVarTorusClass_eq_gmClass :
    krVarTorusClass = gmClass := by
  have hA : krVarAffineClass = affineLineClass := krVarAffineClass_eq
  rw [krVarTorusClass_eq.1, hA, affineLineClass_eq_gmClass_add_one]
  ring

/-- **Example 3.22 (two-point class comparison in `K RVar`)**:
the constructible-point class `example322TwoRootsClass` of `{x² = 1}` equals the algebraic-set
class `twoPointClass` in `KRVar`. -/
theorem example322TwoRootsClass_eq_twoPointClass :
    example322TwoRootsClass = twoPointClass :=
  example322TwoRootsClass_eq.2.trans twoPointClass_eq_two.symm

/-- **Example 3.22 (`𝒮¹ = 2[{x⁶ + x²y² = 1}] − 2[𝔾_m]` in algebraic-set classes)**:
the real motivic Milnor class `𝒮¹` of `f(x, y) = x⁶ + x²y² + y⁶` at the origin equals
`2 * example322CurveClass - 2 * gmClass` in `KRVar`. -/
theorem example322_positiveMotivicMilnorClass_eq_algebraicSet :
    positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
      2 * example322CurveClass - 2 * gmClass := by
  rw [example322_positiveMotivicMilnorClass.2.2,
    example322CurveRealClass_eq_example322CurveClass, krVarTorusClass_eq_gmClass]

/-! ### Part 2 · Example 3.22: virtual Poincaré polynomial of `𝒮¹` -/

/-- **Example 3.22 (`β(𝒮¹) = 0`)**:
for `f(x, y) = x⁶ + x²y² + y⁶` on `𝔸²` at the origin, the virtual Poincaré polynomial of the real
motivic Milnor fiber class `𝒮¹` vanishes in `ℤ[u]`, assuming `McCroryParusinskiTheorem` and
`RealCircleHomologyHypothesis`. -/
theorem example322_beta_positiveMotivicMilnorClass
    (h : McCroryParusinskiTheorem) (hS1 : RealCircleHomologyHypothesis) :
    beta h (positiveMotivicMilnorClass example322GermChart example322GermChart_etale) = 0 := by
  rw [example322_positiveMotivicMilnorClass_eq_algebraicSet]
  exact example322_beta_eq_zero' h hS1

/-- **Example 3.22 (`β(Vol_puR([𝒳¹])) = 0`)**:
equivalently, the virtual Poincaré polynomial of `Vol_puR([𝒳¹])` vanishes in `ℤ[u]`. -/
theorem example322_beta_volPuR
    (h : McCroryParusinskiTheorem) (hS1 : RealCircleHomologyHypothesis) :
    beta h (VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj))) = 0 := by
  rw [← example322_positiveMotivicMilnorClass.1]
  exact example322_beta_positiveMotivicMilnorClass h hS1

/-- **Example 3.22 (packaged form under `Section3Literature`)**:
for `f(x, y) = x⁶ + x²y² + y⁶` on `𝔸²` at the origin, the real motivic Milnor fiber class `𝒮¹` in
`K RVar` equals `2[{x⁶ + x²y² = 1}] − 2[𝔾_m]`, and its virtual Poincaré polynomial `β(𝒮¹)` is `0`. -/
theorem example_3_22 (L : Section3Literature) :
    positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
        2 * example322CurveClass - 2 * gmClass ∧
      L.beta (positiveMotivicMilnorClass example322GermChart example322GermChart_etale) = 0 :=
  ⟨example322_positiveMotivicMilnorClass_eq_algebraicSet,
   example322_beta_positiveMotivicMilnorClass L.mccroryParusinski L.circleSingular⟩

/-! ### Part 3 · Example 3.28: the `puR`-variety `X = {x⁶ + x²y² + y⁶ = t}` in `KPuiseux` -/

/-- The uniformizer `t ∈ ℝ((t))` (`RealLaurent`). -/
def example328LaurentUniformizer : RealLaurent :=
  HahnSeries.single (1 : ℤ) (1 : ℝ)

/-- The Laurent-coefficient defining polynomial `X₀⁶ + X₀² X₁² + X₁⁶ − t ∈ ℝ((t))[X₀, X₁]` of the
curve `X` in Example 3.28. -/
def example328LaurentPoly : MvPolynomial (Fin 2) RealLaurent :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 6 -
    MvPolynomial.C example328LaurentUniformizer

/-- **Example 3.28 (the `puR`-variety `X = {x⁶ + x²y² + y⁶ = t}` defined over `ℝ((t))`)**:
presented as an object of the Laurent-defined affine constructible category
`PuiseuxVariety.PuiseuxObject` (the generators of `KPuiseux`). -/
def example328PuiseuxObject : PuiseuxVariety.PuiseuxObject :=
  ⟨2, RealConstructible.AlgFormula.zero example328LaurentPoly⟩

/-- The `puR`-point set of `example328PuiseuxObject` is `example328PuiseuxCurve`. -/
theorem example328PuiseuxObject_domain :
    example328PuiseuxObject.domain = example328PuiseuxCurve := by
  ext (p : Fin 2 → RealPuiseux)
  change MvPolynomial.aeval p example328LaurentPoly = 0 ↔
    p 0 ^ 6 + p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 6 = realPuiseuxUniformizer
  simp only [example328LaurentPoly, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, sub_eq_zero]
  change p 0 ^ 6 + p 0 ^ 2 * p 1 ^ 2 + p 1 ^ 6 =
      realLaurentToRealPuiseux (HahnSeries.single (1 : ℤ) (1 : ℝ)) ↔ _
  rw [realLaurentToRealPuiseux_single_one]

/-- **Example 3.28 (trace object comparison)**:
the `VF_puR`-trace object of `example328PuiseuxObject` coincides with the `puR`-trace of
`example328CurveVFObj closedRealLaurentKummerGround`. -/
theorem example328PuiseuxObject_traceVFObject :
    PuiseuxVariety.traceVFObject example328PuiseuxObject =
      M₀.vfTraceObj (example328CurveVFObj K₀) := by
  let _ : Algebra RealLaurent (VF N₀) := (ambientRealLaurentHom A₀).toAlgebra
  have hcar :
      (PuiseuxVarietyTrace.formulaObject example328PuiseuxObject.formula).domain.carrier =
        (example328CurveVFObj K₀).domain.carrier := by
    ext (q : Mixed N₀ 2 0)
    change MvPolynomial.aeval q.1 example328LaurentPoly = 0 ↔
      q.1 0 ^ 6 + q.1 0 ^ 2 * q.1 1 ^ 2 + q.1 1 ^ 6 = K₀.uniformizer.val
    simp only [example328LaurentPoly, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, sub_eq_zero]
    change q.1 0 ^ 6 + q.1 0 ^ 2 * q.1 1 ^ 2 + q.1 1 ^ 6 =
        ambientRealLaurentHom A₀ (HahnSeries.single (1 : ℤ) (1 : ℝ)) ↔ _
    rw [ambientRealLaurentHom_single_one]
  change TraceVFObj.mk 2 0
      (M₀.trace (PuiseuxVarietyTrace.formulaObject example328PuiseuxObject.formula).domain.carrier) _ =
    TraceVFObj.mk 2 0 (M₀.trace (example328CurveVFObj K₀).domain.carrier) _
  simp only [hcar]

/-- **Example 3.28 (trace class under `PuiseuxVariety.vfTraceHom`)**:
the natural homomorphism `K tRVar_S → K VF_puR` sends `[X]` to the class of the `puR`-trace of
`example328CurveVFObj closedRealLaurentKummerGround`. -/
theorem example328PuiseuxObject_vfTraceHom :
    PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls example328PuiseuxObject) =
      of (traceVFSemiringClass (M₀.vfTraceObj (example328CurveVFObj K₀))) := by
  rw [PuiseuxVariety.vfTraceHom_cls, example328PuiseuxObject_traceVFObject]
  rfl

/-- **Example 3.28 (forgetful image in `RealVariety.K RealPuiseux`)**:
under the forgetful homomorphism `PuiseuxVariety.forget hpoints` used to define `β^puR`, the class
of `example328PuiseuxObject` maps to `AlgebraicSets.algebraicSetClass example328PuiseuxCurve`. -/
theorem example328PuiseuxObject_forget
    (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux) :
    PuiseuxVariety.forget hpoints (PuiseuxVariety.cls example328PuiseuxObject) =
      AlgebraicSets.algebraicSetClass example328PuiseuxCurve := by
  apply hpoints.injective
  rw [PuiseuxVariety.pointsBCRQuotGen_forget_cls,
    pointsBCRQuotGen_algebraicSetClass example328PuiseuxCurve Example328Beta.curve_isAlgebraicSet]
  apply RealConstructible.cls_biregular
  exact RealConstructible.BiregularIso.ofEqDomain _ _ example328PuiseuxObject_domain

/-! ### Part 4 · Example 3.28: `Vol_puR([X]) = Vol_puR([𝒳¹]) = 𝒮¹` -/

/-- **Example 3.28 (`Vol_puR([X]) = Vol_puR([𝒳¹])`)**:
applying `Θ_puR ∘ 𝔼_{b, puR}` to the trace integral identity `∫_puR [𝒳¹] = [1] · ∫_puR [X]` and
using `𝔼_{b, puR}([1]) = 1` shows that `Vol_puR` takes the same value on `[X]` and `[𝒳¹]`. -/
theorem example328_volPuR_eq_milnorVolume :
    VolPuR (PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls example328PuiseuxObject)) =
      VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) := by
  rw [example328PuiseuxObject_vfTraceHom]
  symm
  change ThetaPuR
      (retractionBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (traceVFIntegral M₀ (of (traceVFSemiringClass example322RealMilnorFiberObj)))) =
    ThetaPuR
      (retractionBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (traceVFIntegral M₀ (of (traceVFSemiringClass (M₀.vfTraceObj (example328CurveVFObj K₀))))))
  change ThetaPuR
      (retractionBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (traceVFIntegral M₀
          (of (traceVFSemiringClass (M₀.vfTraceObj (example328MilnorFiberVFObj K₀)))))) = _
  rw [example_3_28_realTrace_integral, map_mul,
    retractionBM_rvOneClassM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma, one_mul]

/-- **Example 3.28 (`Vol_puR([X]) = 𝒮¹`)**:
the real-Puiseux motivic volume of the trace of `X = {x⁶ + x²y² + y⁶ = t}` equals the real
motivic Milnor fiber class `𝒮¹` of `f(x, y) = x⁶ + x²y² + y⁶` at the origin in `K RVar`. -/
theorem example328_volPuR_eq_positiveMotivicMilnorClass :
    VolPuR (PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls example328PuiseuxObject)) =
      positiveMotivicMilnorClass example322GermChart example322GermChart_etale :=
  example328_volPuR_eq_milnorVolume.trans example322_positiveMotivicMilnorClass.1.symm

/-! ### Part 5 · Example 3.28: `β^lim([X]) = 0`, `β^puR([X]) = 1 + u`, and `β^lim ≠ β^puR` -/

/-- **Example 3.28 (`β^lim([X]) = 0`)**:
the limit virtual Poincaré polynomial of `X = {x⁶ + x²y² + y⁶ = t}` vanishes, since
`Vol_puR([X]) = 𝒮¹` and `β(𝒮¹) = 0`. -/
theorem example328_betaLim
    (h : McCroryParusinskiTheorem) (hS1 : RealCircleHomologyHypothesis) :
    betaLim h (PuiseuxVariety.cls example328PuiseuxObject) = 0 := by
  change beta h (VolPuR (PuiseuxVariety.vfTraceHom (PuiseuxVariety.cls example328PuiseuxObject))) = 0
  rw [example328_volPuR_eq_positiveMotivicMilnorClass]
  exact example322_beta_positiveMotivicMilnorClass h hS1

/-- **Example 3.28 (`β^puR([X]) = 1 + u`)**:
the real-Puiseux virtual Poincaré polynomial of `X = {x⁶ + x²y² + y⁶ = t}` in `KPuiseux` equals
`1 + u` (writing `Polynomial.X` for `u`), since `X` is closed, bounded, nonsingular, and
semialgebraically homeomorphic to the unit circle over `ℝ⟨⟨t⟩⟩`. -/
theorem example328_betaPuR_cls
    (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux)
    (h : Theorem323Hypothesis RealPuiseux)
    [Semialgebraic.TarskiSeidenberg RealPuiseux]
    (hS1 : SemialgebraicCircleHomologyHypothesis RealPuiseux) :
    betaPuR hpoints h (PuiseuxVariety.cls example328PuiseuxObject) = 1 + Polynomial.X := by
  change betaR h (PuiseuxVariety.forget hpoints (PuiseuxVariety.cls example328PuiseuxObject)) = _
  rw [example328PuiseuxObject_forget hpoints]
  exact example328_betaPuR h hS1

/-- **Example 3.28 (`β^lim ≠ β^puR`)**:
the two homomorphisms `β^lim` and `β^puR` from `K tRVar_S` to `ℤ[u]` do not coincide, witnessed by
the curve `X = {x⁶ + x²y² + y⁶ = t}`. -/
theorem example328_betaLim_ne_betaPuR
    (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux)
    (h : McCroryParusinskiTheorem) (hS1 : RealCircleHomologyHypothesis)
    (h323 : Theorem323Hypothesis RealPuiseux)
    [Semialgebraic.TarskiSeidenberg RealPuiseux]
    (hS1sa : SemialgebraicCircleHomologyHypothesis RealPuiseux) :
    betaLim h ≠ betaPuR hpoints h323 := by
  intro hEq
  have hval := congrArg (fun f : PuiseuxVariety.KPuiseux →+* Polynomial ℤ =>
      f (PuiseuxVariety.cls example328PuiseuxObject)) hEq
  rw [example328_betaLim h hS1, example328_betaPuR_cls hpoints h323 hS1sa] at hval
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff 0) hval
  simp at hcoeff

/-- **Example 3.28 (packaged form under `Section3Literature`)**:
for the real Puiseux curve `X = {x⁶ + x²y² + y⁶ = t}` defined over `ℝ((t))`, we have
`β^lim([X]) = 0`, `β^puR([X]) = 1 + u` (writing `Polynomial.X` for `u`), and consequently
`β^lim ≠ β^puR`. -/
theorem example_3_28 (L : Section3Literature) :
    L.betaLim (PuiseuxVariety.cls example328PuiseuxObject) = 0 ∧
      L.betaPuR (PuiseuxVariety.cls example328PuiseuxObject) = 1 + Polynomial.X ∧
      L.betaLim ≠ L.betaPuR := by
  have : Semialgebraic.TarskiSeidenberg RealPuiseux := L.tarskiSeidenberg RealPuiseux
  exact
    ⟨example328_betaLim L.mccroryParusinski L.circleSingular,
     example328_betaPuR_cls L.puiseuxPointKernel (L.theorem323 RealPuiseux)
       (L.circleSemialgebraic RealPuiseux),
     example328_betaLim_ne_betaPuR L.puiseuxPointKernel L.mccroryParusinski L.circleSingular
       (L.theorem323 RealPuiseux) (L.circleSemialgebraic RealPuiseux)⟩

end MotivicMilnor.Section3
