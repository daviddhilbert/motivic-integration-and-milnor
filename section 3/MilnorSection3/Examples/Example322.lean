import MilnorSection3.Examples.Example322Integrals
import MilnorSection3.Theta.Volumes
import MilnorSection3.Zeta.MilnorClassComparison

/-!
# Section 3 · Example 3.22 (real motivic volume and identity (3.17) in `K RVar`)

Formalization of the real motivic volume evaluation and identity (3.17) of Example 3.22 in
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin) for `f(x, y) = x⁶ + x²y² + y⁶` on
`𝔸²` at the origin.

Combining the seven-piece partition `𝒳¹ = A ⊔ A' ⊔ B ⊔ B' ⊔ C ⊔ C' ⊔ D` (`Example322Partition`)
with the four `puR`-motivic integrals and bounded Euler characteristics (`Example322Integrals`),
this module establishes:

* general `K RVar` bridge lemmas identifying `realConstructibleClass` of any basic cell
  `V(A) ∩ D(g) ⊆ ℝ^n` with `XiR (Variety.cls (basicCellVariety A g).val)`
  (`realConstructibleClass_basicCell`) and showing that every real point singleton `{a} ⊆ ℝ^n` has
  class `1` in `K RVar` (`realConstructibleClass_singleton`);
* the classes in `K RVar` of the real algebraic sets and corresponding `ℝ`-varieties appearing in
  Example 3.22:
  - `[𝔾_m] = [𝔸¹_ℝ] − 1` (`krVarTorusClass`, proved equal to `XiR [D(X₀)]`, `realConstructibleClass
    {x ≠ 0}`, and `ThetaPuR (reducedRESTraceTorusClass M₀)`),
  - `[{x⁶ = 1}]` (`example322SixRootsClass`, proved equal to `XiR [V(X₀⁶ − 1)]` and to `2`),
  - `[{x² = 1}]` (`example322TwoRootsClass`, proved equal to `XiR [V(X₀² − 1)]` and to `2`),
  - `[{x⁶ + x²y² = 1}]` (`example322CurveRealClass`, proved equal to `XiR [V(X₀⁶ + X₀²X₁² − 1)]`),
  - `[{x⁶ + x²y² = 1} ∩ 𝔾_m²]` (`example322CurveTorusClass`, proved equal to
    `XiR [V(X₀⁶ + X₀²X₁² − 1) ∩ D(X₀X₁)]`),
  together with the scissor identity `[{x⁶ = 1}] + [{x⁶ + x²y² = 1} ∩ 𝔾_m²] = [{x⁶ + x²y² = 1}]`
  (`example322_curve_scissor`);
* the real Kummer-coordinate images `g_r(U(puR)) ⊆ ℝ^n` of the three `RES` objects
  `example322ResA`, `example322ResC`, and `example322ResD`;
* the values of `Vol_puR` on the four pieces (`example322_VolPuR_A`, `example322_VolPuR_B`,
  `example322_VolPuR_C`, `example322_VolPuR_D`);
* the full chain of identities (3.17) in `K RVar` (`example322_volPuR_eq_3_17`) and the matching
  evaluation of the real motivic Milnor class `𝒮¹` (`example322_positiveMotivicMilnorClass`):
  `Vol_puR([𝒳¹]) = 2 Vol_puR([A]) + 2 Vol_puR([B]) + 2 Vol_puR([C]) + Vol_puR([D])`
  `= 2[{x⁶ = 1}] + 2[{x⁶ + x²y² = 1} ∩ 𝔾_m²] − [𝔾_m][{x² = 1}]`
  `= 2[{x⁶ + x²y² = 1}] − [𝔾_m][{x² = 1}]`
  `= 2[{x⁶ + x²y² = 1}] − 2[𝔾_m]`.

Conventions: `K RVar` is presented as the quotient `KRVar = K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩`, the value
group `Γ` is written multiplicatively, and the working category of dihedral varieties uses affine
orbit neighbourhoods instead of quasi-projectivity.

## Namespace conventions

* Auxiliary Kummer-image and real-point variety lemmas live in
  `MotivicMilnor.Section3.Examples.Example322`.
* Paper-level classes, piece volumes, and identity (3.17) theorems live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2
open scoped TensorProduct

namespace MotivicMilnor.Section3

namespace Examples.Example322

open Examples.Example322Partition (A₀ N₀ K₀ P₀ M₀)
open Examples.Example322Integrals (vrv_pow_six_eq_tGamma_iff vrv_pow_two_eq_tGamma_iff)

/-! ### Part 1 · `KRVar` bridges for basic cells and real point singletons -/

/-- Prime-spectrum range characterization of `basicCellInclusion A g`. -/
theorem basicCellInclusion_range_mem {n : ℕ}
    (A : Finset (MvPolynomial (Fin n) ℝ)) (g : MvPolynomial (Fin n) ℝ)
    (𝔭 : PrimeSpectrum (MvPolynomial (Fin n) ℝ)) :
    𝔭 ∈ Set.range (Variety.RealPointComparison.basicCellInclusion A g).hom ↔
      (∀ q ∈ A, q ∈ 𝔭.asIdeal) ∧ g ∉ 𝔭.asIdeal := by
  let _ : IsAffine (Variety.RealPointComparison.affineSpace ℝ n).scheme :=
    Variety.RealPointComparison.affineSpace_isAffine ℝ n
  let Z : Closeds (Variety.RealPointComparison.affineSpace ℝ n).scheme :=
    ⟨PrimeSpectrum.zeroLocus (A : Set (MvPolynomial (Fin n) ℝ)),
      PrimeSpectrum.isClosed_zeroLocus _⟩
  let U : (Variety.RealPointComparison.affineSpace ℝ n).scheme.Opens :=
    (Variety.RealPointComparison.affineSpace ℝ n).scheme.basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℝ))).inv g)
  have hU : IsAffineOpen U :=
    (isAffineOpen_top (Variety.RealPointComparison.affineSpace ℝ n).scheme).basicOpen _
  have hU_eq : (U : Set (Variety.RealPointComparison.affineSpace ℝ n).scheme) =
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (MvPolynomial (Fin n) ℝ))) :=
    congrArg (fun W : (Variety.RealPointComparison.affineSpace ℝ n).scheme.Opens =>
        (W : Set (Variety.RealPointComparison.affineSpace ℝ n).scheme))
      (AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin n) ℝ)) g)
  have hrb : Set.range (Variety.RealPointComparison.basicCellInclusion A g).hom =
      (Z : Set (Variety.RealPointComparison.affineSpace ℝ n).scheme) ∩
        (U : Set (Variety.RealPointComparison.affineSpace ℝ n).scheme) :=
    Variety.AffinePresentation.closedInterAffineOpenInclusion_range
      (Variety.RealPointComparison.affineSpaceAffine ℝ n) Z U hU
  rw [hrb, Set.mem_inter_iff, hU_eq]
  change (A : Set (MvPolynomial (Fin n) ℝ)) ⊆ 𝔭.asIdeal ∧ g ∉ 𝔭.asIdeal ↔ _
  exact and_congr (by simp [Set.subset_def]) Iff.rfl

/-- `realConstructibleClass` of any basic cell `RealConstructible.basicCell A g` equals
`XiR (Variety.cls (basicCellVariety A g).val)`. -/
theorem realConstructibleClass_basicCell {n : ℕ}
    (A : Finset (MvPolynomial (Fin n) ℝ)) (g : MvPolynomial (Fin n) ℝ) :
    realConstructibleClass (RealConstructible.basicCell A g)
        (RealConstructible.isAlgConstructible_basicCell A g) =
      XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety A g).val) := by
  let f := Variety.RealPointComparison.basicCellInclusion A g
  have hf_imm : IsImmersion f.hom := Variety.RealPointComparison.basicCellInclusion_isImmersion A g
  have hD : IsConstructible (Set.range f.hom) := by
    let _ := (Variety.RealPointComparison.affineSpace ℝ n).noetherian
    exact locallyClosed_constructible_of_noetherian f.hom.isLocallyClosed_range
  have hbot : (default : PrimeSpectrum ℝ).asIdeal = ⊥ :=
    Ideal.eq_bot_of_prime (default : PrimeSpectrum ℝ).asIdeal
  rw [realConstructibleClass_eq_locus _ _ (Set.range f.hom) hD (fun p => by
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
    rw [hp_pt, basicCellInclusion_range_mem]
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hbot, Ideal.mem_bot]
    rfl)]
  exact congrArg XiR (Variety.constructibleClass_of_immersion f)

/-- Closed immersion of a real point `a : Fin n → ℝ` into `𝔸^n_ℝ`. -/
def pointMorphism {n : ℕ} (a : Fin n → ℝ) :
    Variety.Morphism (Variety.pointObject ℝ) (Variety.RealPointComparison.affineSpace ℝ n) where
  hom := Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))
  overBase := by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.eval a)) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ)) =
      𝟙 (Spec (.of ℝ))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hcomp : (MvPolynomial.eval a).comp (MvPolynomial.C : ℝ →+* MvPolynomial (Fin n) ℝ) =
        RingHom.id ℝ := by
      ext r
      simp only [RingHom.comp_apply, RingHom.id_apply, MvPolynomial.eval_C]
    rw [hcomp]
    exact Spec.map_id (.of ℝ)

/-- `pointMorphism a` is a closed immersion (hence an immersion). -/
theorem pointMorphism_isClosedImmersion {n : ℕ} (a : Fin n → ℝ) :
    IsClosedImmersion (pointMorphism a).hom := by
  apply IsClosedImmersion.spec_of_surjective
  intro r
  refine ⟨MvPolynomial.C r, ?_⟩
  change MvPolynomial.eval a (MvPolynomial.C r) = r
  simp only [MvPolynomial.eval_C]

/-- Every singleton `{a} ⊆ ℝ^n` is real algebraically constructible. -/
theorem singleton_isAlgConstructible {n : ℕ} (a : Fin n → ℝ) :
    RealConstructible.IsAlgConstructible ({a} : Set (Fin n → ℝ)) := by
  let A : Finset (MvPolynomial (Fin n) ℝ) :=
    Finset.univ.image (fun i : Fin n => MvPolynomial.X i - MvPolynomial.C (a i))
  have heq : ({a} : Set (Fin n → ℝ)) = RealConstructible.basicCell A 1 := by
    ext x
    simp only [Set.mem_singleton_iff, RealConstructible.basicCell, Set.mem_ofPred_eq, A,
      Finset.mem_image, Finset.mem_univ, true_and, map_one, ne_eq, one_ne_zero, not_false_eq_true,
      and_true]
    constructor
    · rintro rfl q ⟨i, rfl⟩
      rw [RingHom.map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
    · intro h
      funext i
      have hi := h (MvPolynomial.X i - MvPolynomial.C (a i)) ⟨i, rfl⟩
      rw [RingHom.map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hi
      exact hi
  rw [heq]
  exact RealConstructible.isAlgConstructible_basicCell A 1

/-- Every singleton `{a} ⊆ ℝ^n` has class `1` in `K RVar`. -/
theorem realConstructibleClass_singleton {n : ℕ} (a : Fin n → ℝ)
    (ha : RealConstructible.IsAlgConstructible ({a} : Set (Fin n → ℝ))) :
    realConstructibleClass ({a} : Set (Fin n → ℝ)) ha = 1 := by
  let f := pointMorphism a
  have hf_cl : IsClosedImmersion f.hom := pointMorphism_isClosedImmersion a
  have hf_imm : IsImmersion f.hom := inferInstance
  have hD : IsConstructible (Set.range f.hom) := by
    let _ := (Variety.RealPointComparison.affineSpace ℝ n).noetherian
    exact locallyClosed_constructible_of_noetherian f.hom.isLocallyClosed_range
  have hbot : (default : PrimeSpectrum ℝ).asIdeal = ⊥ :=
    Ideal.eq_bot_of_prime (default : PrimeSpectrum ℝ).asIdeal
  rw [realConstructibleClass_eq_locus _ ha (Set.range f.hom) hD (fun p => by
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
    rw [hp_pt]
    change PrimeSpectrum.comap (MvPolynomial.eval x) (default : PrimeSpectrum ℝ) ∈
        Set.range (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) ↔ x = a
    constructor
    · rintro ⟨q, hq⟩
      have hq_eq : PrimeSpectrum.comap (MvPolynomial.eval a) (default : PrimeSpectrum ℝ) =
          PrimeSpectrum.comap (MvPolynomial.eval x) (default : PrimeSpectrum ℝ) := by
        have hqd : (q : PrimeSpectrum ℝ) = (default : PrimeSpectrum ℝ) :=
          Subsingleton.elim (α := PrimeSpectrum ℝ) q default
        change PrimeSpectrum.comap (MvPolynomial.eval a) q = _ at hq
        rwa [hqd] at hq
      funext i
      have hmem_x : MvPolynomial.X i - MvPolynomial.C (x i) ∈
          (PrimeSpectrum.comap (MvPolynomial.eval x) (default : PrimeSpectrum ℝ)).asIdeal := by
        simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hbot, Ideal.mem_bot,
          RingHom.map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
      have hmem_a : MvPolynomial.X i - MvPolynomial.C (x i) ∈
          (PrimeSpectrum.comap (MvPolynomial.eval a) (default : PrimeSpectrum ℝ)).asIdeal := by
        rwa [← hq_eq] at hmem_x
      simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hbot, Ideal.mem_bot,
        RingHom.map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmem_a
      exact hmem_a.symm
    · rintro rfl
      exact ⟨(default : PrimeSpectrum ℝ), rfl⟩)]
  rw [Variety.constructibleClass_of_immersion f, Variety.cls_pointObject ℝ, map_one]

/-! ### Part 2 · Real polynomial root identities -/

/-- Over `ℝ`, `x ^ 2 = 1 ↔ x = 1 ∨ x = -1`. -/
theorem real_sq_eq_one_iff (x : ℝ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  have h : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  constructor
  · intro hx
    have h0 : (x - 1) * (x + 1) = 0 := by rw [← h, hx, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Over `ℝ`, `x ^ 6 = 1 ↔ x = 1 ∨ x = -1`. -/
theorem real_pow_six_eq_one_iff (x : ℝ) : x ^ 6 = 1 ↔ x = 1 ∨ x = -1 := by
  have h : x ^ 6 - 1 = (x ^ 2 - 1) * ((x ^ 2 + 1 / 2) ^ 2 + 3 / 4) := by ring
  constructor
  · intro hx
    have h0 : (x ^ 2 - 1) * ((x ^ 2 + 1 / 2) ^ 2 + 3 / 4) = 0 := by rw [← h, hx, sub_self]
    have hpos : (0 : ℝ) < (x ^ 2 + 1 / 2) ^ 2 + 3 / 4 := by positivity
    have hx2 : x ^ 2 - 1 = 0 := (mul_eq_zero.mp h0).resolve_right hpos.ne'
    exact (real_sq_eq_one_iff x).mp (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-! ### Part 3 · Kummer-coordinate real image computations -/

/-- `r₆ = realPosKummerRoot 6` satisfies `r₆ ^ 6 = K₀.rvUniformizer`. -/
theorem r6_pow_six : (realPosKummerRoot 6).val ^ 6 = K₀.rvUniformizer :=
  (realPosKummerRoot 6).property

/-- `r₂ = realPosKummerRoot 2` satisfies `r₂ ^ 2 = K₀.rvUniformizer`. -/
theorem r2_pow_two : (realPosKummerRoot 2).val ^ 2 = K₀.rvUniformizer :=
  (realPosKummerRoot 2).property

/-- `Values.vrv (realPosKummerRoot 6).val = (rationalValue K₀ (1 / 6)).val`. -/
theorem vrv_r6 :
    Values.vrv (realPosKummerRoot 6).val = (rationalValue K₀ (1 / 6 : ℚ)).val := by
  apply (vrv_pow_six_eq_tGamma_iff _).mp
  rw [r6_pow_six, K₀.vrv_rvUniformizer]

/-- `Values.vrv ((realPosKummerRoot 6).val ^ 2) = (rationalValue K₀ (1 / 3)).val`. -/
theorem vrv_r6_sq :
    Values.vrv ((realPosKummerRoot 6).val ^ 2) = (rationalValue K₀ (1 / 3 : ℚ)).val := by
  rw [Kummer.vrv_pow, vrv_r6, ← Kummer.gamma_val_pow, sq, ← rationalValue_add]
  congr 2
  norm_num

/-- `Values.vrv (realPosKummerRoot 2).val = (rationalValue K₀ (1 / 2)).val`. -/
theorem vrv_r2 :
    Values.vrv (realPosKummerRoot 2).val = (rationalValue K₀ (1 / 2 : ℚ)).val := by
  apply (vrv_pow_two_eq_tGamma_iff _).mp
  rw [r2_pow_two, K₀.vrv_rvUniformizer]

/-- `example322ResA` is contained in `valueLineProductSet K₀ 6 ![1]`. -/
theorem example322ResA_subset_frame :
    example322ResA.obj.domain.carrier ⊆ valueLineProductSet K₀ 6 ![1] := by
  intro u hu j
  let u' : Fin 1 → CanonicalRV.RVSort N₀ := u
  let j' : Fin 1 := j
  have hj : j' = (0 : Fin 1) := Fin.fin_one_eq_zero j'
  change u' j' = 0 ∨ Values.vrv (u' j') = (rationalValue K₀ ((![1] j' : ℤ) / (6 : ℕ))).val
  rw [hj]
  right
  have h6 : (u' 0) ^ 6 = K₀.rvUniformizer := (mem_example322ResA_iff u').mp hu
  have hv : Values.vrv (u' 0) = (rationalValue K₀ (1 / 6 : ℚ)).val :=
    (vrv_pow_six_eq_tGamma_iff (u' 0)).mp (by rw [h6, K₀.vrv_rvUniformizer])
  rw [hv]
  exact congrArg (fun q => (rationalValue K₀ q).val) (by norm_num)

/-- `example322ResC` is contained in `valueLineProductSet K₀ 6 ![1, 2]`. -/
theorem example322ResC_subset_frame :
    example322ResC.obj.domain.carrier ⊆ valueLineProductSet K₀ 6 ![1, 2] := by
  intro u hu j
  let u' : Fin 2 → CanonicalRV.RVSort N₀ := u
  let j' : Fin 2 := j
  obtain ⟨h0, h1, _⟩ := (mem_example322ResC_iff u').mp hu
  change u' j' = 0 ∨ Values.vrv (u' j') = (rationalValue K₀ ((![1, 2] j' : ℤ) / (6 : ℕ))).val
  have hj : j' = (0 : Fin 2) ∨ j' = (1 : Fin 2) := by
    have hval : j'.val = 0 ∨ j'.val = 1 := by omega
    rcases hval with h0 | h1
    · left; exact Fin.ext h0
    · right; exact Fin.ext h1
  rcases hj with hj | hj
  · rw [hj]
    right
    rw [h0]
    exact congrArg (fun q => (rationalValue K₀ q).val) (by norm_num)
  · rw [hj]
    right
    rw [h1]
    exact congrArg (fun q => (rationalValue K₀ q).val) (by norm_num)

/-- `example322ResD` is contained in `valueLineProductSet K₀ 2 ![1]`. -/
theorem example322ResD_subset_frame :
    example322ResD.obj.domain.carrier ⊆ valueLineProductSet K₀ 2 ![1] := by
  intro u hu j
  let u' : Fin 1 → CanonicalRV.RVSort N₀ := u
  let j' : Fin 1 := j
  have hj : j' = (0 : Fin 1) := Fin.fin_one_eq_zero j'
  change u' j' = 0 ∨ Values.vrv (u' j') = (rationalValue K₀ ((![1] j' : ℤ) / (2 : ℕ))).val
  rw [hj]
  right
  have h2 : (u' 0) ^ 2 = K₀.rvUniformizer := (mem_example322ResD_iff u').mp hu
  have hv : Values.vrv (u' 0) = (rationalValue K₀ (1 / 2 : ℚ)).val :=
    (vrv_pow_two_eq_tGamma_iff (u' 0)).mp (by rw [h2, K₀.vrv_rvUniformizer])
  rw [hv]
  exact congrArg (fun q => (rationalValue K₀ q).val) (by norm_num)

/-- Real Kummer-coordinate image of `example322ResA` is `{x : ℝ | x⁶ = 1}`. -/
theorem kummerCoordRealImage_resA :
    kummerCoordRealImage 6 ![1] example322ResA.obj.domain.carrier =
      {x : Fin 1 → ℝ | (x 0) ^ 6 = 1} := by
  ext x
  rw [mem_kummerCoordRealImage_iff, mem_example322ResA_iff]
  change ((realPosKummerRoot 6).val ^ (1 : ℤ) *
      residueRV (ambientRealResidueHom A₀ (x 0))) ^ 6 = K₀.rvUniformizer ↔ (x 0) ^ 6 = 1
  rw [zpow_one, mul_pow, r6_pow_six, ← Kummer.residueRV_pow, ← RingHom.map_pow]
  constructor
  · intro h
    have h1 : residueRV (ambientRealResidueHom A₀ ((x 0) ^ 6)) =
        residueRV (ambientRealResidueHom A₀ 1) := by
      rw [RingHom.map_one, residueRV_one]
      exact mul_left_cancel₀ K₀.rvUniformizer_ne_zero (h.trans (mul_one _).symm)
    exact (ambientRealResidueHom A₀).injective (residueRV_injective h1)
  · intro h
    rw [h, RingHom.map_one, residueRV_one, mul_one]

/-- Real Kummer-coordinate image of `example322ResD` is `{x : ℝ | x² = 1}`. -/
theorem kummerCoordRealImage_resD :
    kummerCoordRealImage 2 ![1] example322ResD.obj.domain.carrier =
      {x : Fin 1 → ℝ | (x 0) ^ 2 = 1} := by
  ext x
  rw [mem_kummerCoordRealImage_iff, mem_example322ResD_iff]
  change ((realPosKummerRoot 2).val ^ (1 : ℤ) *
      residueRV (ambientRealResidueHom A₀ (x 0))) ^ 2 = K₀.rvUniformizer ↔ (x 0) ^ 2 = 1
  rw [zpow_one, mul_pow, r2_pow_two, ← Kummer.residueRV_pow, ← RingHom.map_pow]
  constructor
  · intro h
    have h1 : residueRV (ambientRealResidueHom A₀ ((x 0) ^ 2)) =
        residueRV (ambientRealResidueHom A₀ 1) := by
      rw [RingHom.map_one, residueRV_one]
      exact mul_left_cancel₀ K₀.rvUniformizer_ne_zero (h.trans (mul_one _).symm)
    exact (ambientRealResidueHom A₀).injective (residueRV_injective h1)
  · intro h
    rw [h, RingHom.map_one, residueRV_one, mul_one]

/-- Real Kummer-coordinate image of `example322ResC` is
`{(x, y) ∈ ℝ² | x⁶ + x²y² = 1 ∧ x ≠ 0 ∧ y ≠ 0}` (`{x⁶ + x²y² = 1} ∩ 𝔾_m²`). -/
theorem kummerCoordRealImage_resC :
    kummerCoordRealImage 6 ![1, 2] example322ResC.obj.domain.carrier =
      {x : Fin 2 → ℝ | (x 0) ^ 6 + (x 0) ^ 2 * (x 1) ^ 2 = 1 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0} := by
  ext x
  rw [mem_kummerCoordRealImage_iff, mem_example322ResC_iff, example322ResCPred_iff]
  set r6 : CanonicalRV.RVSort N₀ := (realPosKummerRoot 6).val
  set u0 : CanonicalRV.RVSort N₀ := r6 * residueRV (ambientRealResidueHom A₀ (x 0))
  set u1 : CanonicalRV.RVSort N₀ := r6 ^ 2 * residueRV (ambientRealResidueHom A₀ (x 1))
  have h0_eq : r6 ^ (1 : ℤ) * residueRV (ambientRealResidueHom A₀ (x 0)) = u0 := by
    rw [zpow_one]
  have h1_eq : r6 ^ (2 : ℤ) * residueRV (ambientRealResidueHom A₀ (x 1)) = u1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  change Values.vrv (r6 ^ (1 : ℤ) * residueRV (ambientRealResidueHom A₀ (x 0))) =
      (rationalValue K₀ (1 / 6 : ℚ)).val ∧
    Values.vrv (r6 ^ (2 : ℤ) * residueRV (ambientRealResidueHom A₀ (x 1))) =
      (rationalValue K₀ (1 / 3 : ℚ)).val ∧
    ValuedModelMap.addK
      ((r6 ^ (1 : ℤ) * residueRV (ambientRealResidueHom A₀ (x 0))) ^ 6 / K₀.rvUniformizer)
      (((r6 ^ (1 : ℤ) * residueRV (ambientRealResidueHom A₀ (x 0))) ^ 2 *
        (r6 ^ (2 : ℤ) * residueRV (ambientRealResidueHom A₀ (x 1))) ^ 2) / K₀.rvUniformizer) =
      1 ↔ _
  rw [h0_eq, h1_eq]
  have hv0_iff : Values.vrv u0 = (rationalValue K₀ (1 / 6 : ℚ)).val ↔ x 0 ≠ 0 := by
    constructor
    · intro hv hx0
      dsimp only [u0] at hv
      rw [hx0, RingHom.map_zero, residueRV_zero, mul_zero, RVOperations.vrv_zero] at hv
      exact (rationalValue K₀ (1 / 6 : ℚ)).property (hv.symm.trans Values.infinity_eq_zero.symm)
    · intro hx0
      have hne : ambientRealResidueHom A₀ (x 0) ≠ 0 :=
        (map_ne_zero (ambientRealResidueHom A₀)).mpr hx0
      dsimp only [u0]
      rw [RVOperations.vrv_mul, vrv_r6, Kummer.vrv_residueRV_of_ne_zero hne, mul_one]
  have hv1_iff : Values.vrv u1 = (rationalValue K₀ (1 / 3 : ℚ)).val ↔ x 1 ≠ 0 := by
    constructor
    · intro hv hx1
      dsimp only [u1] at hv
      rw [hx1, RingHom.map_zero, residueRV_zero, mul_zero, RVOperations.vrv_zero] at hv
      exact (rationalValue K₀ (1 / 3 : ℚ)).property (hv.symm.trans Values.infinity_eq_zero.symm)
    · intro hx1
      have hne : ambientRealResidueHom A₀ (x 1) ≠ 0 :=
        (map_ne_zero (ambientRealResidueHom A₀)).mpr hx1
      dsimp only [u1]
      rw [RVOperations.vrv_mul, vrv_r6_sq, Kummer.vrv_residueRV_of_ne_zero hne, mul_one]
  have hterm1 : u0 ^ 6 / K₀.rvUniformizer =
      residueRV (ambientRealResidueHom A₀ ((x 0) ^ 6)) := by
    dsimp only [u0]
    rw [mul_pow, r6_pow_six, ← Kummer.residueRV_pow, ← RingHom.map_pow,
      mul_div_cancel_left₀ _ K₀.rvUniformizer_ne_zero]
  have hterm2 : (u0 ^ 2 * u1 ^ 2) / K₀.rvUniformizer =
      residueRV (ambientRealResidueHom A₀ ((x 0) ^ 2 * (x 1) ^ 2)) := by
    have hprod : u0 ^ 2 * u1 ^ 2 =
        r6 ^ 6 * (residueRV (ambientRealResidueHom A₀ (x 0)) ^ 2 *
          residueRV (ambientRealResidueHom A₀ (x 1)) ^ 2) := by
      dsimp only [u0, u1]
      rw [mul_pow, mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
    rw [hprod, r6_pow_six, ← Kummer.residueRV_pow, ← Kummer.residueRV_pow, ← residueRV_mul,
      ← RingHom.map_pow, ← RingHom.map_pow, ← RingHom.map_mul,
      mul_div_cancel_left₀ _ K₀.rvUniformizer_ne_zero]
  have hadd_iff : ValuedModelMap.addK (u0 ^ 6 / K₀.rvUniformizer)
      ((u0 ^ 2 * u1 ^ 2) / K₀.rvUniformizer) = 1 ↔
      (x 0) ^ 6 + (x 0) ^ 2 * (x 1) ^ 2 = 1 := by
    rw [hterm1, hterm2, ← residueRV_add, ← RingHom.map_add, ← residueRV_one,
      ← RingHom.map_one (ambientRealResidueHom A₀)]
    exact ⟨fun h => (ambientRealResidueHom A₀).injective (residueRV_injective h),
      fun h => congrArg (fun r => residueRV (ambientRealResidueHom A₀ r)) h⟩
  rw [hv0_iff, hv1_iff, hadd_iff]
  exact ⟨fun ⟨h0, h1, he⟩ => ⟨he, h0, h1⟩, fun ⟨he, h0, h1⟩ => ⟨h0, h1, he⟩⟩

/-! ### Part 4 · Evaluation of `retractionBM` and `ThetaPuR` on `1` and `[𝔾_m]` -/

/-- `1 : TraceGammaGrothendieckRing M₀` is the class of `M₀.gammaTraceObj (GammaGroundGammaObject.unit ...)`. -/
theorem traceGamma_one_eq_unit :
    (1 : TraceGammaGrothendieckRing M₀) =
      of (traceGammaSemiringClass (M₀.gammaTraceObj (GammaGroundGammaObject.unit K₀.hc K₀.B_Γ))) := by
  have h1 : gammaTraceRingHom M₀
      (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.unit K₀.hc K₀.B_Γ))) = 1 := by
    rw [gammaGroundGammaSemiringClass_unit]
    exact RingHom.map_one (gammaTraceRingHom M₀)
  rw [gammaTraceRingHom_of, gammaTraceHom_class] at h1
  exact h1.symm

/-- `ThetaPuR` sends `reducedRESTraceTorusClass M₀` to `Xi dihedralTorusClass` (`= krVarAffineClass - 1`). -/
theorem ThetaPuR_reducedRESTraceTorusClass :
    ThetaPuR (reducedRESTraceTorusClass M₀) = Xi dihedralTorusClass := by
  change ThetaPuR (reducedRESTraceQuotient M₀ (Retraction.reducedRESTorusClass P₀)) = _
  rw [ThetaPuR_quotient]
  exact congrArg Xi (ThetaAmbient_reducedRESTorusClass A₀).1

end Examples.Example322

open Examples.Example322Partition (A₀ N₀ K₀ P₀ M₀)
open Examples.Example322

/-! ### Part 5 · Real algebraic sets, varieties, and classes in `K RVar` for Example 3.22 -/

/-- **Example 3.22 (`[𝔾_m]` in `K RVar`)**:
the class `[𝔾_m] = [𝔸¹_ℝ] − 1` of the real multiplicative torus in `K RVar`. -/
abbrev krVarTorusClass : KRVar :=
  Xi dihedralTorusClass

/-- The real torus `{x ∈ ℝ¹ | x ≠ 0}` as a basic cell in `ℝ¹`, together with its identifications
with `krVarTorusClass = krVarAffineClass − 1` and `XiR [D(X₀)]`. -/
theorem krVarTorusClass_eq :
    krVarTorusClass = krVarAffineClass - 1 ∧
      krVarTorusClass =
        XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety
          (∅ : Finset (MvPolynomial (Fin 1) ℝ)) (MvPolynomial.X 0)).val) ∧
      krVarTorusClass =
        realConstructibleClass {x : Fin 1 → ℝ | x 0 ≠ 0}
          (by
            have heq : {x : Fin 1 → ℝ | x 0 ≠ 0} =
                RealConstructible.basicCell (∅ : Finset (MvPolynomial (Fin 1) ℝ)) (MvPolynomial.X 0) := by
              ext x
              simp [RealConstructible.basicCell]
            rw [heq]
            exact RealConstructible.isAlgConstructible_basicCell _ _) := by
  have h1 : krVarTorusClass = krVarAffineClass - 1 := by
    rw [krVarTorusClass, dihedralTorusClass_eq, RingHom.map_sub, RingHom.map_one]
  have hcell_eq : {x : Fin 1 → ℝ | x 0 ≠ 0} =
      RealConstructible.basicCell (∅ : Finset (MvPolynomial (Fin 1) ℝ)) (MvPolynomial.X 0) := by
    ext x
    simp [RealConstructible.basicCell]
  have halg : RealConstructible.IsAlgConstructible {x : Fin 1 → ℝ | x 0 ≠ 0} := by
    rw [hcell_eq]
    exact RealConstructible.isAlgConstructible_basicCell _ _
  have hsc : realConstructibleClass (Set.univ : Set (Fin 1 → ℝ)) RealConstructible.isAlgConstructible_univ =
      realConstructibleClass ({![(0 : ℝ)]} : Set (Fin 1 → ℝ)) (singleton_isAlgConstructible ![0]) +
        realConstructibleClass {x : Fin 1 → ℝ | x 0 ≠ 0} halg := by
    have hun : (Set.univ : Set (Fin 1 → ℝ)) = ({![(0 : ℝ)]} : Set (Fin 1 → ℝ)) ∪ {x | x 0 ≠ 0} := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, true_iff]
      by_cases hx : x 0 = 0
      · left; funext i; have hi : i = 0 := Fin.fin_one_eq_zero i; subst hi; exact hx
      · right; exact hx
    have hdisj : Disjoint ({![(0 : ℝ)]} : Set (Fin 1 → ℝ)) {x | x 0 ≠ 0} :=
      Set.disjoint_left.mpr fun x h0 hne => hne (by rw [Set.mem_singleton_iff.mp h0]; rfl)
    rw [realConstructibleClass_congr _ ((singleton_isAlgConstructible ![0]).union halg) hun,
      realConstructibleClass_union_disjoint _ _ _ _ hdisj]
  rw [realConstructibleClass_univ, ← krVarAffineClass_eq, realConstructibleClass_singleton] at hsc
  have h3 : krVarTorusClass = realConstructibleClass {x : Fin 1 → ℝ | x 0 ≠ 0} halg := by
    rw [h1, hsc]
    ring
  have h2 : krVarTorusClass =
      XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety
        (∅ : Finset (MvPolynomial (Fin 1) ℝ)) (MvPolynomial.X 0)).val) := by
    rw [h3, realConstructibleClass_congr halg (RealConstructible.isAlgConstructible_basicCell _ _) hcell_eq,
      realConstructibleClass_basicCell]
  exact ⟨h1, h2, h3⟩

/-- The real algebraic set `{x ∈ ℝ | x⁶ = 1}` in `ℝ¹`. -/
def example322SixRootsSet : Set (Fin 1 → ℝ) :=
  {x | (x 0) ^ 6 = 1}

theorem example322SixRootsSet_eq_basicCell :
    example322SixRootsSet =
      RealConstructible.basicCell ({MvPolynomial.X 0 ^ 6 - 1} : Finset (MvPolynomial (Fin 1) ℝ)) 1 := by
  ext x
  simp only [example322SixRootsSet, RealConstructible.basicCell, Set.mem_ofPred_eq,
    Finset.mem_singleton, forall_eq, RingHom.map_sub, RingHom.map_pow, MvPolynomial.eval_X,
    RingHom.map_one, sub_eq_zero, ne_eq, one_ne_zero, not_false_eq_true, and_true]

theorem example322SixRootsSet_isAlgConstructible :
    RealConstructible.IsAlgConstructible example322SixRootsSet := by
  rw [example322SixRootsSet_eq_basicCell]
  exact RealConstructible.isAlgConstructible_basicCell _ _

/-- **Example 3.22 (`[{x⁶ = 1}]` in `K RVar`)**:
the class of `{x⁶ = 1}` in `K RVar`. -/
def example322SixRootsClass : KRVar :=
  realConstructibleClass example322SixRootsSet example322SixRootsSet_isAlgConstructible

/-- `example322SixRootsClass` equals both `XiR [V(X₀⁶ − 1)]` and `2` in `K RVar`. -/
theorem example322SixRootsClass_eq :
    example322SixRootsClass =
        XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety
          ({MvPolynomial.X 0 ^ 6 - 1} : Finset (MvPolynomial (Fin 1) ℝ)) 1).val) ∧
      example322SixRootsClass = 2 := by
  have hvar : example322SixRootsClass =
      XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety
        ({MvPolynomial.X 0 ^ 6 - 1} : Finset (MvPolynomial (Fin 1) ℝ)) 1).val) := by
    rw [example322SixRootsClass,
      realConstructibleClass_congr _ (RealConstructible.isAlgConstructible_basicCell _ _)
        example322SixRootsSet_eq_basicCell,
      realConstructibleClass_basicCell]
  have hun : example322SixRootsSet = ({![(1 : ℝ)]} : Set (Fin 1 → ℝ)) ∪ {![(-1 : ℝ)]} := by
    ext x
    simp only [example322SixRootsSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
      real_pow_six_eq_one_iff]
    constructor
    · rintro (h | h)
      · left; funext i; have hi : i = 0 := Fin.fin_one_eq_zero i; subst hi; exact h
      · right; funext i; have hi : i = 0 := Fin.fin_one_eq_zero i; subst hi; exact h
    · rintro (rfl | rfl) <;> [left; right] <;> rfl
  have hdisj : Disjoint ({![(1 : ℝ)]} : Set (Fin 1 → ℝ)) {![(-1 : ℝ)]} :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      have heq := (Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)
      have h0 : (1 : ℝ) = -1 := congrFun heq 0
      norm_num at h0
  have h2 : example322SixRootsClass = 2 := by
    rw [example322SixRootsClass,
      realConstructibleClass_congr _
        ((singleton_isAlgConstructible ![1]).union (singleton_isAlgConstructible ![-1])) hun,
      realConstructibleClass_union_disjoint _ _
        (singleton_isAlgConstructible ![1]) (singleton_isAlgConstructible ![-1]) hdisj,
      realConstructibleClass_singleton, realConstructibleClass_singleton]
    norm_num
  exact ⟨hvar, h2⟩

/-- The real algebraic set `{x ∈ ℝ | x² = 1}` in `ℝ¹`. -/
def example322TwoRootsSet : Set (Fin 1 → ℝ) :=
  {x | (x 0) ^ 2 = 1}

theorem example322TwoRootsSet_eq_basicCell :
    example322TwoRootsSet =
      RealConstructible.basicCell ({MvPolynomial.X 0 ^ 2 - 1} : Finset (MvPolynomial (Fin 1) ℝ)) 1 := by
  ext x
  simp only [example322TwoRootsSet, RealConstructible.basicCell, Set.mem_ofPred_eq,
    Finset.mem_singleton, forall_eq, RingHom.map_sub, RingHom.map_pow, MvPolynomial.eval_X,
    RingHom.map_one, sub_eq_zero, ne_eq, one_ne_zero, not_false_eq_true, and_true]

theorem example322TwoRootsSet_isAlgConstructible :
    RealConstructible.IsAlgConstructible example322TwoRootsSet := by
  rw [example322TwoRootsSet_eq_basicCell]
  exact RealConstructible.isAlgConstructible_basicCell _ _

/-- **Example 3.22 (`[{x² = 1}]` in `K RVar`)**:
the class of `{x² = 1}` in `K RVar`. -/
def example322TwoRootsClass : KRVar :=
  realConstructibleClass example322TwoRootsSet example322TwoRootsSet_isAlgConstructible

/-- `example322TwoRootsClass` equals both `XiR [V(X₀² − 1)]` and `2` in `K RVar`. -/
theorem example322TwoRootsClass_eq :
    example322TwoRootsClass =
        XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety
          ({MvPolynomial.X 0 ^ 2 - 1} : Finset (MvPolynomial (Fin 1) ℝ)) 1).val) ∧
      example322TwoRootsClass = 2 := by
  have hvar : example322TwoRootsClass =
      XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety
        ({MvPolynomial.X 0 ^ 2 - 1} : Finset (MvPolynomial (Fin 1) ℝ)) 1).val) := by
    rw [example322TwoRootsClass,
      realConstructibleClass_congr _ (RealConstructible.isAlgConstructible_basicCell _ _)
        example322TwoRootsSet_eq_basicCell,
      realConstructibleClass_basicCell]
  have hset : example322TwoRootsSet = example322SixRootsSet := by
    ext x
    simp only [example322TwoRootsSet, example322SixRootsSet, Set.mem_ofPred_eq,
      real_sq_eq_one_iff, real_pow_six_eq_one_iff]
  have h2 : example322TwoRootsClass = 2 := by
    rw [example322TwoRootsClass,
      realConstructibleClass_congr _ example322SixRootsSet_isAlgConstructible hset]
    exact example322SixRootsClass_eq.2
  exact ⟨hvar, h2⟩

/-- The defining polynomial `X₀⁶ + X₀²X₁² − 1 ∈ ℝ[X₀, X₁]` of the curve in equation (3.17). -/
def example322CurvePoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 6 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 - 1

/-- The real affine curve `{(x, y) ∈ ℝ² | x⁶ + x²y² = 1}`. -/
def example322CurveSet : Set (Fin 2 → ℝ) :=
  {x | (x 0) ^ 6 + (x 0) ^ 2 * (x 1) ^ 2 = 1}

theorem example322CurveSet_eq_basicCell :
    example322CurveSet =
      RealConstructible.basicCell ({example322CurvePoly} : Finset (MvPolynomial (Fin 2) ℝ)) 1 := by
  ext x
  simp only [example322CurveSet, example322CurvePoly, RealConstructible.basicCell,
    Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, RingHom.map_sub, RingHom.map_add,
    RingHom.map_mul, RingHom.map_pow, MvPolynomial.eval_X, RingHom.map_one, sub_eq_zero,
    ne_eq, one_ne_zero, not_false_eq_true, and_true]

theorem example322CurveSet_isAlgConstructible :
    RealConstructible.IsAlgConstructible example322CurveSet := by
  rw [example322CurveSet_eq_basicCell]
  exact RealConstructible.isAlgConstructible_basicCell _ _

/-- **Example 3.22 (`[{x⁶ + x²y² = 1}]` in `K RVar`)**:
the class of `{x⁶ + x²y² = 1}` in `K RVar`. -/
def example322CurveRealClass : KRVar :=
  realConstructibleClass example322CurveSet example322CurveSet_isAlgConstructible

theorem example322CurveRealClass_eq_variety :
    example322CurveRealClass =
      XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety
        ({example322CurvePoly} : Finset (MvPolynomial (Fin 2) ℝ)) 1).val) := by
  rw [example322CurveRealClass,
    realConstructibleClass_congr _ (RealConstructible.isAlgConstructible_basicCell _ _)
      example322CurveSet_eq_basicCell,
    realConstructibleClass_basicCell]

/-- The real torus slice `{(x, y) ∈ ℝ² | x⁶ + x²y² = 1 ∧ x ≠ 0 ∧ y ≠ 0}`
(`{x⁶ + x²y² = 1} ∩ 𝔾_m²`). -/
def example322CurveTorusSet : Set (Fin 2 → ℝ) :=
  {x | (x 0) ^ 6 + (x 0) ^ 2 * (x 1) ^ 2 = 1 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0}

theorem example322CurveTorusSet_eq_basicCell :
    example322CurveTorusSet =
      RealConstructible.basicCell ({example322CurvePoly} : Finset (MvPolynomial (Fin 2) ℝ))
        (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  ext x
  simp only [example322CurveTorusSet, example322CurvePoly, RealConstructible.basicCell,
    Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, RingHom.map_sub, RingHom.map_add,
    RingHom.map_mul, RingHom.map_pow, MvPolynomial.eval_X, RingHom.map_one, sub_eq_zero,
    mul_ne_zero_iff]

theorem example322CurveTorusSet_isAlgConstructible :
    RealConstructible.IsAlgConstructible example322CurveTorusSet := by
  rw [example322CurveTorusSet_eq_basicCell]
  exact RealConstructible.isAlgConstructible_basicCell _ _

/-- **Example 3.22 (`[{x⁶ + x²y² = 1} ∩ 𝔾_m²]` in `K RVar`)**:
the class of `{x⁶ + x²y² = 1} ∩ 𝔾_m²` in `K RVar`. -/
def example322CurveTorusClass : KRVar :=
  realConstructibleClass example322CurveTorusSet example322CurveTorusSet_isAlgConstructible

theorem example322CurveTorusClass_eq_variety :
    example322CurveTorusClass =
      XiR (Variety.cls (Variety.RealPointComparison.basicCellVariety
        ({example322CurvePoly} : Finset (MvPolynomial (Fin 2) ℝ))
        (MvPolynomial.X 0 * MvPolynomial.X 1)).val) := by
  rw [example322CurveTorusClass,
    realConstructibleClass_congr _ (RealConstructible.isAlgConstructible_basicCell _ _)
      example322CurveTorusSet_eq_basicCell,
    realConstructibleClass_basicCell]

/-- **Example 3.22 (scissor relation `[{x⁶ = 1}] + [{x⁶ + x²y² = 1} ∩ 𝔾_m²] = [{x⁶ + x²y² = 1}]`)**:
splitting `{x⁶ + x²y² = 1} ⊆ ℝ²` along `y = 0` versus `y ≠ 0` (since `x = 0` is impossible on the
curve) yields `[{x⁶ = 1}] + [{x⁶ + x²y² = 1} ∩ 𝔾_m²] = [{x⁶ + x²y² = 1}]` in `K RVar`. -/
theorem example322_curve_scissor :
    example322SixRootsClass + example322CurveTorusClass = example322CurveRealClass := by
  let S0 : Set (Fin 2 → ℝ) := ({![(1 : ℝ), 0]} : Set (Fin 2 → ℝ)) ∪ {![(-1 : ℝ), 0]}
  have hS0_alg : RealConstructible.IsAlgConstructible S0 :=
    (singleton_isAlgConstructible ![1, 0]).union (singleton_isAlgConstructible ![-1, 0])
  have hS0_disj : Disjoint ({![(1 : ℝ), 0]} : Set (Fin 2 → ℝ)) {![(-1 : ℝ), 0]} :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      have heq := (Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)
      have h0 : (1 : ℝ) = -1 := congrFun heq 0
      norm_num at h0
  have hS0_cls : realConstructibleClass S0 hS0_alg = 2 := by
    rw [realConstructibleClass_union_disjoint _ _
        (singleton_isAlgConstructible ![1, 0]) (singleton_isAlgConstructible ![-1, 0]) hS0_disj,
      realConstructibleClass_singleton, realConstructibleClass_singleton]
    norm_num
  have hun : example322CurveSet = S0 ∪ example322CurveTorusSet := by
    ext x
    simp only [example322CurveSet, example322CurveTorusSet, S0, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hx0 : x 0 ≠ 0 := by
        intro h0
        rw [h0] at h
        norm_num at h
      by_cases hx1 : x 1 = 0
      · rw [hx1] at h
        have h6 : (x 0) ^ 6 = 1 := by linarith
        rcases (real_pow_six_eq_one_iff (x 0)).mp h6 with h1 | hm1
        · left; left; funext i; fin_cases i <;> [exact h1; exact hx1]
        · left; right; funext i; fin_cases i <;> [exact hm1; exact hx1]
      · right; exact ⟨h, hx0, hx1⟩
    · rintro ((rfl | rfl) | ⟨h, _, _⟩)
      · norm_num
      · norm_num
      · exact h
  have hdisj : Disjoint S0 example322CurveTorusSet :=
    Set.disjoint_left.mpr fun x hx0 hxt => by
      rcases hx0 with rfl | rfl
      · exact hxt.2.2 rfl
      · exact hxt.2.2 rfl
  rw [example322CurveRealClass,
    realConstructibleClass_congr _ (hS0_alg.union example322CurveTorusSet_isAlgConstructible) hun,
    realConstructibleClass_union_disjoint _ _ hS0_alg example322CurveTorusSet_isAlgConstructible hdisj,
    hS0_cls, example322SixRootsClass_eq.2]
  rfl

/-! ### Part 6 · Values of `Vol_puR` on the four pieces and identity (3.17) in `K RVar` -/

/-- **Example 3.22 (`Vol_puR([A]) = [{x⁶ = 1}]`)**:
the real-Puiseux motivic volume of piece `A` equals `[{x⁶ = 1}]` (`= 2`) in `K RVar`. -/
theorem example322_VolPuR_A :
    VolPuR (of (traceVFSemiringClass example322PieceA)) = example322SixRootsClass := by
  change ThetaPuR
      (retractionBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceA)))) = _
  rw [example322_integral_A.2, traceGamma_one_eq_unit,
    retractionBM_psiMTensorGroup_objects M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma,
    ← traceGamma_one_eq_unit, map_one, Int.cast_one, one_mul, pow_zero, mul_one,
    example322TraceResA, (ThetaPuR_frame example322ResA 6 ![1] example322ResA_subset_frame).2]
  exact realConstructibleClass_congr _ example322SixRootsSet_isAlgConstructible
    kummerCoordRealImage_resA

/-- **Example 3.22 (`Vol_puR([B]) = 0`)**:
since `χ_b((1/3, ∞)) = 0`, the real-Puiseux motivic volume of piece `B` vanishes in `K RVar`. -/
theorem example322_VolPuR_B :
    VolPuR (of (traceVFSemiringClass example322PieceB)) = 0 := by
  change ThetaPuR
      (retractionBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceB)))) = 0
  rw [example322_integral_B,
    retractionBM_psiMTensorGroup_objects M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma,
    example322_chiBM_B, Int.cast_zero, zero_mul, zero_mul, map_zero]

/-- **Example 3.22 (`Vol_puR([C]) = [{x⁶ + x²y² = 1} ∩ 𝔾_m²]`)**:
the real-Puiseux motivic volume of piece `C` equals `[{x⁶ + x²y² = 1} ∩ 𝔾_m²]` in `K RVar`. -/
theorem example322_VolPuR_C :
    VolPuR (of (traceVFSemiringClass example322PieceC)) = example322CurveTorusClass := by
  change ThetaPuR
      (retractionBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
        (traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceC)))) = _
  rw [example322_integral_C.2, traceGamma_one_eq_unit,
    retractionBM_psiMTensorGroup_objects M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma,
    ← traceGamma_one_eq_unit, map_one, Int.cast_one, one_mul, pow_zero, mul_one,
    example322TraceResC, (ThetaPuR_frame example322ResC 6 ![1, 2] example322ResC_subset_frame).2]
  exact realConstructibleClass_congr _ example322CurveTorusSet_isAlgConstructible
    kummerCoordRealImage_resC

/-- **Example 3.22 (`Vol_puR([D]) = −[𝔾_m][{x² = 1}] = −2[𝔾_m]`)**:
since `χ_b((1/6, 1/3)) = −1`, the real-Puiseux motivic volume of piece `D` equals
`−[𝔾_m][{x² = 1}] = −2[𝔾_m]` in `K RVar`. -/
theorem example322_VolPuR_D :
    VolPuR (of (traceVFSemiringClass example322PieceD)) =
        -(krVarTorusClass * example322TwoRootsClass) ∧
      VolPuR (of (traceVFSemiringClass example322PieceD)) = -(2 * krVarTorusClass) := by
  have h1 : VolPuR (of (traceVFSemiringClass example322PieceD)) =
      -(krVarTorusClass * example322TwoRootsClass) := by
    change ThetaPuR
        (retractionBM M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma
          (traceVFIntegral M₀ (of (traceVFSemiringClass example322PieceD)))) = _
    rw [example322_integral_D,
      retractionBM_psiMTensorGroup_objects M₀ closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma,
      example322_chiBM_D, Int.cast_neg, Int.cast_one, pow_one,
      map_mul, map_mul, map_neg, map_one, ThetaPuR_reducedRESTraceTorusClass,
      example322TraceResD, (ThetaPuR_frame example322ResD 2 ![1] example322ResD_subset_frame).2,
      realConstructibleClass_congr _ example322TwoRootsSet_isAlgConstructible
        kummerCoordRealImage_resD]
    change -1 * example322TwoRootsClass * krVarTorusClass =
      -(krVarTorusClass * example322TwoRootsClass)
    ring
  refine ⟨h1, ?_⟩
  rw [h1, example322TwoRootsClass_eq.2]
  ring

/-- **Example 3.22 and equation (3.17) (real motivic Milnor fiber volume in `K RVar`)**:
for `f(x, y) = x⁶ + x²y² + y⁶` on `𝔸²` at the origin, the real-Puiseux motivic volume
`Vol_puR([𝒳¹])` in `K RVar` satisfies the full chain of identities of Example 3.22:
1. `Vol_puR([𝒳¹]) = 2 Vol_puR([A]) + 2 Vol_puR([B]) + 2 Vol_puR([C]) + Vol_puR([D])`,
2. `Vol_puR([𝒳¹]) = 2[{x⁶ = 1}] + 2[{x⁶ + x²y² = 1} ∩ 𝔾_m²] − [𝔾_m][{x² = 1}]`,
3. `Vol_puR([𝒳¹]) = 2[{x⁶ + x²y² = 1}] − [𝔾_m][{x² = 1}]` (equation (3.17)),
4. `Vol_puR([𝒳¹]) = 2[{x⁶ + x²y² = 1}] − 2[𝔾_m]`. -/
theorem example322_volPuR_eq_3_17 :
    VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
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
        2 * example322CurveRealClass - 2 * krVarTorusClass := by
  have h1 : VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
      2 * VolPuR (of (traceVFSemiringClass example322PieceA)) +
      2 * VolPuR (of (traceVFSemiringClass example322PieceB)) +
      2 * VolPuR (of (traceVFSemiringClass example322PieceC)) +
      VolPuR (of (traceVFSemiringClass example322PieceD)) := by
    rw [example322_realMilnor_class_decomp.2, map_add, map_add, map_add,
      map_mul, map_mul, map_mul, map_ofNat]
  have h2 : VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
      2 * example322SixRootsClass + 2 * example322CurveTorusClass -
        krVarTorusClass * example322TwoRootsClass := by
    rw [h1, example322_VolPuR_A, example322_VolPuR_B, example322_VolPuR_C, example322_VolPuR_D.1]
    ring
  have h3 : VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
      2 * example322CurveRealClass - krVarTorusClass * example322TwoRootsClass := by
    rw [h2, ← example322_curve_scissor]
    ring
  have h4 : VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) =
      2 * example322CurveRealClass - 2 * krVarTorusClass := by
    rw [h3, example322TwoRootsClass_eq.2]
    ring
  exact ⟨h1, h2, h3, h4⟩

/-- **Example 3.22 (real motivic Milnor class `𝒮¹` in `K RVar`)**:
the real motivic Milnor class `positiveMotivicMilnorClass` of `f(x, y) = x⁶ + x²y² + y⁶` at the
origin agrees with `Vol_puR([𝒳¹])` (via `Vol^ℝ = Vol_puR ∘ (−/F_puR)`) and therefore equals
`2[{x⁶ + x²y² = 1}] − 2[𝔾_m]` in `K RVar`. -/
theorem example322_positiveMotivicMilnorClass :
    positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
        VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) ∧
      positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
        2 * example322CurveRealClass - krVarTorusClass * example322TwoRootsClass ∧
      positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
        2 * example322CurveRealClass - 2 * krVarTorusClass := by
  have hvol : positiveMotivicMilnorClass example322GermChart example322GermChart_etale =
      VolPuR (of (traceVFSemiringClass example322RealMilnorFiberObj)) := by
    unfold positiveMotivicMilnorClass
    rw [example322MilnorVFObj_eq_forgetDiamond]
    change VolReal (of (gammaGroundVFSemiringClass example322MilnorVFObj)) = _
    rw [← volume_trace_square, RingHom.comp_apply, vfTraceRingHom_of, vfTraceHom_class]
    rfl
  exact ⟨hvol, hvol.trans example322_volPuR_eq_3_17.2.2.1,
    hvol.trans example322_volPuR_eq_3_17.2.2.2⟩

end MotivicMilnor.Section3
