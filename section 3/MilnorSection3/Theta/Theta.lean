import MilnorSection3.Theta.ReductionIdeals
import MilnorSection2.Retraction
import «section 8».ThetaBridge

/-!
# Section 3 · The realization isomorphism `Θ : !K RES ≃+* K^{δ̂} Var_ℝ`

Formalization of the ambient homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` (equation (3.6) at the start
of Section 3.3), its bijectivity (injectivity and surjectivity of `Θ` in Remark 3.12), its
compatibility with the complex comparison after forgetting the real structure and enlarging
parameters from `ℝ((t))` to `ℂ((t))`, and its explicit Kummer-coordinate generator formula,
root-independence, level-independence, and value-line / value-fibre identities in
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

In Section 3.3 of the paper, working in `puC` over the parameter ground `S = ℝ((t))`, Kummer
coordinates define a ring homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` (3.6): for an RES object `U`
contained in a product of residue lines `∏_j L_{a_j/N}`, choosing the positive real `N`-th root
`t^{1/N} ∈ puR` and setting `r = rv(t^{1/N})`, `Θ([U])` is the class of the complexified
constructible set `g_r(U(puC)) ⊆ ℂ^n` over `ℝ` with `σ ∈ μ̂` acting by `x_j ↦ σ_N^{a_j} x_j` and
`c` acting by coordinatewise complex conjugation. For even `N`, picking `-t^{1/N}` instead of
`t^{1/N}` rescales each coordinate by `(-1)^{a_j}`, a sign transformation commuting with `δ̂`, and
passing to a larger level `M` with `N ∣ M` leaves the coordinates unchanged. Each residue line
`L_{a/N}` maps to the affine line `𝔸^1_ℂ` with the linear `δ̂`-action `x ↦ σ_N^a x`, so the
value-fibre relation `[q^♯] = [𝔾_m]` of `!K RES` maps into the linear-action ideal (3.2). By
Remark 3.12, `Θ` is injective and surjective, hence a ring isomorphism.

Concretely, this module establishes:

* real coefficient enumeration (`realCoefficientEnumeration`) and the ambient carrier and
  value-group definability identities (`realAmbient_carrier`, `realAmbient_names`);
* the ambient ring isomorphism `ThetaAmbient A : ReducedRESRing (realLaurentPaperGround A) ≃+*
  DihedralVariety.K` for every `PuiseuxAmbient` `A`, and its specialization
  `Theta : ReducedRESRing closedRealLaurentKummerGround.toPaperGround ≃+* DihedralVariety.K`
  (equation (3.6)), together with separate injectivity and surjectivity theorems
  (`Theta_injective`, `Theta_surjective`, `Theta_bijective`, Remark 3.12);
* compatibility with the complex ambient comparison `ambientPuiseuxComparisonEquiv` after forgetting
  the real structure and enlarging parameters from `ℝ((t))` to `ℂ((t))` (`ThetaAmbient_forgetReal`,
  `Theta_forgetReal`, and `ThetaAmbient_forgetReal_ambientBase`);
* the generator wrapper `reducedRESClass` and the framing formula `ThetaAmbient_frame` and
  `Theta_frame` identifying `Θ([U])` for `U ⊆ ∏_j L_{a_j/N}` with the class in `DihedralVariety.K`
  (via `DihedralVariety.constructibleClass` inside `DihedralVariety.diagonalObject`) of
  `g_r(U(puC)) ⊆ ℂ^n`, together with the finite common-level sum formula for arbitrary RES objects
  (`Theta_eq_sum_kummerCoord`);
* independence of the choice of real `N`-th root `±t^{1/N}` (`kummerCoordClass_negRoot`,
  `kummerCoordClass_indep_realRoot`, `Theta_frame_realRoot`) and of the level `N`
  (`kummerCoordClass_change_level`);
* explicit evaluation on residue lines `L_{a/N}`, punctured residue lines `L_{a/N} \ {0} = (a/N)^♯`,
  `[𝔾_m]`, and `[𝔸]` (`valueLineRESObject`, `puncturedValueLineRESObject`, `kummerCoord_valueLine_raw`,
  `kummerCoord_puncturedValueLine_raw`, `fibreRelation_mem_linearIdeal`, `Theta_valueLineRESObject`,
  `Theta_puncturedValueLineRESObject`, `Theta_reducedRESTorusClass`, `Theta_reducedRESAffineClass`).

Conventions: the value group `Γ` is written multiplicatively, and the working category of dihedral
varieties uses affine orbit neighbourhoods instead of quasi-projectivity.

## Namespace conventions

* Auxiliary technical constructions and transport lemmas live in
  `MotivicMilnor.Section3.Theta.Realization`.
* The main homomorphisms, isomorphisms, compatibility theorems, generator formulas, root/level
  independence theorems, and value-line evaluations live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open FirstOrder FirstOrder.Language HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace MotivicMilnor.Section3

local instance thetaConcreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance thetaConcreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-! ### Part 1: Real coefficient enumeration and ambient carrier identities -/

/-- Type of concrete real Laurent parameter names inside `PuiseuxOriginal.Carrier`. -/
abbrev RealLaurentCoefficientNames := {c : Carrier // realBaseCarrier c}

/-- Enumeration of the concrete real Laurent parameter names inside `PuiseuxOriginal.Carrier`. -/
def realCoefficientEnumeration (c : RealLaurentCoefficientNames) : Carrier :=
  c.val

theorem realCoefficientEnumeration_range :
    Set.range realCoefficientEnumeration = realCarrierNames := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro h
    exact ⟨⟨c, h⟩, rfl⟩

/-- For every `PuiseuxAmbient` `A`, the real parameter carrier of `realLaurentPaperGround A` equals
the image of `realCoefficientEnumeration` under the elementary embedding `A.e`. -/
theorem realAmbient_carrier (A : PuiseuxAmbient) :
    (realLaurentPaperGround A).B_Γ.real =
      Set.range (A.e ∘ realCoefficientEnumeration) := by
  rw [Set.range_comp, realCoefficientEnumeration_range]
  exact (image_realCarrierNames_eq_realLaurent_S A).symm

/-- For every `PuiseuxAmbient` `A`, every named value-group parameter in
`(realLaurentPaperGround A).B_Γ.gamma` is already definable over the real parameter set alone. -/
theorem realAmbient_names (A : PuiseuxAmbient) :
    ∀ γ ∈ (realLaurentPaperGround A).B_Γ.gamma,
      GammaDefinableClosureAtBase
        (EmptyGammaGround.base (realLaurentPaperGround A).B_Γ.real) γ :=
  (realLaurentPaperGround A).gamma_names

/-! ### Part 2: Auxiliary ambient transport machinery -/

namespace Theta.Realization

local instance realizationStructure : LRV.Structure Carrier := canonicalInterpret
local instance realizationModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-- Concrete comparison transported along an equality `S = realCarrierNames`. -/
def realCoefficientGroundComparison (S : Set Carrier) (hS : S = realCarrierNames) :
    RESDimensionFreeReduction.Ring (EmptyGammaGround.base S) ≃+* DihedralVariety.K := by
  subst S
  exact thetaConcrete

theorem realCoefficient_resSetClass (S : Set Carrier) (hS : S = realCarrierNames) {n : ℕ}
    (D : DefSet (rawRVSpace (M := Carrier) n) S)
    (hD : (Set.range (fun u : D => fun i => Values.vrv (u.val i))).Finite) :
    ∃ (D' : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
      (hD' : (Set.range (fun u : D' => fun i => Values.vrv (u.val i))).Finite),
      D'.carrier = D.carrier ∧
      realCoefficientGroundComparison S hS
          (RESDimensionFreeReduction.quotient (EmptyGammaGround.base S)
            (resSetClass canonicalInterpret_isCanonical D hD)) =
        thetaConcrete (RESDimensionFreeReduction.quotient realOriginalGround
          (resSetClass canonicalInterpret_isCanonical D' hD')) := by
  subst hS
  exact ⟨D, hD, rfl, rfl⟩

/-- Ring equivalence identifying the reduced RES rings of equal empty-`Γ` bases. -/
def emptyGammaBaseEqEquiv {N : Type} [LRV.Structure N] [N ⊨ Axioms.ACVF]
    {S T : Set N} (h : S = T) :
    RESDimensionFreeReduction.Ring (EmptyGammaGround.base S) ≃+*
      RESDimensionFreeReduction.Ring (EmptyGammaGround.base T) := by
  subst h
  exact RingEquiv.refl _

/-- Eliminating `Γ`-names already definable over the real ground as a ring isomorphism. -/
def eliminateRealGammaRESEquiv {N : Type} [LRV.Structure N] [N ⊨ Axioms.ACVF]
    (B : Base (M := N))
    (hγ : ∀ γ ∈ B.gamma, GammaDefinableClosureAtBase (EmptyGammaGround.base B.real) γ) :
    RESDimensionFreeReduction.Ring B ≃+*
      RESDimensionFreeReduction.Ring (EmptyGammaGround.base B.real) :=
  RingEquiv.ofBijective (eliminateRealGammaRES B hγ) (eliminateRealGammaRES_bijective B hγ)

theorem eliminateRealGammaRESEquiv_apply {N : Type} [LRV.Structure N] [N ⊨ Axioms.ACVF]
    (B : Base (M := N))
    (hγ : ∀ γ ∈ B.gamma, GammaDefinableClosureAtBase (EmptyGammaGround.base B.real) γ)
    (x : RESDimensionFreeReduction.Ring B) :
    eliminateRealGammaRESEquiv B hγ x = eliminateRealGammaRES B hγ x := rfl

/-- Ambient comparison on the empty-`Γ` real Laurent ground in any elementary extension `N`. -/
def ambientRealEmptyGammaTheta {N : Type} [LRV.Structure N] [N ⊨ Axioms.ACVF]
    (hcN : CanonicalStructure.IsCanonical (M := N)) (e : Carrier ↪ₑ[LRV] N) :
    RESDimensionFreeReduction.Ring
        (EmptyGammaGround.base (Set.range (e ∘ realCoefficientEnumeration))) ≃+*
      DihedralVariety.K :=
  (elementaryRESReducedRestrictionEquiv canonicalInterpret_isCanonical hcN e
      realCoefficientEnumeration).trans
    (realCoefficientGroundComparison _ realCoefficientEnumeration_range)

/-- Ambient comparison on any base `B` whose real part is the `e`-image of `realCarrierNames` and
whose `Γ`-names are definable over that real part. -/
def ambientRealBaseTheta {N : Type} [LRV.Structure N] [N ⊨ Axioms.ACVF]
    (hcN : CanonicalStructure.IsCanonical (M := N)) (e : Carrier ↪ₑ[LRV] N)
    (B : Base (M := N))
    (hB : B.real = Set.range (e ∘ realCoefficientEnumeration))
    (hγ : ∀ γ ∈ B.gamma, GammaDefinableClosureAtBase (EmptyGammaGround.base B.real) γ) :
    RESDimensionFreeReduction.Ring B ≃+* DihedralVariety.K :=
  ((eliminateRealGammaRESEquiv B hγ).trans (emptyGammaBaseEqEquiv hB)).trans
    (ambientRealEmptyGammaTheta hcN e)

/-- Chart-level concrete trace formula for `ambientRealBaseTheta`: the image of an ambient RES
chart class equals `thetaConcrete` of the class of its concrete `RV`-trace. -/
theorem ambientRealBaseTheta_chart {N : Type} [LRV.Structure N] [N ⊨ Axioms.ACVF]
    (hcN : CanonicalStructure.IsCanonical (M := N)) (e : Carrier ↪ₑ[LRV] N)
    (B : Base (M := N))
    (hB : B.real = Set.range (e ∘ realCoefficientEnumeration))
    (hγ : ∀ γ ∈ B.gamma, GammaDefinableClosureAtBase (EmptyGammaGround.base B.real) γ)
    {k : ℕ} (C : RVMeasuredCharts.RESChart B k) :
    ∃ (D : DefSet (rawRVSpace (M := Carrier) C.arity) realCarrierNames)
      (hD : (Set.range (fun u : D => fun i => Values.vrv (u.val i))).Finite),
      (∀ x, x ∈ D.carrier ↔ (fun i => e (x i).val) ∈ C.domain) ∧
      ambientRealBaseTheta hcN e B hB hγ (nativeRESChartClass C) =
        thetaConcrete (RESDimensionFreeReduction.quotient realOriginalGround
          (resSetClass canonicalInterpret_isCanonical D hD)) := by
  obtain ⟨real, gamma⟩ := B
  change real = _ at hB
  subst hB
  let C' := resGroundTransferObject (fun sn A h =>
    (realGammaGround_definable_iff
      (⟨Set.range (e ∘ realCoefficientEnumeration), gamma⟩ : Base (M := N)) hγ sn A).mp h) C
  let R := elementaryNativeRESRestriction canonicalInterpret_isCanonical hcN e
    realCoefficientEnumeration (Section3RVChartBridge.nativeRES hcN C')
  have key : ambientRealBaseTheta hcN e _ rfl hγ (nativeRESChartClass C) =
      realCoefficientGroundComparison _ realCoefficientEnumeration_range
        (RESDimensionFreeReduction.quotient _
          (resSetClass canonicalInterpret_isCanonical
            (originalDomain canonicalInterpret_isCanonical R)
            (originalDomain_finite_values canonicalInterpret_isCanonical R))) := by
    change ambientRealEmptyGammaTheta hcN e
        (eliminateRealGammaRES _ hγ
          (RESDimensionFreeReduction.fromOrdinary _ (RESOrdinaryRing.objectClass C))) = _
    unfold eliminateRealGammaRES
    rw [resGroundTransferReduced_objectClass]
    change realCoefficientGroundComparison _ realCoefficientEnumeration_range
        (elementaryRESReducedRestriction canonicalInterpret_isCanonical hcN e
          realCoefficientEnumeration
          (RESDimensionFreeReduction.fromOrdinary _ (RESOrdinaryRing.objectClass C'))) = _
    rw [elementaryRESReducedRestriction_class, resSetClass_originalDomain]
    rfl
  obtain ⟨D', hD', hcar, heq⟩ := realCoefficient_resSetClass _ realCoefficientEnumeration_range _
    (originalDomain_finite_values canonicalInterpret_isCanonical R)
  refine ⟨D', hD', fun x => ?_, key.trans heq⟩
  rw [hcar]
  change x ∈ (elementaryNativeRVRestriction canonicalInterpret_isCanonical hcN e
    realCoefficientEnumeration (Section3RVChartBridge.nativeRES hcN C').obj.domain).carrier ↔ _
  rw [elementaryNativeRVRestriction_mem]
  rfl

theorem complexSpectrumExtension_congr {n : ℕ} (D E : Set (Fin n → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hE : (Set.univ : Set ℂ).Definable Language.ring E) (h : D = E) :
    complexSpectrumExtension D hD = complexSpectrumExtension E hE := by
  subst h
  rfl

theorem enlargeRawRES_resSetClass {n : ℕ}
    (D : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hD : (Set.range (fun u : D => fun i => Values.vrv (u.val i))).Finite) :
    enlargeRawRES (resSetClass canonicalInterpret_isCanonical D hD) =
      resSetClass canonicalInterpret_isCanonical (enlargeDefSet D) hD := by
  have hD' : (Set.range (fun u : enlargeDefSet D => fun i => Values.vrv (u.val i))).Finite := hD
  apply PuiseuxOriginal.rawRESComparison.injective
  change PuiseuxOriginal.rawRESComparison.toRingHom
      (enlargeRawRES (resSetClass canonicalInterpret_isCanonical D hD)) =
    PuiseuxOriginal.rawRESComparison
      (resSetClass canonicalInterpret_isCanonical (enlargeDefSet D) hD')
  have h1 := RingHom.congr_fun frame_forgetReal (resSetClass canonicalInterpret_isCanonical D hD)
  simp only [RingHom.comp_apply] at h1
  rw [← h1, frameHom_resSetClass, RawRealRESComparison.forgetReal_realForwardRESValue]
  exact (PuiseuxOriginal.rawRESComparison_resSetClass (enlargeDefSet D) hD').symm

theorem enlargeConcreteReducedRES_mk (x : RealRawRES) :
    enlargeConcreteReducedRES (RESDimensionFreeReduction.quotient realOriginalGround x) =
      RESDimensionFreeReduction.quotient originalPuiseuxGround (enlargeRawRES x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Transfer `DefinableOverBase` from `realLaurentPaperGround A` to the ambient complex base
`A.G.base`. -/
theorem realDefinableOverBase_to_ambientBase (A : PuiseuxAmbient) {n : ℕ}
    (sn : Fin n → SortTag) (S : Set (Fin n → A.N))
    (h : DefinableOverBase (realLaurentPaperGround A).B_Γ sn S) :
    DefinableOverBase A.G.base sn S := by
  have h0 : DefinableOverBase
      (EmptyGammaGround.base (realLaurentPaperGround A).B_Γ.real) sn S :=
    (realGammaGround_definable_iff (realLaurentPaperGround A).B_Γ (realAmbient_names A) sn S).mp h
  have hsub : (realLaurentPaperGround A).B_Γ.real ⊆ A.G.base.real := by
    have hs := realLaurentKummerGround_S_subset_puiseux A
    rw [puiseuxPaperGround_S_eq A] at hs
    exact hs
  have h1 : DefinableOverBase (EmptyGammaGround.base A.G.base.real) sn S :=
    h0.mono hsub Set.Subset.rfl
  exact (realGammaGround_definable_iff A.G.base A.hγ sn S).mpr h1

/-- Elementary `RV`-map preserves `0`. -/
theorem elementaryRVMap_zero {M N : Type} [LRV.Structure M] [LRV.Structure N]
    [M ⊨ Axioms.ACVF] [N ⊨ Axioms.ACVF] (e : M ↪ₑ[LRV] N) :
    elementaryRVMap e (0 : CanonicalRV.RVSort M) = 0 := by
  apply Subtype.ext
  change e (0 : CanonicalRV.RVSort M).val = (0 : CanonicalRV.RVSort N).val
  rw [RVOperations.zero_val, RVOperations.zero_val]
  have h := e.map_fun Fn.rvZero Fin.elim0
  have hcomp : e ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [hcomp] at h
  exact h

theorem vrv_pow {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (r : CanonicalRV.RVSort M) (m : ℕ) :
    Values.vrv (r ^ m) = Values.vrv r ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact RVOperations.vrv_one
  | succ m ih =>
    rw [pow_succ, pow_succ, RVOperations.vrv_mul, ih]

theorem gamma_val_pow {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (γ : Values.Gamma (M := M)) (m : ℕ) :
    (γ ^ m).val = γ.val ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact congrArg (· * γ.val) ih

theorem gamma_val_zpow_of_vrv {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (γ : Values.Gamma (M := M)) (r : CanonicalRV.RVSort M)
    (hr0 : r ≠ 0) (hrv : γ.val = Values.vrv r) (z : ℤ) :
    (γ ^ z).val = Values.vrv (r ^ z) := by
  cases z with
  | ofNat m =>
    change (γ ^ (m : ℤ)).val = Values.vrv (r ^ (m : ℤ))
    rw [zpow_natCast, zpow_natCast, gamma_val_pow, vrv_pow, hrv]
  | negSucc m =>
    have hpos : (γ ^ (m + 1)).val = Values.vrv (r ^ (m + 1)) := by
      rw [gamma_val_pow, vrv_pow, hrv]
    have hne_pow : r ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hr0
    have hmul_val : (γ ^ (Int.negSucc m)).val * (γ ^ (m + 1)).val =
        (1 : Values.GammaTop (M := M)) := by
      change (γ ^ (Int.negSucc m) * γ ^ ((m + 1 : ℕ) : ℤ)).val = 1
      rw [← zpow_add, Int.negSucc_eq, show -((m : ℤ) + 1) + (m + 1 : ℕ) = 0 by omega, zpow_zero]
      rfl
    have hmul_rv : Values.vrv (r ^ Int.negSucc m) * Values.vrv (r ^ (m + 1)) =
        (1 : Values.GammaTop (M := M)) := by
      rw [← RVOperations.vrv_mul, zpow_negSucc, inv_mul_cancel₀ hne_pow, RVOperations.vrv_one]
    let g1 : Values.Gamma (M := M) := γ ^ Int.negSucc m
    let g2 : Values.Gamma (M := M) := γ ^ (m + 1)
    let g3 : Values.Gamma (M := M) :=
      ⟨Values.vrv (r ^ Int.negSucc m), fun hinf =>
        (zpow_ne_zero _ hr0) (Subtype.ext (((Values.vrv_eq_infinity_iff _).mp hinf).trans
          RVOperations.zero_val.symm))⟩
    have h12 : g1 * g2 = 1 := Subtype.ext hmul_val
    have h32 : g3 * g2 = 1 := Subtype.ext (by
      change g3.val * g2.val = 1
      rw [hpos]
      exact hmul_rv)
    have h13 : g1 = g3 := mul_right_cancel (h12.trans h32.symm)
    exact congrArg Subtype.val h13

/-- For every `PuiseuxAmbient` `A`, `N : ℕ+`, and `a : ℤ`, pushing the concrete unit point of
valuation `a / N` along `A.e` lands in `RV` with value `rationalValue (realLaurentKummerGround A) (a / N)`. -/
theorem elementaryRVMap_linePoint_one_vrv (A : PuiseuxAmbient) (N : ℕ+) (a : ℤ) :
    Values.vrv (elementaryRVMap A.e (rvTag (linePoint ((a : ℚ) / (N : ℕ)) 1))) =
      (rationalValue (realLaurentKummerGround A) ((a : ℚ) / (N : ℕ))).val := by
  let x₀ : ComplexPuiseux := puiseuxRoot (k := ℂ) N ^ a
  have hx₀_ne : x₀ ≠ 0 := zpow_ne_zero a (puiseuxRoot_ne_zero N)
  have hrv : rvOfField x₀ = linePoint ((a : ℚ) / (N : ℕ)) 1 := by
    have h := RealFrames.rvOfField_puiseuxRoot_zpow_mul_const N a 1
    simpa only [map_one, mul_one] using h
  have he : elementaryRVMap A.e (rvTag (linePoint ((a : ℚ) / (N : ℕ)) 1)) =
      CanonicalRV.encodedRv (ambientComplexPuiseuxHom A x₀) := by
    apply Subtype.ext
    change A.e (Sum.inr (linePoint ((a : ℚ) / (N : ℕ)) 1)) = _
    rw [← hrv]
    exact (ambientPuiseux_rv_val A.e x₀).symm
  rw [he]
  have hne_vf : ambientComplexPuiseuxHom A x₀ ≠ 0 :=
    (map_ne_zero (ambientComplexPuiseuxHom A)).mpr hx₀_ne
  have hne_rv : CanonicalRV.encodedRv (ambientComplexPuiseuxHom A x₀) ≠ 0 :=
    (RVOperations.rv_ne_zero _).mpr hne_vf
  let γ₀ : Values.Gamma (M := A.N) :=
    ⟨Values.vrv (CanonicalRV.encodedRv (ambientComplexPuiseuxHom A x₀)), fun hinf =>
      hne_rv (Subtype.ext (((Values.vrv_eq_infinity_iff _).mp hinf).trans
        RVOperations.zero_val.symm))⟩
  suffices hγ : γ₀ = rationalValue (realLaurentKummerGround A) ((a : ℚ) / (N : ℕ)) by
    exact congrArg Subtype.val hγ
  apply (rationalValue_spec (realLaurentKummerGround A) a N γ₀).mp
  apply Subtype.ext
  have hpow_lhs : (γ₀ ^ (N : ℕ)).val =
      Values.vrv (CanonicalRV.encodedRv (ambientComplexPuiseuxHom A (x₀ ^ (N : ℕ)))) := by
    rw [gamma_val_pow]
    change Values.vrv (CanonicalRV.encodedRv (ambientComplexPuiseuxHom A x₀)) ^ (N : ℕ) = _
    rw [← vrv_pow]
    change Values.vrv (RVOperations.rvHom (ambientComplexPuiseuxHom A x₀) ^ (N : ℕ)) =
      Values.vrv (RVOperations.rvHom (ambientComplexPuiseuxHom A (x₀ ^ (N : ℕ))))
    rw [← map_pow (RVOperations.rvHom (M := A.N)), ← map_pow (ambientComplexPuiseuxHom A)]
  have hx₀_pow : x₀ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val ^ a := by
    dsimp only [x₀]
    rw [← zpow_natCast, ← zpow_mul, mul_comm a (N : ℤ), zpow_mul, zpow_natCast, puiseuxRoot_pow]
    rfl
  have hunif : ambientComplexPuiseuxHom A (puiseuxBaseUniformizer (k := ℂ)).val =
      (realLaurentKummerGround A).uniformizer.val := by
    have hr := realLaurentKummerGround_uniformizer_eq_complex A
    rw [hr]
    rfl
  have hpow_rhs : ((realLaurentKummerGround A).tGamma ^ a).val =
      Values.vrv (CanonicalRV.encodedRv ((realLaurentKummerGround A).uniformizer.val ^ a)) := by
    have hrv_t : (realLaurentKummerGround A).tGamma.val =
        Values.vrv (CanonicalRV.encodedRv (realLaurentKummerGround A).uniformizer.val) :=
      vfFieldGammaMap_val _ _
    have hu0 : (realLaurentKummerGround A).uniformizer.val ≠ 0 :=
      fun h0 => (realLaurentKummerGround A).uniformizer_ne_zero (Subtype.ext h0)
    have hrv0 : CanonicalRV.encodedRv (realLaurentKummerGround A).uniformizer.val ≠ 0 :=
      (RVOperations.rv_ne_zero _).mpr hu0
    change ((realLaurentKummerGround A).tGamma ^ a).val =
      Values.vrv (RVOperations.rvHom ((realLaurentKummerGround A).uniformizer.val ^ a))
    rw [map_zpow₀ (RVOperations.rvHom (M := A.N))]
    exact gamma_val_zpow_of_vrv (realLaurentKummerGround A).tGamma
      (CanonicalRV.encodedRv (realLaurentKummerGround A).uniformizer.val) hrv0 hrv_t a
  rw [hpow_lhs, hx₀_pow, map_zpow₀ (ambientComplexPuiseuxHom A), hunif, hpow_rhs]

/-- Concrete trace of a `GammaGroundDefSet` over `realLaurentPaperGround A` as a
`realCarrierNames`-definable `RV`-set on `PuiseuxOriginal.Carrier`. -/
def realConcreteTrace (A : PuiseuxAmbient) {n : ℕ}
    (D : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVSpace (M := A.N) n)) :
    DefSet (rawRVSpace (M := Carrier) n) realCarrierNames :=
  let D₀ : GammaGroundDefSet A.hc
      (EmptyGammaGround.base (Set.range (A.e ∘ realCoefficientEnumeration)))
      (rawRVSpace (M := A.N) n) :=
    Section3RVCodeBridge.ofRaw (Section3RVCodeBridge.rawDomain D) (by
      have hdef := (realGammaGround_definable_iff (realLaurentPaperGround A).B_Γ
        (realAmbient_names A) _ _).mp (Section3RVCodeBridge.rawDomain_definable D)
      have heq : EmptyGammaGround.base (realLaurentPaperGround A).B_Γ.real =
          EmptyGammaGround.base (Set.range (A.e ∘ realCoefficientEnumeration)) :=
        congrArg EmptyGammaGround.base (realAmbient_carrier A)
      exact heq ▸ hdef)
  let R := elementaryNativeRVRestriction canonicalInterpret_isCanonical A.hc A.e
    realCoefficientEnumeration D₀
  { carrier := R.carrier
    definable := by
      rw [← realCoefficientEnumeration_range]
      exact (EmptyGammaGround.toReal canonicalInterpret_isCanonical R).definable }

theorem realConcreteTrace_mem (A : PuiseuxAmbient) {n : ℕ}
    (D : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVSpace (M := A.N) n))
    (x : Fin n → CanonicalRV.RVSort Carrier) :
    x ∈ (realConcreteTrace A D).carrier ↔ elementaryRVMap A.e ∘ x ∈ D.carrier := by
  dsimp only [realConcreteTrace]
  rw [elementaryNativeRVRestriction_mem]
  change rvValues (elementaryRVMap A.e ∘ x) ∈ Section3RVCodeBridge.rawDomain D ↔ _
  constructor
  · rintro ⟨u, hu, he⟩
    have h : u = elementaryRVMap A.e ∘ x := rvValues_injective he
    exact h ▸ hu
  · intro hx
    exact ⟨elementaryRVMap A.e ∘ x, hx, rfl⟩

theorem realConcreteTrace_finite (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k) :
    (Set.range (fun u : realConcreteTrace A U.obj.domain =>
      fun i => Values.vrv (u.val i))).Finite := by
  have h := elementaryRV_finite_values_restrict A.e U.obj.domain.carrier U.property
  refine h.subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨u.val, (realConcreteTrace_mem A U.obj.domain u.val).mp u.property, rfl⟩

/-- Inclusion in a product of residue lines `∏_j L_{a_j/N}` transfers to `RationalFrameSupport`
for the concrete trace on `PuiseuxOriginal.Carrier`. -/
theorem realConcreteTrace_rationalFrameSupport (A : PuiseuxAmbient) {n : ℕ}
    (D : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVSpace (M := A.N) n))
    (N : ℕ+) (a : Fin n → ℤ)
    (hs : D.carrier ⊆ valueLineProductSet (realLaurentKummerGround A) N a) :
    RationalFrameSupport (fun j => (a j : ℚ) / (N : ℕ)) (enlargeDefSet (realConcreteTrace A D)) := by
  intro r hr j
  have hu : elementaryRVMap A.e (r j) ∈
      valueLineSet (realLaurentKummerGround A) ((a j : ℚ) / (N : ℕ)) :=
    hs ((realConcreteTrace_mem A D r).mp hr) j
  rcases hu with hu0 | huv
  · left
    have hr0 : r j = 0 := elementaryRVMap_injective A.e (hu0.trans (elementaryRVMap_zero A.e).symm)
    exact (rv_normal_eq_none_iff (r j)).mpr ((congrArg Subtype.val hr0).trans RVOperations.zero_val)
  · right
    let s₀ : CanonicalRV.RVSort Carrier := rvTag (linePoint ((a j : ℚ) / (N : ℕ)) 1)
    have hv : Values.vrv (elementaryRVMap A.e (r j)) = Values.vrv (elementaryRVMap A.e s₀) :=
      huv.trans (elementaryRVMap_linePoint_one_vrv A N (a j)).symm
    have hvr : Values.vrv (r j) = Values.vrv s₀ := elementaryGammaTopMap_injective A.e hv
    have hval := (vrv_eq_iff_value_eq (r j) s₀).mp hvr
    rw [hval]
    change PuiseuxOriginal.value (linePoint ((a j : ℚ) / (N : ℕ)) 1) =
      (((a j : ℚ) / ((N : ℕ) : ℚ) : ℚ) : WithTop ℚ)
    rw [linePoint, dite_eq_right one_ne_zero]
    rfl

theorem kummerCoord_elem_eq_rationalFrame {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (x : Fin n → ℂ) :
    elementaryRVMap DiamondIntegral.Section8.Closed.ambient.e ∘
        rationalFrame (fun j => (a j : ℚ) / (N : ℕ)) x =
      ((kummerCoordPuCEquivComplex N a).symm x).val := by
  funext j
  apply Subtype.ext
  exact ambient_e_rationalFrame_eq_kummerCoord N a (fun j => (a j : ℚ) / (N : ℕ))
    (fun _ => rfl) x j

/-- For any `closedRealLaurentKummerGround`-definable `RV`-set `D`, the complex domain of its
framed concrete trace is literally `kummerCoordComplexImage N a D.carrier` (`g_{r_N}(D(puC))`). -/
theorem framedRealObject_realConcreteTrace_domain {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (framedRealObject (fun j => (a j : ℚ) / (N : ℕ))
        (realConcreteTrace DiamondIntegral.Section8.Closed.ambient D)).rot.domain =
      kummerCoordComplexImage N a D.carrier := by
  let D' : GammaGroundDefSet
      (realLaurentPaperGround DiamondIntegral.Section8.Closed.ambient).hc
      (realLaurentPaperGround DiamondIntegral.Section8.Closed.ambient).B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n) := D
  ext x
  change rationalFrame (fun j => (a j : ℚ) / (N : ℕ)) x ∈
      (realConcreteTrace DiamondIntegral.Section8.Closed.ambient D').carrier ↔
    x ∈ kummerCoordComplexImage N a D'.carrier
  rw [realConcreteTrace_mem, kummerCoord_elem_eq_rationalFrame,
    mem_kummerCoordComplexImage_iff]
  rfl

end Theta.Realization

/-! ### Part 3: The ambient isomorphism `ThetaAmbient`, `Theta`, and Remark 3.12 -/

/-- The ambient realization ring isomorphism
`ReducedRESRing (realLaurentPaperGround A) ≃+* DihedralVariety.K` for an arbitrary
`PuiseuxAmbient` `A`.

Formalizes the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` of equation (3.6) at the start of
Section 3.3 and its bijectivity (Remark 3.12) in *Motivic integration and Milnor fiber*,
constructed for an arbitrary saturated Puiseux ambient `A`. -/
def ThetaAmbient (A : PuiseuxAmbient) :
    ReducedRESRing (realLaurentPaperGround A) ≃+* DihedralVariety.K :=
  Theta.Realization.ambientRealBaseTheta A.hc A.e (realLaurentPaperGround A).B_Γ
    (realAmbient_carrier A) (realAmbient_names A)

/-- Injectivity of `ThetaAmbient A` (Remark 3.12 of the paper, general ambient form). -/
theorem ThetaAmbient_injective (A : PuiseuxAmbient) : Function.Injective (ThetaAmbient A) :=
  (ThetaAmbient A).injective

/-- Surjectivity of `ThetaAmbient A` (Remark 3.12 of the paper, general ambient form). -/
theorem ThetaAmbient_surjective (A : PuiseuxAmbient) : Function.Surjective (ThetaAmbient A) :=
  (ThetaAmbient A).surjective

/-- Bijectivity of `ThetaAmbient A` (Remark 3.12 of the paper, general ambient form). -/
theorem ThetaAmbient_bijective (A : PuiseuxAmbient) : Function.Bijective (ThetaAmbient A) :=
  (ThetaAmbient A).bijective

/-- **Section 3.3, equation (3.6), and Remark 3.12 (`Θ : !K RES ≃+* K^{δ̂} Var_ℝ`)**:
the Kummer-coordinate ring isomorphism between the reduced degree-free RES Grothendieck ring
`!K RES` over the real Laurent parameter ground `S = ℝ((t))` (`closedRealLaurentKummerGround`) and
the equivariant Grothendieck ring `K^{δ̂} Var_ℝ` (`DihedralVariety.K`) built from complexified
`ℝ`-varieties equipped with good `δ̂`-actions modulo the linear-action ideal (3.2).

How the Lean form compares to the paper:
* the domain is `ReducedRESRing closedRealLaurentKummerGround.toPaperGround`, the reduced
  degree-free RES Grothendieck ring over `S = ℝ((t))` inside the fixed saturated Puiseux ambient;
* the codomain `DihedralVariety.K` is built on the working category of dihedral varieties with
  affine orbit neighbourhoods instead of quasi-projectivity;
* the homomorphism is constructed directly as a `RingEquiv` by transferring the concrete
  isomorphism `thetaConcrete` along the elementary embedding `Closed.ambient.e`. -/
def Theta :
    ReducedRESRing closedRealLaurentKummerGround.toPaperGround ≃+* DihedralVariety.K :=
  ThetaAmbient DiamondIntegral.Section8.Closed.ambient

/-- **Remark 3.12 (injectivity of `Θ`)**:
the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` of equation (3.6) is injective. -/
theorem Theta_injective : Function.Injective Theta :=
  Theta.injective

/-- **Remark 3.12 (surjectivity of `Θ`)**:
the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` of equation (3.6) is surjective. -/
theorem Theta_surjective : Function.Surjective Theta :=
  Theta.surjective

/-- **Remark 3.12 (bijectivity of `Θ`)**:
the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` of equation (3.6) is bijective. -/
theorem Theta_bijective : Function.Bijective Theta :=
  Theta.bijective

/-! ### Part 4: Compatibility with the complex comparison after forgetting the real structure -/

/-- Parameter enlargement on reduced RES rings from the real Laurent ground `ℝ((t))` to the complex
Laurent ground `ℂ((t))` in any `PuiseuxAmbient` `A`. -/
def enlargeRESAmbient (A : PuiseuxAmbient) :
    ReducedRESRing (realLaurentPaperGround A) →+* ReducedRESRing (puiseuxPaperGround A) :=
  resGroundTransferReduced (fun _ _ h => realDefinableOverBase_BGamma_to_complex A h)

/-- The complex ambient comparison `ReducedRESRing (puiseuxPaperGround A) ≃+* K^{μ̂} Var_ℂ`
specialized to `puiseuxPaperGround A`. -/
def complexThetaAmbient (A : PuiseuxAmbient) :
    ReducedRESRing (puiseuxPaperGround A) ≃+* EquivariantVariety.ModifiedRing :=
  ambientPuiseuxComparisonEquiv A.hc A.e (puiseuxPaperGround A).B_Γ
    (ambientLaurent_carrier A.e A.hc) (puiseuxPaperGround A).gamma_names

/-- Parameter enlargement on reduced RES rings from `closedRealLaurentKummerGround` (`ℝ((t))`) to
`closedPuiseuxPaperGround` (`ℂ((t))`). -/
def enlargeRES :
    ReducedRESRing closedRealLaurentKummerGround.toPaperGround →+*
      ReducedRESRing closedPuiseuxPaperGround :=
  enlargeRESAmbient DiamondIntegral.Section8.Closed.ambient

/-- The complex ambient comparison `ReducedRESRing closedPuiseuxPaperGround ≃+* K^{μ̂} Var_ℂ` in the
fixed saturated Puiseux ambient. -/
def complexTheta :
    ReducedRESRing closedPuiseuxPaperGround ≃+* EquivariantVariety.ModifiedRing :=
  complexThetaAmbient DiamondIntegral.Section8.Closed.ambient

/-- **Compatibility with the complex ambient comparison (general `PuiseuxAmbient`)**:
forgetting the real structure on `K^{δ̂} Var_ℝ` after `ThetaAmbient A` agrees with enlarging
parameters from `ℝ((t))` to `ℂ((t))` and applying `complexThetaAmbient A`. -/
theorem ThetaAmbient_forgetReal (A : PuiseuxAmbient) :
    forgetReal.comp (ThetaAmbient A).toRingHom =
      (complexThetaAmbient A).toRingHom.comp (enlargeRESAmbient A) := by
  apply reducedRESRing_hom_ext (realLaurentPaperGround A).B_Γ
  intro k C
  change forgetReal (ThetaAmbient A (nativeRESChartClass C)) =
    complexThetaAmbient A (enlargeRESAmbient A (nativeRESChartClass C))
  obtain ⟨D_real, hD_real, hmem_real, hEq_real⟩ :=
    Theta.Realization.ambientRealBaseTheta_chart A.hc A.e (realLaurentPaperGround A).B_Γ
      (realAmbient_carrier A) (realAmbient_names A) C
  rw [ThetaAmbient, hEq_real]
  have hfg := RingHom.congr_fun thetaConcrete_forgetReal
    (RESDimensionFreeReduction.quotient realOriginalGround
      (resSetClass canonicalInterpret_isCanonical D_real hD_real))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hfg
  rw [hfg, Theta.Realization.enlargeConcreteReducedRES_mk,
    Theta.Realization.enlargeRawRES_resSetClass]
  change _ = ambientPuiseuxComparison A.hc A.e (puiseuxPaperGround A).B_Γ
      (ambientLaurent_carrier A.e A.hc) (puiseuxPaperGround A).gamma_names
      (resGroundTransferReduced _ (RESDimensionFreeReduction.fromOrdinary _
        (RESOrdinaryRing.objectClass C)))
  rw [resGroundTransferReduced_objectClass]
  let C_c := resGroundTransferObject (fun _ _ h => realDefinableOverBase_BGamma_to_complex A h) C
  obtain ⟨D_c, hD_c, hmem_c, hEq_c⟩ :=
    DiamondIntegral.Section8.Truncation.ambient_chart_class A.hc A.e (puiseuxPaperGround A).B_Γ
      (ambientLaurent_carrier A.e A.hc) (puiseuxPaperGround A).gamma_names C_c
  change _ = ambientPuiseuxComparison A.hc A.e (puiseuxPaperGround A).B_Γ
      (ambientLaurent_carrier A.e A.hc) (puiseuxPaperGround A).gamma_names (nativeRESChartClass C_c)
  rw [hEq_c]
  congr 2
  have hD_real' : (Set.range (fun u : enlargeDefSet D_real => fun i => Values.vrv (u.val i))).Finite :=
    hD_real
  exact resSetClass_congr canonicalInterpret_isCanonical (enlargeDefSet D_real) D_c hD_real' hD_c
    (Set.ext fun x => (hmem_real x).trans (hmem_c x).symm)

/-- **Compatibility with the complex comparison (`Theta_forgetReal`)**:
forgetting the real structure on `K^{δ̂} Var_ℝ` after `Theta` agrees with enlarging parameters from
`ℝ((t))` to `ℂ((t))` (`enlargeRES`) and applying the complex ambient comparison `complexTheta`. -/
theorem Theta_forgetReal :
    forgetReal.comp Theta.toRingHom =
      complexTheta.toRingHom.comp enlargeRES :=
  ThetaAmbient_forgetReal DiamondIntegral.Section8.Closed.ambient

/-- Parameter enlargement from `realLaurentPaperGround A` to the ambient complex base `A.G.base`. -/
def enlargeRESToAmbientBase (A : PuiseuxAmbient) :
    ReducedRESRing (realLaurentPaperGround A) →+* RESDimensionFreeReduction.Ring A.G.base :=
  resGroundTransferReduced (Theta.Realization.realDefinableOverBase_to_ambientBase A)

/-- Compatibility of `ThetaAmbient A` with `ambientPuiseuxComparison A.hc A.e A.G.base A.hB A.hγ`
directly on the ambient base `A.G.base`. -/
theorem ThetaAmbient_forgetReal_ambientBase (A : PuiseuxAmbient) :
    forgetReal.comp (ThetaAmbient A).toRingHom =
      (ambientPuiseuxComparison A.hc A.e A.G.base A.hB A.hγ).comp (enlargeRESToAmbientBase A) := by
  apply reducedRESRing_hom_ext (realLaurentPaperGround A).B_Γ
  intro k C
  change forgetReal (ThetaAmbient A (nativeRESChartClass C)) =
    ambientPuiseuxComparison A.hc A.e A.G.base A.hB A.hγ
      (enlargeRESToAmbientBase A (nativeRESChartClass C))
  obtain ⟨D_real, hD_real, hmem_real, hEq_real⟩ :=
    Theta.Realization.ambientRealBaseTheta_chart A.hc A.e (realLaurentPaperGround A).B_Γ
      (realAmbient_carrier A) (realAmbient_names A) C
  rw [ThetaAmbient, hEq_real]
  have hfg := RingHom.congr_fun thetaConcrete_forgetReal
    (RESDimensionFreeReduction.quotient realOriginalGround
      (resSetClass canonicalInterpret_isCanonical D_real hD_real))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hfg
  rw [hfg, Theta.Realization.enlargeConcreteReducedRES_mk,
    Theta.Realization.enlargeRawRES_resSetClass]
  change _ = ambientPuiseuxComparison A.hc A.e A.G.base A.hB A.hγ
      (resGroundTransferReduced _ (RESDimensionFreeReduction.fromOrdinary _
        (RESOrdinaryRing.objectClass C)))
  rw [resGroundTransferReduced_objectClass]
  let C_c := resGroundTransferObject (Theta.Realization.realDefinableOverBase_to_ambientBase A) C
  obtain ⟨D_c, hD_c, hmem_c, hEq_c⟩ :=
    DiamondIntegral.Section8.Truncation.ambient_chart_class A.hc A.e A.G.base A.hB A.hγ C_c
  change _ = ambientPuiseuxComparison A.hc A.e A.G.base A.hB A.hγ (nativeRESChartClass C_c)
  rw [hEq_c]
  congr 2
  have hD_real' : (Set.range (fun u : enlargeDefSet D_real => fun i => Values.vrv (u.val i))).Finite :=
    hD_real
  exact resSetClass_congr canonicalInterpret_isCanonical (enlargeDefSet D_real) D_c hD_real' hD_c
    (Set.ext fun x => (hmem_real x).trans (hmem_c x).symm)

/-! ### Part 5: Generator formula `Theta_frame`, finite decomposition, and root/level independence -/

/-- Convenience wrapper for the class of a native RES object `U` in `ReducedRESRing P` (`!K RES`),
applying `Retraction.resToReducedRES P` to the groupified native class of `U`. -/
def reducedRESClass {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (P : PaperGround M) {k : ℕ}
    (U : GammaGroundRESObject P.hc P.B_Γ k) : ReducedRESRing P :=
  Retraction.resToReducedRES P (Section3RESClassCuts.ordinaryClass U)

theorem reducedRESClass_eq_chart {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) {k : ℕ} (U : GammaGroundRESObject P.hc P.B_Γ k) :
    reducedRESClass P U = nativeRESChartClass (Section3RVChartBridge.chartRES U) := by
  change RESDimensionFreeReduction.fromOrdinary P.B_Γ
      ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3RESClassCuts.ordinaryClass U)) = _
  exact congrArg (RESDimensionFreeReduction.fromOrdinary P.B_Γ)
    (Section3RESRingEquivalences.ordinary_symm_class P.hc P.B_Γ U)

theorem reducedRESClass_bijection {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) {k l : ℕ}
    (U : GammaGroundRESObject P.hc P.B_Γ k) (V : GammaGroundRESObject P.hc P.B_Γ l)
    (f : GammaGroundBijection U.obj.domain V.obj.domain) :
    reducedRESClass P U = reducedRESClass P V := by
  rw [reducedRESClass_eq_chart, reducedRESClass_eq_chart]
  change RESDimensionFreeReduction.quotient P.B_Γ (nativeUngradedClass P.hc U) =
    RESDimensionFreeReduction.quotient P.B_Γ (nativeUngradedClass P.hc V)
  exact congrArg (RESDimensionFreeReduction.quotient P.B_Γ)
    (nativeUngradedClass_bijection P.hc U V f)

theorem reducedRESClass_empty {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) {k : ℕ} (U : GammaGroundRESObject P.hc P.B_Γ k)
    (h : U.obj.domain.carrier = ∅) :
    reducedRESClass P U = 0 := by
  have he := reducedRESClass_bijection P U (GammaGroundRESObject.empty P.hc P.B_Γ k)
    (GammaGroundBijection.ofEmpty h rfl)
  rw [he, reducedRESClass_eq_chart]
  change RESDimensionFreeReduction.quotient P.B_Γ
      (nativeUngradedClass P.hc (GammaGroundRESObject.empty P.hc P.B_Γ k)) = 0
  rw [nativeUngradedClass_empty, map_zero]

theorem reducedRESClass_unit {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) :
    reducedRESClass P (GammaGroundRESObject.unit P.hc P.B_Γ) = 1 := by
  rw [reducedRESClass_eq_chart]
  change RESDimensionFreeReduction.quotient P.B_Γ
      (nativeUngradedClass P.hc (GammaGroundRESObject.unit P.hc P.B_Γ)) = 1
  rw [nativeUngradedClass_unit, map_one]

theorem reducedRESClass_product {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) {k l : ℕ}
    (U : GammaGroundRESObject P.hc P.B_Γ k) (V : GammaGroundRESObject P.hc P.B_Γ l) :
    reducedRESClass P (U.product V) = reducedRESClass P U * reducedRESClass P V := by
  rw [reducedRESClass_eq_chart, reducedRESClass_eq_chart, reducedRESClass_eq_chart]
  change RESDimensionFreeReduction.quotient P.B_Γ (nativeUngradedClass P.hc (U.product V)) =
    RESDimensionFreeReduction.quotient P.B_Γ (nativeUngradedClass P.hc U) *
      RESDimensionFreeReduction.quotient P.B_Γ (nativeUngradedClass P.hc V)
  rw [nativeUngradedClass_product, map_mul]

theorem reducedRESClass_cut {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) {k : ℕ} (U : GammaGroundRESObject P.hc P.B_Γ k)
    (X : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := M) U.obj.arity))
    (hX : X.carrier ⊆ U.obj.domain.carrier) :
    reducedRESClass P U =
      reducedRESClass P (U.restrict X hX) +
        reducedRESClass P (U.restrict (U.obj.domain.sdiff X) (fun _ h => h.1)) := by
  rw [reducedRESClass_eq_chart, reducedRESClass_eq_chart, reducedRESClass_eq_chart]
  change RESDimensionFreeReduction.quotient P.B_Γ (nativeUngradedClass P.hc U) =
    RESDimensionFreeReduction.quotient P.B_Γ (nativeUngradedClass P.hc (U.restrict X hX)) +
      RESDimensionFreeReduction.quotient P.B_Γ
        (nativeUngradedClass P.hc (U.restrict (U.obj.domain.sdiff X) (fun _ h => h.1)))
  rw [← map_add, nativeUngradedClass_cut]

/-- Evaluating `ThetaAmbient A` on `reducedRESClass (realLaurentPaperGround A) U` computes
`thetaConcrete` on the concrete `RV`-trace of `U`. -/
theorem ThetaAmbient_reducedRESClass (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k) :
    ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U) =
      thetaConcrete (RESDimensionFreeReduction.quotient realOriginalGround
        (resSetClass canonicalInterpret_isCanonical
          (Theta.Realization.realConcreteTrace A U.obj.domain)
          (Theta.Realization.realConcreteTrace_finite A U))) := by
  rw [reducedRESClass_eq_chart]
  obtain ⟨D, hD, hmem, hEq⟩ :=
    Theta.Realization.ambientRealBaseTheta_chart A.hc A.e (realLaurentPaperGround A).B_Γ
      (realAmbient_carrier A) (realAmbient_names A) (Section3RVChartBridge.chartRES U)
  rw [ThetaAmbient, hEq]
  congr 2
  apply resSetClass_congr canonicalInterpret_isCanonical
  ext x
  rw [hmem x, Theta.Realization.realConcreteTrace_mem]
  change (fun i => A.e (x i).val) ∈ Section3RVCodeBridge.rawDomain U.obj.domain ↔ _
  constructor
  · rintro ⟨u, hu, he⟩
    have h : u = elementaryRVMap A.e ∘ x := rvValues_injective he
    exact h ▸ hu
  · intro hx
    exact ⟨elementaryRVMap A.e ∘ x, hx, rfl⟩

/-- The dihedral constructible object obtained by framing the concrete trace of an ambient RES
object `U` at level `N` with integer weights `a`. -/
def ambientFramedObject (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ) : DihedralConstructible.Object :=
  framedRealObject (fun j => (a j : ℚ) / (N : ℕ))
    (Theta.Realization.realConcreteTrace A U.obj.domain)

/-- General-ambient generator formula for `ThetaAmbient A`: if `U ⊆ ∏_j L_{a_j/N}`, then
`ThetaAmbient A ([U])` equals `qDelta (DihedralConstructible.geometricValue (ambientFramedObject A U N a))`. -/
theorem ThetaAmbient_frame (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hs : U.obj.domain.carrier ⊆ valueLineProductSet (realLaurentKummerGround A) N a) :
    ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U) =
      qDelta (DihedralConstructible.geometricValue (ambientFramedObject A U N a)) := by
  rw [ThetaAmbient_reducedRESClass A U, thetaConcrete_mk, rawRealVarietyComparison_apply,
    frameHom_of_support (fun j => (a j : ℚ) / (N : ℕ)) _ _
      (Theta.Realization.realConcreteTrace_rationalFrameSupport A U.obj.domain N a hs),
    toVarietyRing_cls]
  rfl

/-! #### Paper-form Kummer-coordinate objects and generator formula over `closedRealLaurentKummerGround` -/

/-- For every `ℝ((t))`-definable `RV`-set `D` in the fixed Puiseux ambient, its Kummer-coordinate
image `kummerCoordComplexImage N a D.carrier` (`g_{r_N}(D(puC)) ⊆ ℂ^n`) is constructible
(`ℂ`-definable in `Language.ring`). -/
theorem kummerCoordComplexImage_definable {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (Set.univ : Set ℂ).Definable Language.ring (kummerCoordComplexImage N a D.carrier) := by
  rw [← Theta.Realization.framedRealObject_realConcreteTrace_domain N a D]
  exact (framedRealObject (fun j => (a j : ℚ) / (N : ℕ))
    (Theta.Realization.realConcreteTrace DiamondIntegral.Section8.Closed.ambient D)).rot.definable

/-- For every `ℝ((t))`-definable `RV`-set `D`, `kummerCoordComplexImage N a D.carrier` is invariant
under the diagonal `μ̂`-action of rational weights `j ↦ a_j / N` (i.e. `x_j ↦ σ_N^{a_j} x_j`). -/
theorem kummerCoordComplexImage_rationalInvariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    RationalInvariant (fun j => (a j : ℚ) / (N : ℕ)) (kummerCoordComplexImage N a D.carrier) := by
  rw [← Theta.Realization.framedRealObject_realConcreteTrace_domain N a D]
  exact (framedRealObject (fun j => (a j : ℚ) / (N : ℕ))
    (Theta.Realization.realConcreteTrace DiamondIntegral.Section8.Closed.ambient D)).rot.invariant

/-- For every `ℝ((t))`-definable `RV`-set `D`, `kummerCoordComplexImage N a D.carrier` is invariant
under coordinatewise complex conjugation. -/
theorem kummerCoordComplexImage_conjInvariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    ConjInvariant (kummerCoordComplexImage N a D.carrier) :=
  kummerCoordComplexImage_conj_invariant N a D

/-- The prime-spectrum extension of `g_{r_N}(D(puC)) ⊆ ℂ^n` is `δ̂`-invariant inside
`DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ))`. -/
theorem kummerCoordComplexImage_dihedral_invariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ))).Invariant
      (complexSpectrumExtension (kummerCoordComplexImage N a D.carrier)
        (kummerCoordComplexImage_definable N a D)) :=
  Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
    (fun j => (a j : ℚ) / (N : ℕ)) (kummerCoordComplexImage N a D.carrier)
    (kummerCoordComplexImage_definable N a D)
    (kummerCoordComplexImage_rationalInvariant N a D)
    (kummerCoordComplexImage_conjInvariant N a D)

/-- The dihedral constructible object `g_{r_N}(D(puC)) ⊆ ℂ^n` equipped with the diagonal `δ̂`-action
of weights `a_j / N` and coordinatewise complex conjugation. -/
def kummerCoordDihedralObject {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    DihedralConstructible.Object :=
  DihedralConstructible.ofSet (fun j => (a j : ℚ) / (N : ℕ))
    (kummerCoordComplexImage N a D.carrier)
    (kummerCoordComplexImage_definable N a D)
    (kummerCoordComplexImage_rationalInvariant N a D)
    (kummerCoordComplexImage_conjInvariant N a D)

theorem kummerCoordDihedralObject_eq_ambientFramed {k : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ) :
    kummerCoordDihedralObject N a U.obj.domain =
      ambientFramedObject DiamondIntegral.Section8.Closed.ambient U N a := by
  apply RawRealRESComparison.dihedralObject_ext
  have hdom : (kummerCoordDihedralObject N a U.obj.domain).rot.domain =
      (ambientFramedObject DiamondIntegral.Section8.Closed.ambient U N a).rot.domain :=
    (Theta.Realization.framedRealObject_realConcreteTrace_domain N a U.obj.domain).symm
  change DiagonalConstructible.Object.mk U.obj.arity _ _ _ _ =
    DiagonalConstructible.Object.mk U.obj.arity _ _ _ _
  congr 1

/-- **Section 3.3 (Kummer-coordinate generator formula for `Θ`)**:
for an RES object `U` over `S = ℝ((t))` contained in the product of residue lines
`∏_j L_{a_j/N}`, `Θ([U])` in `K^{δ̂} Var_ℝ` equals the class (formed via
`DihedralVariety.constructibleClass` inside `DihedralVariety.diagonalObject (a / N)`, on which
`σ ∈ μ̂` acts by `x_j ↦ σ_N^{a_j} x_j` and `c` acts by coordinatewise complex conjugation) of the
`δ̂`-invariant constructible set `g_r(U(puC)) ⊆ ℂ^n` for the positive real root `r = rv(t^{1/N})`. -/
theorem Theta_frame {k : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hs : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a) :
    Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U) =
      qDelta (DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension (kummerCoordComplexImage N a U.obj.domain.carrier)
          (kummerCoordComplexImage_definable N a U.obj.domain))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImage_dihedral_invariant N a U.obj.domain)) := by
  change ThetaAmbient DiamondIntegral.Section8.Closed.ambient
      (reducedRESClass (realLaurentPaperGround DiamondIntegral.Section8.Closed.ambient) U) = _
  rw [ThetaAmbient_frame DiamondIntegral.Section8.Closed.ambient U N a hs,
    ← kummerCoordDihedralObject_eq_ambientFramed U N a]
  rfl

/-- Equivalent form of `Theta_frame` written via `DihedralConstructible.geometricValue`. -/
theorem Theta_frame_geometricValue {k : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hs : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a) :
    Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U) =
      qDelta (DihedralConstructible.geometricValue
        (kummerCoordDihedralObject N a U.obj.domain)) :=
  Theta_frame U N a hs

/-- **General RES object decomposition formula for `Θ` (Section 3.3)**:
every RES object `U` over `S = ℝ((t))` decomposes into finitely many pairwise-disjoint definable
pieces `pieces i ⊆ ∏_j L_{a_{i,j}/N}` at a common level `N`, and `Θ([U])` is the sum of the
`δ̂`-equivariant constructible classes of `g_{r_N}((pieces i)(puC)) ⊆ ℂ^n`. -/
theorem Theta_eq_sum_kummerCoord {k : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k) :
    ∃ (I : Type) (_ : Fintype I) (N : ℕ+) (a : I → Fin U.obj.arity → ℤ)
      (pieces : I → GammaGroundDefSet closedRealLaurentKummerGround.hc
        closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) U.obj.arity)),
      (∀ i, (pieces i).carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N (a i)) ∧
      Pairwise (fun i j => Disjoint (pieces i).carrier (pieces j).carrier) ∧
      U.obj.domain.carrier = ⋃ i, (pieces i).carrier ∧
      Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U) =
        ∑ i : I,
          qDelta (DihedralVariety.constructibleClass
            (DihedralVariety.diagonalObject (fun j => (a i j : ℚ) / (N : ℕ)))
            (complexSpectrumExtension (kummerCoordComplexImage N (a i) (pieces i).carrier)
              (kummerCoordComplexImage_definable N (a i) (pieces i)))
            (complexSpectrumExtension_constructible _ _)
            (kummerCoordComplexImage_dihedral_invariant N (a i) (pieces i))) := by
  obtain ⟨I, hfinI, N, a, pieces, hsub, hdisj, hcov⟩ :=
    res_finite_disjoint_union_valueLineProducts_commonLevel closedRealLaurentKummerGround U
  let _ := hfinI
  have hdom (i : I) : (pieces i).carrier ⊆ U.obj.domain.carrier := fun x hx => by
    rw [hcov]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  have hcls : gammaGroundRESClass U =
      ∑ i : I, gammaGroundRESClass (U.restrict (pieces i) (hdom i)) :=
    Kummer.gammaGroundRESClass_finite_partition U pieces (fun i j hij => hdisj hij)
      (fun x => by rw [hcov, Set.mem_iUnion])
  have hred : reducedRESClass closedRealLaurentKummerGround.toPaperGround U =
      ∑ i : I, reducedRESClass closedRealLaurentKummerGround.toPaperGround
        (U.restrict (pieces i) (hdom i)) := by
    unfold reducedRESClass Section3RESClassCuts.ordinaryClass gammaGroundRESDirectSumClass
    rw [hcls, map_sum, map_sum, map_sum]
  refine ⟨I, hfinI, N, a, pieces, hsub, hdisj, hcov, ?_⟩
  rw [hred, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Theta_frame (U.restrict (pieces i) (hdom i)) N (a i) (hsub i)

/-! #### Independence of the real `N`-th root `±t^{1/N}` and of the level `N` -/

/-- The `ℂ^n`-valued Kummer-coordinate image `g_r(U(puC)) ⊆ ℂ^n` with respect to an arbitrary root
`r ∈ T_N` (`KummerRootTorsor closedRealLaurentKummerGround N`). -/
def kummerCoordComplexImageAt {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor closedRealLaurentKummerGround N)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    Set (Fin n → ℂ) :=
  {x | (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈
    kummerCoordImage closedRealLaurentKummerGround N a r U}

theorem kummerCoordComplexImageAt_pos {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordComplexImageAt N a (realPosKummerRoot N) U = kummerCoordComplexImage N a U := rfl

/-- The Kummer root `rv(τ) ∈ T_N` associated to any real `N`-th root `τ ∈ puR` of `t`. -/
def realKummerRootOf (N : ℕ+) (τ : RealPuiseux)
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val) :
    KummerRootTorsor closedRealLaurentKummerGround N :=
  ⟨CanonicalRV.encodedRv (ambientRealPuiseuxHom DiamondIntegral.Section8.Closed.ambient τ), by
    change RVOperations.rvHom (ambientRealPuiseuxHom DiamondIntegral.Section8.Closed.ambient τ) ^
        (N : ℕ) =
      RVOperations.rvHom closedRealLaurentKummerGround.uniformizer.val
    rw [← map_pow, ← map_pow, hτ]
    change RVOperations.rvHom (ambientRealPuiseuxHom DiamondIntegral.Section8.Closed.ambient
        (realLaurentToRealPuiseux (single 1 1))) = _
    rw [← RingHom.comp_apply, ← ambientRealLaurentHom_eq_comp_realPuiseux]
    rfl⟩

namespace Theta.Realization

theorem realKummerRootOf_eq_pos_or_neg (N : ℕ+) (τ : RealPuiseux)
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val) :
    realKummerRootOf N τ hτ = realPosKummerRoot N ∨
      ∃ hN : Even (N : ℕ), realKummerRootOf N τ hτ = realNegKummerRoot N hN := by
  rcases Nat.even_or_odd (N : ℕ) with hEven | hOdd
  · rcases (remark_3_6_realPuiseux_roots_of_even hEven τ).mp hτ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨hEven, rfl⟩
  · have huniq := (remark_3_6_realPuiseux_unique_root_of_odd hOdd).unique hτ (puiseuxRoot_pow N)
    subst huniq
    exact Or.inl rfl

theorem kummerCoordComplexImageAt_neg_eq_signFlip {n : ℕ} (N : ℕ+) (hN : Even (N : ℕ))
    (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordComplexImageAt N a (realNegKummerRoot N hN) U =
      {y : Fin n → ℂ | RawRealRESComparison.signFlipTuple a y ∈ kummerCoordComplexImage N a U} := by
  ext y
  change (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ y) ∈
      kummerCoordImage closedRealLaurentKummerGround N a (realNegKummerRoot N hN) U ↔
    (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘
        RawRealRESComparison.signFlipTuple a y) ∈
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U
  rw [(kummerCoord_realNegKummerRoot N hN a).2 U]
  have hmap : ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘
        RawRealRESComparison.signFlipTuple a y =
      fun j => (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j) *
        ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (y j) := by
    funext j
    simp [RawRealRESComparison.signFlipTuple, map_mul, map_zpow₀]
  rw [hmap]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hz_eq : z = fun j =>
        (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j) *
          ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (y j) := by
      funext j
      have hj := congrFun hzy j
      dsimp only at hj
      have hsq : (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j) *
          ((-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j) * z j) = z j := by
        rw [← mul_assoc, ← mul_zpow]
        simp
      rw [← hsq, hj]
      rfl
    exact hz_eq ▸ hz
  · intro hy
    refine ⟨_, hy, ?_⟩
    funext j
    dsimp only
    rw [← mul_assoc, ← mul_zpow]
    simp

theorem negRootFramedRealObject_realConcreteTrace_domain {n : ℕ} (N : ℕ+) (hN : Even (N : ℕ))
    (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (negRootFramedRealObject N a
        (realConcreteTrace DiamondIntegral.Section8.Closed.ambient D)).rot.domain =
      kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier := by
  rw [kummerCoordComplexImageAt_neg_eq_signFlip N hN a D.carrier,
    ← framedRealObject_realConcreteTrace_domain N a D]
  rfl

end Theta.Realization

/-- For `N` even and any `ℝ((t))`-definable `RV`-set `D`, the negative-root Kummer image
`g_{rv(-t^{1/N})}(D(puC)) ⊆ ℂ^n` is constructible (`ℂ`-definable in `Language.ring`). -/
theorem kummerCoordComplexImageAt_neg_definable {n : ℕ} (N : ℕ+) (hN : Even (N : ℕ))
    (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (Set.univ : Set ℂ).Definable Language.ring
      (kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier) := by
  rw [← Theta.Realization.negRootFramedRealObject_realConcreteTrace_domain N hN a D]
  exact (negRootFramedRealObject N a
    (Theta.Realization.realConcreteTrace DiamondIntegral.Section8.Closed.ambient D)).rot.definable

/-- For `N` even, the prime-spectrum extension of `g_{rv(-t^{1/N})}(D(puC)) ⊆ ℂ^n` is
`δ̂`-invariant inside `DihedralVariety.diagonalObject (a / N)`. -/
theorem kummerCoordComplexImageAt_neg_dihedral_invariant {n : ℕ} (N : ℕ+) (hN : Even (N : ℕ))
    (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ))).Invariant
      (complexSpectrumExtension (kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier)
        (kummerCoordComplexImageAt_neg_definable N hN a D)) := by
  have hrot : RationalInvariant (fun j => (a j : ℚ) / (N : ℕ))
      (kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier) := by
    rw [← Theta.Realization.negRootFramedRealObject_realConcreteTrace_domain N hN a D]
    exact (negRootFramedRealObject N a
      (Theta.Realization.realConcreteTrace DiamondIntegral.Section8.Closed.ambient D)).rot.invariant
  have hconj : ConjInvariant
      (kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier) := by
    rw [← Theta.Realization.negRootFramedRealObject_realConcreteTrace_domain N hN a D]
    exact (negRootFramedRealObject N a
      (Theta.Realization.realConcreteTrace DiamondIntegral.Section8.Closed.ambient D)).real
  exact Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant _ _ _ hrot hconj

/-- **Section 3.3 (independence of the negative real root `-t^{1/N}` for even `N`, raw and reduced
geometric forms)**:
when `N` is even, replacing `r = rv(t^{1/N})` by `rv(-t^{1/N})` changes Kummer coordinates by the
sign-flip automorphism `x_j ↦ (-1)^{a_j} x_j`, which commutes with the `δ̂`-action, so the
constructible class in `DihedralVariety.Raw` (and hence in `DihedralVariety.K`) is unchanged. -/
theorem kummerCoordClass_negRoot {n : ℕ} (N : ℕ+) (hN : Even (N : ℕ)) (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension
          (kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier)
          (kummerCoordComplexImageAt_neg_definable N hN a D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImageAt_neg_dihedral_invariant N hN a D) =
      DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension (kummerCoordComplexImage N a D.carrier)
          (kummerCoordComplexImage_definable N a D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImage_dihedral_invariant N a D) := by
  let D₀ := Theta.Realization.realConcreteTrace DiamondIntegral.Section8.Closed.ambient D
  have hpos : DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension (kummerCoordComplexImage N a D.carrier)
          (kummerCoordComplexImage_definable N a D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImage_dihedral_invariant N a D) =
      DihedralConstructible.geometricValue
        (framedRealObject (fun j => (a j : ℚ) / (N : ℕ)) D₀) := by
    apply DihedralVariety.constructibleClass_set_congr
    have heq := (Theta.Realization.framedRealObject_realConcreteTrace_domain N a D).symm
    exact Theta.Realization.complexSpectrumExtension_congr _ _ _ _ heq
  have hneg : DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension
          (kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier)
          (kummerCoordComplexImageAt_neg_definable N hN a D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImageAt_neg_dihedral_invariant N hN a D) =
      DihedralConstructible.geometricValue (negRootFramedRealObject N a D₀) := by
    apply DihedralVariety.constructibleClass_set_congr
    have heq := (Theta.Realization.negRootFramedRealObject_realConcreteTrace_domain N hN a D).symm
    exact Theta.Realization.complexSpectrumExtension_congr _ _ _ _ heq
  rw [hneg, hpos]
  exact (DihedralConstructible.geometricValue_iso (signFlipDihedralIso N a D₀)).symm

/-- For any real `N`-th root `τ ∈ puR` of `t`, `g_{rv(τ)}(D(puC)) ⊆ ℂ^n` is constructible. -/
theorem kummerCoordComplexImageAt_realRoot_definable {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (τ : RealPuiseux) (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (Set.univ : Set ℂ).Definable Language.ring
      (kummerCoordComplexImageAt N a (realKummerRootOf N τ hτ) D.carrier) := by
  rcases Theta.Realization.realKummerRootOf_eq_pos_or_neg N τ hτ with hpos | ⟨hN, hneg⟩
  · rw [hpos]
    exact kummerCoordComplexImage_definable N a D
  · rw [hneg]
    exact kummerCoordComplexImageAt_neg_definable N hN a D

/-- For any real `N`-th root `τ ∈ puR` of `t`, the spectrum extension of `g_{rv(τ)}(D(puC)) ⊆ ℂ^n`
is `δ̂`-invariant inside `DihedralVariety.diagonalObject (a / N)`. -/
theorem kummerCoordComplexImageAt_realRoot_dihedral_invariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (τ : RealPuiseux) (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ))).Invariant
      (complexSpectrumExtension
        (kummerCoordComplexImageAt N a (realKummerRootOf N τ hτ) D.carrier)
        (kummerCoordComplexImageAt_realRoot_definable N a τ hτ D)) := by
  rcases Theta.Realization.realKummerRootOf_eq_pos_or_neg N τ hτ with hpos | ⟨hN, hneg⟩
  · have heq : complexSpectrumExtension
        (kummerCoordComplexImageAt N a (realKummerRootOf N τ hτ) D.carrier)
        (kummerCoordComplexImageAt_realRoot_definable N a τ hτ D) =
      complexSpectrumExtension (kummerCoordComplexImage N a D.carrier)
        (kummerCoordComplexImage_definable N a D) :=
      Theta.Realization.complexSpectrumExtension_congr _ _ _ _ (by rw [hpos]; rfl)
    rw [heq]
    exact kummerCoordComplexImage_dihedral_invariant N a D
  · have heq : complexSpectrumExtension
        (kummerCoordComplexImageAt N a (realKummerRootOf N τ hτ) D.carrier)
        (kummerCoordComplexImageAt_realRoot_definable N a τ hτ D) =
      complexSpectrumExtension
        (kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier)
        (kummerCoordComplexImageAt_neg_definable N hN a D) :=
      Theta.Realization.complexSpectrumExtension_congr _ _ _ _ (by rw [hneg])
    rw [heq]
    exact kummerCoordComplexImageAt_neg_dihedral_invariant N hN a D

/-- **Section 3.3 (independence of the chosen real `N`-th root of `t` in `puR`)**:
for any real `N`-th root `τ ∈ puR` of `t` (either `t^{1/N}`, or `-t^{1/N}` when `N` is even), the
constructible class of `g_{rv(τ)}(D(puC)) ⊆ ℂ^n` inside `DihedralVariety.diagonalObject (a / N)`
equals that for the positive root `r = rv(t^{1/N})`, already in `DihedralVariety.Raw` (`K^{♭, δ̂} Var_ℝ`). -/
theorem kummerCoordClass_indep_realRoot {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (τ : RealPuiseux) (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension
          (kummerCoordComplexImageAt N a (realKummerRootOf N τ hτ) D.carrier)
          (kummerCoordComplexImageAt_realRoot_definable N a τ hτ D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImageAt_realRoot_dihedral_invariant N a τ hτ D) =
      DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension (kummerCoordComplexImage N a D.carrier)
          (kummerCoordComplexImage_definable N a D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImage_dihedral_invariant N a D) := by
  rcases Theta.Realization.realKummerRootOf_eq_pos_or_neg N τ hτ with hpos | ⟨hN, hneg⟩
  · apply DihedralVariety.constructibleClass_set_congr
    exact Theta.Realization.complexSpectrumExtension_congr _ _ _ _ (by rw [hpos]; rfl)
  · trans DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension
          (kummerCoordComplexImageAt N a (realNegKummerRoot N hN) D.carrier)
          (kummerCoordComplexImageAt_neg_definable N hN a D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImageAt_neg_dihedral_invariant N hN a D)
    · apply DihedralVariety.constructibleClass_set_congr
      exact Theta.Realization.complexSpectrumExtension_congr _ _ _ _ (by rw [hneg])
    · exact kummerCoordClass_negRoot N hN a D

/-- **Section 3.3 (generator formula for `Θ` with any real `N`-th root `τ ∈ puR` of `t`)**:
for any `U ⊆ ∏_j L_{a_j/N}` and any real `N`-th root `τ ∈ puR` of `t`, `Θ([U])` equals the class
in `K^{δ̂} Var_ℝ` of `g_{rv(τ)}(U(puC)) ⊆ ℂ^n` inside `diagonalObject (a / N)`. -/
theorem Theta_frame_realRoot {k : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hs : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (τ : RealPuiseux) (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val) :
    Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U) =
      qDelta (DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension
          (kummerCoordComplexImageAt N a (realKummerRootOf N τ hτ) U.obj.domain.carrier)
          (kummerCoordComplexImageAt_realRoot_definable N a τ hτ U.obj.domain))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImageAt_realRoot_dihedral_invariant N a τ hτ U.obj.domain)) := by
  rw [kummerCoordClass_indep_realRoot N a τ hτ U.obj.domain]
  exact Theta_frame U N a hs

/-- **Section 3.3 (independence of the level `N`)**:
replacing `(N, a)` by a larger level `M` with `N ∣ M` and rescaled weights
`b_j = a_j · (M / N)` leaves both the Kummer-coordinate image `g_{r_N}(D(puC)) ⊆ ℂ^n` and the
diagonal `δ̂`-action unchanged, so the constructible class in `DihedralVariety.Raw` (and hence in
`DihedralVariety.K`) is unchanged. -/
theorem kummerCoordClass_change_level {n : ℕ} (N M : ℕ+) (hdiv : (N : ℕ) ∣ (M : ℕ))
    (a : Fin n → ℤ)
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    let b : Fin n → ℤ := fun j => a j * Int.ofNat ((M : ℕ) / (N : ℕ))
    DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (b j : ℚ) / (M : ℕ)))
        (complexSpectrumExtension (kummerCoordComplexImage M b D.carrier)
          (kummerCoordComplexImage_definable M b D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImage_dihedral_invariant M b D) =
      DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension (kummerCoordComplexImage N a D.carrier)
          (kummerCoordComplexImage_definable N a D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImage_dihedral_invariant N a D) := by
  intro b
  have hrat : (fun j : Fin n => (b j : ℚ) / (M : ℕ)) = fun j => (a j : ℚ) / (N : ℕ) := by
    funext j
    have hmul : (((M : ℕ) / (N : ℕ) : ℕ) : ℚ) * ((N : ℕ) : ℚ) = (M : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    have hM0 : ((M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.ne_zero
    have hN0 : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    change ((a j * Int.ofNat ((M : ℕ) / (N : ℕ)) : ℤ) : ℚ) / (M : ℕ) = (a j : ℚ) / (N : ℕ)
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
    rw [div_eq_div_iff hM0 hN0, mul_assoc, hmul]
  have hobj : kummerCoordDihedralObject M b D = kummerCoordDihedralObject N a D := by
    apply RawRealRESComparison.dihedralObject_ext
    have hdom := kummerCoordComplexImage_change_level N M hdiv a D.carrier
    change DiagonalConstructible.Object.mk n _ _ _ _ = DiagonalConstructible.Object.mk n _ _ _ _
    congr 1
  exact congrArg DihedralConstructible.geometricValue hobj

/-- Any two level presentations `(N, a)` and `(M, b)` of the same rational weights
`a_j / N = b_j / M` yield the exact same constructible class in `DihedralVariety.Raw` (and hence
in `DihedralVariety.K`). -/
theorem kummerCoordClass_change_presentation {n : ℕ} (N M : ℕ+)
    (a b : Fin n → ℤ) (hab : ∀ j, (a j : ℚ) / (N : ℕ) = (b j : ℚ) / (M : ℕ))
    (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
        (complexSpectrumExtension (kummerCoordComplexImage N a D.carrier)
          (kummerCoordComplexImage_definable N a D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImage_dihedral_invariant N a D) =
      DihedralVariety.constructibleClass
        (DihedralVariety.diagonalObject (fun j => (b j : ℚ) / (M : ℕ)))
        (complexSpectrumExtension (kummerCoordComplexImage M b D.carrier)
          (kummerCoordComplexImage_definable M b D))
        (complexSpectrumExtension_constructible _ _)
        (kummerCoordComplexImage_dihedral_invariant M b D) := by
  let L : ℕ+ := N * M
  have hNL : (N : ℕ) ∣ (L : ℕ) := ⟨M, rfl⟩
  have hML : (M : ℕ) ∣ (L : ℕ) := ⟨N, mul_comm (N : ℕ) (M : ℕ)⟩
  have hcoef : (fun j => a j * Int.ofNat ((L : ℕ) / (N : ℕ))) =
      fun j => b j * Int.ofNat ((L : ℕ) / (M : ℕ)) := by
    funext j
    have hLN : (L : ℕ) / (N : ℕ) = (M : ℕ) := Nat.mul_div_cancel_left (M : ℕ) N.pos
    have hLM : (L : ℕ) / (M : ℕ) = (N : ℕ) := Nat.mul_div_cancel (N : ℕ) M.pos
    rw [hLN, hLM]
    have hj := hab j
    have hN0 : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have hM0 : ((M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.ne_zero
    rw [div_eq_div_iff hN0 hM0] at hj
    exact_mod_cast hj
  have h1 := (kummerCoordClass_change_level N L hNL a D).symm
  have h2 := kummerCoordClass_change_level M L hML b D
  refine h1.trans ?_
  have hobj : kummerCoordDihedralObject L (fun j => a j * Int.ofNat ((L : ℕ) / (N : ℕ))) D =
      kummerCoordDihedralObject L (fun j => b j * Int.ofNat ((L : ℕ) / (M : ℕ))) D := by
    rw [hcoef]
  exact (congrArg DihedralConstructible.geometricValue hobj).trans h2

/-! ### Part 6: Evaluation on `L_{a/N}`, `L_{a/N} \ {0}`, `[𝔾_m]`, and `[𝔸]` -/

/-- The residue line `L_{a/N} ⊆ RV^1` as a native RES object over `closedRealLaurentKummerGround`. -/
def valueLineRESObject (N : ℕ+) (a : ℤ) :
    GammaGroundRESObject closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ 1 :=
  nativeRESObjectOfGammaSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
    ⟨valueLineProductSet closedRealLaurentKummerGround N (fun _ : Fin 1 => a),
      (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
        (rawRVSpace 1) _).mpr
        (valueLineProductSet_definable closedRealLaurentKummerGround N (fun _ : Fin 1 => a))⟩
    (by
      let S : Set (Values.GammaTop (M := DiamondIntegral.Section8.Closed.ambient.N)) :=
        {Values.infinity, (rationalValue closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ))).val}
      have hS : S.Finite := (Set.finite_singleton _).insert _
      refine (Set.Finite.pi (t := fun _ : Fin 1 => S) (fun _ => hS)).subset ?_
      rintro _ ⟨u, hu, rfl⟩ j -
      change Values.vrv (u j) ∈ S
      rcases hu j with h0 | hv
      · exact Or.inl (by rw [h0]; exact (Values.vrv_eq_infinity_iff 0).mpr RVOperations.zero_val)
      · exact Or.inr hv)

/-- The punctured residue line `L_{a/N} \ {0} = (a/N)^♯ ⊆ RV^1` as a native RES object over
`closedRealLaurentKummerGround`. -/
def puncturedValueLineRESObject (N : ℕ+) (a : ℤ) :
    GammaGroundRESObject closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ 1 :=
  nativeRESObjectOfGammaSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
    ⟨{u : Fin 1 → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N |
        u 0 ∈ valueLineSet closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ)) ∧ u 0 ≠ 0},
      (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
        (rawRVSpace 1) _).mpr
        (Space.Definable.inter (rawRVSpace 1)
          (valueLineSet_definable closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ)))
          (Space.Definable.compl (rawRVSpace 1)
            (Kummer.rawRV_coord_zero_definable
              (closedRealLaurentKummerGround.S : Set DiamondIntegral.Section8.Closed.ambient.N)
              (0 : Fin 1))))⟩
    (by
      let v0 : Fin 1 → Values.GammaTop (M := DiamondIntegral.Section8.Closed.ambient.N) :=
        fun _ => (rationalValue closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ))).val
      refine (Set.finite_singleton v0).subset ?_
      rintro _ ⟨u, hu, rfl⟩
      funext j
      fin_cases j
      exact hu.1.resolve_left hu.2)

theorem puncturedValueLineRESObject_domain (N : ℕ+) (a : ℤ) :
    (puncturedValueLineRESObject N a).obj.domain.carrier =
      {u : Fin 1 → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N |
        u 0 ∈ valueLineSet closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ)) ∧ u 0 ≠ 0} := rfl

theorem puncturedValueLineRESObject_subset_valueLine (N : ℕ+) (a : ℤ) :
    (puncturedValueLineRESObject N a).obj.domain.carrier ⊆
      valueLineProductSet closedRealLaurentKummerGround N (fun _ : Fin 1 => a) := by
  intro u hu j
  fin_cases j
  exact hu.1

theorem puncturedValueLineRESObject_class_eq_gammaFibre (N : ℕ+) (a : ℤ) :
    reducedRESClass closedRealLaurentKummerGround.toPaperGround
        (puncturedValueLineRESObject N a) =
      reducedRESClass closedRealLaurentKummerGround.toPaperGround
        (Retraction.nativeGammaFibreRESObject closedRealLaurentKummerGround.toPaperGround
          (rationalValue closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ)))
          (rationalValue_definable_B_Γ closedRealLaurentKummerGround a N)) := by
  apply reducedRESClass_bijection
  have heq : (puncturedValueLineRESObject N a).obj.domain.carrier =
      (Retraction.nativeGammaFibreRESObject closedRealLaurentKummerGround.toPaperGround
        (rationalValue closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ)))
        (rationalValue_definable_B_Γ closedRealLaurentKummerGround a N)).obj.domain.carrier := by
    refine Set.ext fun (u : Fin 1 → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) => ?_
    change (u 0 ∈ valueLineSet closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ)) ∧ u 0 ≠ 0) ↔
      rvValues u ∈ (RESFibreObjects.fibre closedRealLaurentKummerGround.B_Γ
        (rationalValue closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ))) 1
        (rationalValue_definable_B_Γ closedRealLaurentKummerGround a N)
        (GammaGroupNames.one_definable_base closedRealLaurentKummerGround.B_Γ)).domain
    rw [fibre_domain_eq_full, fullRawValueFibre_mem]
    constructor
    · rintro ⟨hmem, h0⟩
      exact ⟨u 0, rfl, hmem.resolve_left h0⟩
    · rintro ⟨r, hr, hv⟩
      have hru : r = u 0 := Subtype.ext hr
      subst hru
      refine ⟨Or.inr hv, ?_⟩
      intro h0
      exact (rationalValue closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ))).property
        (hv.symm.trans ((Values.vrv_eq_infinity_iff (u 0)).mpr
          ((congrArg Subtype.val h0).trans RVOperations.zero_val)))
  exact GammaGroundBijection.ofCarrierEq heq

theorem kummerCoordComplexImage_valueLine (N : ℕ+) (a : ℤ) :
    kummerCoordComplexImage N (fun _ : Fin 1 => a) (valueLineRESObject N a).obj.domain.carrier =
      Set.univ := by
  ext x
  rw [mem_kummerCoordComplexImage_iff]
  exact iff_of_true ((kummerCoordPuCEquivComplex N (fun _ : Fin 1 => a)).symm x).property.1
    (Set.mem_univ x)

theorem kummerCoordComplexImage_puncturedValueLine (N : ℕ+) (a : ℤ) :
    kummerCoordComplexImage N (fun _ : Fin 1 => a)
        (puncturedValueLineRESObject N a).obj.domain.carrier =
      (DihedralConstructible.puncturedLine ((a : ℚ) / (N : ℕ))).rot.domain := by
  ext x
  rw [mem_kummerCoordComplexImage_iff, puncturedValueLineRESObject_domain]
  have hmem : ((kummerCoordPuCEquivComplex N (fun _ : Fin 1 => a)).symm x).val 0 ∈
      valueLineSet closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ)) :=
    ((kummerCoordPuCEquivComplex N (fun _ : Fin 1 => a)).symm x).property.1 0
  have hne : (realPosKummerRoot N).val ^ a *
      residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x 0)) ≠ 0 ↔
      x 0 ≠ 0 := by
    have hr0 : (realPosKummerRoot N).val ^ a ≠ 0 :=
      kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N (realPosKummerRoot N) a
    rw [ne_eq, mul_eq_zero, not_or]
    refine ⟨fun h => ?_, fun hx => ⟨hr0, ?_⟩⟩
    · intro hx0
      apply h.2
      rw [hx0, map_zero, residueRV_zero]
    · intro hres
      have h0 : ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x 0) = 0 :=
        residueRV_injective (hres.trans residueRV_zero.symm)
      exact hx ((map_eq_zero_iff _
        (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient).injective).mp h0)
  have hzero : x ∈ DiagonalConstructible.zeroSet 1 ↔ x 0 = 0 :=
    ⟨fun h => h 0, fun h i => by fin_cases i; exact h⟩
  change (((kummerCoordPuCEquivComplex N (fun _ : Fin 1 => a)).symm x).val 0 ∈ _ ∧ _) ↔
    x ∈ Set.univ \ DiagonalConstructible.zeroSet 1
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, hmem, hzero]
  exact hne

/-- **Section 3.3 (raw geometric image of `L_{a/N}`)**:
under Kummer coordinates, the residue line `L_{a/N}` maps in `K^{♭, δ̂} Var_ℝ` to the affine line
`𝔸^1_ℂ` equipped with the linear `δ̂`-action `x ↦ σ_N^a x` and complex conjugation. -/
theorem kummerCoord_valueLine_raw (N : ℕ+) (a : ℤ) :
    DihedralConstructible.geometricValue
        (kummerCoordDihedralObject N (fun _ : Fin 1 => a) (valueLineRESObject N a).obj.domain) =
      DihedralVariety.cls
        (DihedralVariety.linearObject
          (DihedralVariety.GoodLinearAction.diagonal N (fun _ : Fin 1 => a))) := by
  have hobj : kummerCoordDihedralObject N (fun _ : Fin 1 => a)
      (valueLineRESObject N a).obj.domain =
      DihedralConstructible.affineLine ((a : ℚ) / (N : ℕ)) := by
    apply RawRealRESComparison.dihedralObject_ext
    have hdom := kummerCoordComplexImage_valueLine N a
    change DiagonalConstructible.Object.mk 1 _ _ _ _ = DiagonalConstructible.Object.mk 1 _ _ _ _
    congr 1
  rw [hobj]
  change DihedralConstructible.geometricValue
      (DihedralConstructible.affineSpace (fun _ : Fin 1 => (a : ℚ) / (N : ℕ))) = _
  rw [DihedralConstructible.geometricValue_affineSpace,
    DihedralVariety.cls_iso (DihedralVariety.diagonalLinearIso N (fun _ : Fin 1 => a)).symm]

/-- **Section 3.3 (raw geometric image of `L_{a/N} \ {0} = (a/N)^♯`)**:
under Kummer coordinates, the punctured residue line `L_{a/N} \ {0}` maps in `K^{♭, δ̂} Var_ℝ` to
the punctured diagonal line `𝔾_m` with the linear `δ̂`-action `x ↦ σ_N^a x` and complex conjugation. -/
theorem kummerCoord_puncturedValueLine_raw (N : ℕ+) (a : ℤ) :
    DihedralConstructible.geometricValue
        (kummerCoordDihedralObject N (fun _ : Fin 1 => a)
          (puncturedValueLineRESObject N a).obj.domain) =
      DihedralVariety.cls (DihedralVariety.puncturedDiagonalLine ((a : ℚ) / (N : ℕ))) := by
  have hobj : kummerCoordDihedralObject N (fun _ : Fin 1 => a)
      (puncturedValueLineRESObject N a).obj.domain =
      DihedralConstructible.puncturedLine ((a : ℚ) / (N : ℕ)) := by
    apply RawRealRESComparison.dihedralObject_ext
    have hdom := kummerCoordComplexImage_puncturedValueLine N a
    change DiagonalConstructible.Object.mk 1 _ _ _ _ = DiagonalConstructible.Object.mk 1 _ _ _ _
    congr 1
  rw [hobj, DihedralConstructible.geometricValue_puncturedLine]

/-- **Section 3.3 (the relation `[q^♯] = [𝔾_m]` goes into the linear-action ideal (3.2))**:
the raw difference in `K^{♭, δ̂} Var_ℝ` between the Kummer-coordinate image of `L_{a/N} \ {0} = (a/N)^♯`
and that of `L_0 \ {0} = 𝔾_m` equals `[𝔸^1_ℂ, x ↦ σ_N^a x] - [𝔸^1_ℂ, c]` and therefore lies in
`DihedralVariety.linearIdeal` (equation (3.2)). -/
theorem fibreRelation_mem_linearIdeal (N : ℕ+) (a : ℤ) :
    DihedralConstructible.geometricValue
        (kummerCoordDihedralObject N (fun _ : Fin 1 => a)
          (puncturedValueLineRESObject N a).obj.domain) -
      DihedralConstructible.geometricValue
        (kummerCoordDihedralObject 1 (fun _ : Fin 1 => (0 : ℤ))
          (puncturedValueLineRESObject 1 0).obj.domain) ∈
      DihedralVariety.linearIdeal := by
  rw [kummerCoord_puncturedValueLine_raw N a, kummerCoord_puncturedValueLine_raw 1 0]
  have h0 : ((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ) = 0 := by norm_num
  rw [h0]
  exact DihedralVariety.puncturedDiagonalLine_sub_mem_linearIdeal ((a : ℚ) / (N : ℕ))

/-- **Section 3.3 (`Θ` on residue lines `L_{a/N}`)**:
`Θ([L_{a/N}])` equals the class in `K^{δ̂} Var_ℝ` of `𝔸^1_ℂ` with the linear `δ̂`-action
`x ↦ σ_N^a x`, which equals `[(𝔸^1_ℂ, c)]` modulo the linear-action ideal (3.2). -/
theorem Theta_valueLineRESObject (N : ℕ+) (a : ℤ) :
    Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround (valueLineRESObject N a)) =
      DihedralVariety.clsK
        (DihedralVariety.linearObject
          (DihedralVariety.GoodLinearAction.diagonal N (fun _ : Fin 1 => a))) ∧
    Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround (valueLineRESObject N a)) =
      DihedralVariety.clsK (DihedralVariety.affineTrivial 1) := by
  have h1 : Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
      (valueLineRESObject N a)) =
      DihedralVariety.clsK
        (DihedralVariety.linearObject
          (DihedralVariety.GoodLinearAction.diagonal N (fun _ : Fin 1 => a))) := by
    rw [Theta_frame_geometricValue (valueLineRESObject N a) N (fun _ : Fin 1 => a) (Set.Subset.refl _),
      kummerCoord_valueLine_raw]
    rfl
  exact ⟨h1, h1.trans (DihedralVariety.clsK_linear_self _)⟩

/-- **Section 3.3 (`Θ([L_{a/N} \ {0}]) = [𝔾_m]` with the linear action, and equality with trivial `[𝔾_m]`)**:
`Θ([L_{a/N} \ {0}])` equals the class in `K^{δ̂} Var_ℝ` of `𝔾_m` with the linear `δ̂`-action
`x ↦ σ_N^a x`, which equals the trivial-action torus class `[𝔾_m] = [(𝔸^1_ℂ, c)] - 1`. -/
theorem Theta_puncturedValueLineRESObject (N : ℕ+) (a : ℤ) :
    Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
        (puncturedValueLineRESObject N a)) =
      DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine ((a : ℚ) / (N : ℕ))) ∧
    Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
        (puncturedValueLineRESObject N a)) =
      DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine 0) ∧
    Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
        (puncturedValueLineRESObject N a)) =
      DihedralVariety.clsK (DihedralVariety.affineTrivial 1) - 1 := by
  have h1 : Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
      (puncturedValueLineRESObject N a)) =
      DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine ((a : ℚ) / (N : ℕ))) := by
    rw [Theta_frame_geometricValue (puncturedValueLineRESObject N a) N (fun _ : Fin 1 => a)
        (puncturedValueLineRESObject_subset_valueLine N a),
      kummerCoord_puncturedValueLine_raw]
    rfl
  exact ⟨h1,
    h1.trans (DihedralVariety.clsK_puncturedDiagonalLine_eq_zero _),
    h1.trans (DihedralVariety.clsK_puncturedDiagonalLine _)⟩

/-- `Θ` maps the torus class `[𝔾_m]` of `!K RES` to the trivial-action torus class
`[𝔾_{m, 0}] = [(𝔸^1_ℂ, c)] - 1` in `K^{δ̂} Var_ℝ`. -/
theorem Theta_reducedRESTorusClass :
    Theta (Retraction.reducedRESTorusClass closedRealLaurentKummerGround.toPaperGround) =
      DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine 0) ∧
    Theta (Retraction.reducedRESTorusClass closedRealLaurentKummerGround.toPaperGround) =
      DihedralVariety.clsK (DihedralVariety.affineTrivial 1) - 1 := by
  have htorus : reducedRESClass closedRealLaurentKummerGround.toPaperGround
      (puncturedValueLineRESObject 1 0) =
      Retraction.reducedRESTorusClass closedRealLaurentKummerGround.toPaperGround := by
    rw [puncturedValueLineRESObject_class_eq_gammaFibre 1 0]
    have h := Retraction.resToReducedRES_gammaFibre closedRealLaurentKummerGround.toPaperGround
      (rationalValue closedRealLaurentKummerGround (((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ)))
      (rationalValue_definable_B_Γ closedRealLaurentKummerGround 0 1)
    rw [← Retraction.gammaFibre_class_eq_singletonLift] at h
    exact h
  have hp := Theta_puncturedValueLineRESObject 1 0
  rw [htorus] at hp
  exact ⟨hp.2.1, hp.2.2⟩

/-- `Θ` maps the affine-line class `[𝔸] = [𝔾_m] + 1` of `!K RES` to `[(𝔸^1_ℂ, c)]` in
`K^{δ̂} Var_ℝ`. -/
theorem Theta_reducedRESAffineClass :
    Theta (Retraction.reducedRESAffineClass closedRealLaurentKummerGround.toPaperGround) =
      DihedralVariety.clsK (DihedralVariety.affineTrivial 1) := by
  rw [Retraction.reducedRESAffineClass_eq, map_add, map_one, Theta_reducedRESTorusClass.2]
  abel

end MotivicMilnor.Section3
