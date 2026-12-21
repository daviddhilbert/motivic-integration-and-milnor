import MilnorSection3.Theta.ThetaPuR
import MilnorSection3.Zeta.ThetaLocalization

/-!
# Section 3 · Volume operators and the monomial retraction formula (3.9) (Remark 3.13)

Formalization of Remark 3.13 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin):

* the bounded (`𝔼_b`) volume operators
  - `Vol^{δ̂} = Θ ∘ 𝔼_b ∘ ∫ : K VF_* →+* K^{δ̂} Var_ℝ` (`VolDeltaAmbient`, `VolDelta`),
  - `Vol^ℝ = Ξ ∘ Vol^{δ̂} : K VF_* →+* K RVar` (`VolRealAmbient`, `VolReal`),
  - `Vol_puR = Θ_puR ∘ 𝔼_{b, puR} ∘ ∫_puR : K VF_puR →+* K RVar` (`VolPuRAmbient`, `VolPuR`),
  satisfying `Vol^ℝ = Vol_puR ∘ (−/F_puR)` (`volume_trace_square_ambient`, `volume_trace_square`);
* the `[𝔸]`-localized rings `K^{δ̂} Var_ℝ[[𝔸]^{-1}]` (`DihedralAffineLoc`) and
  `K RVar[[𝔸]^{-1}]` (`KRVarAffineLoc`), the localized maps `ThetaAffineLocAmbient`,
  `ThetaAffineLoc`, `XiAffineLoc`, `ThetaPuRAffineLocAmbient`, `ThetaPuRAffineLoc`, and the
  localized diagram (3.8) (`diagram_3_8_affineLoc_ambient`, `diagram_3_8_affineLoc`);
* the geometric (`𝔼_g`) volume operators `VolDeltaGAmbient`, `VolRealGAmbient`, `VolPuRGAmbient`
  (and `VolDeltaG`, `VolRealG`, `VolPuRG`) satisfying `Vol^ℝ_g = Vol_{puR, g} ∘ (−/F_puR)`
  (`volume_trace_square_geometric_ambient`, `volume_trace_square_geometric`), together with the
  Remark 2.8 relation `Vol^{δ̂}_g([A]) = Vol^{δ̂}([A]) [𝔸]^{-n}` for proper invariant `A` of
  dimension `n` (`VolDeltaG_eq_VolDelta_mul_inv`);
* formula (3.9) for every monomial decomposition `h_{M_i}(U_i) = V_i × I_i^♯` of an `RV[*]` object:
  `(Θ ∘ 𝔼_b)([𝐔]) = ∑_i χ_b(I_i) Θ([V_i]) [𝔾_m]^{ℓ_i}` in `K^{δ̂} Var_ℝ` (`formula_3_9_ambient`,
  `formula_3_9`, `formula_3_9_of_bijection_ambient`, `formula_3_9_of_bijection`), its independence
  of the chosen monomial decomposition (`formula_3_9_indep`), and its geometric (`𝔼_g`) analogue
  (`formula_3_9_geometric_ambient`, `formula_3_9_geometric`, `formula_3_9_geometric_of_bijection`).

Conventions: the value group `Γ` is written multiplicatively, `KRVar` is presented as the quotient
of `K Var_ℝ` by the ideal of varieties without real points, and the working category of dihedral
varieties uses affine orbit neighbourhoods instead of quasi-projectivity.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Theta.Volumes`.
* Paper-level volume operators, localized homomorphisms, trace-square identities, and formula (3.9)
  theorems live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

open Classical CategoryTheory
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

/-! ### Part 1: Bounded (`𝔼_b`) volume operators `Vol^{δ̂}`, `Vol^ℝ`, `Vol_puR` (Remark 3.13) -/

/-- **Remark 3.13 (`Vol^{δ̂} = Θ ∘ 𝔼_b ∘ ∫`, general `PuiseuxAmbient`)**:
the equivariant motivic volume homomorphism `K VF_* →+* K^{δ̂} Var_ℝ` over `S = ℝ((t))`. -/
def VolDeltaAmbient (A : PuiseuxAmbient) :
    GammaGroundVFGrothendieckRing (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ →+*
      DihedralVariety.K :=
  ((ThetaAmbient A).toRingHom.comp (retractionBOnQuotient (realLaurentPaperGround A))).comp
    (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom

/-- **Remark 3.13 (`Vol^ℝ = Ξ ∘ Vol^{δ̂}`, general `PuiseuxAmbient`)**:
the real motivic volume homomorphism `K VF_* →+* K RVar` over `S = ℝ((t))`. -/
def VolRealAmbient (A : PuiseuxAmbient) :
    GammaGroundVFGrothendieckRing (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ →+*
      KRVar :=
  Xi.comp (VolDeltaAmbient A)

/-- **Remark 3.13 (`Vol_puR = Θ_puR ∘ 𝔼_{b, puR} ∘ ∫_puR`, general `PuiseuxAmbient`)**:
the real-Puiseux motivic volume homomorphism `K VF_puR →+* K RVar`. -/
def VolPuRAmbient (A : PuiseuxAmbient) :
    TraceVFGrothendieckRing (realPuiseuxHenselianSubstructure A) →+* KRVar :=
  ((ThetaPuRAmbient A).comp
      (retractionBM (realPuiseuxHenselianSubstructure A)
        (realPuiseuxHenselianSubstructure_hasDivisibleGamma A))).comp
    (traceVFIntegral (realPuiseuxHenselianSubstructure A)).toRingHom

/-- **Remark 3.13 (`Vol^ℝ = Vol_puR ∘ (−/F_puR)`, general `PuiseuxAmbient`)**:
appending diagram (3.8) to diagram (3.1) for `M = puR` shows that `VolRealAmbient A` factors
through `vfTraceRingHom (realPuiseuxHenselianSubstructure A)` via `VolPuRAmbient A`. -/
theorem volume_trace_square_ambient (A : PuiseuxAmbient) :
    (VolPuRAmbient A).comp (vfTraceRingHom (realPuiseuxHenselianSubstructure A)) =
      VolRealAmbient A := by
  let M := realPuiseuxHenselianSubstructure A
  let hdiv := realPuiseuxHenselianSubstructure_hasDivisibleGamma A
  calc (VolPuRAmbient A).comp (vfTraceRingHom M)
      = (ThetaPuRAmbient A).comp
          (((retractionBM M hdiv).comp (traceVFIntegral M).toRingHom).comp (vfTraceRingHom M)) := by
          simp only [M, VolPuRAmbient, RingHom.comp_assoc]
    _ = (ThetaPuRAmbient A).comp
          ((reducedRESTraceQuotient M).comp
            ((retractionBOnQuotient (realLaurentPaperGround A)).comp
              (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom)) := by
          rw [diagram_3_1_bounded_outer M hdiv]
    _ = ((ThetaPuRAmbient A).comp (reducedRESTraceQuotient M)).comp
          ((retractionBOnQuotient (realLaurentPaperGround A)).comp
            (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom) := by
          simp only [RingHom.comp_assoc]
    _ = (Xi.comp (ThetaAmbient A).toRingHom).comp
          ((retractionBOnQuotient (realLaurentPaperGround A)).comp
            (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom) := by
          rw [diagram_3_8_ambient A]
    _ = VolRealAmbient A := by
          simp only [VolRealAmbient, VolDeltaAmbient, RingHom.comp_assoc]

/-- **Remark 3.13 (`Vol^{δ̂} = Θ ∘ 𝔼_b ∘ ∫ : K VF_* →+* K^{δ̂} Var_ℝ`)**:
the equivariant motivic volume operator over `S = ℝ((t))` inside the fixed saturated Puiseux
ambient (`closedRealLaurentKummerGround`). -/
def VolDelta :
    GammaGroundVFGrothendieckRing closedRealLaurentKummerGround.hc
        closedRealLaurentKummerGround.B_Γ →+*
      DihedralVariety.K :=
  VolDeltaAmbient DiamondIntegral.Section8.Closed.ambient

/-- **Remark 3.13 (`Vol^ℝ = Ξ ∘ Vol^{δ̂} : K VF_* →+* K RVar`)**:
the real motivic volume operator over `S = ℝ((t))` inside the fixed saturated Puiseux ambient. -/
def VolReal :
    GammaGroundVFGrothendieckRing closedRealLaurentKummerGround.hc
        closedRealLaurentKummerGround.B_Γ →+*
      KRVar :=
  VolRealAmbient DiamondIntegral.Section8.Closed.ambient

theorem VolReal_eq_Xi_comp_VolDelta : VolReal = Xi.comp VolDelta := rfl

/-- **Remark 3.13 (`Vol_puR = Θ_puR ∘ 𝔼_{b, puR} ∘ ∫_puR : K VF_puR →+* K RVar`)**:
the real-Puiseux motivic volume operator over `closedRealPuiseuxHenselianSubstructure`. -/
def VolPuR :
    TraceVFGrothendieckRing closedRealPuiseuxHenselianSubstructure →+* KRVar :=
  VolPuRAmbient DiamondIntegral.Section8.Closed.ambient

/-- **Remark 3.13 (`Vol^ℝ = Vol_puR ∘ (−/F_puR)`)**:
the real volume operator `VolReal` equals the composition of `VolPuR` with the `puR`-trace
quotient map `vfTraceRingHom closedRealPuiseuxHenselianSubstructure`. -/
theorem volume_trace_square :
    VolPuR.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure) = VolReal :=
  volume_trace_square_ambient DiamondIntegral.Section8.Closed.ambient

/-! ### Part 2: Torus and affine-line evaluations, `[𝔸]`-localizations, and `𝔼_g` volume operators -/

/-- The trivial-action torus class `[𝔾_m] = [𝔸] − 1` in `K^{δ̂} Var_ℝ` (`DihedralVariety.K`). -/
abbrev dihedralTorusClass : DihedralVariety.K :=
  DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine 0)

theorem dihedralTorusClass_eq : dihedralTorusClass = dihedralAffineClass - 1 :=
  DihedralVariety.clsK_puncturedDiagonalLine 0

/-- The affine-line class `[𝔸] = Ξ([𝔸^1_ℂ, c]) = [𝔸^1_ℝ]` in `K RVar`. -/
abbrev krVarAffineClass : KRVar :=
  Xi dihedralAffineClass

theorem krVarAffineClass_eq :
    krVarAffineClass = XiR (Variety.cls (Variety.RealPointComparison.affineSpace ℝ 1)) :=
  Xi_dihedralAffineLineClass

namespace Theta.Volumes

local instance concreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance concreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-- On the concrete carrier, `linePoint 0 c` has value `1` iff `c ≠ 0`. -/
theorem vrv_linePoint_zero_eq_one_iff (c : ℂ) :
    Values.vrv (rvTag (linePoint 0 c)) = 1 ↔ c ≠ 0 := by
  by_cases hc : c = 0
  · subst hc
    have h0 : rvTag (linePoint 0 0) = (0 : CanonicalRV.RVSort Carrier) := by
      apply Subtype.ext
      rw [RVOperations.zero_val]
      simp [linePoint, rvTag]
      rfl
    rw [h0, (Values.vrv_eq_infinity_iff (0 : CanonicalRV.RVSort Carrier)).mpr RVOperations.zero_val]
    have hne : (1 : Values.GammaTop (M := Carrier)) ≠ Values.infinity :=
      (1 : Values.Gamma (M := Carrier)).property
    exact ⟨fun h => absurd h.symm hne, fun h => absurd rfl h⟩
  · refine iff_of_true ?_ hc
    have h1 : rvTag (linePoint 0 1) = (1 : CanonicalRV.RVSort Carrier) := by
      apply Subtype.ext
      rw [RVOperations.one_val]
      simp only [linePoint, one_ne_zero, ↓reduceDIte, rvTag, ofAdd_zero]
      change Sum.inr (some (1, Units.mk0 (1 : ℂ) one_ne_zero)) = Sum.inr (some (1, 1))
      congr 3
      exact Units.ext rfl
    have hv := (vrv_eq_iff_value_eq (rvTag (linePoint 0 c)) (rvTag (linePoint 0 1))).mpr (by
      change PuiseuxOriginal.value (linePoint 0 c) = PuiseuxOriginal.value (linePoint 0 1)
      simp [linePoint, hc, PuiseuxOriginal.value])
    rw [hv, h1]
    exact RVOperations.vrv_one

/-- For every `PuiseuxAmbient A`, `ThetaAmbient A` sends `[𝔾_m]` to `dihedralTorusClass`
(`= dihedralAffineClass - 1`). -/
theorem ThetaAmbient_reducedRESTorusClass_aux (A : PuiseuxAmbient) :
    ThetaAmbient A (Retraction.reducedRESTorusClass (realLaurentPaperGround A)) =
      dihedralTorusClass := by
  let P := realLaurentPaperGround A
  let U := Retraction.nativeGammaFibreRESObject P 1 (GammaGroupNames.one_definable_base P.B_Γ)
  have htorus : reducedRESClass P U = Retraction.reducedRESTorusClass P := by
    have h := Retraction.resToReducedRES_gammaFibre P 1 (GammaGroupNames.one_definable_base P.B_Γ)
    rw [← Retraction.gammaFibre_class_eq_singletonLift] at h
    exact h
  have hrat0 : (rationalValue (realLaurentKummerGround A) (((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ))).val =
      (1 : Values.GammaTop (M := A.N)) := by
    have h1 : rationalValue (realLaurentKummerGround A) (((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ)) = 1 :=
      ((rationalValue_spec (realLaurentKummerGround A) 0 1 1).mp (by simp)).symm
    exact congrArg Subtype.val h1
  have hmemU (u : Fin 1 → CanonicalRV.RVSort A.N) :
      u ∈ U.obj.domain.carrier ↔ Values.vrv (u 0) = 1 := by
    change rvValues u ∈ (RESFibreObjects.fibre P.B_Γ 1 1
      (GammaGroupNames.one_definable_base P.B_Γ) (GammaGroupNames.one_definable_base P.B_Γ)).domain ↔ _
    rw [fibre_domain_eq_full, fullRawValueFibre_mem]
    constructor
    · rintro ⟨r, hr, hv⟩
      have hru : r = u 0 := Subtype.ext hr
      subst hru
      exact hv
    · intro hv
      exact ⟨u 0, rfl, hv⟩
  have hsub : U.obj.domain.carrier ⊆
      valueLineProductSet (realLaurentKummerGround A) 1 (fun _ : Fin 1 => (0 : ℤ)) := by
    intro u hu j
    fin_cases j
    right
    rw [hrat0]
    exact (hmemU u).mp hu
  rw [← htorus, ThetaAmbient_frame A U 1 (fun _ => 0) hsub]
  have h0q : (fun _ : Fin 1 => ((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ)) = fun _ : Fin 1 => (0 : ℚ) := by
    funext _; norm_num
  have hdom : (ambientFramedObject A U 1 (fun _ => 0)).rot.domain =
      (DihedralConstructible.puncturedLine 0).rot.domain := by
    change {x : Fin 1 → ℂ | rationalFrame (fun _ : Fin 1 => ((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ)) x ∈
        (Theta.Realization.realConcreteTrace A U.obj.domain).carrier} =
      Set.univ \ DiagonalConstructible.zeroSet 1
    ext x
    rw [Set.mem_ofPred_eq, Theta.Realization.realConcreteTrace_mem, hmemU]
    have he1 : Values.vrv (elementaryRVMap A.e (1 : CanonicalRV.RVSort Carrier)) = 1 := by
      have h1 : elementaryRVMap A.e (1 : CanonicalRV.RVSort Carrier) = 1 := by
        apply Subtype.ext
        change A.e (1 : CanonicalRV.RVSort Carrier).val = (1 : CanonicalRV.RVSort A.N).val
        rw [RVOperations.one_val, RVOperations.one_val]
        have h := A.e.map_fun Fn.rvOne Fin.elim0
        have hcomp : A.e ∘ (Fin.elim0 : Fin 0 → Carrier) = Fin.elim0 := funext fun i => Fin.elim0 i
        rw [hcomp] at h
        exact h
      rw [h1]
      exact RVOperations.vrv_one
    have hiff : Values.vrv (elementaryRVMap A.e
        (rationalFrame (fun _ : Fin 1 => ((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ)) x 0)) = 1 ↔
        Values.vrv (rvTag (linePoint 0 (x 0))) = 1 := by
      have h0 : ((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ) = 0 := by norm_num
      change Values.vrv (elementaryRVMap A.e (rvTag (linePoint (((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ)) (x 0)))) = 1 ↔ _
      rw [h0, ← he1]
      constructor
      · intro h
        have hinj : Values.vrv (rvTag (linePoint 0 (x 0))) =
            Values.vrv (1 : CanonicalRV.RVSort Carrier) :=
          elementaryGammaTopMap_injective A.e h
        exact hinj.trans RVOperations.vrv_one
      · intro h
        rw [← RVOperations.vrv_one (M := Carrier)] at h
        exact congrArg (elementaryGammaTopMap A.e) h
    have hzero : x ∈ DiagonalConstructible.zeroSet 1 ↔ x 0 = 0 :=
      ⟨fun h => h 0, fun h i => by fin_cases i; exact h⟩
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, hzero]
    exact hiff.trans (vrv_linePoint_zero_eq_one_iff (x 0))
  have hobj : ambientFramedObject A U 1 (fun _ => 0) = DihedralConstructible.puncturedLine 0 := by
    apply RawRealRESComparison.dihedralObject_ext
    change DiagonalConstructible.Object.mk 1 _ _ _ _ = DiagonalConstructible.Object.mk 1 _ _ _ _
    congr 1
  rw [hobj, DihedralConstructible.geometricValue_puncturedLine]
  rfl

end Theta.Volumes

/-- For every `PuiseuxAmbient A`, `ThetaAmbient A` sends `[𝔾_m]` to `dihedralTorusClass`
(`= [𝔸] - 1`). -/
theorem ThetaAmbient_reducedRESTorusClass (A : PuiseuxAmbient) :
    ThetaAmbient A (Retraction.reducedRESTorusClass (realLaurentPaperGround A)) =
      dihedralTorusClass ∧
    ThetaAmbient A (Retraction.reducedRESTorusClass (realLaurentPaperGround A)) =
      dihedralAffineClass - 1 :=
  ⟨Theta.Volumes.ThetaAmbient_reducedRESTorusClass_aux A,
   (Theta.Volumes.ThetaAmbient_reducedRESTorusClass_aux A).trans dihedralTorusClass_eq⟩

/-- For every `PuiseuxAmbient A`, `ThetaAmbient A` sends `[𝔸]` to `dihedralAffineClass`. -/
theorem ThetaAmbient_reducedRESAffineClass (A : PuiseuxAmbient) :
    ThetaAmbient A (Retraction.reducedRESAffineClass (realLaurentPaperGround A)) =
      dihedralAffineClass := by
  rw [Retraction.reducedRESAffineClass_eq, map_add, map_one,
    (ThetaAmbient_reducedRESTorusClass A).2]
  abel

/-- The `[𝔸]`-localized equivariant Grothendieck ring `K^{δ̂} Var_ℝ[[𝔸]^{-1}]`. -/
abbrev DihedralAffineLoc := Localization.Away dihedralAffineClass

/-- The inverse `[𝔸]^{-1}` in `K^{δ̂} Var_ℝ[[𝔸]^{-1}]`. -/
def dihedralAffineInv : DihedralAffineLoc :=
  IsLocalization.Away.invSelf dihedralAffineClass

@[simp]
theorem dihedralAffineClass_mul_inv :
    algebraMap DihedralVariety.K DihedralAffineLoc dihedralAffineClass * dihedralAffineInv = 1 :=
  Retraction.algebraMap_mul_invSelf dihedralAffineClass

/-- The `[𝔸]`-localized real Grothendieck ring `K RVar[[𝔸]^{-1}]`. -/
abbrev KRVarAffineLoc := Localization.Away krVarAffineClass

/-- The inverse `[𝔸]^{-1}` in `K RVar[[𝔸]^{-1}]`. -/
def krVarAffineInv : KRVarAffineLoc :=
  IsLocalization.Away.invSelf krVarAffineClass

@[simp]
theorem krVarAffineClass_mul_inv :
    algebraMap KRVar KRVarAffineLoc krVarAffineClass * krVarAffineInv = 1 :=
  Retraction.algebraMap_mul_invSelf krVarAffineClass

/-- The `[𝔸]`-localized realization isomorphism
`!K RES[[𝔸]^{-1}] ≃+* K^{δ̂} Var_ℝ[[𝔸]^{-1}]` for any `PuiseuxAmbient A`. -/
def ThetaAffineLocAmbient (A : PuiseuxAmbient) :
    ReducedRESAffineLoc (realLaurentPaperGround A) ≃+* DihedralAffineLoc :=
  let P := realLaurentPaperGround A
  let fwd : ReducedRESAffineLoc P →+* DihedralAffineLoc :=
    IsLocalization.Away.lift (Retraction.reducedRESAffineClass P)
      (g := (algebraMap DihedralVariety.K DihedralAffineLoc).comp (ThetaAmbient A).toRingHom)
      (by
        change IsUnit (algebraMap DihedralVariety.K DihedralAffineLoc
          (ThetaAmbient A (Retraction.reducedRESAffineClass P)))
        rw [ThetaAmbient_reducedRESAffineClass A]
        exact IsLocalization.Away.algebraMap_isUnit dihedralAffineClass)
  let bwd : DihedralAffineLoc →+* ReducedRESAffineLoc P :=
    IsLocalization.Away.lift dihedralAffineClass
      (g := (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)).comp
        (ThetaAmbient A).symm.toRingHom)
      (by
        change IsUnit (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          ((ThetaAmbient A).symm dihedralAffineClass))
        have h : (ThetaAmbient A).symm dihedralAffineClass = Retraction.reducedRESAffineClass P := by
          rw [← ThetaAmbient_reducedRESAffineClass A, RingEquiv.symm_apply_apply]
        rw [h]
        exact IsLocalization.Away.algebraMap_isUnit (Retraction.reducedRESAffineClass P))
  have hfwd : ∀ y : ReducedRESRing P,
      fwd (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) y) =
        algebraMap DihedralVariety.K DihedralAffineLoc (ThetaAmbient A y) := fun y =>
    IsLocalization.Away.lift_eq (Retraction.reducedRESAffineClass P) _ y
  have hbwd : ∀ y : DihedralVariety.K,
      bwd (algebraMap DihedralVariety.K DihedralAffineLoc y) =
        algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) ((ThetaAmbient A).symm y) := fun y =>
    IsLocalization.Away.lift_eq dihedralAffineClass _ y
  RingEquiv.ofRingHom fwd bwd
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers dihedralAffineClass)
      apply RingHom.ext
      intro x
      change fwd (bwd (algebraMap DihedralVariety.K DihedralAffineLoc x)) =
        algebraMap DihedralVariety.K DihedralAffineLoc x
      rw [hbwd, hfwd, RingEquiv.apply_symm_apply])
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Retraction.reducedRESAffineClass P))
      apply RingHom.ext
      intro x
      change bwd (fwd (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x)) =
        algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x
      rw [hfwd, hbwd, RingEquiv.symm_apply_apply])

@[simp]
theorem ThetaAffineLocAmbient_algebraMap (A : PuiseuxAmbient)
    (x : ReducedRESRing (realLaurentPaperGround A)) :
    ThetaAffineLocAmbient A
        (algebraMap (ReducedRESRing (realLaurentPaperGround A))
          (ReducedRESAffineLoc (realLaurentPaperGround A)) x) =
      algebraMap DihedralVariety.K DihedralAffineLoc (ThetaAmbient A x) := by
  dsimp only [ThetaAffineLocAmbient]
  rw [RingEquiv.ofRingHom_apply]
  exact IsLocalization.Away.lift_eq _ _ x

@[simp]
theorem ThetaAffineLocAmbient_inv (A : PuiseuxAmbient) :
    ThetaAffineLocAmbient A (Retraction.reducedRESAffineInv (realLaurentPaperGround A)) =
      dihedralAffineInv := by
  let P := realLaurentPaperGround A
  have h1 := congrArg (ThetaAffineLocAmbient A) (Retraction.reducedRESAffineClass_mul_inv P)
  rw [map_mul, map_one, ThetaAffineLocAmbient_algebraMap, ThetaAmbient_reducedRESAffineClass A] at h1
  calc ThetaAffineLocAmbient A (Retraction.reducedRESAffineInv P)
      = 1 * ThetaAffineLocAmbient A (Retraction.reducedRESAffineInv P) := (one_mul _).symm
    _ = (dihedralAffineInv *
          algebraMap DihedralVariety.K DihedralAffineLoc dihedralAffineClass) *
          ThetaAffineLocAmbient A (Retraction.reducedRESAffineInv P) := by
            rw [mul_comm dihedralAffineInv, dihedralAffineClass_mul_inv]
    _ = dihedralAffineInv *
          (algebraMap DihedralVariety.K DihedralAffineLoc dihedralAffineClass *
            ThetaAffineLocAmbient A (Retraction.reducedRESAffineInv P)) := mul_assoc _ _ _
    _ = dihedralAffineInv := by rw [h1, mul_one]

/-- The `[𝔸]`-localized realization isomorphism `!K RES[[𝔸]^{-1}] ≃+* K^{δ̂} Var_ℝ[[𝔸]^{-1}]`
over `closedRealLaurentKummerGround`. -/
def ThetaAffineLoc :
    ReducedRESAffineLoc closedRealLaurentKummerGround.toPaperGround ≃+* DihedralAffineLoc :=
  ThetaAffineLocAmbient DiamondIntegral.Section8.Closed.ambient

@[simp]
theorem ThetaAffineLoc_algebraMap
    (x : ReducedRESRing closedRealLaurentKummerGround.toPaperGround) :
    ThetaAffineLoc
        (algebraMap (ReducedRESRing closedRealLaurentKummerGround.toPaperGround)
          (ReducedRESAffineLoc closedRealLaurentKummerGround.toPaperGround) x) =
      algebraMap DihedralVariety.K DihedralAffineLoc (Theta x) :=
  ThetaAffineLocAmbient_algebraMap DiamondIntegral.Section8.Closed.ambient x

@[simp]
theorem ThetaAffineLoc_inv :
    ThetaAffineLoc (Retraction.reducedRESAffineInv closedRealLaurentKummerGround.toPaperGround) =
      dihedralAffineInv :=
  ThetaAffineLocAmbient_inv DiamondIntegral.Section8.Closed.ambient

/-- The `[𝔸]`-localized forgetful-real-points homomorphism
`Ξ : K^{δ̂} Var_ℝ[[𝔸]^{-1}] →+* K RVar[[𝔸]^{-1}]`. -/
def XiAffineLoc : DihedralAffineLoc →+* KRVarAffineLoc :=
  IsLocalization.Away.lift dihedralAffineClass
    (g := (algebraMap KRVar KRVarAffineLoc).comp Xi)
    (IsLocalization.Away.algebraMap_isUnit krVarAffineClass)

@[simp]
theorem XiAffineLoc_algebraMap (x : DihedralVariety.K) :
    XiAffineLoc (algebraMap DihedralVariety.K DihedralAffineLoc x) =
      algebraMap KRVar KRVarAffineLoc (Xi x) :=
  IsLocalization.Away.lift_eq _ _ x

/-- The `[𝔸]`-localized trace realization homomorphism
`Θ_puR : !K RES_puR[[𝔸]^{-1}] →+* K RVar[[𝔸]^{-1}]` for any `PuiseuxAmbient A`. -/
def ThetaPuRAffineLocAmbient (A : PuiseuxAmbient) :
    ReducedRESTraceAffineLoc (realPuiseuxHenselianSubstructure A) →+* KRVarAffineLoc :=
  IsLocalization.Away.lift (reducedRESTraceAffineClass (realPuiseuxHenselianSubstructure A))
    (g := (algebraMap KRVar KRVarAffineLoc).comp (ThetaPuRAmbient A))
    (by
      change IsUnit (algebraMap KRVar KRVarAffineLoc
        (ThetaPuRAmbient A (reducedRESTraceAffineClass (realPuiseuxHenselianSubstructure A))))
      rw [reducedRESTraceAffineClass, ThetaPuRAmbient_quotient, ThetaAmbient_reducedRESAffineClass A]
      exact IsLocalization.Away.algebraMap_isUnit krVarAffineClass)

@[simp]
theorem ThetaPuRAffineLocAmbient_algebraMap (A : PuiseuxAmbient)
    (x : ReducedRESTraceRing (realPuiseuxHenselianSubstructure A)) :
    ThetaPuRAffineLocAmbient A
        (algebraMap (ReducedRESTraceRing (realPuiseuxHenselianSubstructure A))
          (ReducedRESTraceAffineLoc (realPuiseuxHenselianSubstructure A)) x) =
      algebraMap KRVar KRVarAffineLoc (ThetaPuRAmbient A x) :=
  IsLocalization.Away.lift_eq _ _ x

/-- The `[𝔸]`-localized trace realization homomorphism
`Θ_puR : !K RES_puR[[𝔸]^{-1}] →+* K RVar[[𝔸]^{-1}]` over `closedRealPuiseuxHenselianSubstructure`. -/
def ThetaPuRAffineLoc :
    ReducedRESTraceAffineLoc closedRealPuiseuxHenselianSubstructure →+* KRVarAffineLoc :=
  ThetaPuRAffineLocAmbient DiamondIntegral.Section8.Closed.ambient

/-- **`[𝔸]`-localized diagram (3.8) (general `PuiseuxAmbient`)**:
`Θ_{puR, loc} ∘ (−/R_puR) = Ξ_loc ∘ Θ_loc` on `!K RES[[𝔸]^{-1}]`. -/
theorem diagram_3_8_affineLoc_ambient (A : PuiseuxAmbient) :
    (ThetaPuRAffineLocAmbient A).comp
        (reducedRESAffineLocTraceHom (realPuiseuxHenselianSubstructure A)) =
      XiAffineLoc.comp (ThetaAffineLocAmbient A).toRingHom := by
  let P := realLaurentPaperGround A
  let M := realPuiseuxHenselianSubstructure A
  apply IsLocalization.ringHom_ext (Submonoid.powers (Retraction.reducedRESAffineClass P))
  apply RingHom.ext
  intro x
  change ThetaPuRAffineLocAmbient A
      (reducedRESAffineLocTraceHom M (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x)) =
    XiAffineLoc (ThetaAffineLocAmbient A (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x))
  rw [reducedRESAffineLocTraceHom_algebraMap, ThetaPuRAffineLocAmbient_algebraMap,
    ThetaAffineLocAmbient_algebraMap, XiAffineLoc_algebraMap, ThetaPuRAmbient_quotient]

/-- **`[𝔸]`-localized diagram (3.8)** over `closedRealLaurentKummerGround`. -/
theorem diagram_3_8_affineLoc :
    ThetaPuRAffineLoc.comp (reducedRESAffineLocTraceHom closedRealPuiseuxHenselianSubstructure) =
      XiAffineLoc.comp ThetaAffineLoc.toRingHom :=
  diagram_3_8_affineLoc_ambient DiamondIntegral.Section8.Closed.ambient

/-- **Remark 3.13 (`Vol^{δ̂}_g = Θ ∘ 𝔼_g ∘ ∫`, general `PuiseuxAmbient`)**:
the geometric (`𝔼_g`) equivariant volume homomorphism `K VF_* →+* K^{δ̂} Var_ℝ[[𝔸]^{-1}]`. -/
def VolDeltaGAmbient (A : PuiseuxAmbient) :
    GammaGroundVFGrothendieckRing (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ →+*
      DihedralAffineLoc :=
  ((ThetaAffineLocAmbient A).toRingHom.comp (retractionGOnQuotient (realLaurentPaperGround A))).comp
    (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom

/-- **Remark 3.13 (`Vol^ℝ_g = Ξ ∘ Vol^{δ̂}_g`, general `PuiseuxAmbient`)**:
the geometric (`𝔼_g`) real volume homomorphism `K VF_* →+* K RVar[[𝔸]^{-1}]`. -/
def VolRealGAmbient (A : PuiseuxAmbient) :
    GammaGroundVFGrothendieckRing (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ →+*
      KRVarAffineLoc :=
  XiAffineLoc.comp (VolDeltaGAmbient A)

/-- **Remark 3.13 (`Vol_{puR, g} = Θ_puR ∘ 𝔼_{g, puR} ∘ ∫_puR`, general `PuiseuxAmbient`)**:
the geometric (`𝔼_g`) real-Puiseux volume homomorphism `K VF_puR →+* K RVar[[𝔸]^{-1}]`. -/
def VolPuRGAmbient (A : PuiseuxAmbient) :
    TraceVFGrothendieckRing (realPuiseuxHenselianSubstructure A) →+* KRVarAffineLoc :=
  ((ThetaPuRAffineLocAmbient A).comp
      (retractionGM (realPuiseuxHenselianSubstructure A)
        (realPuiseuxHenselianSubstructure_hasDivisibleGamma A))).comp
    (traceVFIntegral (realPuiseuxHenselianSubstructure A)).toRingHom

/-- **Remark 3.13 (`Vol^ℝ_g = Vol_{puR, g} ∘ (−/F_puR)`, general `PuiseuxAmbient`)**:
the geometric (`𝔼_g`) variant of the volume factorization square. -/
theorem volume_trace_square_geometric_ambient (A : PuiseuxAmbient) :
    (VolPuRGAmbient A).comp (vfTraceRingHom (realPuiseuxHenselianSubstructure A)) =
      VolRealGAmbient A := by
  let M := realPuiseuxHenselianSubstructure A
  let hdiv := realPuiseuxHenselianSubstructure_hasDivisibleGamma A
  calc (VolPuRGAmbient A).comp (vfTraceRingHom M)
      = (ThetaPuRAffineLocAmbient A).comp
          (((retractionGM M hdiv).comp (traceVFIntegral M).toRingHom).comp (vfTraceRingHom M)) := by
          simp only [M, VolPuRGAmbient, RingHom.comp_assoc]
    _ = (ThetaPuRAffineLocAmbient A).comp
          ((reducedRESAffineLocTraceHom M).comp
            ((retractionGOnQuotient (realLaurentPaperGround A)).comp
              (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom)) := by
          rw [diagram_3_1_geometric_outer M hdiv]
    _ = ((ThetaPuRAffineLocAmbient A).comp (reducedRESAffineLocTraceHom M)).comp
          ((retractionGOnQuotient (realLaurentPaperGround A)).comp
            (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom) := by
          simp only [RingHom.comp_assoc]
    _ = (XiAffineLoc.comp (ThetaAffineLocAmbient A).toRingHom).comp
          ((retractionGOnQuotient (realLaurentPaperGround A)).comp
            (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom) := by
          rw [diagram_3_8_affineLoc_ambient A]
    _ = VolRealGAmbient A := by
          simp only [VolRealGAmbient, VolDeltaGAmbient, RingHom.comp_assoc]

/-- **Remark 3.13 (`Vol^{δ̂}_g : K VF_* →+* K^{δ̂} Var_ℝ[[𝔸]^{-1}]`)**:
the geometric (`𝔼_g`) equivariant volume operator over `closedRealLaurentKummerGround`. -/
def VolDeltaG :
    GammaGroundVFGrothendieckRing closedRealLaurentKummerGround.hc
        closedRealLaurentKummerGround.B_Γ →+*
      DihedralAffineLoc :=
  VolDeltaGAmbient DiamondIntegral.Section8.Closed.ambient

/-- **Remark 3.13 (`Vol^ℝ_g : K VF_* →+* K RVar[[𝔸]^{-1}]`)**:
the geometric (`𝔼_g`) real volume operator over `closedRealLaurentKummerGround`. -/
def VolRealG :
    GammaGroundVFGrothendieckRing closedRealLaurentKummerGround.hc
        closedRealLaurentKummerGround.B_Γ →+*
      KRVarAffineLoc :=
  VolRealGAmbient DiamondIntegral.Section8.Closed.ambient

theorem VolRealG_eq_XiAffineLoc_comp_VolDeltaG : VolRealG = XiAffineLoc.comp VolDeltaG := rfl

/-- **Remark 3.13 (`Vol_{puR, g} : K VF_puR →+* K RVar[[𝔸]^{-1}]`)**:
the geometric (`𝔼_g`) real-Puiseux volume operator over `closedRealPuiseuxHenselianSubstructure`. -/
def VolPuRG :
    TraceVFGrothendieckRing closedRealPuiseuxHenselianSubstructure →+* KRVarAffineLoc :=
  VolPuRGAmbient DiamondIntegral.Section8.Closed.ambient

/-- **Remark 3.13 (`Vol^ℝ_g = Vol_{puR, g} ∘ (−/F_puR)`)**:
the geometric (`𝔼_g`) volume factorization identity over `closedRealLaurentKummerGround`. -/
theorem volume_trace_square_geometric :
    VolPuRG.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure) = VolRealG :=
  volume_trace_square_geometric_ambient DiamondIntegral.Section8.Closed.ambient

/-- **Comparison of `Vol^{δ̂}_g` and `Vol^{δ̂}` (from Remark 2.8)**:
for every proper invariant object `A` of `VF_*` of dimension `n`,
`Vol^{δ̂}_g([A]) = Vol^{δ̂}([A]) · [𝔸]^{-n}` in `K^{δ̂} Var_ℝ[[𝔸]^{-1}]`. -/
theorem VolDeltaG_eq_VolDelta_mul_inv
    (A : GammaGroundFiniteVFObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ)
    (hA : IsProperInvariant closedRealLaurentKummerGround.toPaperGround A.domain.carrier)
    (n : ℕ)
    (hdim : letI := closedRealLaurentKummerGround.toPaperGround.valued;
      DiamondIntegral.Section2.vfDimension A.domain.carrier = (n : WithBot ℕ)) :
    VolDeltaG (of (gammaGroundVFSemiringClass A)) =
      algebraMap DihedralVariety.K DihedralAffineLoc (VolDelta (of (gammaGroundVFSemiringClass A))) *
        dihedralAffineInv ^ n := by
  change ThetaAffineLoc (retractionGOnQuotient closedRealLaurentKummerGround.toPaperGround
      (theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround
        (of (gammaGroundVFSemiringClass A)))) = _
  rw [remark_2_8 closedRealLaurentKummerGround.toPaperGround A hA n hdim,
    map_mul, map_pow, ThetaAffineLoc_algebraMap, ThetaAffineLoc_inv]
  rfl

/-! ### Part 3: Formula (3.9) for every monomial decomposition (Remark 3.13) -/

namespace Theta.Volumes

section RetractionBijectionInvariance

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]

/-- Multiplying an `RV[k]` object by `rvOneObj P` `m` times yields an `RV[k + m]` object. -/
def rvObjPowOne (P : PaperGround U) {k : ℕ} (X : GammaGroundRVObject P.hc P.B_Γ k) :
    (m : ℕ) → GammaGroundRVObject P.hc P.B_Γ (k + m)
  | 0 => X
  | m + 1 => (rvObjPowOne P X m).product (rvOneObj P)

theorem rvObjPowOne_class (P : PaperGround U) {k : ℕ} (X : GammaGroundRVObject P.hc P.B_Γ k)
    (m : ℕ) :
    gammaGroundRVSemiringClass (rvObjPowOne P X m) =
      gammaGroundRVSemiringClass X * (rvOneClass P) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    rfl
  | succ m ih =>
    change gammaGroundRVSemiringClass ((rvObjPowOne P X m).product (rvOneObj P)) = _
    rw [gammaGroundRVSemiringClass_product, ih, pow_succ, mul_assoc]

/-- The domain of `rvOneObj P` is a singleton, so `X.domain × (rvOneObj P).domain ≃ X.domain`. -/
def productRvOneDomainBijection (P : PaperGround U) {k : ℕ}
    (X : GammaGroundRVObject P.hc P.B_Γ k) :
    GammaGroundBijection (X.product (rvOneObj P)).domain X.domain := by
  let epack := (gammaGroundRVPackBijection X.domain (rvOneObj P).domain).symm
  have hone_uniq : ∀ a b : (rvOneObj P).domain, a = b := by
    intro a b
    obtain ⟨u, hu⟩ := a.property
    obtain ⟨v, hv⟩ := b.property
    have huv : u = v := Subtype.ext (funext fun i => Fin.elim0 i)
    subst huv
    exact Subtype.ext (hu.symm.trans hv)
  have hone_nonempty : Nonempty (rvOneObj P).domain := by
    let u₀ : (RVObject.unit P.B_Γ.real).domain := ⟨Fin.elim0, Set.mem_univ _⟩
    exact ⟨⟨((rvRightTagMap (RVObject.unit P.B_Γ.real).domain 0).toFun u₀).val, ⟨u₀, rfl⟩⟩⟩
  let b₀ : (rvOneObj P).domain := Classical.choice hone_nonempty
  let pr : GammaGroundBijection (X.domain.prod (rvOneObj P).domain) X.domain :=
    { map := GammaGroundMap.prodFst X.domain (rvOneObj P).domain
      bijective := by
        constructor
        · intro p q hpq
          apply Subtype.ext
          apply Prod.ext
          · exact congrArg Subtype.val hpq
          · exact congrArg Subtype.val
              (hone_uniq ⟨p.val.2, p.property.2⟩ ⟨q.val.2, q.property.2⟩)
        · intro x
          exact ⟨⟨(x.val, b₀.val), ⟨x.property, b₀.property⟩⟩, Subtype.ext rfl⟩ }
  exact pr.comp epack

/-- Inductively, `rvObjPowOne P X m` has a domain definably bijective to `X.domain`. -/
def rvObjPowOneDomainBijection (P : PaperGround U) {k : ℕ}
    (X : GammaGroundRVObject P.hc P.B_Γ k) :
    (m : ℕ) → GammaGroundBijection (rvObjPowOne P X m).domain X.domain
  | 0 => GammaGroundBijection.id X.domain
  | m + 1 => (rvObjPowOneDomainBijection P X m).comp
      (productRvOneDomainBijection P (rvObjPowOne P X m))

/-- Two `RV`-objects (possibly of different degrees `k, n`) with definably bijective domains
satisfy `[X] · [1]^n = [Y] · [1]^k` in `K₊RV[*]`. -/
theorem rvClass_mul_one_pow_eq (P : PaperGround U) {k n : ℕ}
    (X : GammaGroundRVObject P.hc P.B_Γ k) (Y : GammaGroundRVObject P.hc P.B_Γ n)
    (e : GammaGroundBijection X.domain Y.domain) :
    gammaGroundRVSemiringClass X * (rvOneClass P) ^ n =
      gammaGroundRVSemiringClass Y * (rvOneClass P) ^ k := by
  rw [← rvObjPowOne_class P X n, ← rvObjPowOne_class P Y k]
  let bij : GammaGroundBijection (rvObjPowOne P X n).domain (rvObjPowOne P Y k).domain :=
    (rvObjPowOneDomainBijection P Y k).symm.comp (e.comp (rvObjPowOneDomainBijection P X n))
  exact PositiveGrothendieck.of_iso (gammaGroundRVSemiringPresentation P.hc P.B_Γ)
    ⟨Nat.add_comm k n, ⟨bij⟩⟩

/-- `retractionB P` is invariant under arbitrary definable bijections of domains (even across
different degrees `k, n`). -/
theorem retractionB_eq_of_domainBijection (P : PaperGround U) {k n : ℕ}
    (X : GammaGroundRVObject P.hc P.B_Γ k) (Y : GammaGroundRVObject P.hc P.B_Γ n)
    (e : GammaGroundBijection X.domain Y.domain) :
    retractionB P (of (gammaGroundRVSemiringClass X)) =
      retractionB P (of (gammaGroundRVSemiringClass Y)) := by
  have h := congrArg (fun z => retractionB P (ofRingHom z)) (rvClass_mul_one_pow_eq P X Y e)
  simp only [map_mul, map_pow] at h
  change retractionB P (of (gammaGroundRVSemiringClass X)) *
      retractionB P (of (rvOneClass P)) ^ n =
    retractionB P (of (gammaGroundRVSemiringClass Y)) *
      retractionB P (of (rvOneClass P)) ^ k at h
  rw [remark_2_11_retractionB_one P, one_pow, one_pow, mul_one, mul_one] at h
  exact h

/-- `retractionG P` scales by `[𝔸]^{n - k}` under a definable bijection between an `RV[k]` object
and an `RV[n]` object. -/
theorem retractionG_eq_of_domainBijection (P : PaperGround U) {k n : ℕ}
    (X : GammaGroundRVObject P.hc P.B_Γ k) (Y : GammaGroundRVObject P.hc P.B_Γ n)
    (e : GammaGroundBijection X.domain Y.domain) :
    retractionG P (of (gammaGroundRVSemiringClass X)) =
      retractionG P (of (gammaGroundRVSemiringClass Y)) *
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (Retraction.reducedRESAffineClass P)) ^ n *
        (Retraction.reducedRESAffineInv P) ^ k := by
  have h := congrArg (fun z => retractionG P (ofRingHom z)) (rvClass_mul_one_pow_eq P X Y e)
  simp only [map_mul, map_pow] at h
  change retractionG P (of (gammaGroundRVSemiringClass X)) *
      retractionG P (of (rvOneClass P)) ^ n =
    retractionG P (of (gammaGroundRVSemiringClass Y)) *
      retractionG P (of (rvOneClass P)) ^ k at h
  rw [remark_2_11_retractionG_one P] at h
  have hcancel :
      (Retraction.reducedRESAffineInv P) ^ n *
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (Retraction.reducedRESAffineClass P)) ^ n = 1 := by
    rw [← mul_pow, mul_comm, Retraction.reducedRESAffineClass_mul_inv, one_pow]
  calc retractionG P (of (gammaGroundRVSemiringClass X))
      = retractionG P (of (gammaGroundRVSemiringClass X)) *
          ((Retraction.reducedRESAffineInv P) ^ n *
            (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
              (Retraction.reducedRESAffineClass P)) ^ n) := by rw [hcancel, mul_one]
    _ = (retractionG P (of (gammaGroundRVSemiringClass X)) *
          (Retraction.reducedRESAffineInv P) ^ n) *
          (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
            (Retraction.reducedRESAffineClass P)) ^ n := (mul_assoc _ _ _).symm
    _ = (retractionG P (of (gammaGroundRVSemiringClass Y)) *
          (Retraction.reducedRESAffineInv P) ^ k) *
          (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
            (Retraction.reducedRESAffineClass P)) ^ n := by rw [h]
    _ = _ := by ring

end RetractionBijectionInvariance

end Theta.Volumes

/-- **Remark 3.13, equation (3.9) (general `PuiseuxAmbient`, `MonomialDecomposition` form)**:
for any definable `W ⊆ (RV^×)^n` over `S = ℝ((t))` and any monomial decomposition
`h_{M_i}(U_i) = V_i × I_i^♯` of `W`,
`(Θ ∘ 𝔼_b)([W]) = ∑_i χ_b(I_i) · Θ([V_i]) · [𝔾_m]^{ℓ_i}` in `K^{δ̂} Var_ℝ`. -/
theorem formula_3_9_ambient (A : PuiseuxAmbient) {n : ℕ}
    {W : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVUnitSpace (M := A.N) n)}
    (D : MonomialDecomposition (realLaurentPaperGround A) W) :
    ThetaAmbient A
        (retractionB (realLaurentPaperGround A)
          (of (gammaGroundRVSemiringClass
            (Monomial.rvUnitObject (realLaurentPaperGround A) W)))) =
      ∑ i : Fin D.size,
        (chiB (realLaurentPaperGround A)
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralVariety.K) *
          ThetaAmbient A
            (reducedRESClass (realLaurentPaperGround A) (D.pieces i).residueRESObject) *
          dihedralTorusClass ^ (D.pieces i).freeDim := by
  rw [retractionB_monomialDecomposition_eq_sum (realLaurentPaperGround A) D,
    map_sum (ThetaAmbient A)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_intCast, map_pow,
    (ThetaAmbient_reducedRESTorusClass A).1]
  rfl

/-- **Remark 3.13, equation (3.9) (general `PuiseuxAmbient`, arbitrary `𝐔 ∈ RV[k]`)**:
for any object `𝐔 ∈ RV[k]` over `S = ℝ((t))` whose domain is definably bijective to a definable
`W ⊆ (RV^×)^n` and any monomial decomposition `h_{M_i}(U_i) = V_i × I_i^♯` of `W`,
`(Θ ∘ 𝔼_b)([𝐔]) = ∑_i χ_b(I_i) · Θ([V_i]) · [𝔾_m]^{ℓ_i}` in `K^{δ̂} Var_ℝ`. -/
theorem formula_3_9_of_bijection_ambient (A : PuiseuxAmbient) {k n : ℕ}
    (U : GammaGroundRVObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    {W : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVUnitSpace (M := A.N) n)}
    (e : GammaGroundBijection U.domain (Monomial.rvUnitObject (realLaurentPaperGround A) W).domain)
    (D : MonomialDecomposition (realLaurentPaperGround A) W) :
    ThetaAmbient A (retractionB (realLaurentPaperGround A) (of (gammaGroundRVSemiringClass U))) =
      ∑ i : Fin D.size,
        (chiB (realLaurentPaperGround A)
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralVariety.K) *
          ThetaAmbient A
            (reducedRESClass (realLaurentPaperGround A) (D.pieces i).residueRESObject) *
          dihedralTorusClass ^ (D.pieces i).freeDim := by
  rw [Theta.Volumes.retractionB_eq_of_domainBijection (realLaurentPaperGround A) U _ e]
  exact formula_3_9_ambient A D

/-- **Remark 3.13, equation (3.9) (monomial decomposition formula for `Θ ∘ 𝔼_b`)**:
over `S = ℝ((t))` (`closedRealLaurentKummerGround`), for any definable `W ⊆ (RV^×)^n` and any
monomial decomposition `D` (`h_{M_i}(U_i) = V_i × I_i^♯`),
`(Θ ∘ 𝔼_b)([W]) = ∑_i χ_b(I_i) · Θ([V_i]) · [𝔾_m]^{ℓ_i}` in `K^{δ̂} Var_ℝ`. -/
theorem formula_3_9 {n : ℕ}
    {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    (D : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W) :
    Theta (retractionB closedRealLaurentKummerGround.toPaperGround
        (of (gammaGroundRVSemiringClass
          (Monomial.rvUnitObject closedRealLaurentKummerGround.toPaperGround W)))) =
      ∑ i : Fin D.size,
        (chiB closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralVariety.K) *
          Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (D.pieces i).residueRESObject) *
          dihedralTorusClass ^ (D.pieces i).freeDim :=
  formula_3_9_ambient DiamondIntegral.Section8.Closed.ambient D

/-- **Remark 3.13, equation (3.9) (general `𝐔 ∈ RV[k]` over `closedRealLaurentKummerGround`)**:
for any `𝐔 ∈ RV[k]` with domain definably bijective to `W ⊆ (RV^×)^n` and any monomial
decomposition `D` of `W`, `(Θ ∘ 𝔼_b)([𝐔]) = ∑_i χ_b(I_i) · Θ([V_i]) · [𝔾_m]^{ℓ_i}`. -/
theorem formula_3_9_of_bijection {k n : ℕ}
    (U : GammaGroundRVObject closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ k)
    {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    (e : GammaGroundBijection U.domain
      (Monomial.rvUnitObject closedRealLaurentKummerGround.toPaperGround W).domain)
    (D : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W) :
    Theta (retractionB closedRealLaurentKummerGround.toPaperGround
        (of (gammaGroundRVSemiringClass U))) =
      ∑ i : Fin D.size,
        (chiB closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralVariety.K) *
          Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (D.pieces i).residueRESObject) *
          dihedralTorusClass ^ (D.pieces i).freeDim :=
  formula_3_9_of_bijection_ambient DiamondIntegral.Section8.Closed.ambient U e D

/-- **Remark 3.13 (independence of the monomial decomposition in equation (3.9))**:
any two monomial decompositions `D₁, D₂` of the same definable set `W ⊆ (RV^×)^n` produce the
exact same sum `∑_i χ_b(I_i) · Θ([V_i]) · [𝔾_m]^{ℓ_i}` in `K^{δ̂} Var_ℝ`. -/
theorem formula_3_9_indep {n : ℕ}
    {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    (D₁ D₂ : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W) :
    (∑ i : Fin D₁.size,
        (chiB closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D₁.pieces i).gamma))) : DihedralVariety.K) *
          Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (D₁.pieces i).residueRESObject) *
          dihedralTorusClass ^ (D₁.pieces i).freeDim) =
      ∑ j : Fin D₂.size,
        (chiB closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D₂.pieces j).gamma))) : DihedralVariety.K) *
          Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (D₂.pieces j).residueRESObject) *
          dihedralTorusClass ^ (D₂.pieces j).freeDim :=
  (formula_3_9 D₁).symm.trans (formula_3_9 D₂)

/-- **Remark 3.13, geometric (`𝔼_g`) variant of equation (3.9) (general `PuiseuxAmbient`)**:
for any definable `W ⊆ (RV^×)^n` and any monomial decomposition `D` of `W`,
`(Θ ∘ 𝔼_g)([W]) = ∑_i χ_g(I_i) · Θ([V_i]) · [𝔾_m]^{ℓ_i} · [𝔸]^{-n}` in
`K^{δ̂} Var_ℝ[[𝔸]^{-1}]`. -/
theorem formula_3_9_geometric_ambient (A : PuiseuxAmbient) {n : ℕ}
    {W : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVUnitSpace (M := A.N) n)}
    (D : MonomialDecomposition (realLaurentPaperGround A) W) :
    ThetaAffineLocAmbient A
        (retractionG (realLaurentPaperGround A)
          (of (gammaGroundRVSemiringClass
            (Monomial.rvUnitObject (realLaurentPaperGround A) W)))) =
      ∑ i : Fin D.size,
        (chiG (realLaurentPaperGround A)
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralAffineLoc) *
          algebraMap DihedralVariety.K DihedralAffineLoc
            (ThetaAmbient A
              (reducedRESClass (realLaurentPaperGround A) (D.pieces i).residueRESObject)) *
          (algebraMap DihedralVariety.K DihedralAffineLoc dihedralTorusClass) ^ (D.pieces i).freeDim *
          dihedralAffineInv ^ n := by
  rw [retractionG_monomialDecomposition_eq_sum (realLaurentPaperGround A) D,
    map_sum (ThetaAffineLocAmbient A)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_mul, map_intCast, map_pow, map_pow,
    Retraction.resToReducedRESAffineLoc, RingHom.comp_apply,
    ThetaAffineLocAmbient_algebraMap, ThetaAffineLocAmbient_algebraMap,
    ThetaAffineLocAmbient_inv, (ThetaAmbient_reducedRESTorusClass A).1,
    (D.pieces i).m_add_freeDim]
  rfl

/-- **Remark 3.13, geometric (`𝔼_g`) variant of equation (3.9) for arbitrary `𝐔 ∈ RV[k]`**:
for any `𝐔 ∈ RV[k]` with domain definably bijective to `W ⊆ (RV^×)^n` and any monomial
decomposition `D` of `W`,
`(Θ ∘ 𝔼_g)([𝐔]) = ∑_i χ_g(I_i) · Θ([V_i]) · [𝔾_m]^{ℓ_i} · [𝔸]^{-k}` in
`K^{δ̂} Var_ℝ[[𝔸]^{-1}]`. -/
theorem formula_3_9_geometric_of_bijection_ambient (A : PuiseuxAmbient) {k n : ℕ}
    (U : GammaGroundRVObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    {W : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVUnitSpace (M := A.N) n)}
    (e : GammaGroundBijection U.domain (Monomial.rvUnitObject (realLaurentPaperGround A) W).domain)
    (D : MonomialDecomposition (realLaurentPaperGround A) W) :
    ThetaAffineLocAmbient A
        (retractionG (realLaurentPaperGround A) (of (gammaGroundRVSemiringClass U))) =
      ∑ i : Fin D.size,
        (chiG (realLaurentPaperGround A)
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralAffineLoc) *
          algebraMap DihedralVariety.K DihedralAffineLoc
            (ThetaAmbient A
              (reducedRESClass (realLaurentPaperGround A) (D.pieces i).residueRESObject)) *
          (algebraMap DihedralVariety.K DihedralAffineLoc dihedralTorusClass) ^ (D.pieces i).freeDim *
          dihedralAffineInv ^ k := by
  rw [Theta.Volumes.retractionG_eq_of_domainBijection (realLaurentPaperGround A) U _ e,
    map_mul, map_mul, map_pow, map_pow, ThetaAffineLocAmbient_algebraMap,
    ThetaAmbient_reducedRESAffineClass A, ThetaAffineLocAmbient_inv,
    formula_3_9_geometric_ambient A D, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcancel : dihedralAffineInv ^ n *
      (algebraMap DihedralVariety.K DihedralAffineLoc dihedralAffineClass) ^ n = 1 := by
    rw [← mul_pow, mul_comm, dihedralAffineClass_mul_inv, one_pow]
  let c : DihedralAffineLoc :=
    (chiG (realLaurentPaperGround A)
        (of (gammaGroundGammaSemiringClass
          (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralAffineLoc) *
      algebraMap DihedralVariety.K DihedralAffineLoc
        (ThetaAmbient A
          (reducedRESClass (realLaurentPaperGround A) (D.pieces i).residueRESObject)) *
      (algebraMap DihedralVariety.K DihedralAffineLoc dihedralTorusClass) ^ (D.pieces i).freeDim
  calc c * dihedralAffineInv ^ n *
        (algebraMap DihedralVariety.K DihedralAffineLoc dihedralAffineClass) ^ n *
        dihedralAffineInv ^ k
      = c * (dihedralAffineInv ^ n *
          (algebraMap DihedralVariety.K DihedralAffineLoc dihedralAffineClass) ^ n) *
          dihedralAffineInv ^ k := by ring
    _ = c * dihedralAffineInv ^ k := by rw [hcancel, mul_one]

/-- **Remark 3.13, geometric (`𝔼_g`) variant of equation (3.9)** over
`closedRealLaurentKummerGround`. -/
theorem formula_3_9_geometric {n : ℕ}
    {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    (D : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W) :
    ThetaAffineLoc (retractionG closedRealLaurentKummerGround.toPaperGround
        (of (gammaGroundRVSemiringClass
          (Monomial.rvUnitObject closedRealLaurentKummerGround.toPaperGround W)))) =
      ∑ i : Fin D.size,
        (chiG closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralAffineLoc) *
          algebraMap DihedralVariety.K DihedralAffineLoc
            (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
              (D.pieces i).residueRESObject)) *
          (algebraMap DihedralVariety.K DihedralAffineLoc dihedralTorusClass) ^ (D.pieces i).freeDim *
          dihedralAffineInv ^ n :=
  formula_3_9_geometric_ambient DiamondIntegral.Section8.Closed.ambient D

/-- **Remark 3.13, geometric (`𝔼_g`) variant of equation (3.9) for arbitrary `𝐔 ∈ RV[k]`** over
`closedRealLaurentKummerGround`. -/
theorem formula_3_9_geometric_of_bijection {k n : ℕ}
    (U : GammaGroundRVObject closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ k)
    {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    (e : GammaGroundBijection U.domain
      (Monomial.rvUnitObject closedRealLaurentKummerGround.toPaperGround W).domain)
    (D : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W) :
    ThetaAffineLoc (retractionG closedRealLaurentKummerGround.toPaperGround
        (of (gammaGroundRVSemiringClass U))) =
      ∑ i : Fin D.size,
        (chiG closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundGammaSemiringClass
              (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralAffineLoc) *
          algebraMap DihedralVariety.K DihedralAffineLoc
            (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
              (D.pieces i).residueRESObject)) *
          (algebraMap DihedralVariety.K DihedralAffineLoc dihedralTorusClass) ^ (D.pieces i).freeDim *
          dihedralAffineInv ^ k :=
  formula_3_9_geometric_of_bijection_ambient DiamondIntegral.Section8.Closed.ambient U e D

end MotivicMilnor.Section3
