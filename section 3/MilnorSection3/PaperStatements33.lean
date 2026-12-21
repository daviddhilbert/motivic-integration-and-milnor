import MilnorSection3.Theta.Remark210
import MilnorSection3.Zeta.ThetaSpecialization
import MilnorSection3.Zeta.RealRadiusIdeal

/-!
# Paper statements for Section 3.3 (Piecewise retraction to `RES`) and Remark 2.10

This module collects the paper statements of Subsection 3.3 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin), in the numbering of the revised text, together with Remark 2.10
(which belongs to Section 2 of the paper and requires the equivariant realization homomorphism `Θ`
constructed in Subsection 3.3). Every theorem is proved by direct reference to existing
declarations in `MilnorSection3`.

## Conventions

* Following `MilnorSection2`, the paper's additive value group `Γ` is written multiplicatively as
  `Values.Gamma`, so `v(t) = 1 > 0` corresponds to `1 < closedRealLaurentKummerGround.tGamma`
  (`uniformizerValue Closed.ambient`), the lattice `m⁻¹ℤ` is `InLattice π m`, positive integers
  `n ∈ ℤ⁺ = Γ⁺(ℝ((t)))` are powers `tGamma ^ (n : ℕ)`, the constant volume form `0` is `1`, a
  constant integer form `z ∈ ℤ` is `π ^ z`, and rational exponents are converted via `ratValue π`.
* In `DihedralVariety.Object` (complexified `ℝ`-varieties equipped with good `δ̂`-actions), affine
  neighbourhoods of `δ̂`-orbits replace quasi-projectivity, and `K RVar` is presented as the
  quotient `KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ`.
* Monomial decompositions in `MilnorSection2` are stated for definable subsets `W ⊆ (RV^×)^n` with
  nonzero `RV`-coordinates; arbitrary objects of `RV[k]` are covered in formula (3.9) through a
  definable bijection with such a `W`, and `WeightedMonomialDecomposition` in formula (3.11) uses a
  two-level index `(j, i)` (first the corrected-weight contraction partition, then the monomial
  decomposition of each part).
* The counting homomorphism `h_m`, Laurent evaluation `η`, formula (3.11), the lattice-fibre
  formula, the vanishing on `J_var ∩ K^♮_m μRV^db[*]`, Remark 3.14, and Lemma 3.15 are established
  in `MilnorSection3/Zeta/` for an arbitrary coefficient homomorphism `θ : !K RES →+* R` with a unit
  `L = θ([𝔸])` (`eta`, `hm`, `formula_3_11`, `hm_lattice_fibre_formula`, `naturalRing`, `etaHm`,
  `lemma_8_3_real`, `remark_3_14_constant_natural`, `remark_3_14_integral_mem_natural_image`,
  `remark_3_14_evaluation`, `remark_3_14_wellDefined`, `thetaLocalization`, `lemma_3_15`). The
  statements below present the paper's specializations to `Θ` (`ThetaSpecialization.lean`).
* The `[𝔸]`-localizations `DihedralAffineLoc` (`Theta/Volumes.lean`) and
  `DihedralAffineLocalization` (`Zeta/ThetaLocalization.lean`) are both
  `Localization.Away dihedralAffineClass`. For `K RVar`, `KRVarAffineLoc` (`Theta/Volumes.lean`)
  localizes at `krVarAffineClass = Xi dihedralAffineClass`, while `RealAffineLocalization`
  (`Zeta/ThetaLocalization.lean`) localizes at `realAffineClass = XiR [𝔸¹_ℝ]`; the two localized
  elements are equal by `Xi_dihedralAffineClass`.
* On the remark that `[A[m; β]] [𝔸]^{-m ∑ β}` fails to be independent of `β` in the unreduced ring
  `K RES_m[[𝔸]^{-1}]`, the formalization proves the underlying non-isomorphism `L_γ ≇ L_0` for
  `γ ∉ ℤ` (`valueLine_not_isomorphic_zero`, and even the non-existence of a definable bijection over
  `ℝ((t))`), while the non-equality in `K RES_m[[𝔸]^{-1}]` itself is not formalized.

## Definitions recorded by reference

* **Real Kummer coordinates, `δ̂`-actions, and real points**: `realPosKummerRoot`,
  `realNegKummerRoot`, `signFlipLinearEquiv`, `puCPoints`, `puRPoints`, `kummerCoordPuCEquiv`,
  `kummerCoordPuCEquivComplex`, `kummerCoordPuREquiv`, `kummerCoordPuREquivReal`,
  `kummerCoordComplexImage`, `deltaNWeightedAction`, `deltaHatWeightedAction`,
  `deltaHatRVAction`, `deltaHatRVTupleAction`, `closedPuiseuxRVConj`
  (`MilnorSection3/KummerReal.lean`).
* **The equivariant realization isomorphism `Θ` (equation (3.6))**: `ThetaAmbient`, `Theta`,
  `enlargeRESAmbient`, `enlargeRES`, `complexThetaAmbient`, `complexTheta`, `reducedRESClass`,
  `ambientFramedObject`, `kummerCoordDihedralObject`, `kummerCoordComplexImageAt`,
  `realKummerRootOf`, `valueLineRESObject`, `puncturedValueLineRESObject`
  (`MilnorSection3/Theta/Theta.lean`).
* **Real constructible classes and `Θ_puR` (equation (3.7), diagram (3.8))**:
  `Variety.constructibleClass`, `RealConstructible.value`, `realConstructibleClass`, `realDomain`,
  `realObject`, `kummerCoordRealImage` (`MilnorSection3/Theta/RealPoints.lean`), `ThetaPuRAmbient`,
  `ThetaPuR` (`MilnorSection3/Theta/ThetaPuR.lean`).
* **Volume operators and `[𝔸]`-localizations (Remark 3.13)**: `VolDeltaAmbient`, `VolRealAmbient`,
  `VolPuRAmbient`, `VolDelta`, `VolReal`, `VolPuR`, `dihedralTorusClass`, `krVarAffineClass`,
  `DihedralAffineLoc`, `dihedralAffineInv`, `KRVarAffineLoc`, `krVarAffineInv`,
  `ThetaAffineLocAmbient`, `ThetaAffineLoc`, `XiAffineLoc`, `ThetaPuRAffineLocAmbient`,
  `ThetaPuRAffineLoc`, `VolDeltaGAmbient`, `VolRealGAmbient`, `VolPuRGAmbient`, `VolDeltaG`,
  `VolRealG`, `VolPuRG` (`MilnorSection3/Theta/Volumes.lean`), and `dihedralAffineClass`,
  `realAffineClass`, `DihedralAffineLocalization`, `RealAffineLocalization`, `dihedralAffineUnit`,
  `realAffineUnit`, `thetaToDihedralLocalization`, `localizedTheta`, `localizedXi`,
  `thetaToRealLocalization` (`MilnorSection3/Zeta/ThetaLocalization.lean`).
* **Puiseux polynomials, Laurent evaluation `η` (equation (3.10)), counting homomorphisms `h_m`,
  and natural subrings**: `PuiseuxPolynomial`, `PuiseuxPolynomial.ofLaurent`,
  `PuiseuxPolynomial.laurentSubring`, `PuiseuxPolynomial.integerPart` (in
  `DiamondIntegral.Section8`), `RealLattice.latticeDomain`, `RealLattice.latticeFibre`,
  `RealLattice.fibreChart`, `RealLattice.weights` (`MilnorSection3/Zeta/RealLattice.lean`),
  `WeightedMonomialDecomposition`, `RealHmFormula.latticeValues`, `RealHmFormula.valueFinset`
  (`MilnorSection3/Zeta/RealHmFormula.lean`), `hm` (`MilnorSection3/Zeta/RealHm.lean`), `eta`,
  `naturalRing`, `etaHm`, `naturalRingAll` (`MilnorSection3/Zeta/RealHmNatural.lean`),
  `RealHmLocalized.naturalQuotientMap`, `remark_3_14_evaluation`
  (`MilnorSection3/Zeta/RealHmLocalized.lean`), `etaTheta`, `hmTheta`, `naturalRingTheta`,
  `etaHmTheta`, `naturalRingAllTheta`, `remark_3_14_evaluationTheta`, `integralAtZeroTheta`
  (`MilnorSection3/Zeta/ThetaSpecialization.lean`).
* **Finite-level subcategories `RES_m`, truncations `A[m; β]`, and `Ã[m]`**: `RESm`,
  `RealRESm.onLattice`, `RealRESm.valueLineDefSet`, `RealRESm.valueLineObject`
  (`MilnorSection3/Zeta/RealRESm.lean`), `RealValueLines.line`, `RealValueLines.reduced_line`
  (`MilnorSection3/Zeta/RealValueLines.lean`), `realTruncObjectSigned`, `realTruncRESObject`,
  `normalizedTruncClassSigned`, `Atilde` (`MilnorSection3/Zeta/RealSignedTruncation.lean`),
  `RealLift.zeroFormObject` (`MilnorSection3/Zeta/RealLift.lean`), `thetaLocalization`,
  `RealLemma315.integralAtZero`, `RealLemma315.zeroFormAtCutoff`
  (`MilnorSection3/Zeta/RealLemma315.lean`).
* **Remark 2.10 (descended diamond retraction `𝔼^◇`)**: `diamondRetractionOnQuotient`
  (`MilnorSection3/Theta/Remark210.lean`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory LaurentPolynomial
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondLift DiamondIntegral.Section6.DiamondSurjectivity
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2
open MotivicMilnor.Section3

namespace MotivicMilnor.Section3.Paper

/-! ### Opening of Section 3.3: the equivariant realization homomorphism `Θ` (equation (3.6)) -/

/-- **Opening of Section 3.3 and equation (3.6) (the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ`)**:

Over the real Laurent ground `S = ℝ((t))` in the saturated Puiseux ambient:
1. Kummer coordinates define a ring isomorphism `Θ : !K RES ≃+* K^{δ̂} Var_ℝ` (also uniformly for
   every `PuiseuxAmbient A` as `ThetaAmbient A`), compatible after forgetting the real structure
   with parameter enlargement to `ℂ((t))` and the complex equivariant comparison `complexTheta`.
2. For each level `N ≥ 1`, the positive real `N`-th root `r_N = rv(t^{1/N})` lies in `RV(puR)`, is
   fixed by complex conjugation `c`, and is compatible across divisible levels `N ∣ M`.
3. Under Kummer coordinates `g_{r_N}`, the Galois action of `δ̂` on `(∏_j L_{a_j/N})(puC)` is the
   pullback along `δ̂ → δ_N` of the diagonal `δ_N`-action where `σ ∈ μ̂` acts by `x_j ↦ σ_N^{a_j} x_j`
   and `c` acts by coordinatewise complex conjugation. For every `ℝ((t))`-definable `U`, the image
   `g_{r_N}(U(puC)) ⊆ ℂ^n` is constructible and invariant under this `δ̂`-action.
4. On any `U ∈ RES` contained in `∏_j L_{a_j/N}`, `Θ([U])` equals the `K^{δ̂} Var_ℝ`-class of
   `g_{r_N}(U(puC))` with this diagonal `δ̂`-action; every `U ∈ RES` splits into finitely many
   pairwise-disjoint definable pieces at a common level `N` whose classes sum to `Θ([U])`.
5. Independence of the real `N`-th root and of the level `N`:
   * when `N` is even, replacing `t^{1/N}` by `-t^{1/N}` changes Kummer coordinates by the sign
     flips `x_j ↦ (-1)^{a_j} x_j`, which commute with the `δ_N`-action, leaving the constructible
     class unchanged already in `K^{♭, δ̂} Var_ℝ`; the same holds for any real `N`-th root
     `τ ∈ puR` of `t`, giving the same generator formula for `Θ([U])`;
   * replacing `(N, a)` by a larger level `M` (`N ∣ M`) with weights `b_j = a_j · (M / N)` leaves
     the Kummer coordinates, the `δ̂`-action, and the raw constructible class unchanged, and more
     generally any two presentations `(N, a)` and `(M, b)` with `a_j / N = b_j / M` yield the same
     class in `K^{♭, δ̂} Var_ℝ`.
6. The residue line `L_{a/N}` maps in `K^{♭, δ̂} Var_ℝ` to `𝔸^1_ℂ` with the linear action
   `x ↦ σ_N^a x`, and `L_{a/N} \ {0} = (a/N)^♯` maps to `𝔾_m` with the same linear action. The raw
   difference between the images of `(a/N)^♯` and `𝔾_m = 0^♯` lies in the linear-action ideal (3.2);
   hence in `K^{δ̂} Var_ℝ` we have `Θ([L_{a/N}]) = [𝔸]`, `Θ([L_{a/N} \ {0}]) = [𝔾_m] = [𝔸] - 1`,
   `Θ([𝔾_m]) = [𝔾_m]`, and `Θ([𝔸]) = [𝔸]`.

Lean form: the working category of dihedral varieties uses affine neighbourhoods of `δ̂`-orbits in
place of quasi-projectivity, and `Θ` is constructed directly as a `RingEquiv`. -/
theorem section_3_3_theta :
    (Nonempty (ReducedRESRing closedRealLaurentKummerGround.toPaperGround ≃+* DihedralVariety.K) ∧
      (∀ A : PuiseuxAmbient,
        Nonempty (ReducedRESRing (realLaurentPaperGround A) ≃+* DihedralVariety.K)) ∧
      forgetReal.comp Theta.toRingHom = complexTheta.toRingHom.comp enlargeRES ∧
      (∀ A : PuiseuxAmbient,
        forgetReal.comp (ThetaAmbient A).toRingHom =
          (complexThetaAmbient A).toRingHom.comp (enlargeRESAmbient A))) ∧
    ((∀ N : ℕ+,
        (realPosKummerRoot N).val ∈
            vfFieldRVImage (ambientRealPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient) ∧
          closedPuiseuxRVConj ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩ =
            ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩) ∧
      (∀ {N M : ℕ+}, (N : ℕ) ∣ (M : ℕ) →
        (realPosKummerRoot M).val ^ ((M : ℕ) / (N : ℕ)) = (realPosKummerRoot N).val)) ∧
    ((∀ {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (g : deltaHat)
        (u : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a)),
        let gu : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
          ⟨(g • (⟨u.val, u.property.2⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints n)).val,
            (deltaHatRVTupleAction_mem_puCPoints_iff
              ⟨valueLineProductSet closedRealLaurentKummerGround N a,
                (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
                  (rawRVSpace n) _).mpr
                  (valueLineProductSet_definable closedRealLaurentKummerGround N a)⟩
              g ⟨u.val, u.property.2⟩).mpr u.property⟩
        kummerCoordPuCEquivComplex N a gu =
          deltaNWeightedAction N a (deltaHatProj N g) (kummerCoordPuCEquivComplex N a u)) ∧
      (∀ {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
        (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)),
        (∀ g : deltaN N, ∀ x : Fin n → ℂ,
          deltaNWeightedAction N a g x ∈ kummerCoordComplexImage N a D.carrier ↔
            x ∈ kummerCoordComplexImage N a D.carrier) ∧
        (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ))).Invariant
          (complexSpectrumExtension (kummerCoordComplexImage N a D.carrier)
            (kummerCoordComplexImage_definable N a D)))) ∧
    ((∀ {k : ℕ}
        (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k)
        (N : ℕ+) (a : Fin U.obj.arity → ℤ)
        (_ : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a),
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U) =
          qDelta (DihedralVariety.constructibleClass
            (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
            (complexSpectrumExtension (kummerCoordComplexImage N a U.obj.domain.carrier)
              (kummerCoordComplexImage_definable N a U.obj.domain))
            (complexSpectrumExtension_constructible _ _)
            (kummerCoordComplexImage_dihedral_invariant N a U.obj.domain))) ∧
      (∀ (A : PuiseuxAmbient) {k : ℕ}
        (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
        (N : ℕ+) (a : Fin U.obj.arity → ℤ)
        (_ : U.obj.domain.carrier ⊆ valueLineProductSet (realLaurentKummerGround A) N a),
        ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U) =
          qDelta (DihedralConstructible.geometricValue (ambientFramedObject A U N a))) ∧
      (∀ {k : ℕ}
        (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k),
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
                (kummerCoordComplexImage_dihedral_invariant N (a i) (pieces i))))) ∧
    ((∀ {n : ℕ} (N : ℕ+) (hN : Even (N : ℕ)) (a : Fin n → ℤ),
        (∀ (u : ValueLineProduct closedRealLaurentKummerGround N a) (j : Fin n),
          kummerCoord closedRealLaurentKummerGround N a (realNegKummerRoot N hN) u j =
            (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j) *
              kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) u j) ∧
        (∀ (g : deltaN N) (x : Fin n → ℂ),
          signFlipLinearEquiv a (deltaNWeightedAction N a g x) =
            deltaNWeightedAction N a g (signFlipLinearEquiv a x)) ∧
        (∀ D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
            (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n),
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
              (kummerCoordComplexImage_dihedral_invariant N a D))) ∧
      (∀ {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (τ : RealPuiseux)
        (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val)
        (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)),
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
            (kummerCoordComplexImage_dihedral_invariant N a D)) ∧
      (∀ {k : ℕ}
        (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k)
        (N : ℕ+) (a : Fin U.obj.arity → ℤ)
        (_ : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
        (τ : RealPuiseux) (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val),
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U) =
          qDelta (DihedralVariety.constructibleClass
            (DihedralVariety.diagonalObject (fun j => (a j : ℚ) / (N : ℕ)))
            (complexSpectrumExtension
              (kummerCoordComplexImageAt N a (realKummerRootOf N τ hτ) U.obj.domain.carrier)
              (kummerCoordComplexImageAt_realRoot_definable N a τ hτ U.obj.domain))
            (complexSpectrumExtension_constructible _ _)
            (kummerCoordComplexImageAt_realRoot_dihedral_invariant N a τ hτ U.obj.domain))) ∧
      (∀ {n : ℕ} (N M : ℕ+) (hdiv : (N : ℕ) ∣ (M : ℕ)) (a : Fin n → ℤ),
        (∀ u : ValueLineProduct closedRealLaurentKummerGround N a,
          kummerCoord closedRealLaurentKummerGround M
              (fun j => a j * Int.ofNat ((M : ℕ) / (N : ℕ))) (realPosKummerRoot M)
              (valueLineProductCast closedRealLaurentKummerGround N M hdiv a u) =
            kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) u) ∧
        (∀ (g : deltaHat) (x : Fin n → ℂ),
          deltaHatWeightedAction M (fun j => a j * Int.ofNat ((M : ℕ) / (N : ℕ))) g x =
            deltaHatWeightedAction N a g x) ∧
        (∀ D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
            (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n),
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
              (kummerCoordComplexImage_dihedral_invariant N a D))) ∧
      (∀ {n : ℕ} (N M : ℕ+) (a b : Fin n → ℤ)
        (_ : ∀ j, (a j : ℚ) / (N : ℕ) = (b j : ℚ) / (M : ℕ))
        (D : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)),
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
            (kummerCoordComplexImage_dihedral_invariant M b D))) ∧
    ((∀ (N : ℕ+) (a : ℤ),
        reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (puncturedValueLineRESObject N a) =
          reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (Retraction.nativeGammaFibreRESObject closedRealLaurentKummerGround.toPaperGround
              (rationalValue closedRealLaurentKummerGround ((a : ℚ) / (N : ℕ)))
              (rationalValue_definable_B_Γ closedRealLaurentKummerGround a N)) ∧
        DihedralConstructible.geometricValue
            (kummerCoordDihedralObject N (fun _ : Fin 1 => a) (valueLineRESObject N a).obj.domain) =
          DihedralVariety.cls
            (DihedralVariety.linearObject
              (DihedralVariety.GoodLinearAction.diagonal N (fun _ : Fin 1 => a))) ∧
        DihedralConstructible.geometricValue
            (kummerCoordDihedralObject N (fun _ : Fin 1 => a)
              (puncturedValueLineRESObject N a).obj.domain) =
          DihedralVariety.cls (DihedralVariety.puncturedDiagonalLine ((a : ℚ) / (N : ℕ))) ∧
        DihedralConstructible.geometricValue
            (kummerCoordDihedralObject N (fun _ : Fin 1 => a)
              (puncturedValueLineRESObject N a).obj.domain) -
          DihedralConstructible.geometricValue
            (kummerCoordDihedralObject 1 (fun _ : Fin 1 => (0 : ℤ))
              (puncturedValueLineRESObject 1 0).obj.domain) ∈
          DihedralVariety.linearIdeal ∧
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (valueLineRESObject N a)) =
          DihedralVariety.clsK
            (DihedralVariety.linearObject
              (DihedralVariety.GoodLinearAction.diagonal N (fun _ : Fin 1 => a))) ∧
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (valueLineRESObject N a)) =
          DihedralVariety.clsK (DihedralVariety.affineTrivial 1) ∧
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (puncturedValueLineRESObject N a)) =
          DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine ((a : ℚ) / (N : ℕ))) ∧
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (puncturedValueLineRESObject N a)) =
          DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine 0) ∧
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
            (puncturedValueLineRESObject N a)) =
          DihedralVariety.clsK (DihedralVariety.affineTrivial 1) - 1) ∧
      (Theta (Retraction.reducedRESTorusClass closedRealLaurentKummerGround.toPaperGround) =
          DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine 0) ∧
        Theta (Retraction.reducedRESTorusClass closedRealLaurentKummerGround.toPaperGround) =
          DihedralVariety.clsK (DihedralVariety.affineTrivial 1) - 1 ∧
        Theta (Retraction.reducedRESAffineClass closedRealLaurentKummerGround.toPaperGround) =
          DihedralVariety.clsK (DihedralVariety.affineTrivial 1)) ∧
      (∀ A : PuiseuxAmbient,
        ThetaAmbient A (Retraction.reducedRESTorusClass (realLaurentPaperGround A)) =
            dihedralTorusClass ∧
          ThetaAmbient A (Retraction.reducedRESTorusClass (realLaurentPaperGround A)) =
            dihedralAffineClass - 1 ∧
          ThetaAmbient A (Retraction.reducedRESAffineClass (realLaurentPaperGround A)) =
            dihedralAffineClass)) :=
  ⟨⟨⟨Theta⟩, fun A => ⟨ThetaAmbient A⟩, Theta_forgetReal, ThetaAmbient_forgetReal⟩,
   ⟨fun N => ⟨realPosKummerRoot_mem_puR N, closedPuiseuxRVConj_fixes_realPosKummerRoot N⟩,
    fun hdiv => realPosKummerRoot_compatible hdiv⟩,
   ⟨fun N a g u => kummerCoord_deltaHat_action N a g u,
    fun N a D => ⟨kummerCoordComplexImage_deltaN_invariant N a D,
      kummerCoordComplexImage_dihedral_invariant N a D⟩⟩,
   ⟨fun U N a hs => Theta_frame U N a hs,
    fun A {_} U N a hs => ThetaAmbient_frame A U N a hs,
    fun U => Theta_eq_sum_kummerCoord U⟩,
   ⟨fun N hN a => ⟨(kummerCoord_realNegKummerRoot N hN a).1,
      signFlipLinearEquiv_commutes_deltaN N a,
      kummerCoordClass_negRoot N hN a⟩,
    fun N a τ hτ D => kummerCoordClass_indep_realRoot N a τ hτ D,
    fun U N a hs τ hτ => Theta_frame_realRoot U N a hs τ hτ,
    fun N M hdiv a => ⟨kummerCoord_realPos_change_level N M hdiv a,
      deltaHatWeightedAction_change_level N M hdiv a,
      kummerCoordClass_change_level N M hdiv a⟩,
    fun N M a b hab D => kummerCoordClass_change_presentation N M a b hab D⟩,
   ⟨fun N a => ⟨puncturedValueLineRESObject_class_eq_gammaFibre N a,
      kummerCoord_valueLine_raw N a,
      kummerCoord_puncturedValueLine_raw N a,
      fibreRelation_mem_linearIdeal N a,
      (Theta_valueLineRESObject N a).1,
      (Theta_valueLineRESObject N a).2,
      (Theta_puncturedValueLineRESObject N a).1,
      (Theta_puncturedValueLineRESObject N a).2.1,
      (Theta_puncturedValueLineRESObject N a).2.2⟩,
    ⟨Theta_reducedRESTorusClass.1, Theta_reducedRESTorusClass.2, Theta_reducedRESAffineClass⟩,
    fun A => ⟨(ThetaAmbient_reducedRESTorusClass A).1,
      (ThetaAmbient_reducedRESTorusClass A).2,
      ThetaAmbient_reducedRESAffineClass A⟩⟩⟩

/-! ### Remark 3.12 (bijectivity of `Θ`, `Ξ(Θ([U])) = [g_r(U(puR))]`, `Θ_puR`, and diagram (3.8)) -/

/-- **Remark 3.12, equation (3.7), and diagram (3.8)**:

1. `Θ : !K RES → K^{δ̂} Var_ℝ` is injective and surjective (hence bijective), both in the fixed
   saturated Puiseux ambient (`Theta`) and for any `PuiseuxAmbient A` (`ThetaAmbient A`).
2. For `U ∈ RES` contained in `∏_j L_{a_j/N}`, the same Kummer coordinates with `t^{1/N} ∈ puR`
   carry `U(puR)` onto the real locus `g_r(U(puC)) ∩ ℝ^n`, and `Ξ(Θ([U])) = [g_r(U(puR))]` in
   `K RVar` (`Xi_Theta_frame`, `Xi_ThetaAmbient_frame`).
3. In `RES_puR`, `Ξ(Θ([U]))` is invariant under isomorphisms of `U(puR)`, via the two facts:
   * replacing `U` by a definable subset `U' ⊆ U` containing `U(puR)` preserves `U'(puR) = U(puR)`
     and `Ξ(Θ([U'])) = Ξ(Θ([U]))`;
   * any `RES_puR[k]`-morphism `f : U(puR) ⟶ V(puR)` extends to a definable bijection
     `F : U' ⟶ V'` between definable subsets `U' ⊆ U` (containing `U(puR)`) and `V' ⊆ V`
     (containing `V(puR)`), giving `Θ([U']) = Θ([V'])` and `Ξ(Θ([U])) = Ξ(Θ([V]))`.
4. Consequently the trace ideal `R_puR` lies in `ker (Ξ ∘ Θ)`, and `[U(puR)] ↦ Ξ(Θ([U]))` induces a
   ring homomorphism `Θ_puR : !K RES_puR →+* K RVar` (equation (3.7)) uniquely determined by the
   commutativity of diagram (3.8), `Θ_puR ∘ Ξ_puR = Ξ ∘ Θ`, evaluating on framed generators to
   `[g_r(U(puR))]`. Because `Θ` and `Ξ` are surjective, `Θ_puR` is surjective (no injectivity is
   claimed).

Lean form: in clause (1), surjectivity of `Θ` is proved via finite invariant diagonal affine
presentations and Kummer descent rather than via quasi-projective quotients `X / μ_n`. In clauses
(2)–(4), `K RVar` is presented as `KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ` and the class of
`g_r(U(puR))` is `realConstructibleClass`. -/
theorem remark_3_12 :
    ((Function.Injective Theta ∧ Function.Surjective Theta ∧ Function.Bijective Theta) ∧
      (∀ A : PuiseuxAmbient,
        Function.Injective (ThetaAmbient A) ∧
          Function.Surjective (ThetaAmbient A) ∧
          Function.Bijective (ThetaAmbient A))) ∧
    ((∀ {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
        (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
        (_ : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a),
        kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N)
            (puRPoints U.carrier) =
          kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N)
            (puCPoints U.carrier) ∩ closedRealResiduePoints n ∧
        kummerCoordComplexImage N a (puRPoints U.carrier) =
          kummerCoordComplexImage N a U.carrier ∩
            {x : Fin n → ℂ | ∀ j, x j ∈ Complex.ofRealHom.fieldRange} ∧
        kummerCoordRealImage N a U.carrier =
          kummerCoordPuREquivReal N a ''
            {u : puRPoints (valueLineProductSet closedRealLaurentKummerGround N a) |
              u.val ∈ U.carrier}) ∧
      (∀ {k : ℕ}
        (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k)
        (N : ℕ+) (a : Fin U.obj.arity → ℤ)
        (_ : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a),
        Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) =
          realConstructibleClass (kummerCoordRealImage N a U.obj.domain.carrier)
            (kummerCoordRealImage_isAlgConstructible N a U.obj.domain)) ∧
      (∀ (A : PuiseuxAmbient) {k : ℕ}
        (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
        (N : ℕ+) (a : Fin U.obj.arity → ℤ)
        (_ : U.obj.domain.carrier ⊆ valueLineProductSet (realLaurentKummerGround A) N a),
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) =
          realConstructibleClass (realDomain (ambientFramedObject A U N a))
            (realDomain_isAlgConstructible (ambientFramedObject A U N a)))) ∧
    ((∀ {k : ℕ}
        (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k)
        (U' : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) U.obj.arity))
        (hsub : U'.carrier ⊆ U.obj.domain.carrier)
        (_ : closedRealPuiseuxHenselianSubstructure.rvTrace U.obj.domain.carrier ⊆ U'.carrier),
        closedRealPuiseuxHenselianSubstructure.rvTrace U'.carrier =
            closedRealPuiseuxHenselianSubstructure.rvTrace U.obj.domain.carrier ∧
          Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
              (U.restrict U' hsub))) =
            Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U))) ∧
      (∀ {k : ℕ}
        (U V : GammaGroundRESObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k)
        (f : closedRealPuiseuxHenselianSubstructure.resTraceObj U ⟶
          closedRealPuiseuxHenselianSubstructure.resTraceObj V),
        ∃ (U' : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
            (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) U.obj.arity))
          (V' : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
            (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) V.obj.arity))
          (hU'_sub : U'.carrier ⊆ U.obj.domain.carrier)
          (hV'_sub : V'.carrier ⊆ V.obj.domain.carrier)
          (hU'_tr : closedRealPuiseuxHenselianSubstructure.rvTrace U.obj.domain.carrier ⊆ U'.carrier)
          (_ : closedRealPuiseuxHenselianSubstructure.rvTrace V.obj.domain.carrier ⊆ V'.carrier)
          (F : U.restrict U' hU'_sub ⟶ V.restrict V' hV'_sub),
          (∀ a : (closedRealPuiseuxHenselianSubstructure.resTraceObj U).obj.carrier,
            (F.hom.map ⟨a.val, hU'_tr a.property⟩).val = (f.hom.toEquiv a).val) ∧
          Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
              (U.restrict U' hU'_sub)) =
            Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
              (V.restrict V' hV'_sub)) ∧
          Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) =
            Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround V)))) ∧
    ((∀ A : PuiseuxAmbient,
        reducedRESTraceIdeal (realPuiseuxHenselianSubstructure A) ≤
          RingHom.ker (Xi.comp (ThetaAmbient A).toRingHom)) ∧
      ThetaPuR.comp (reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure) =
        Xi.comp Theta.toRingHom ∧
      (∀ f : ReducedRESTraceRing closedRealPuiseuxHenselianSubstructure →+* KRVar,
        f.comp (reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure) =
          Xi.comp Theta.toRingHom → f = ThetaPuR) ∧
      Function.Surjective ThetaPuR ∧
      (∀ {k : ℕ}
        (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k)
        (N : ℕ+) (a : Fin U.obj.arity → ℤ)
        (_ : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a),
        ThetaPuR (reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure
            (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) =
          realConstructibleClass (kummerCoordRealImage N a U.obj.domain.carrier)
            (kummerCoordRealImage_isAlgConstructible N a U.obj.domain) ∧
        ThetaPuR (resTraceToReducedRESTrace closedRealPuiseuxHenselianSubstructure
            (of (traceRESSemiringClass (closedRealPuiseuxHenselianSubstructure.resTraceObj U)))) =
          realConstructibleClass (kummerCoordRealImage N a U.obj.domain.carrier)
            (kummerCoordRealImage_isAlgConstructible N a U.obj.domain)) ∧
      (∀ A : PuiseuxAmbient,
        (ThetaPuRAmbient A).comp (reducedRESTraceQuotient (realPuiseuxHenselianSubstructure A)) =
            Xi.comp (ThetaAmbient A).toRingHom ∧
          (∀ f : ReducedRESTraceRing (realPuiseuxHenselianSubstructure A) →+* KRVar,
            f.comp (reducedRESTraceQuotient (realPuiseuxHenselianSubstructure A)) =
              Xi.comp (ThetaAmbient A).toRingHom → f = ThetaPuRAmbient A) ∧
          Function.Surjective (ThetaPuRAmbient A))) :=
  ⟨⟨⟨Theta_injective, Theta_surjective, Theta_bijective⟩,
    fun A => ⟨ThetaAmbient_injective A, ThetaAmbient_surjective A, ThetaAmbient_bijective A⟩⟩,
   ⟨fun N a U hU => ⟨(remark_3_12_kummerCoord_realPoints N a U hU).2.1,
      (remark_3_12_kummerCoord_realPoints N a U hU).2.2,
      kummerCoordRealImage_eq_image_puR N a U.carrier⟩,
    fun U N a hs => Xi_Theta_frame U N a hs,
    fun A {_} U N a hs => Xi_ThetaAmbient_frame A U N a hs⟩,
   ⟨fun U U' hsub htr => Xi_Theta_shrink_restrict U U' hsub htr,
    fun U V f => remark_3_12_morphism_restriction U V f⟩,
   ⟨traceIdeal_le_ker_Xi_ThetaAmbient,
    diagram_3_8,
    ThetaPuR_unique,
    ThetaPuR_surjective,
    fun U N a hs => ThetaPuR_frame U N a hs,
    fun A => ⟨diagram_3_8_ambient A, ThetaPuRAmbient_unique A, ThetaPuRAmbient_surjective A⟩⟩⟩

/-! ### Remark 3.13 (volume operators, `𝔼_g` variants, and formula (3.9)) -/

/-- **Remark 3.13 and equation (3.9) (volume operators and monomial retraction formula)**:

1. Appending diagram (3.8) to diagram (3.1) for `M = puR` yields the bounded (`𝔼_b`) volume
   operators `Vol^{δ̂} = Θ ∘ 𝔼_b ∘ ∫ : K VF_* →+* K^{δ̂} Var_ℝ`,
   `Vol^ℝ = Ξ ∘ Vol^{δ̂} : K VF_* →+* K RVar`, and
   `Vol_puR = Θ_puR ∘ 𝔼_{b, puR} ∘ ∫_puR : K VF_puR →+* K RVar`, satisfying
   `Vol^ℝ = Vol_puR ∘ (−/F_puR)` (both over `closedRealLaurentKummerGround` and for any
   `PuiseuxAmbient A`).
2. Equation (3.9): for any definable `W ⊆ (RV^×)^n` (and any `𝐔 ∈ RV[k]` definably bijective to
   such a `W`) and any monomial decomposition `h_{M_i}(U_i) = V_i × I_i^♯`,
   `(Θ ∘ 𝔼_b)([𝐔]) = ∑_i χ_b(I_i) · Θ([V_i]) · [𝔾_m]^{ℓ_i}` in `K^{δ̂} Var_ℝ`, independent of the
   chosen monomial decomposition.
3. Replacing `𝔼_b` by `𝔼_g` and inverting `[𝔸]` yields the `[𝔸]`-localized diagram (3.8) and the
   geometric volume operators `Vol^{δ̂}_g = Θ_loc ∘ 𝔼_g ∘ ∫`, `Vol^ℝ_g = Ξ_loc ∘ Vol^{δ̂}_g`, and
   `Vol_{puR, g} = Θ_{puR, loc} ∘ 𝔼_{g, puR} ∘ ∫_puR` satisfying
   `Vol^ℝ_g = Vol_{puR, g} ∘ (−/F_puR)`, the dimension-shift comparison
   `Vol^{δ̂}_g([A]) = Vol^{δ̂}([A]) · [𝔸]^{-n}` on proper invariant `A` of dimension `n`, and the
   `𝔼_g` variant of formula (3.9) with factor `[𝔸]^{-k}`.

Lean form: `MonomialDecomposition` is formulated on `W ⊆ (RV^×)^n` (nonzero `RV`-coordinates), so
general `𝐔 ∈ RV[k]` are handled via a definable bijection with `W`. For `K RVar[[𝔸]^{-1}]`, the
`𝔼_g` operators localize at `krVarAffineClass = Xi dihedralAffineClass`. -/
theorem remark_3_13 :
    ((VolDelta =
        (Theta.toRingHom.comp
            (retractionBOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
          (theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom ∧
      VolReal = Xi.comp VolDelta ∧
      VolPuR =
        (ThetaPuR.comp
            (retractionBM closedRealPuiseuxHenselianSubstructure
              closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma)).comp
          (traceVFIntegral closedRealPuiseuxHenselianSubstructure).toRingHom ∧
      VolPuR.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure) = VolReal ∧
      (∀ A : PuiseuxAmbient,
        (VolPuRAmbient A).comp (vfTraceRingHom (realPuiseuxHenselianSubstructure A)) =
          VolRealAmbient A)) ∧
    ((∀ {n : ℕ}
        {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
        (D : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W),
        Theta (retractionB closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundRVSemiringClass
              (Monomial.rvUnitObject closedRealLaurentKummerGround.toPaperGround W)))) =
          ∑ i : Fin D.size,
            (chiB closedRealLaurentKummerGround.toPaperGround
                (of (gammaGroundGammaSemiringClass
                  (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralVariety.K) *
              Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
                (D.pieces i).residueRESObject) *
              dihedralTorusClass ^ (D.pieces i).freeDim) ∧
      (∀ {k n : ℕ}
        (U : GammaGroundRVObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k)
        {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
        (_ : GammaGroundBijection U.domain
          (Monomial.rvUnitObject closedRealLaurentKummerGround.toPaperGround W).domain)
        (D : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W),
        Theta (retractionB closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundRVSemiringClass U))) =
          ∑ i : Fin D.size,
            (chiB closedRealLaurentKummerGround.toPaperGround
                (of (gammaGroundGammaSemiringClass
                  (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralVariety.K) *
              Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
                (D.pieces i).residueRESObject) *
              dihedralTorusClass ^ (D.pieces i).freeDim) ∧
      (∀ {n : ℕ}
        {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
        (D₁ D₂ : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W),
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
              dihedralTorusClass ^ (D₂.pieces j).freeDim)) ∧
    (ThetaPuRAffineLoc.comp
          (reducedRESAffineLocTraceHom closedRealPuiseuxHenselianSubstructure) =
        XiAffineLoc.comp ThetaAffineLoc.toRingHom ∧
      VolDeltaG =
        (ThetaAffineLoc.toRingHom.comp
            (retractionGOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
          (theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom ∧
      VolRealG = XiAffineLoc.comp VolDeltaG ∧
      VolPuRG =
        (ThetaPuRAffineLoc.comp
            (retractionGM closedRealPuiseuxHenselianSubstructure
              closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma)).comp
          (traceVFIntegral closedRealPuiseuxHenselianSubstructure).toRingHom ∧
      VolPuRG.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure) = VolRealG ∧
      (∀ A : PuiseuxAmbient,
        (VolPuRGAmbient A).comp (vfTraceRingHom (realPuiseuxHenselianSubstructure A)) =
          VolRealGAmbient A) ∧
      (∀ (A : GammaGroundFiniteVFObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ),
        IsProperInvariant closedRealLaurentKummerGround.toPaperGround A.domain.carrier →
        ∀ (n : ℕ),
          (letI := closedRealLaurentKummerGround.toPaperGround.valued
           DiamondIntegral.Section2.vfDimension A.domain.carrier = (n : WithBot ℕ)) →
          VolDeltaG (of (gammaGroundVFSemiringClass A)) =
            algebraMap DihedralVariety.K DihedralAffineLoc
                (VolDelta (of (gammaGroundVFSemiringClass A))) *
              dihedralAffineInv ^ n) ∧
      (∀ {n : ℕ}
        {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
        (D : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W),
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
              (algebraMap DihedralVariety.K DihedralAffineLoc dihedralTorusClass) ^
                (D.pieces i).freeDim *
              dihedralAffineInv ^ n) ∧
      (∀ {k n : ℕ}
        (U : GammaGroundRVObject closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ k)
        {W : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
          (rawRVUnitSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
        (_ : GammaGroundBijection U.domain
          (Monomial.rvUnitObject closedRealLaurentKummerGround.toPaperGround W).domain)
        (D : MonomialDecomposition closedRealLaurentKummerGround.toPaperGround W),
        ThetaAffineLoc (retractionG closedRealLaurentKummerGround.toPaperGround
            (of (gammaGroundRVSemiringClass U))) =
          ∑ i : Fin D.size,
            (chiG closedRealLaurentKummerGround.toPaperGround
                (of (gammaGroundGammaSemiringClass
                  (GammaGroundGammaObject.single (D.pieces i).gamma))) : DihedralAffineLoc) *
              algebraMap DihedralVariety.K DihedralAffineLoc
                (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround
                  (D.pieces i).residueRESObject)) *
              (algebraMap DihedralVariety.K DihedralAffineLoc dihedralTorusClass) ^
                (D.pieces i).freeDim *
              dihedralAffineInv ^ k))) :=
  ⟨⟨rfl, VolReal_eq_Xi_comp_VolDelta, rfl, volume_trace_square, volume_trace_square_ambient⟩,
   ⟨fun D => formula_3_9 D,
    fun {_ _} U {_} e D => formula_3_9_of_bijection U e D,
    fun D₁ D₂ => formula_3_9_indep D₁ D₂⟩,
   ⟨diagram_3_8_affineLoc, rfl, VolRealG_eq_XiAffineLoc_comp_VolDeltaG, rfl,
    volume_trace_square_geometric, volume_trace_square_geometric_ambient,
    VolDeltaG_eq_VolDelta_mul_inv,
    fun D => formula_3_9_geometric D,
    fun {_ _} U {_} e D => formula_3_9_geometric_of_bijection U e D⟩⟩

/-! ### `R[T^ℚ]`, `η` (3.10), `h_m` and formula (3.11), natural subrings, and `(P_Γ)` -/

/-- **Section 3.3, equations (3.10)–(3.11) (`R[T^ℚ]`, `η`, `h_m`, natural subrings, and `(P_Γ)`)**:

1. For every commutative ring `R`, the Laurent polynomial ring `R[T, T^{-1}]` embeds injectively
   into the Puiseux polynomial ring `R[T^ℚ] = AddMonoidAlgebra R ℚ`. Over
   `K^{δ̂} Var_ℝ[[𝔸]^{-1}]`, the Laurent evaluation homomorphism `η` of equation (3.10) (`etaTheta`)
   sends `T` to `[𝔸]`.
2. For any measured `RV`-chart over `ℝ((t))` with nonzero `RV`-coordinates, the fibres of the
   corrected weight `ω_f` on `vrv`-fibres are uniformly finite (`correctedWeight_fibres_finite`),
   yielding a finite definable partition on each piece of which `ω_f` `vrv`-contracts and a
   weighted monomial decomposition (`weightedMonomialDecomposition_exists`) whose lattice value sets
   `D_{i, m} = D_i ∩ (m⁻¹ℤ)^n` are finite (`RealHmFormula.latticeValues_finite`), as is the set of
   corrected weights on the `m`-lattice (`RealLattice.latticeWeights_finite`).
3. For every `m ∈ ℤ^+`, the ring homomorphism
   `h_m : K μRV^db[*] →+* K^{δ̂} Var_ℝ[[𝔸]^{-1}][T^ℚ]` (`hmTheta m`) satisfies both:
   * formula (3.11):
     `h_m([𝐔]) = ∑_{j, i} Θ([V_{j,i}]) [𝔾_m]^{ℓ_{j,i}} ∑_{γ ∈ D_{j,i,m}} T^{-m σ_{j,i}(γ)}`;
   * the decomposition-free lattice-fibre formula (Forey–Yin, Lemma 8.2):
     `h_m([𝐔]) = ∑_w Θ([U^{(m)}_w]) T^{-m w}`.
4. On the `m`-th natural subring `K^♮_m μRV^db[*] = h_m⁻¹(K^{δ̂} Var_ℝ[[𝔸]^{-1}][T, T^{-1}])`
   (`naturalRingTheta m`), the composite `η ∘ h_m : K^♮_m μRV^db[*] →+* K^{δ̂} Var_ℝ[[𝔸]^{-1}]`
   (`etaHmTheta m`) agrees with `etaTheta` on Laurent preimages and vanishes on
   `J_var ∩ K^♮_m μRV^db[*]` (Forey–Yin, Lemma 8.3).
5. The ideal `(P_Γ)` of `K μRV^db[*]` over `S = ℝ((t))` is generated by the elements `P_γ` with
   `γ ∈ ℤ^+ = Γ^+(ℝ((t)))`.

Lean form: stated with `Θ` (`thetaToDihedralLocalization`, `hmTheta`, `etaTheta`, `etaHmTheta`),
writing the canonical map `K^{δ̂} Var_ℝ → K^{δ̂} Var_ℝ[[𝔸]^{-1}]` explicitly as `algebraMap`;
general-`θ` versions are recorded in `MilnorSection3/Zeta/RealHm*.lean`. In clause (2),
`WeightedMonomialDecomposition` assumes nonzero `RV`-coordinates (`Proper u`) and indexes pieces by
`(j, i)`. In clause (5), additive `n ∈ ℤ^+` corresponds to the multiplicative power
`closedRealLaurentKummerGround.tGamma ^ (n : ℕ)`. -/
theorem section_3_3_hm_and_natural_subrings :
    ((∀ (R : Type*) [CommRing R], Function.Injective (PuiseuxPolynomial.ofLaurent R)) ∧
      etaTheta (LaurentPolynomial.T 1) =
        algebraMap DihedralVariety.K DihedralAffineLocalization dihedralAffineClass) ∧
    ((∀ (P : PuiseuxAmbient) {k : ℕ} (a : RVMeasuredCharts.Chart (RealLattice.B P) k),
        (∀ u ∈ a.domain, Proper u) →
        (∃ N : ℕ, ∀ γ : Fin a.arity → Values.Gamma (M := P.N),
          let S := a.correctedWeight '' {u | u ∈ a.domain ∧ ∀ i, codeValue (u i) = γ i}
          S.Finite ∧ S.ncard ≤ N) ∧
        Nonempty (WeightedMonomialDecomposition P a)) ∧
      (∀ (P : PuiseuxAmbient) {k : ℕ} {a : RVMeasuredCharts.Chart (RealLattice.B P) k}
        (D : WeightedMonomialDecomposition P a) (i : RealHmFormula.PieceIndex D)
        (_ : RVMeasuredBounds.DomainBounded a) (m : ℕ+),
        (RealHmFormula.latticeValues D i m).Finite) ∧
      (∀ (P : PuiseuxAmbient) {k : ℕ}
        (a : RVBoundedCharts.BoundedChart (RealLattice.B P) k) (m : ℕ+),
        (a.correctedWeight '' RealLattice.latticeDomain P a.toChart m).Finite)) ∧
    ((∀ (m : ℕ+) {k : ℕ}
        (U : RVBoundedCharts.BoundedChart closedRealLaurentKummerGround.toPaperGround.BT k)
        (D : WeightedMonomialDecomposition DiamondIntegral.Section8.Closed.ambient
          (RealHm.promoteBounded DiamondIntegral.Section8.Closed.ambient U).toChart),
        hmTheta m (RVBoundedRing.objectClass U) =
          ∑ j, ∑ i,
            AddMonoidAlgebra.single 0
                (algebraMap DihedralVariety.K DihedralAffineLocalization
                  (Theta (Retraction.resToReducedRES closedRealLaurentKummerGround.toPaperGround
                      (Section3RESClassCuts.ordinaryClass
                        ((D.decompositions j).pieces i).residueRESObject)) *
                    DihedralVariety.clsK (DihedralVariety.puncturedDiagonalLine 0) ^
                      ((D.decompositions j).pieces i).freeDim)) *
              ∑ γ ∈ RealHmFormula.valueFinset D ⟨j, i⟩
                  (RealHm.promoteBounded DiamondIntegral.Section8.Closed.ambient U).domain_bounded m,
                AddMonoidAlgebra.single
                  (-(m : ℚ) *
                    ratValue (uniformizerValue DiamondIntegral.Section8.Closed.ambient)
                      (D.sigma j i γ))
                  (1 : DihedralAffineLocalization)) ∧
      (∀ (m : ℕ+) {k : ℕ}
        (U : RVBoundedCharts.BoundedChart closedRealLaurentKummerGround.toPaperGround.BT k),
        let U' := RealHm.promoteBounded DiamondIntegral.Section8.Closed.ambient U
        hmTheta m (RVBoundedRing.objectClass U) =
          ∑ w ∈ RealLattice.weights DiamondIntegral.Section8.Closed.ambient U'.toChart
              U'.domain_bounded m,
            AddMonoidAlgebra.single
              (-(m : ℚ) *
                ratValue (uniformizerValue DiamondIntegral.Section8.Closed.ambient) w)
              (algebraMap DihedralVariety.K DihedralAffineLocalization
                (Theta (nativeRESChartClass
                  (RealLattice.fibreChart DiamondIntegral.Section8.Closed.ambient
                    U'.toChart U'.domain_bounded m w)))))) ∧
    ((∀ (m : ℕ+) (x : naturalRingTheta m) (a : DihedralAffineLocalization[T;T⁻¹]),
        hmTheta m x = PuiseuxPolynomial.ofLaurent DihedralAffineLocalization a →
        etaHmTheta m x = etaTheta a) ∧
      (∀ (m : ℕ+) (x : naturalRingTheta m),
        (x : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround) ∈
          relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround →
        etaHmTheta m x = 0)) ∧
    radiusIdeal closedRealLaurentPaperGround =
      Ideal.span (Set.range fun n : ℕ+ =>
        pGamma closedRealLaurentPaperGround (closedRealLaurentKummerGround.tGamma ^ (n : ℕ))
          (RealRadiusIdeal.pow_mem_gammaNonneg n)) :=
  ⟨⟨fun R _ => PuiseuxPolynomial.ofLaurent_injective R, etaTheta_T⟩,
   ⟨fun P {_} a h => ⟨correctedWeight_fibres_finite P a h, weightedMonomialDecomposition_exists P a h⟩,
    fun _ {_ _} D i ha m => RealHmFormula.latticeValues_finite D i ha m,
    fun P {_} a m => RealLattice.latticeWeights_finite P a m.ne_zero⟩,
   ⟨fun m {_} U D => formula_3_11_Theta m U D,
    fun m {_} U => hmTheta_lattice_fibre_formula m U⟩,
   ⟨fun m x a hx => RealHmNatural.etaHm_apply_ofLaurent thetaToDihedralLocalization m
      dihedralAffineUnit x a hx,
    fun m x hx => etaHmTheta_eq_zero_of_mem_annular m x hx⟩,
   radiusIdeal_eq_span_positive_integers⟩

/-! ### Remark 3.14 (constant volume forms, `K^♮ μRV^db[*]`, and well-definedness of `η ∘ h_m ∘ ∫^◇`) -/

/-- **Remark 3.14 (constant volume forms and evaluation of `η ∘ h_m ∘ ∫^◇`)**:

1. If `𝐔 = (U, f, l) ∈ μRV^db[k]` has constant volume form `l ∈ m⁻¹ℤ`, then every exponent
   appearing in formula (3.11) is an integer and `[𝐔] ∈ K^♮_m μRV^db[*]`.
2. The common natural subring is `K^♮ μRV^db[*] = ⋂_{m ∈ ℤ^+} K^♮_m μRV^db[*]`.
3. If `𝐀 = (A, l) ∈ μVF^◇[k]` has constant volume form `l`, then `∫^◇ [𝐀]` can be expressed as
   `[(U, f, l)] / J_var` for a doubly bounded chart of the same constant form `l`.
4. Consequently, if `l ∈ ℤ` (multiplicative `π ^ z`), then `∫^◇ [𝐀]` lies in the image of
   `K^♮ μRV^db[*]` in `K μRV^db[*] / J_var`, and for every `m ∈ ℤ^+`, `(η ∘ h_m ∘ ∫^◇)([𝐀])` in
   `K^{δ̂} Var_ℝ[[𝔸]^{-1}]` is uniquely well-defined (independent of the natural representative),
   with the zero-form (`l = 1`) specialization `integralAtZeroTheta m A hA` evaluating to
   `etaHmTheta m x` on every natural representative `x`.

Lean form: stated with `Θ` (`ThetaSpecialization.lean`); general-`θ` versions are in
`MilnorSection3/Zeta/RealHmLocalized.lean`. In the multiplicative value group, `l ∈ m⁻¹ℤ` is
`InLattice π m l`, `l ∈ ℤ` is `l = π ^ z`, and `l = 0` is `1`. -/
theorem remark_3_14 :
    ((∀ (m : ℕ+) {k : ℕ}
        (a : RVBoundedCharts.BoundedChart closedRealLaurentKummerGround.toPaperGround.BT k)
        (l : Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N)),
        InLattice (uniformizerValue DiamondIntegral.Section8.Closed.ambient) m l →
        (∀ u ∈ a.toChart.domain, a.toChart.volume u = l) →
        (∀ (D : WeightedMonomialDecomposition DiamondIntegral.Section8.Closed.ambient
            (RealHm.promoteBounded DiamondIntegral.Section8.Closed.ambient a).toChart)
          {t : RealHmFormula.TermIndex D},
          t ∈ RealHmFormula.termFinset D
              (RealHm.promoteBounded DiamondIntegral.Section8.Closed.ambient a).domain_bounded m →
          -(m : ℚ) *
              ratValue (uniformizerValue DiamondIntegral.Section8.Closed.ambient)
                (RealHmFormula.weight D t) ∈
            Set.range (Int.cast : ℤ → ℚ)) ∧
        RVBoundedRing.objectClass a ∈ naturalRingTheta m) ∧
      naturalRingAllTheta = ⨅ m : ℕ+, naturalRingTheta m) ∧
    (∀ {k : ℕ} (A : DiamondVFObject closedRealLaurentKummerGround.toPaperGround k)
      (l : Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N)),
      (∀ p, gammaMapValue A.form p = l) →
      ∃ a : RVBoundedCharts.BoundedChart closedRealLaurentKummerGround.toPaperGround.BT k,
        (∀ u ∈ a.toChart.domain, a.toChart.volume u = l) ∧
        theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround
            (diamondKVFClass closedRealLaurentKummerGround.toPaperGround A) =
          Ideal.Quotient.mk (relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround)
            (RVBoundedRing.objectClass a)) ∧
    (∀ {k : ℕ} (A : DiamondVFObject closedRealLaurentKummerGround.toPaperGround k) (z : ℤ),
      (∀ p, gammaMapValue A.form p =
        (uniformizerValue DiamondIntegral.Section8.Closed.ambient) ^ z) →
      theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround
          (diamondKVFClass closedRealLaurentKummerGround.toPaperGround A) ∈
        naturalRingAllTheta.map
          (Ideal.Quotient.mk (relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround)) ∧
      (∀ m : ℕ+,
        ∃! r : DihedralAffineLocalization,
          (∃ x : naturalRingTheta m,
            Ideal.Quotient.mk (relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround)
                (x : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround) =
              theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround
                (diamondKVFClass closedRealLaurentKummerGround.toPaperGround A)) ∧
          ∀ x : naturalRingTheta m,
            Ideal.Quotient.mk (relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround)
                (x : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround) =
              theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround
                (diamondKVFClass closedRealLaurentKummerGround.toPaperGround A) →
            etaHmTheta m x = r)) ∧
    (∀ (m : ℕ+) {n : ℕ} (A : DiamondVFObject closedRealLaurentKummerGround.toPaperGround n)
      (hA : ∀ a, gammaMapValue A.form a = 1) (x : naturalRingTheta m),
      Ideal.Quotient.mk (relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround)
          (x : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround) =
        theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround
          (diamondKVFClass closedRealLaurentKummerGround.toPaperGround A) →
      integralAtZeroTheta m A hA = etaHmTheta m x) :=
  ⟨⟨fun m {_} a l hl ha => ⟨fun D {_} ht => remark_3_14_constant_exponents m a l hl ha D ht,
      remark_3_14_constant_naturalTheta m a l hl ha⟩,
    rfl⟩,
   fun A l hA => remark_3_14_constant_lift A l hA,
   fun A z hA => ⟨remark_3_14_integral_mem_natural_imageTheta A z hA,
     fun m => remark_3_14_wellDefinedTheta m A z hA⟩,
   fun m {_} A hA x hx => integralAtZeroTheta_eq_etaHmTheta m A hA x hx⟩

/-! ### `RES_m`, `A[m; β]`, `Ã[m]`, `L_γ ≇ L_0`, and `[𝔸]`-localized `Θ` -/

/-- **Section 3.3 (`RES_m`, `A[m; β]`, `Ã[m]`, `L_γ ≇ L_0`, and `[𝔸]`-localized `Θ`)**:

1. For every `m ≥ 1`, an object `U ∈ RES` belongs to the full subcategory `RES_m` (all coordinate
   values in `m⁻¹ℤ`) if and only if the kernel of the canonical projection `δ̂ → δ_m` acts trivially
   on `U(puC)`.
2. For any cutoff `β = (b_1 / m, …, b_n / m) ∈ (m⁻¹ℤ)^n` and any `ℝ((t))`-definable
   `β`-invariant set `A ⊆ O^n × RV^l` with doubly bounded `RV`-support, the truncation `A[m; β]`
   is an object of `RES_m`.
3. In `!K RES[[𝔸]^{-1}]`, the normalized class `[A[m; β]] [𝔸]^{-m ∑ β}` is independent of the
   admissible cutoff `β`, defining `Ã[m]`.
4. Underlying the failure of `β`-independence in the unreduced ring `K RES_m[[𝔸]^{-1}]`, for every
   `q ∈ ℚ \ ℤ` the residue line `L_q` is not isomorphic to `L_0` in `RES[1]` (and there is not even
   an `ℝ((t))`-definable bijection between their underlying `RV`-sets), whereas in `!K RES` the
   value-fibre relation gives `[L_q] = [𝔸]`.
5. Localizing `Θ` at `[𝔸]` yields a ring isomorphism
   `localizedTheta : !K RES[[𝔸]^{-1}] ≃+* K^{δ̂} Var_ℝ[[𝔸]^{-1}]` extending `Θ`, and `localizedXi`
   extends `Ξ : K^{δ̂} Var_ℝ →+* K RVar` to the `[𝔸]`-localizations, identifying
   `Ξ([𝔸^1_ℂ, c]) = [𝔸^1_ℝ]`.

Lean form: in clause (2), finite-to-one `VF`-projection is not needed to form `A[m; β]` and `Ã[m]`
(it enters in Lemma 3.15). In clause (4), only the non-isomorphism `L_γ ≇ L_0` (`γ ∉ ℤ`) is
formalized; the resulting non-equality of normalized truncation classes in the unreduced ring
`K RES_m[[𝔸]^{-1}]` itself is not formalized. -/
theorem section_3_3_resm_and_truncation :
    (∀ (m : ℕ+) {k : ℕ}
      (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
        closedRealLaurentKummerGround.B_Γ k),
      RESm m U ↔
        ∀ (g : deltaHat), g ∈ (deltaHatProj m).ker →
          ∀ u : closedComplexPuiseuxTraceSubstructure.rvPoints U.obj.arity,
            u.val ∈ U.obj.domain.carrier → g • u = u) ∧
    (∀ {n l : ℕ} (m : ℕ+) (b : Fin n → ℤ)
      (A : DefSet (rawMixedSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n l)
        RealTruncation.realParameters)
      (hO : RealTruncBounds.Integral DiamondIntegral.Section8.Closed.ambient A.carrier)
      (hi : AmbInvariant DiamondIntegral.Section8.Closed.ambient
        (RealTruncBounds.signedRadius DiamondIntegral.Section8.Closed.ambient m b) A.carrier)
      (hRV : RVSupportDoublyBounded A.carrier),
      RESm m (realTruncRESObject m b A hO hi hRV)) ∧
    ((∀ {n l : ℕ} (m : ℕ+) (b b' : Fin n → ℤ)
        (A : DefSet (rawMixedSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n l)
          RealTruncation.realParameters)
        (hO : RealTruncBounds.Integral DiamondIntegral.Section8.Closed.ambient A.carrier)
        (hi : AmbInvariant DiamondIntegral.Section8.Closed.ambient
          (RealTruncBounds.signedRadius DiamondIntegral.Section8.Closed.ambient m b) A.carrier)
        (hi' : AmbInvariant DiamondIntegral.Section8.Closed.ambient
          (RealTruncBounds.signedRadius DiamondIntegral.Section8.Closed.ambient m b') A.carrier)
        (hRV : RVSupportDoublyBounded A.carrier),
        normalizedTruncClassSigned m b A hO hi hRV =
          normalizedTruncClassSigned m b' A hO hi' hRV) ∧
      (∀ {n l : ℕ} (m : ℕ+) (b : Fin n → ℤ)
        (A : DefSet (rawMixedSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n l)
          RealTruncation.realParameters)
        (hO : RealTruncBounds.Integral DiamondIntegral.Section8.Closed.ambient A.carrier)
        (hRV : RVSupportDoublyBounded A.carrier)
        (h : ∃ b' : Fin n → ℤ,
          AmbInvariant DiamondIntegral.Section8.Closed.ambient
            (RealTruncBounds.signedRadius DiamondIntegral.Section8.Closed.ambient m b') A.carrier)
        (hi : AmbInvariant DiamondIntegral.Section8.Closed.ambient
          (RealTruncBounds.signedRadius DiamondIntegral.Section8.Closed.ambient m b) A.carrier),
        Atilde m A hO hRV h = normalizedTruncClassSigned m b A hO hi hRV)) ∧
    ((∀ q : ℚ, (∀ z : ℤ, q ≠ (z : ℚ)) →
        ¬ Nonempty (RealRESm.valueLineObject q ≅ RealRESm.valueLineObject 0) ∧
        ¬ Nonempty (GammaGroundBijection (RealRESm.valueLineDefSet q) (RealRESm.valueLineDefSet 0))) ∧
      (∀ q : ℚ,
        RealRESClasses.reducedClass closedRealLaurentKummerGround.toPaperGround
            (RealValueLines.line q) (RealValueLines.line_finite q) =
          Retraction.reducedRESAffineClass closedRealLaurentKummerGround.toPaperGround)) ∧
    (Nonempty
        (ReducedRESAffineLoc closedRealLaurentKummerGround.toPaperGround ≃+*
          DihedralAffineLocalization) ∧
      (∀ x : ReducedRESRing closedRealLaurentKummerGround.toPaperGround,
        localizedTheta
            (algebraMap (ReducedRESRing closedRealLaurentKummerGround.toPaperGround)
              (ReducedRESAffineLoc closedRealLaurentKummerGround.toPaperGround) x) =
          thetaToDihedralLocalization x) ∧
      Xi dihedralAffineClass = realAffineClass ∧
      (∀ x : DihedralVariety.K,
        localizedXi (algebraMap DihedralVariety.K DihedralAffineLocalization x) =
          algebraMap KRVar RealAffineLocalization (Xi x)) ∧
      Units.map localizedXi.toMonoidHom dihedralAffineUnit = realAffineUnit) :=
  ⟨fun m {_} U => resm_iff_deltaHat_kernel_fixes m U,
   fun m b A hO hi hRV => realTruncRESObject_RESm m b A hO hi hRV,
   ⟨fun m b b' A hO hi hi' hRV => normalizedTruncClassSigned_independent m b b' A hO hi hi' hRV,
    fun m b A hO hRV h hi => Atilde_eq_normalizedTruncClass m b A hO hRV h hi⟩,
   ⟨fun q hq => ⟨valueLine_not_isomorphic_zero q hq, RealRESm.valueLine_not_isomorphic_zero q hq⟩,
    RealValueLines.reduced_line⟩,
   ⟨⟨localizedTheta⟩, localizedTheta_algebraMap, Xi_dihedralAffineClass,
    localizedXi_algebraMap, localizedXi_dihedralAffineUnit⟩⟩

/-! ### Lemma 3.15 (with `Θ`, special covariant bijection, and localized `Ξ`) -/

/-- **Lemma 3.15 (and the two remarks following it)**:

1. For any `m ≥ 1`, any cutoff `β = (b_1 / m, …, b_n / m) ∈ (m⁻¹ℤ)^n`, and any proper
   `β`-invariant definable set `A ⊆ O^n × RV^l` over `ℝ((t))` whose `VF`-projection is
   finite-to-one,
   `(η ∘ h_m ∘ ∫^◇)([(A, 0)]) = Θ(Ã[m])` in `K^{δ̂} Var_ℝ[[𝔸]^{-1}]`.
2. Special covariant bijection (used in the proof of Lemma 3.15): for every `DiamondVFObject`
   `(A, 0)` over `ℝ((t))` with constant volume form `0`, there exists a special covariant bijection
   `F : (A, 0) → (𝕃 𝐔, 0)` with `𝐔 ∈ RV^db[*]`.
3. Applying the `[𝔸]`-localized homomorphism `Ξ : K^{δ̂} Var_ℝ[[𝔸]^{-1}] →+* K RVar[[𝔸]^{-1}]`
   to Lemma 3.15 yields the corresponding identity in `K RVar[[𝔸]^{-1}]`.

Lean form: stated with `Θ` (`lemma_3_15_Theta` and `lemma_3_15_Theta_Xi` in
`Zeta/ThetaSpecialization.lean`; the general-`θ` form is `lemma_3_15` in `Zeta/RealLemma315.lean`).
Properness is expressed by `VF`-integrality (`RealTruncBounds.Integral`) together with doubly
bounded `RV`-support (`RVSupportDoublyBounded`), and the constant volume form `0` is multiplicative
`1`. -/
theorem lemma_3_15 :
    (∀ {n l : ℕ} (m : ℕ+) (b : Fin n → ℤ)
      (A : DefSet (rawMixedSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n l)
        RealTruncation.realParameters)
      (hO : RealTruncBounds.Integral DiamondIntegral.Section8.Closed.ambient A.carrier)
      (hi : AmbInvariant DiamondIntegral.Section8.Closed.ambient
        (RealTruncBounds.signedRadius DiamondIntegral.Section8.Closed.ambient m b) A.carrier)
      (hRV : RVSupportDoublyBounded A.carrier)
      (hfin : ∀ x : Fin n → VF DiamondIntegral.Section8.Closed.ambient.N,
        {u | (x, u) ∈ A.carrier}.Finite),
      integralAtZeroTheta m (RealLemma315.zeroFormAtCutoff m b A hO hi hRV hfin) (fun _ => rfl) =
        localizedTheta (Atilde m A hO hRV ⟨b, hi⟩)) ∧
    (∀ {n : ℕ} (A : DiamondVFObject closedRealLaurentKummerGround.toPaperGround n),
      (∀ p, gammaMapValue A.form p = 1) →
      let _ := closedRealLaurentKummerGround.toPaperGround.valued
      ∃ ω : Map A.carrier
          (DefSet.univ (rawGammaPresentation (M := DiamondIntegral.Section8.Closed.ambient.N))
            (closedRealLaurentKummerGround.toPaperGround.S :
              Set DiamondIntegral.Section8.Closed.ambient.N)),
        ∃ D : MeasuredRVLiftData (G := closedRealLaurentKummerGround.toPaperGround.G) A.carrier ω,
          (∀ p, (ω p).val = (A.form p).val) ∧ (liftDataObject D).doublyBounded ∧
          (∀ u, gammaMapValue (liftDataObject D).form u = 1) ∧
          ∃ hP : ProperInvariant
              (closedRealLaurentKummerGround.toPaperGround.S :
                Set DiamondIntegral.Section8.Closed.ambient.N)
              (rvLift (liftDataObject D).object).carrier,
            ∃ F : Bounded.DiamondMorphismRaw closedRealLaurentKummerGround.toPaperGround A
                (liftObject (liftDataObject D) hP),
              F.toMap = D.map) ∧
    (∀ {n l : ℕ} (m : ℕ+) (b : Fin n → ℤ)
      (A : DefSet (rawMixedSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n l)
        RealTruncation.realParameters)
      (hO : RealTruncBounds.Integral DiamondIntegral.Section8.Closed.ambient A.carrier)
      (hi : AmbInvariant DiamondIntegral.Section8.Closed.ambient
        (RealTruncBounds.signedRadius DiamondIntegral.Section8.Closed.ambient m b) A.carrier)
      (hRV : RVSupportDoublyBounded A.carrier)
      (hfin : ∀ x : Fin n → VF DiamondIntegral.Section8.Closed.ambient.N,
        {u | (x, u) ∈ A.carrier}.Finite),
      localizedXi
          (integralAtZeroTheta m (RealLemma315.zeroFormAtCutoff m b A hO hi hRV hfin)
            (fun _ => rfl)) =
        localizedXi (localizedTheta (Atilde m A hO hRV ⟨b, hi⟩))) :=
  ⟨fun m b A hO hi hRV hfin => lemma_3_15_Theta m b A hO hi hRV hfin,
   fun A hA => exists_specialCovariantLift A hA,
   fun m b A hO hi hRV hfin => lemma_3_15_Theta_Xi m b A hO hi hRV hfin⟩

/-! ### Remark 2.10 (belongs to Section 2; requires `Θ` from Section 3.3) -/

/-- **Remark 2.10 (belongs to Section 2 of the paper; restated here because it requires `Θ`)**:

Appending the retraction compatibility diagram (2.7) to the left square of the diamond integration
diagram (2.4) and composing with `Θ : !K RES ≃+* K^{δ̂} Var_ℝ` (from Section 3.3) yields the upper
portion of the summary diagram:
1. Over any `PaperGround M`, `𝔼^◇` descends modulo `J_var` to satisfy `𝔼^◇ = 𝔼_b ∘ forget` on
   `K μRV^db[*] / J_var` and `𝔼^◇ ∘ ∫^◇ = 𝔼_b ∘ ∫ ∘ forget` on `K μVF^◇[*]`.
2. Over `S = ℝ((t))` (both in the fixed closed ambient and in any `PuiseuxAmbient A`), composing
   with `Θ` gives `Θ ∘ 𝔼^◇ ∘ ∫^◇ = Θ ∘ 𝔼_b ∘ ∫ ∘ forget = Vol^{δ̂} ∘ forget` as ring homomorphisms
   `K μVF^◇[*] →+* K^{δ̂} Var_ℝ`.
3. Composing further with `Ξ : K^{δ̂} Var_ℝ →+* K RVar` identifies `Ξ ∘ Θ ∘ 𝔼^◇ ∘ ∫^◇` with both
   `Vol^ℝ ∘ forget` and `Vol_puR ∘ (−/F_puR) ∘ forget` into `K RVar`. -/
theorem remark_2_10 :
    (∀ {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] (P : PaperGround M),
      diamondRetractionOnQuotient P =
          (retractionBOnQuotient P).comp (diamondRVQuotientToOrdinary P) ∧
        (diamondRetractionOnQuotient P).comp (theorem_2_6_diamondIntegral P).toRingHom =
          ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom).comp
            (forgetDiamondToVF P)) ∧
    ((Theta.toRingHom.comp
            (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
          (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom =
        ((Theta.toRingHom.comp
              (retractionBOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
            (theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom).comp
          (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround) ∧
      (Theta.toRingHom.comp
            (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
          (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom =
        VolDelta.comp (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround) ∧
      (∀ A : PuiseuxAmbient,
        ((ThetaAmbient A).toRingHom.comp
              (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
            (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom =
          (((ThetaAmbient A).toRingHom.comp
                (retractionBOnQuotient (realLaurentPaperGround A))).comp
              (theorem_2_4_vfIntegral (realLaurentPaperGround A)).toRingHom).comp
            (forgetDiamondToVF (realLaurentPaperGround A)) ∧
        ((ThetaAmbient A).toRingHom.comp
              (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
            (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom =
          (VolDeltaAmbient A).comp (forgetDiamondToVF (realLaurentPaperGround A)))) ∧
    (Xi.comp
          ((Theta.toRingHom.comp
              (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
            (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom) =
        VolReal.comp (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround) ∧
      Xi.comp
          ((Theta.toRingHom.comp
              (diamondRetractionOnQuotient closedRealLaurentKummerGround.toPaperGround)).comp
            (theorem_2_6_diamondIntegral closedRealLaurentKummerGround.toPaperGround).toRingHom) =
        (VolPuR.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure)).comp
          (forgetDiamondToVF closedRealLaurentKummerGround.toPaperGround) ∧
      (∀ A : PuiseuxAmbient,
        (Xi.comp
              (((ThetaAmbient A).toRingHom.comp
                  (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
                (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom)) =
            (VolRealAmbient A).comp (forgetDiamondToVF (realLaurentPaperGround A)) ∧
          (Xi.comp
              (((ThetaAmbient A).toRingHom.comp
                  (diamondRetractionOnQuotient (realLaurentPaperGround A))).comp
                (theorem_2_6_diamondIntegral (realLaurentPaperGround A)).toRingHom)) =
            ((VolPuRAmbient A).comp
                (vfTraceRingHom (realPuiseuxHenselianSubstructure A))).comp
              (forgetDiamondToVF (realLaurentPaperGround A)))) :=
  ⟨fun P => ⟨diagram_2_7_jVar P, remark_2_10_reducedRES P⟩,
   ⟨MotivicMilnor.Section3.remark_2_10, remark_2_10_volDelta,
    fun A => ⟨remark_2_10_ambient A, remark_2_10_volDelta_ambient A⟩⟩,
   ⟨remark_2_10_real.1, remark_2_10_real.2, remark_2_10_real_ambient⟩⟩

end MotivicMilnor.Section3.Paper
