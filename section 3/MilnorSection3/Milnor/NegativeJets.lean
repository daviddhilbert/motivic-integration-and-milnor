import MilnorSection3.Milnor.Jets
import MilnorSection3.Milnor.MilnorFiber
import MilnorSection3.Variety.DihedralTwistIdeal

/-!
# Section 3 · Negative truncated arcs and the negative motivic zeta function `Z^{-1}(T)` (§3.4)

Formalization of the paragraph following Remark 3.17 in Section 3.4 of *Motivic integration and
Milnor fiber* (G. Fichou and Y. Yin), describing the negative counterpart `Z^{-1}(T)` of the
positive motivic zeta function `Z^1(T)` and the identification of the twisted positive truncated-arc
space with the negative truncated-arc space:

1. **The half-winding root `λ_m = exp(π i / m)`**:
   - `halfWindingRoot m` and `halfWindingRootUnit m : ℂˣ`, satisfying
     `λ_m^2 = ξ_m = exp(2πi/m)` (`halfWindingRoot_sq`), `λ_m^m = -1` (`halfWindingRoot_pow_m`),
     and `conj(λ_m) = λ_m⁻¹` (`conj_halfWindingRoot`).

2. **Twisted real points and the dihedral isomorphism `twist ξ (𝒳_m) ≅ 𝒳_m^{-}`**:
   - `mem_twistedJet_realPoint_iff`: for `ξ = windingRootSystem`, the real points of `𝒳_m` for the
     twisted real structure `c ĥ(ξ)` are precisely the complex jets `a` satisfying
     `conj(ξ_m)^k conj(a_{i,k}) = a_{i,k}` (that is, `conj(γ)(ξ̄_m t) = γ(t)`);
   - `twistedJetNegativeIso C m : DihedralVariety.Iso (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)) (negativeJetVariety C m)`:
     the dihedral isomorphism induced by `a_{i,k} ↦ e^{π i k / m} a_{i,k}`
     (`twistedJetNegativeIso_complexPoint`), intertwining the twisted real structure `c ĥ(ξ)` on
     positive truncated arcs with the standard real structure `c` on negative truncated arcs
     (`f(φ) ≡ -t^m mod t^{m+1}`, `φ(0) = z`);
   - `twistedJetRealPointsEquiv`: the induced bijection between the twisted real points of `𝒳_m`
     and the negative real jets `{a : JetTuple ℝ C.ambient m // IsRealJet C m (-1) a}`;
   - `schemeTruncatedArcPosToNeg`: at the scheme level for any `SmoothGerm`, the bijection
     `γ ↦ φ`, `φ(t) = γ(e^{π i / m} t)`, between complex positive and negative truncated arcs,
     intertwining the twisted conjugation `γ ↦ conj(γ)(ξ̄_m t)` with standard conjugation and
     matching `twistedJetNegativeIso` under any certified chart `PresentsGerm g C`;
   - Grothendieck-ring identities:
     `remark_3_5_involutionRaw_positiveJet`, `remark_3_5_involution_positiveJet`, and
     `Xi_remark_3_5_involution_positiveJet : Ξ(remark_3_5_involution [𝒳_m]) = Ξ_ℝ([negativeJetVarietyReal C m])`.

3. **Localization at `[𝔸]` and the negative motivic zeta function `Z^{-1}(T)`**:
   - `complexifyAffineSpaceIso`, `dihedralAffineLineClass`, `realAffineLineClass`,
     `Xi_dihedralAffineLineClass_eq_realAffineLineClass`, and `remark_3_5_involution_dihedralAffineLineClass`;
   - localized rings `KDeltaHatVarRLoc := Localization.Away dihedralAffineLineClass` and
     `KRVarLoc := Localization.Away realAffineLineClass`, together with the lifted maps
     `remark_3_5_involutionLoc : KDeltaHatVarRLoc ≃+* KDeltaHatVarRLoc` and
     `XiLoc : KDeltaHatVarRLoc →+* KRVarLoc`;
   - `dihedralZetaCoeff`, `dihedralZeta`, `negativeZetaCoeff`, `negativeZeta`, and
     `negativeZetaOfGerm`: for any homomorphism `Θ : ReducedRESRing P₀ →+* KDeltaHatVarR` sending
     `[𝔸]` to `dihedralAffineLineClass`, `Z^{-1}(T)` is obtained by applying the Remark 3.5
     involution before `Ξ` to the dihedral zeta coefficients;
   - `negativeZetaCoeff_eq_positiveZetaCoeff_twisted`, `negativeZeta_eq_positiveZeta_twisted`,
     `XiLoc_remark_3_5_involutionLoc_jet_coeff`, and
     `negativeZetaCoeff_eq_negativeJet_of_dihedralCoeff`.

## Conventions and encodings

* **Working category and `K RVar`**: as throughout the variety layer, `K^{δ̂} Var_ℝ` is built on
  the affine-orbit category and `K RVar` is presented as `K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩`.
* **Parameterization by `Θ`**: just as `positiveZeta` is parameterized by an arbitrary coefficient
  homomorphism `θ : ReducedRESRing P₀ →+* R`, `dihedralZeta` and `negativeZeta` are parameterized
  by a ring homomorphism `Θ : ReducedRESRing P₀ →+* KDeltaHatVarR` mapping `[𝔸]` to
  `dihedralAffineLineClass`.

## Namespace conventions

* Auxiliary ring, scheme, and localization lemmas live in
  `MotivicMilnor.Section3.NegativeJets`.
* Paper-level constructions and theorems live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TensorProduct
open DiamondIntegral.Section5
open MotivicMilnor.Section2
open MotivicMilnor.Section3.EtaleChart
open MotivicMilnor.Section3.Variety.AffineRealDescent

namespace MotivicMilnor.Section3

attribute [local instance] Jets.jetQuotientSpecMap_isClosedImmersion
  Variety.RealPointComparison.affineSpace_isAffine
  Variety.RealPointComparison.coordinateAlgebra

/-! ### 1. The half-winding root `λ_m = exp(π i / m)` -/

/-- The complex root `λ_m = exp(π i / m)` whose square is `ξ_m = exp(2π i / m)` and whose `m`-th
power is `-1`. -/
def halfWindingRoot (m : ℕ+) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (m : ℕ))

theorem halfWindingRoot_ne_zero (m : ℕ+) : halfWindingRoot m ≠ 0 :=
  Complex.exp_ne_zero _

/-- `halfWindingRoot m` packaged as a unit in `ℂˣ`. -/
def halfWindingRootUnit (m : ℕ+) : ℂˣ :=
  Units.mk0 (halfWindingRoot m) (halfWindingRoot_ne_zero m)

@[simp]
theorem halfWindingRootUnit_val (m : ℕ+) :
    (halfWindingRootUnit m : ℂ) = halfWindingRoot m :=
  rfl

/-- `(exp(π i / m))^2 = exp(2π i / m) = ξ_m`. -/
theorem halfWindingRoot_sq (m : ℕ+) :
    halfWindingRoot m ^ 2 = ((muHatProj m windingRootSystem).val : ℂ) := by
  rw [halfWindingRoot, ← Complex.exp_nat_mul, windingRootSystem_proj_eq_exp]
  congr 1
  push_cast
  ring

/-- `(exp(π i / m))^m = -1`. -/
theorem halfWindingRoot_pow_m (m : ℕ+) :
    halfWindingRoot m ^ (m : ℕ) = -1 := by
  rw [halfWindingRoot, ← Complex.exp_nat_mul]
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have harg : ((m : ℕ) : ℂ) * (Real.pi * Complex.I / (m : ℕ)) = Real.pi * Complex.I := by
    field_simp [hm0]
  rw [harg, Complex.exp_pi_mul_I]

/-- `(exp(π i / m)⁻¹)^m = -1`. -/
theorem halfWindingRoot_inv_pow_m (m : ℕ+) :
    (halfWindingRoot m)⁻¹ ^ (m : ℕ) = -1 := by
  rw [inv_pow, halfWindingRoot_pow_m, inv_neg, inv_one]

/-- Complex conjugation sends `exp(π i / m)` to its inverse. -/
theorem conj_halfWindingRoot (m : ℕ+) :
    Complex.conjAe (halfWindingRoot m) = (halfWindingRoot m)⁻¹ := by
  change starRingEnd ℂ (Complex.exp (Real.pi * Complex.I / (m : ℕ))) = _
  rw [← Complex.exp_conj, halfWindingRoot, ← Complex.exp_neg]
  congr 1
  rw [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

/-- Complex conjugation sends `ξ_m = exp(2π i / m)` to its inverse. -/
theorem conj_windingRoot (m : ℕ+) :
    Complex.conjAe ((muHatProj m windingRootSystem).val : ℂ) =
      ((muHatProj m windingRootSystem).val : ℂ)⁻¹ := by
  have h := Dihedral.rootsOfUnity_conj_eq_inv m.pos (muHatProj m windingRootSystem)
  change starRingEnd ℂ ((muHatProj m windingRootSystem).val : ℂ) = _
  rw [h, InvMemClass.coe_inv, Units.val_inv_eq_inv_val]

/-- Fundamental intertwining identity for `λ_m = exp(π i / m)` and `ξ_m = exp(2π i / m)`:
`conj(λ_m^k) * ξ_m^k = λ_m^k`. -/
theorem conj_halfWindingRoot_pow_mul_windingRoot_pow (m : ℕ+) (k : ℕ) :
    Complex.conjAe (halfWindingRoot m ^ k) * ((muHatProj m windingRootSystem).val : ℂ) ^ k =
      halfWindingRoot m ^ k := by
  rw [map_pow, conj_halfWindingRoot, ← halfWindingRoot_sq m, ← mul_pow]
  congr 1
  rw [sq, ← mul_assoc, inv_mul_cancel₀ (halfWindingRoot_ne_zero m), one_mul]

/-- Point-level intertwining identity: `λ_m^k * conj(ξ_m)^k = conj(λ_m^k)`. -/
theorem halfWindingRoot_pow_mul_conj_windingRoot_pow (m : ℕ+) (k : ℕ) :
    halfWindingRoot m ^ k * (Complex.conjAe ((muHatProj m windingRootSystem).val : ℂ)) ^ k =
      Complex.conjAe (halfWindingRoot m ^ k) := by
  rw [map_pow, conj_halfWindingRoot, conj_windingRoot, ← halfWindingRoot_sq m, ← mul_pow]
  congr 1
  rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (halfWindingRoot_ne_zero m), one_mul]

/-! ### 2. Auxiliary ring and scheme lemmas (`MotivicMilnor.Section3.NegativeJets`) -/

namespace NegativeJets

/-- Scaling by `λ_m = exp(π i / m)` maps `(jetIdealComplex C m (-1)).radical` into
`(jetIdealComplex C m 1).radical`. -/
theorem halfWindingScale_maps_neg_to_pos (C : GermChart) (m : ℕ+) :
    Ideal.map (Jets.jetPolyScaleHom C m (halfWindingRoot m)).toRingHom
        (jetIdealComplex C m (-1)).radical ≤
      (jetIdealComplex C m 1).radical := by
  rw [Ideal.map_le_iff_le_comap]
  rintro g ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← map_pow]
  have hmap := Jets.jetPolyScaleHom_maps_jetIdealComplex_of_pow_neg_one C m (-1)
    (halfWindingRoot_pow_m m) (Ideal.mem_map_of_mem _ hk)
  rwa [neg_neg] at hmap

/-- Scaling by `λ_m⁻¹` maps `(jetIdealComplex C m 1).radical` into
`(jetIdealComplex C m (-1)).radical`. -/
theorem halfWindingInvScale_maps_pos_to_neg (C : GermChart) (m : ℕ+) :
    Ideal.map (Jets.jetPolyScaleHom C m (halfWindingRoot m)⁻¹).toRingHom
        (jetIdealComplex C m 1).radical ≤
      (jetIdealComplex C m (-1)).radical := by
  rw [Ideal.map_le_iff_le_comap]
  rintro g ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← map_pow]
  exact Jets.jetPolyScaleHom_maps_jetIdealComplex_of_pow_neg_one C m 1
    (halfWindingRoot_inv_pow_m m) (Ideal.mem_map_of_mem _ hk)

/-- The `ℂ`-algebra homomorphism `jetCoordRingComplex C m (-1) →ₐ[ℂ] jetCoordRingComplex C m 1`
sending `X_{i,k} ↦ λ_m^k X_{i,k}`. -/
def negToPosCoordAlgHom (C : GermChart) (m : ℕ+) :
    jetCoordRingComplex C m (-1) →ₐ[ℂ] jetCoordRingComplex C m 1 :=
  Ideal.Quotient.liftₐ (jetIdealComplex C m (-1)).radical
    ((Ideal.Quotient.mkₐ ℂ (jetIdealComplex C m 1).radical).comp
      (Jets.jetPolyScaleHom C m (halfWindingRoot m)))
    (fun g hg => by
      change Ideal.Quotient.mk (jetIdealComplex C m 1).radical
        (Jets.jetPolyScaleHom C m (halfWindingRoot m) g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact halfWindingScale_maps_neg_to_pos C m (Ideal.mem_map_of_mem _ hg))

/-- The inverse `ℂ`-algebra homomorphism `jetCoordRingComplex C m 1 →ₐ[ℂ] jetCoordRingComplex C m (-1)`
sending `X_{i,k} ↦ λ_m⁻ᵏ X_{i,k}`. -/
def posToNegCoordAlgHom (C : GermChart) (m : ℕ+) :
    jetCoordRingComplex C m 1 →ₐ[ℂ] jetCoordRingComplex C m (-1) :=
  Ideal.Quotient.liftₐ (jetIdealComplex C m 1).radical
    ((Ideal.Quotient.mkₐ ℂ (jetIdealComplex C m (-1)).radical).comp
      (Jets.jetPolyScaleHom C m (halfWindingRoot m)⁻¹))
    (fun g hg => by
      change Ideal.Quotient.mk (jetIdealComplex C m (-1)).radical
        (Jets.jetPolyScaleHom C m (halfWindingRoot m)⁻¹ g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact halfWindingInvScale_maps_pos_to_neg C m (Ideal.mem_map_of_mem _ hg))

@[simp]
theorem negToPosCoordAlgHom_mk (C : GermChart) (m : ℕ+)
    (g : MvPolynomial (Fin (jetCoordDim C m)) ℂ) :
    negToPosCoordAlgHom C m (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (Jets.jetPolyScaleHom C m (halfWindingRoot m) g) :=
  rfl

@[simp]
theorem posToNegCoordAlgHom_mk (C : GermChart) (m : ℕ+)
    (g : MvPolynomial (Fin (jetCoordDim C m)) ℂ) :
    posToNegCoordAlgHom C m (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (Jets.jetPolyScaleHom C m (halfWindingRoot m)⁻¹ g) :=
  rfl

/-- The `ℂ`-algebra isomorphism `jetCoordRingComplex C m (-1) ≃ₐ[ℂ] jetCoordRingComplex C m 1`
induced by `X_{i,k} ↦ exp(π i k / m) X_{i,k}`. -/
def negToPosCoordEquiv (C : GermChart) (m : ℕ+) :
    jetCoordRingComplex C m (-1) ≃ₐ[ℂ] jetCoordRingComplex C m 1 :=
  AlgEquiv.ofAlgHom (negToPosCoordAlgHom C m) (posToNegCoordAlgHom C m)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [AlgHom.comp_apply, AlgHom.id_apply, posToNegCoordAlgHom_mk, negToPosCoordAlgHom_mk]
      congr 1
      change (Jets.jetPolyScaleEquiv C m (halfWindingRootUnit m))
          ((Jets.jetPolyScaleEquiv C m (halfWindingRootUnit m)).symm g) = g
      exact (Jets.jetPolyScaleEquiv C m (halfWindingRootUnit m)).apply_symm_apply g)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [AlgHom.comp_apply, AlgHom.id_apply, negToPosCoordAlgHom_mk, posToNegCoordAlgHom_mk]
      congr 1
      change (Jets.jetPolyScaleEquiv C m (halfWindingRootUnit m)).symm
          ((Jets.jetPolyScaleEquiv C m (halfWindingRootUnit m)) g) = g
      exact (Jets.jetPolyScaleEquiv C m (halfWindingRootUnit m)).symm_apply_apply g)

/-- The scheme isomorphism `Spec (jetCoordRingComplex C m 1) ≅ Spec (jetCoordRingComplex C m (-1))`
induced by `negToPosCoordEquiv C m`. -/
def negToPosSpecIso (C : GermChart) (m : ℕ+) :
    Spec (.of (jetCoordRingComplex C m 1)) ≅ Spec (.of (jetCoordRingComplex C m (-1))) :=
  Scheme.Spec.mapIso (ringEquivToCommRingCatIso (negToPosCoordEquiv C m).toRingEquiv).op

theorem negToPosSpecIso_hom (C : GermChart) (m : ℕ+) :
    (negToPosSpecIso C m).hom =
      Spec.map (CommRingCat.ofHom (negToPosCoordAlgHom C m).toRingHom) :=
  congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

/-- The `μ̂`-action on `jetDihedralVariety C m ε` is induced at the coordinate-ring level by
`Jets.jetPolyScaleHom C m ((muHatProj m η).val : ℂ)`. -/
def quotientRotAlgHom (C : GermChart) (m : ℕ+) (ε : ℝ) (η : muHat) :
    jetCoordRingComplex C m ε →ₐ[ℂ] jetCoordRingComplex C m ε :=
  Ideal.Quotient.liftₐ (jetIdealComplex C m ε).radical
    ((Ideal.Quotient.mkₐ ℂ (jetIdealComplex C m ε).radical).comp
      (Jets.jetPolyScaleHom C m ((muHatProj m η).val : ℂ)))
    (fun g ⟨k, hk⟩ => by
      change Ideal.Quotient.mk (jetIdealComplex C m ε).radical
        (Jets.jetPolyScaleHom C m ((muHatProj m η).val : ℂ) g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine ⟨k, ?_⟩
      rw [← map_pow]
      have hpow : ((muHatProj m η).val : ℂ) ^ (m : ℕ) = 1 :=
        (mem_rootsOfUnity' (m : ℕ) (muHatProj m η).val).mp (muHatProj m η).property
      exact Jets.jetPolyScaleHom_maps_jetIdealComplex_of_pow_one C m ε hpow
        (Ideal.mem_map_of_mem _ hk))

@[simp]
theorem quotientRotAlgHom_mk (C : GermChart) (m : ℕ+) (ε : ℝ) (η : muHat)
    (g : MvPolynomial (Fin (jetCoordDim C m)) ℂ) :
    quotientRotAlgHom C m ε η (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (Jets.jetPolyScaleHom C m ((muHatProj m η).val : ℂ) g) :=
  rfl

theorem jetDihedralVariety_rot_action_eq (C : GermChart) (m : ℕ+) (ε : ℝ) (η : muHat) :
    ((jetDihedralVariety C m ε).rot.action η).asIso.hom =
      Spec.map (CommRingCat.ofHom (quotientRotAlgHom C m ε η).toRingHom) := by
  apply (cancel_mono (Jets.jetQuotientSpecMap C m ε)).mp
  have hfac' : ((jetDihedralVariety C m ε).rot.action η).asIso.hom ≫
      Jets.jetQuotientSpecMap C m ε =
      Jets.jetQuotientSpecMap C m ε ≫
        ((DihedralVariety.diagonalObject (jetWeights C m)).rot.action η).asIso.hom :=
    (jetDihedralInclusion C m ε).rot.equivariant η
  rw [hfac']
  have hamb : ((DihedralVariety.diagonalObject (jetWeights C m)).rot.action η).asIso.hom =
      Spec.map (CommRingCat.ofHom (Jets.jetPolyScaleHom C m ((muHatProj m η).val : ℂ)).toRingHom) := by
    change Spec.map (CommRingCat.ofHom
        (rationalPolynomialAction (fun u => -jetWeights C m u) η⁻¹).toRingHom) = _
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun g =>
      AlgHom.congr_fun (Jets.rationalPolynomialAction_neg_jetWeights_eq C m η) g))
  rw [hamb]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) ≫
      Spec.map (CommRingCat.ofHom (Jets.jetPolyScaleHom C m ((muHatProj m η).val : ℂ)).toRingHom) =
    Spec.map (CommRingCat.ofHom (quotientRotAlgHom C m ε η).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

theorem jetDihedralVariety_sigma_eq (C : GermChart) (m : ℕ+) (ε : ℝ) :
    (jetDihedralVariety C m ε).real.sigma.asIso.hom =
      Spec.map (CommRingCat.ofHom (Jets.quotientConjRingHom (jetIdealReal C m ε))) := by
  apply (cancel_mono (Jets.jetQuotientSpecMap C m ε)).mp
  have hfac := DihedralVariety.DihedralImmersions.restrictedDeltaHatAction_fac
    (DihedralVariety.diagonalObject (jetWeights C m))
    (Jets.jetQuotientSpecMap C m ε)
    (Jets.jetZeroLocus_invariant C m ε) deltaHatConj
  rw [DihedralVariety.Object.action_conj] at hfac
  have hfac' : (jetDihedralVariety C m ε).real.sigma.asIso.hom ≫
      Jets.jetQuotientSpecMap C m ε =
      Jets.jetQuotientSpecMap C m ε ≫
        (RealStructure.affine (jetCoordDim C m)).sigma.asIso.hom := hfac
  rw [hfac', RealStructure.affine_sigma_hom]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) ≫
      Spec.map (CommRingCat.ofHom
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m))) =
    Spec.map (CommRingCat.ofHom (Jets.quotientConjRingHom (jetIdealReal C m ε))) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- Polynomial-level commutation of two diagonal jet scalings. -/
theorem jetPolyScaleHom_comm (C : GermChart) (m : ℕ+) (lam₁ lam₂ : ℂ) :
    (Jets.jetPolyScaleHom C m lam₁).comp (Jets.jetPolyScaleHom C m lam₂) =
      (Jets.jetPolyScaleHom C m lam₂).comp (Jets.jetPolyScaleHom C m lam₁) := by
  have hC : ∀ (lam z : ℂ), Jets.jetPolyScaleHom C m lam (MvPolynomial.C z) = MvPolynomial.C z :=
    fun lam z => (Jets.jetPolyScaleHom C m lam).commutes z
  apply MvPolynomial.algHom_ext
  intro u
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Jets.jetPolyScaleHom_X, Jets.jetPolyScaleHom_X,
    map_mul, map_mul, hC, hC, Jets.jetPolyScaleHom_X, Jets.jetPolyScaleHom_X]
  ring

/-- Polynomial-level intertwining between `ψ : X_{i,k} ↦ λ_m^k X_{i,k}`, complex conjugation,
and rotation by `ξ_m = λ_m^2`: `rot_{ξ_m} ∘ conj ∘ ψ = ψ ∘ conj`. -/
theorem halfWindingScale_intertwine_conj (C : GermChart) (m : ℕ+) :
    ((Jets.jetPolyScaleHom C m ((muHatProj m windingRootSystem).val : ℂ)).toRingHom.comp
      (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m))).comp
      (Jets.jetPolyScaleHom C m (halfWindingRoot m)).toRingHom =
      (Jets.jetPolyScaleHom C m (halfWindingRoot m)).toRingHom.comp
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m)) := by
  have hC : ∀ (lam z : ℂ), Jets.jetPolyScaleHom C m lam (MvPolynomial.C z) = MvPolynomial.C z :=
    fun lam z => (Jets.jetPolyScaleHom C m lam).commutes z
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hC, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C, hC, hC]
  · intro u
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Jets.jetPolyScaleHom_X, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X,
      Jets.jetPolyScaleHom_X, map_mul, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C,
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X, map_mul, hC,
      Jets.jetPolyScaleHom_X, ← mul_assoc, ← MvPolynomial.C_mul,
      conj_halfWindingRoot_pow_mul_windingRoot_pow]

/-- Complexification of `Variety.RealPointComparison.affineSpace ℝ n` is canonically isomorphic
as a real form to `RealForm.affine n`. -/
theorem tensorMvPolyEquiv_conj (n : ℕ)
    (x : ℂ ⊗[ℝ] MvPolynomial (Fin n) ℝ) :
    Jets.tensorMvPolyEquiv n (complexTensorConj (MvPolynomial (Fin n) ℝ) x) =
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom n (Jets.tensorMvPolyEquiv n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z p =>
    rw [complexTensorConj_tmul, Jets.tensorMvPolyEquiv_tmul, Jets.tensorMvPolyEquiv_tmul,
      map_mul, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C,
      Jets.affineConjRingHom_map_real]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]

theorem tensorMvPolyEquiv_symm_conj (n : ℕ) (g : MvPolynomial (Fin n) ℂ) :
    (Jets.tensorMvPolyEquiv n).symm
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n g) =
      complexTensorConj (MvPolynomial (Fin n) ℝ) ((Jets.tensorMvPolyEquiv n).symm g) := by
  apply (Jets.tensorMvPolyEquiv n).injective
  rw [(Jets.tensorMvPolyEquiv n).apply_symm_apply, tensorMvPolyEquiv_conj,
    (Jets.tensorMvPolyEquiv n).apply_symm_apply]

/-- Canonical real-form isomorphism `complexify (affineSpace ℝ n) ≅ RealForm.affine n`. -/
def complexifyAffineSpaceIso (n : ℕ) :
    RealForm.Iso (complexify (Variety.RealPointComparison.affineSpace ℝ n))
      (RealForm.affine n) where
  iso := Jets.specComplexifyIsoOfAlgEquiv (Jets.tensorMvPolyEquiv n).symm
  overC := Jets.specComplexifyIsoOfAlgEquiv_hom_overC (Jets.tensorMvPolyEquiv n).symm
  commutes :=
    Jets.specComplexifyIsoOfAlgEquiv_hom_conj (Jets.tensorMvPolyEquiv n).symm
      (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)
      (tensorMvPolyEquiv_symm_conj n)

end NegativeJets

/-! ### 3. Twisted real points and the dihedral isomorphism `twist ξ (𝒳_m) ≅ 𝒳_m^{-}` -/

/-- Explicit action of the twisted real structure `c ĥ(ξ)` (for `ξ = windingRootSystem`) on complex
points of `positiveJetVariety C m`: on jet tuples, it sends `a_{i,k}` to
`conj(ξ_m)^k * conj(a_{i,k})`. -/
theorem jetDihedralComplexPointEquiv_twistedConj (C : GermChart) (m : ℕ+)
    (p : (positiveJetVariety C m).toRealForm.X.Point (K := ℂ)) :
    (jetDihedralComplexPointEquiv C m 1
        (RealForm.conjPoint
          (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).toRealForm p)).val =
      fun (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) =>
        (Complex.conjAe ((muHatProj m windingRootSystem).val : ℂ)) ^ (k : ℕ) *
          Complex.conjAe ((jetDihedralComplexPointEquiv C m 1 p).val i k) := by
  have hpt :
      RealForm.conjPoint
          (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).toRealForm p =
        (positiveJetVariety C m).actionPoint deltaHatConj
          ((positiveJetVariety C m).actionPoint (deltaHatInl windingRootSystem) p) := by
    apply Subtype.ext
    rw [DihedralVariety.Object.actionPoint_conj, RealForm.conjPoint_val, RealForm.conjPoint_val,
      DihedralVariety.Object.actionPoint_inl_val]
    change specConj ≫ p.val ≫
        (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).real.sigma.asIso.hom =
      specConj ≫ (p.val ≫ ((positiveJetVariety C m).rot.action windingRootSystem).asIso.hom) ≫
        (positiveJetVariety C m).real.sigma.asIso.hom
    rw [DihedralVariety.twist_real_sigma_hom, Category.assoc]
  rw [hpt, jetDihedralComplexPointEquiv_actionPoint_conj,
    jetDihedralComplexPointEquiv_actionPoint_inl]
  funext i k
  dsimp only [scaleJet]
  rw [map_mul, map_pow]

/-- **Section 3.4 (real points of `𝒳_m` for the twisted real structure `c ĥ(ξ)`)**:
with `ξ = windingRootSystem` (`ξ_m = exp(2πi/m)`), a complex point `p` of `𝒳_m` is fixed by the
twisted real structure `c ĥ(ξ)` iff its jet tuple `a` satisfies
`conj(ξ_m)^k * conj(a_{i,k}) = a_{i,k}` (that is, `conj(γ)(ξ̄_m t) = γ(t)`). -/
theorem mem_twistedJet_realPoint_iff (C : GermChart) (m : ℕ+)
    (p : (positiveJetVariety C m).toRealForm.X.Point (K := ℂ)) :
    RealForm.conjPoint
        (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).toRealForm p = p ↔
      ∀ (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)),
        (Complex.conjAe ((muHatProj m windingRootSystem).val : ℂ)) ^ (k : ℕ) *
            Complex.conjAe ((jetDihedralComplexPointEquiv C m 1 p).val i k) =
          (jetDihedralComplexPointEquiv C m 1 p).val i k := by
  constructor
  · intro hp i k
    have h := congrFun (congrFun (jetDihedralComplexPointEquiv_twistedConj C m p) i) k
    rw [hp] at h
    exact h.symm
  · intro h
    apply (jetDihedralComplexPointEquiv C m 1).injective
    apply Subtype.ext
    rw [jetDihedralComplexPointEquiv_twistedConj]
    funext i k
    exact h i k

namespace NegativeJets

theorem negToPosSpecIso_overC (C : GermChart) (m : ℕ+) :
    (negToPosSpecIso C m).hom ≫ (negativeJetVariety C m).rot.toC =
      (positiveJetVariety C m).rot.toC := by
  change (negToPosSpecIso C m).hom ≫
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m (-1)).radical)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (jetCoordDim C m)) ℂ)))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m 1).radical)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (jetCoordDim C m)) ℂ)))
  rw [negToPosSpecIso_hom, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact (negToPosCoordAlgHom C m).commutes z

theorem negToPosSpecIso_equivariant (C : GermChart) (m : ℕ+) (η : muHat) :
    ((positiveJetVariety C m).rot.action η).asIso.hom ≫ (negToPosSpecIso C m).hom =
      (negToPosSpecIso C m).hom ≫ ((negativeJetVariety C m).rot.action η).asIso.hom := by
  rw [negToPosSpecIso_hom, jetDihedralVariety_rot_action_eq C m 1 η,
    jetDihedralVariety_rot_action_eq C m (-1) η, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  change quotientRotAlgHom C m 1 η (negToPosCoordAlgHom C m (Ideal.Quotient.mk _ g)) =
    negToPosCoordAlgHom C m (quotientRotAlgHom C m (-1) η (Ideal.Quotient.mk _ g))
  rw [negToPosCoordAlgHom_mk, quotientRotAlgHom_mk, quotientRotAlgHom_mk, negToPosCoordAlgHom_mk]
  exact congrArg (Ideal.Quotient.mk (jetIdealComplex C m 1).radical)
    (AlgHom.congr_fun (jetPolyScaleHom_comm C m ((muHatProj m η).val : ℂ) (halfWindingRoot m)) g)

theorem negToPosSpecIso_commutes (C : GermChart) (m : ℕ+) :
    (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).real.sigma.asIso.hom ≫
        (negToPosSpecIso C m).hom =
      (negToPosSpecIso C m).hom ≫ (negativeJetVariety C m).real.sigma.asIso.hom := by
  rw [negToPosSpecIso_hom, DihedralVariety.twist_real_sigma_hom,
    jetDihedralVariety_rot_action_eq C m 1 windingRootSystem,
    jetDihedralVariety_sigma_eq C m 1, jetDihedralVariety_sigma_eq C m (-1),
    Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (jetIdealComplex C m 1).radical
      (Jets.jetPolyScaleHom C m ((muHatProj m windingRootSystem).val : ℂ)
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m)
          (Jets.jetPolyScaleHom C m (halfWindingRoot m) g))) =
    Ideal.Quotient.mk (jetIdealComplex C m 1).radical
      (Jets.jetPolyScaleHom C m (halfWindingRoot m)
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m) g))
  exact congrArg (Ideal.Quotient.mk (jetIdealComplex C m 1).radical)
    (RingHom.congr_fun (halfWindingScale_intertwine_conj C m) g)

end NegativeJets

/-- **Section 3.4 (dihedral isomorphism between twisted positive jets and negative jets)**:
for `ξ = windingRootSystem`, the scaling `a_{i,k} ↦ exp(π i k / m) a_{i,k}` induces an isomorphism
of dihedral varieties `twist ξ (positiveJetVariety C m) ≅ negativeJetVariety C m`, intertwining
the twisted real structure `c ĥ(ξ)` with the standard real structure `c` and commuting with the
`μ̂`-action. -/
def twistedJetNegativeIso (C : GermChart) (m : ℕ+) :
    DihedralVariety.Iso
      (DihedralVariety.twist windingRootSystem (positiveJetVariety C m))
      (negativeJetVariety C m) where
  rot :=
    { iso := NegativeJets.negToPosSpecIso C m
      overC := NegativeJets.negToPosSpecIso_overC C m
      equivariant := NegativeJets.negToPosSpecIso_equivariant C m }
  commutes := NegativeJets.negToPosSpecIso_commutes C m

/-- Explicit action of `twistedJetNegativeIso C m` on complex points: it sends a complex jet
`a_{i,k}` to `exp(π i k / m) a_{i,k}` (`φ(t) = γ(e^{π i / m} t)`). -/
theorem twistedJetNegativeIso_complexPoint (C : GermChart) (m : ℕ+)
    (p : (positiveJetVariety C m).toRealForm.X.Point (K := ℂ)) :
    (jetDihedralComplexPointEquiv C m (-1)
        ⟨p.val ≫ (twistedJetNegativeIso C m).rot.iso.hom, by
          change (p.val ≫ (twistedJetNegativeIso C m).rot.iso.hom) ≫
              (negativeJetVariety C m).rot.toC = _
          rw [Category.assoc, (twistedJetNegativeIso C m).rot.overC]
          exact p.property⟩).val =
      scaleJet (halfWindingRoot m) (jetDihedralComplexPointEquiv C m 1 p).val := by
  let q := jetWeights C m
  let incPos := jetDihedralInclusion C m 1
  let incNeg := jetDihedralInclusion C m (-1)
  let pNeg : (negativeJetVariety C m).toRealForm.X.Point (K := ℂ) :=
    ⟨p.val ≫ (twistedJetNegativeIso C m).rot.iso.hom, by
      change (p.val ≫ (twistedJetNegativeIso C m).rot.iso.hom) ≫
          (negativeJetVariety C m).rot.toC = _
      rw [Category.assoc, (twistedJetNegativeIso C m).rot.overC]
      exact p.property⟩
  let pAmbPos : (DihedralVariety.diagonalObject q).toRealForm.X.Point (K := ℂ) :=
    ⟨p.val ≫ incPos.rot.hom, by
      change (p.val ≫ incPos.rot.hom) ≫ (DihedralVariety.diagonalObject q).rot.toC = _
      rw [Category.assoc, incPos.rot.overC]
      exact p.property⟩
  let pAmbNeg : (DihedralVariety.diagonalObject q).toRealForm.X.Point (K := ℂ) :=
    ⟨pNeg.val ≫ incNeg.rot.hom, by
      change (pNeg.val ≫ incNeg.rot.hom) ≫ (DihedralVariety.diagonalObject q).rot.toC = _
      rw [Category.assoc, incNeg.rot.overC]
      exact pNeg.property⟩
  have hcomm : (twistedJetNegativeIso C m).rot.iso.hom ≫ incNeg.rot.hom =
      incPos.rot.hom ≫ Spec.map (CommRingCat.ofHom
        (Jets.jetPolyScaleHom C m (halfWindingRoot m)).toRingHom) := by
    change (NegativeJets.negToPosSpecIso C m).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m (-1)).radical)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m 1).radical)) ≫
        Spec.map (CommRingCat.ofHom (Jets.jetPolyScaleHom C m (halfWindingRoot m)).toRingHom)
    rw [NegativeJets.negToPosSpecIso_hom, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have hAmb_eq : pAmbNeg.val =
      pAmbPos.val ≫ Spec.map (CommRingCat.ofHom
        (Jets.jetPolyScaleHom C m (halfWindingRoot m)).toRingHom) := by
    change (p.val ≫ (twistedJetNegativeIso C m).rot.iso.hom) ≫ incNeg.rot.hom = _
    rw [Category.assoc, hcomm, ← Category.assoc]
  have hring : Spec.preimage pAmbNeg.val =
      CommRingCat.ofHom (Jets.jetPolyScaleHom C m (halfWindingRoot m)).toRingHom ≫
        Spec.preimage pAmbPos.val := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, hAmb_eq]
  funext i k
  have hpos := congrFun (jetDihedralComplexPointEquiv_inclusion C m 1 p) (jetCoordEquiv C m (i, k))
  have hneg := congrFun (jetDihedralComplexPointEquiv_inclusion C m (-1) pNeg) (jetCoordEquiv C m (i, k))
  have hflatPos : jetTupleEquivFun ℂ C m (jetDihedralComplexPointEquiv C m 1 p).val
      (jetCoordEquiv C m (i, k)) = (jetDihedralComplexPointEquiv C m 1 p).val i k :=
    congrFun (congrFun ((jetTupleEquivFun ℂ C m).left_inv _) i) k
  have hflatNeg : jetTupleEquivFun ℂ C m (jetDihedralComplexPointEquiv C m (-1) pNeg).val
      (jetCoordEquiv C m (i, k)) = (jetDihedralComplexPointEquiv C m (-1) pNeg).val i k :=
    congrFun (congrFun ((jetTupleEquivFun ℂ C m).left_inv _) i) k
  rw [hflatPos] at hpos
  rw [hflatNeg] at hneg
  dsimp only [scaleJet]
  rw [← hneg, ← hpos]
  change (Spec.preimage pAmbNeg.val) (MvPolynomial.X (jetCoordEquiv C m (i, k))) =
    halfWindingRoot m ^ (k : ℕ) *
      (Spec.preimage pAmbPos.val) (MvPolynomial.X (jetCoordEquiv C m (i, k)))
  rw [hring]
  change (Spec.preimage pAmbPos.val)
      (Jets.jetPolyScaleHom C m (halfWindingRoot m) (MvPolynomial.X (jetCoordEquiv C m (i, k)))) = _
  rw [Jets.jetPolyScaleHom_X_pair, map_mul]
  congr 1
  have hbase : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (jetCoordDim C m)) ℂ)) ≫
      Spec.preimage pAmbPos.val = CommRingCat.ofHom (algebraMap ℂ ℂ) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact pAmbPos.property
  exact congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => f (halfWindingRoot m ^ (k : ℕ))) hbase

/-- **Section 3.4**: the isomorphism `twistedJetNegativeIso C m` induces a canonical bijection
between the real points of `𝒳_m` for the twisted real structure `c ĥ(ξ)` and the negative real
jets `{a : JetTuple ℝ C.ambient m // IsRealJet C m (-1) a}` (equivalently, the real points of
`negativeJetVariety C m`). -/
def twistedJetRealPointsEquiv (C : GermChart) (m : ℕ+) :
    RealForm.Point (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).toRealForm ≃
      {a : JetTuple ℝ C.ambient m // IsRealJet C m (-1) a} :=
  let e := twistedJetNegativeIso C m
  let toNegPt :
      RealForm.Point (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).toRealForm ≃
        RealForm.Point (negativeJetVariety C m).toRealForm :=
    { toFun := fun p =>
        ⟨⟨p.val.val ≫ e.rot.iso.hom, by
          change (p.val.val ≫ e.rot.iso.hom) ≫ (negativeJetVariety C m).rot.toC = _
          rw [Category.assoc, e.rot.overC]
          exact p.val.property⟩, by
          apply Subtype.ext
          rw [RealForm.conjPoint_val]
          have hp : specConj ≫ p.val.val ≫
              (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).real.sigma.asIso.hom =
              p.val.val := congrArg Subtype.val p.property
          calc specConj ≫ (p.val.val ≫ e.rot.iso.hom) ≫
                (negativeJetVariety C m).real.sigma.asIso.hom
              = specConj ≫ p.val.val ≫
                  (e.rot.iso.hom ≫ (negativeJetVariety C m).real.sigma.asIso.hom) := by
                simp only [Category.assoc]
            _ = specConj ≫ p.val.val ≫
                  ((DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).real.sigma.asIso.hom ≫
                    e.rot.iso.hom) := by
                rw [← e.commutes]
            _ = (specConj ≫ p.val.val ≫
                  (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).real.sigma.asIso.hom) ≫
                  e.rot.iso.hom := by
                simp only [Category.assoc]
            _ = p.val.val ≫ e.rot.iso.hom := by
                rw [hp]⟩
      invFun := fun q =>
        ⟨⟨q.val.val ≫ e.rot.iso.inv, by
          change (q.val.val ≫ e.rot.iso.inv) ≫
              (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).rot.toC = _
          have hover : e.rot.iso.inv ≫
              (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).rot.toC =
              (negativeJetVariety C m).rot.toC := by
            rw [← e.rot.overC, Iso.inv_hom_id_assoc]
          rw [Category.assoc, hover]
          exact q.val.property⟩, by
          apply Subtype.ext
          rw [RealForm.conjPoint_val]
          have hinv : e.rot.iso.inv ≫
              (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).real.sigma.asIso.hom =
              (negativeJetVariety C m).real.sigma.asIso.hom ≫ e.rot.iso.inv := by
            apply (cancel_epi e.rot.iso.hom).mp
            rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← e.commutes, Category.assoc,
              Iso.hom_inv_id, Category.comp_id]
          have hq : specConj ≫ q.val.val ≫ (negativeJetVariety C m).real.sigma.asIso.hom =
              q.val.val := congrArg Subtype.val q.property
          calc specConj ≫ (q.val.val ≫ e.rot.iso.inv) ≫
                (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).real.sigma.asIso.hom
              = specConj ≫ q.val.val ≫
                  (e.rot.iso.inv ≫
                    (DihedralVariety.twist windingRootSystem (positiveJetVariety C m)).real.sigma.asIso.hom) := by
                simp only [Category.assoc]
            _ = specConj ≫ q.val.val ≫
                  ((negativeJetVariety C m).real.sigma.asIso.hom ≫ e.rot.iso.inv) := by
                rw [hinv]
            _ = (specConj ≫ q.val.val ≫ (negativeJetVariety C m).real.sigma.asIso.hom) ≫
                  e.rot.iso.inv := by
                simp only [Category.assoc]
            _ = q.val.val ≫ e.rot.iso.inv := by
                rw [hq]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        change (p.val.val ≫ e.rot.iso.hom) ≫ e.rot.iso.inv = p.val.val
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      right_inv := fun q => by
        apply Subtype.ext
        apply Subtype.ext
        change (q.val.val ≫ e.rot.iso.inv) ≫ e.rot.iso.hom = q.val.val
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  toNegPt.trans (jetDihedralRealPointEquiv C m (-1))

/-! ### 4. Scheme-theoretic map `γ ↦ φ`, `φ(t) = γ(e^{π i / m} t)`, on `SchemeTruncatedArcs` -/

/-- At the scheme level, scaling the parameter by `t ↦ λ t` with `λ^m = -1` maps truncated arcs
with `f(γ) ≡ ε t^m mod t^{m+1}` to truncated arcs with `f(φ) ≡ (-ε) t^m mod t^{m+1}`. -/
def schemeTruncatedArcNegScale (g : SmoothGerm) (K : Type) [Field K] [Algebra ℝ K]
    (m : ℕ+) (ε : ℝ) (lam : Kˣ) (hlam : lam.val ^ (m : ℕ) = -1)
    (φ : SchemeTruncatedArcs g K m ε) : SchemeTruncatedArcs g K m (-ε) :=
  let sAlg : TruncArcRing K m →ₐ[ℝ] TruncArcRing K m :=
    (truncArcScaleEquiv K m lam).toAlgHom.restrictScalars ℝ
  let ψ : TruncatedArc g.X K m :=
    ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val, by
      rw [Category.assoc, φ.val.property, ← Spec.map_comp]
      congr 1
      ext r
      exact sAlg.commutes r⟩
  ⟨ψ, by
    constructor
    · rw [evalTruncatedArc]
      have hmap : truncatedArcMap g.f ψ =
          ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ (truncatedArcMap g.f φ.val).val, by
            rw [Category.assoc, (truncatedArcMap g.f φ.val).property, ← Spec.map_comp]
            congr 1
            ext r
            exact sAlg.commutes r⟩ := by
        apply Subtype.ext
        change (Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val) ≫ g.f.hom =
          Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val ≫ g.f.hom
        rw [Category.assoc]
      rw [hmap, affineRingPointEquiv_baseChange (affineLine ℝ) sAlg (truncatedArcMap g.f φ.val),
        AlgHom.comp_apply]
      change truncArcScaleEquiv K m lam (evalTruncatedArc g φ.val) = _
      rw [φ.property.1, map_mul, map_pow, Jets.truncArcScaleEquiv_var, mul_pow,
        ← map_pow, hlam, map_neg, map_one]
      have hε : truncArcScaleEquiv K m lam (algebraMap ℝ (TruncArcRing K m) ε) =
          algebraMap ℝ (TruncArcRing K m) ε := sAlg.commutes ε
      rw [hε, map_neg]
      ring
    · apply Subtype.ext
      change Spec.map (CommRingCat.ofHom (truncArcEvalZero K m).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val) =
        (realPointToFieldPoint K g.z).val
      rw [← Category.assoc, ← Spec.map_comp]
      have hev : CommRingCat.ofHom sAlg.toRingHom ≫
          CommRingCat.ofHom (truncArcEvalZero K m).toRingHom =
          CommRingCat.ofHom (truncArcEvalZero K m).toRingHom := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        exact Jets.truncArcEvalZero_scale K m lam r
      rw [hev]
      exact congrArg Subtype.val φ.property.2⟩

/-- **Section 3.4 (`γ ↦ φ`, `φ(t) = γ(e^{π i / m} t)`)**:
bijection between complex positive truncated arcs (`f(γ) ≡ t^m mod t^{m+1}`, `γ(0) = z`) and
complex negative truncated arcs (`f(φ) ≡ -t^m mod t^{m+1}`, `φ(0) = z`). -/
def schemeTruncatedArcPosToNeg (g : SmoothGerm) (m : ℕ+) :
    SchemeTruncatedArcs g ℂ m 1 ≃ SchemeTruncatedArcs g ℂ m (-1) where
  toFun := schemeTruncatedArcNegScale g ℂ m 1 (halfWindingRootUnit m) (halfWindingRoot_pow_m m)
  invFun φ :=
    let ψ := schemeTruncatedArcNegScale g ℂ m (-1) (halfWindingRootUnit m)⁻¹
      (by
        change (halfWindingRoot m)⁻¹ ^ (m : ℕ) = -1
        exact halfWindingRoot_inv_pow_m m) φ
    ⟨ψ.val, by simpa only [neg_neg] using ψ.property⟩
  left_inv φ := by
    apply Subtype.ext
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom
        ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)⁻¹).toAlgHom.restrictScalars ℝ).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom
        ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).toAlgHom.restrictScalars ℝ).toRingHom) ≫
        φ.val.val) = φ.val.val
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp :
        CommRingCat.ofHom
          ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).toAlgHom.restrictScalars ℝ).toRingHom ≫
        CommRingCat.ofHom
          ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)⁻¹).toAlgHom.restrictScalars ℝ).toRingHom =
        𝟙 (CommRingCat.of (TruncArcRing ℂ m)) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact (truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).symm_apply_apply x
    rw [hcomp, Spec.map_id, Category.id_comp]
  right_inv φ := by
    apply Subtype.ext
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom
        ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).toAlgHom.restrictScalars ℝ).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom
        ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)⁻¹).toAlgHom.restrictScalars ℝ).toRingHom) ≫
        φ.val.val) = φ.val.val
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp :
        CommRingCat.ofHom
          ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)⁻¹).toAlgHom.restrictScalars ℝ).toRingHom ≫
        CommRingCat.ofHom
          ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).toAlgHom.restrictScalars ℝ).toRingHom =
        𝟙 (CommRingCat.of (TruncArcRing ℂ m)) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact (truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).apply_symm_apply x
    rw [hcomp, Spec.map_id, Category.id_comp]

/-- **Section 3.4 (intertwining of real structures on scheme-theoretic truncated arcs)**:
the map `γ ↦ φ`, `φ(t) = γ(e^{π i / m} t)`, intertwines the twisted conjugation
`γ ↦ conj(γ)(ξ̄_m t)` on complex positive truncated arcs with standard complex conjugation
`φ ↦ conj(φ)(t)` on complex negative truncated arcs. -/
theorem schemeTruncatedArcPosToNeg_intertwine_conj (g : SmoothGerm) (m : ℕ+)
    (γ : SchemeTruncatedArcs g ℂ m 1) :
    schemeTruncatedArcPosToNeg g m
        (schemeTruncatedArcConj g m 1
          (schemeTruncatedArcScale g ℂ m 1 (muHatProj m windingRootSystem).val
            (by
              have h := (muHatProj m windingRootSystem).property
              rw [mem_rootsOfUnity] at h
              rw [← Units.val_pow_eq_pow_val, h, Units.val_one]) γ)) =
      schemeTruncatedArcConj g m (-1) (schemeTruncatedArcPosToNeg g m γ) := by
  apply Subtype.ext
  apply Subtype.ext
  let sLam : TruncArcRing ℂ m →+* TruncArcRing ℂ m :=
    ((truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).toAlgHom.restrictScalars ℝ).toRingHom
  let sXi : TruncArcRing ℂ m →+* TruncArcRing ℂ m :=
    ((truncArcScaleEquiv ℂ m (muHatProj m windingRootSystem).val).toAlgHom.restrictScalars ℝ).toRingHom
  let cHom : TruncArcRing ℂ m →+* TruncArcRing ℂ m :=
    (truncArcConjEquiv m).toAlgHom.toRingHom
  change Spec.map (CommRingCat.ofHom sLam) ≫
      (Spec.map (CommRingCat.ofHom cHom) ≫ (Spec.map (CommRingCat.ofHom sXi) ≫ γ.val.val)) =
    Spec.map (CommRingCat.ofHom cHom) ≫ (Spec.map (CommRingCat.ofHom sLam) ≫ γ.val.val)
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using Polynomial.induction_on with
  | C z =>
    change sLam (cHom (sXi (Ideal.Quotient.mk _ (Polynomial.C z)))) =
      cHom (sLam (Ideal.Quotient.mk _ (Polynomial.C z)))
    have hC_sXi : sXi (Ideal.Quotient.mk _ (Polynomial.C z)) =
        Ideal.Quotient.mk _ (Polynomial.C z) :=
      (truncArcScaleEquiv ℂ m (muHatProj m windingRootSystem).val).commutes z
    have hC_sLam : ∀ w : ℂ, sLam (Ideal.Quotient.mk _ (Polynomial.C w)) =
        Ideal.Quotient.mk _ (Polynomial.C w) :=
      fun w => (truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).commutes w
    have hC_cHom : cHom (Ideal.Quotient.mk _ (Polynomial.C z)) =
        Ideal.Quotient.mk _ (Polynomial.C (Complex.conjAe z)) := by
      change Ideal.Quotient.mk _ (Polynomial.map Complex.conjAe.toRingHom (Polynomial.C z)) = _
      rw [Polynomial.map_C]
      rfl
    rw [hC_sXi, hC_cHom, hC_sLam, hC_sLam, hC_cHom]
  | add p q hp hq =>
    have hmk : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ ((m : ℕ) + 1)} :
        Ideal (Polynomial ℂ)) (p + q) =
        Ideal.Quotient.mk _ p + Ideal.Quotient.mk _ q := rfl
    change sLam (cHom (sXi (Ideal.Quotient.mk _ (p + q)))) =
      cHom (sLam (Ideal.Quotient.mk _ (p + q)))
    rw [hmk, map_add, map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a _ =>
    have hmk : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ ((m : ℕ) + 1)} :
        Ideal (Polynomial ℂ)) (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        algebraMap ℂ (TruncArcRing ℂ m) a * truncArcVar ℂ m ^ (n + 1) := by
      change Ideal.Quotient.mk _ (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        Ideal.Quotient.mk _ (Polynomial.C a) * (Ideal.Quotient.mk _ Polynomial.X) ^ (n + 1)
      rw [← map_pow, ← map_mul]
    change sLam (cHom (sXi (Ideal.Quotient.mk _ (Polynomial.C a * Polynomial.X ^ (n + 1))))) =
      cHom (sLam (Ideal.Quotient.mk _ (Polynomial.C a * Polynomial.X ^ (n + 1))))
    rw [hmk, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      map_pow]
    have hC_sXi : sXi (algebraMap ℂ (TruncArcRing ℂ m) a) = algebraMap ℂ (TruncArcRing ℂ m) a :=
      (truncArcScaleEquiv ℂ m (muHatProj m windingRootSystem).val).commutes a
    have hC_sLam : ∀ w : ℂ, sLam (algebraMap ℂ (TruncArcRing ℂ m) w) =
        algebraMap ℂ (TruncArcRing ℂ m) w :=
      fun w => (truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).commutes w
    have hC_cHom : ∀ w : ℂ, cHom (algebraMap ℂ (TruncArcRing ℂ m) w) =
        algebraMap ℂ (TruncArcRing ℂ m) (Complex.conjAe w) := fun w => by
      change Ideal.Quotient.mk _ (Polynomial.map Complex.conjAe.toRingHom (Polynomial.C w)) = _
      rw [Polynomial.map_C]
      rfl
    have hX_sXi : sXi (truncArcVar ℂ m) =
        algebraMap ℂ (TruncArcRing ℂ m) ((muHatProj m windingRootSystem).val : ℂ) *
          truncArcVar ℂ m :=
      Jets.truncArcScaleEquiv_var ℂ m (muHatProj m windingRootSystem).val
    have hX_sLam : sLam (truncArcVar ℂ m) =
        algebraMap ℂ (TruncArcRing ℂ m) (halfWindingRoot m) * truncArcVar ℂ m :=
      Jets.truncArcScaleEquiv_var ℂ m (halfWindingRootUnit m)
    have hX_cHom : cHom (truncArcVar ℂ m) = truncArcVar ℂ m :=
      Jets.truncArcConjEquiv_var m
    rw [hC_sXi, hC_cHom, hC_sLam, hC_sLam, hC_cHom, hX_sXi, map_mul, hC_cHom, hX_cHom, map_mul,
      hC_sLam, hX_sLam, map_mul, hC_cHom, hX_cHom]
    congr 2
    rw [← mul_assoc, ← map_mul, mul_comm (Complex.conjAe ((muHatProj m windingRootSystem).val : ℂ))]
    have h1 : halfWindingRoot m * Complex.conjAe ((muHatProj m windingRootSystem).val : ℂ) =
        Complex.conjAe (halfWindingRoot m) := by
      simpa using halfWindingRoot_pow_mul_conj_windingRoot_pow m 1
    rw [h1]

/-- Under a certified chart `PresentsGerm g C`, `schemeTruncatedArcPosToNeg g m` corresponds to
`scaleJet (halfWindingRoot m)` on complex jet tuples (`a_{i,k} ↦ e^{π i k / m} a_{i,k}`). -/
theorem PresentsGerm.schemeTruncatedArcsEquiv_posToNeg {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) (φ : SchemeTruncatedArcs g ℂ m 1) :
    (hP.schemeTruncatedArcsEquiv ℂ m (-1) (schemeTruncatedArcPosToNeg g m φ)).val =
      scaleJet (halfWindingRoot m) (hP.schemeTruncatedArcsEquiv ℂ m 1 φ).val := by
  let W := Variety.openObject g.X hP.openNeigh
  let _ : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let sAlg : TruncArcRing ℂ m →ₐ[ℝ] TruncArcRing ℂ m :=
    (truncArcScaleEquiv ℂ m (halfWindingRootUnit m)).toAlgHom.restrictScalars ℝ
  have hlift : Jets.liftTruncatedArcToOpen hP (schemeTruncatedArcPosToNeg g m φ) =
      ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ (Jets.liftTruncatedArcToOpen hP φ).val, by
        rw [Category.assoc, (Jets.liftTruncatedArcToOpen hP φ).property, ← Spec.map_comp]
        congr 1
        ext r
        exact sAlg.commutes r⟩ := by
    apply Subtype.ext
    apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
    rw [Jets.liftTruncatedArcToOpen_fac, Category.assoc, Jets.liftTruncatedArcToOpen_fac]
    rfl
  funext i k
  change Jets.truncArcCoeff ℂ m k
      (affineRingPointEquiv W (TruncArcRing ℂ m)
        (Jets.liftTruncatedArcToOpen hP (schemeTruncatedArcPosToNeg g m φ))
        (hP.coordMap (MvPolynomial.X i))) =
    (halfWindingRoot m) ^ (k : ℕ) * Jets.truncArcCoeff ℂ m k
      (affineRingPointEquiv W (TruncArcRing ℂ m)
        (Jets.liftTruncatedArcToOpen hP φ)
        (hP.coordMap (MvPolynomial.X i)))
  rw [hlift, affineRingPointEquiv_baseChange W sAlg (Jets.liftTruncatedArcToOpen hP φ),
    AlgHom.comp_apply]
  exact Jets.truncArcCoeff_scale ℂ m (halfWindingRootUnit m) _ k

/-- Under a certified chart `PresentsGerm g C`, `schemeTruncatedArcPosToNeg g m` matches
`twistedJetNegativeIso C m` on complex points. -/
theorem PresentsGerm.schemeTruncatedArcsComplexEquiv_posToNeg {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) (φ : SchemeTruncatedArcs g ℂ m 1) :
    hP.schemeTruncatedArcsComplexEquiv m (-1) (schemeTruncatedArcPosToNeg g m φ) =
      ⟨(hP.schemeTruncatedArcsComplexEquiv m 1 φ).val ≫ (twistedJetNegativeIso C m).rot.iso.hom, by
        change ((hP.schemeTruncatedArcsComplexEquiv m 1 φ).val ≫
            (twistedJetNegativeIso C m).rot.iso.hom) ≫ (negativeJetVariety C m).rot.toC = _
        rw [Category.assoc, (twistedJetNegativeIso C m).rot.overC]
        exact (hP.schemeTruncatedArcsComplexEquiv m 1 φ).property⟩ := by
  apply (jetDihedralComplexPointEquiv C m (-1)).injective
  apply Subtype.ext
  rw [twistedJetNegativeIso_complexPoint]
  simp only [PresentsGerm.schemeTruncatedArcsComplexEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  exact hP.schemeTruncatedArcsEquiv_posToNeg m φ

/-! ### 5. Grothendieck-ring identities for `remark_3_5_involution` on `[𝒳_m]` -/

/-- In `K^{♭, δ̂} Var_ℝ`, the Remark 3.5 involution sends `[𝒳_m]` to `[negativeJetVariety C m]`. -/
theorem remark_3_5_involutionRaw_positiveJet (C : GermChart) (m : ℕ+) :
    remark_3_5_involutionRaw (DihedralVariety.cls (positiveJetVariety C m)) =
      DihedralVariety.cls (negativeJetVariety C m) := by
  change DihedralVariety.twistRaw windingRootSystem (DihedralVariety.cls (positiveJetVariety C m)) = _
  rw [DihedralVariety.twistRaw_cls]
  exact DihedralVariety.cls_iso (twistedJetNegativeIso C m)

/-- **Section 3.4**: in `K^{δ̂} Var_ℝ`, the Remark 3.5 involution sends `[𝒳_m]` to the class of
the negative truncated-arc dihedral variety `negativeJetVariety C m`. -/
theorem remark_3_5_involution_positiveJet (C : GermChart) (m : ℕ+) :
    remark_3_5_involution (DihedralVariety.clsK (positiveJetVariety C m)) =
      DihedralVariety.clsK (negativeJetVariety C m) := by
  rw [remark_3_5_involution_clsK isTopologicalGenerator_windingRootSystem]
  exact DihedralVariety.clsK_iso (twistedJetNegativeIso C m)

/-- **Section 3.4**: applying `Ξ` after the Remark 3.5 involution sends `[𝒳_m]` to the class of
the negative real truncated-arc variety in `K RVar`. -/
theorem Xi_remark_3_5_involution_positiveJet (C : GermChart) (m : ℕ+) :
    Xi (remark_3_5_involution (DihedralVariety.clsK (positiveJetVariety C m))) =
      XiR (Variety.cls (negativeJetVarietyReal C m)) := by
  rw [remark_3_5_involution_positiveJet, jetDihedralVariety_Xi_clsK]

/-! ### 6. Localization at `[𝔸]` and the negative motivic zeta function `Z^{-1}(T)` -/

/-- The class `[𝔸]` of the affine line with trivial `μ̂`-action in `K^{δ̂} Var_ℝ`. -/
def dihedralAffineLineClass : KDeltaHatVarR :=
  DihedralVariety.clsK (DihedralVariety.affineTrivial 1)

/-- The class `[𝔸]` of the real affine line in `K RVar`. -/
def realAffineLineClass : KRVar :=
  XiR (Variety.cls (affineLine ℝ))

/-- `Φ : K^{δ̂} Var_ℝ →+* K Var_ℝ` sends `dihedralAffineLineClass` to `[𝔸^1_ℝ]`. -/
theorem Phi_dihedralAffineLineClass :
    Phi dihedralAffineLineClass = Variety.cls (affineLine ℝ) := by
  rw [dihedralAffineLineClass, Phi_clsK, DihedralVariety.affineTrivial_toRealForm,
    ← RealForm.cls_iso (NegativeJets.complexifyAffineSpaceIso 1),
    realFormEquiv_symm_class_complexify]

/-- `Ξ : K^{δ̂} Var_ℝ →+* K RVar` sends `dihedralAffineLineClass` to `realAffineLineClass`. -/
theorem Xi_dihedralAffineLineClass_eq_realAffineLineClass :
    Xi dihedralAffineLineClass = realAffineLineClass := by
  change XiR (Phi dihedralAffineLineClass) = realAffineLineClass
  rw [Phi_dihedralAffineLineClass]
  rfl

/-- The Remark 3.5 involution fixes `[𝔸]` in `K^{δ̂} Var_ℝ`. -/
theorem remark_3_5_involution_dihedralAffineLineClass :
    remark_3_5_involution dihedralAffineLineClass = dihedralAffineLineClass := by
  rw [dihedralAffineLineClass, remark_3_5_involution_clsK isTopologicalGenerator_windingRootSystem]
  exact DihedralVariety.clsK_iso (DihedralVariety.twistAffineTrivialIso windingRootSystem 1)

/-- The localized Grothendieck ring `K^{δ̂} Var_ℝ[[𝔸]⁻¹]`. -/
abbrev KDeltaHatVarRLoc := Localization.Away dihedralAffineLineClass

/-- The localized real Grothendieck ring `K RVar[[𝔸]⁻¹]`. -/
abbrev KRVarLoc := Localization.Away realAffineLineClass

/-- The unit `[𝔸]` in `K^{δ̂} Var_ℝ[[𝔸]⁻¹]`. -/
def dihedralAffineLineUnit : KDeltaHatVarRLocˣ :=
  (IsLocalization.Away.algebraMap_isUnit dihedralAffineLineClass).unit

@[simp]
theorem dihedralAffineLineUnit_val :
    (dihedralAffineLineUnit : KDeltaHatVarRLoc) =
      algebraMap KDeltaHatVarR KDeltaHatVarRLoc dihedralAffineLineClass :=
  IsUnit.unit_spec _

/-- The unit `[𝔸]` in `K RVar[[𝔸]⁻¹]`. -/
def realAffineLineUnit : KRVarLocˣ :=
  (IsLocalization.Away.algebraMap_isUnit realAffineLineClass).unit

@[simp]
theorem realAffineLineUnit_val :
    (realAffineLineUnit : KRVarLoc) =
      algebraMap KRVar KRVarLoc realAffineLineClass :=
  IsUnit.unit_spec _

/-- The localization of `Ξ : K^{δ̂} Var_ℝ →+* K RVar` to `K^{δ̂} Var_ℝ[[𝔸]⁻¹] →+* K RVar[[𝔸]⁻¹]`. -/
def XiLoc : KDeltaHatVarRLoc →+* KRVarLoc :=
  IsLocalization.Away.lift dihedralAffineLineClass
    (g := (algebraMap KRVar KRVarLoc).comp Xi)
    (by
      rw [RingHom.comp_apply, Xi_dihedralAffineLineClass_eq_realAffineLineClass]
      exact IsLocalization.Away.algebraMap_isUnit realAffineLineClass)

@[simp]
theorem XiLoc_algebraMap (x : KDeltaHatVarR) :
    XiLoc (algebraMap KDeltaHatVarR KDeltaHatVarRLoc x) =
      algebraMap KRVar KRVarLoc (Xi x) :=
  IsLocalization.lift_eq _ x

@[simp]
theorem XiLoc_dihedralAffineLineUnit :
    Units.map XiLoc.toMonoidHom dihedralAffineLineUnit = realAffineLineUnit := by
  apply Units.ext
  change XiLoc (dihedralAffineLineUnit : KDeltaHatVarRLoc) = (realAffineLineUnit : KRVarLoc)
  rw [dihedralAffineLineUnit_val, realAffineLineUnit_val, XiLoc_algebraMap,
    Xi_dihedralAffineLineClass_eq_realAffineLineClass]

namespace NegativeJets

/-- The underlying ring endomorphism of `remark_3_5_involutionLoc`. -/
def remark_3_5_involutionLocHom : KDeltaHatVarRLoc →+* KDeltaHatVarRLoc :=
  IsLocalization.Away.lift dihedralAffineLineClass
    (g := (algebraMap KDeltaHatVarR KDeltaHatVarRLoc).comp remark_3_5_involution.toRingHom)
    (by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        remark_3_5_involution_dihedralAffineLineClass]
      exact IsLocalization.Away.algebraMap_isUnit dihedralAffineLineClass)

theorem remark_3_5_involutionLocHom_algebraMap (x : KDeltaHatVarR) :
    remark_3_5_involutionLocHom (algebraMap KDeltaHatVarR KDeltaHatVarRLoc x) =
      algebraMap KDeltaHatVarR KDeltaHatVarRLoc (remark_3_5_involution x) :=
  IsLocalization.lift_eq _ x

theorem remark_3_5_involutionLocHom_comp_self :
    remark_3_5_involutionLocHom.comp remark_3_5_involutionLocHom =
      RingHom.id KDeltaHatVarRLoc := by
  apply IsLocalization.ringHom_ext (Submonoid.powers dihedralAffineLineClass)
  ext x
  simp only [RingHom.comp_apply, RingHom.id_apply, remark_3_5_involutionLocHom_algebraMap]
  rw [remark_3_5_involution_involutive]

end NegativeJets

/-- The localization of the Remark 3.5 involution to a ring involution of `K^{δ̂} Var_ℝ[[𝔸]⁻¹]`. -/
def remark_3_5_involutionLoc : KDeltaHatVarRLoc ≃+* KDeltaHatVarRLoc :=
  RingEquiv.ofRingHom NegativeJets.remark_3_5_involutionLocHom
    NegativeJets.remark_3_5_involutionLocHom
    NegativeJets.remark_3_5_involutionLocHom_comp_self
    NegativeJets.remark_3_5_involutionLocHom_comp_self

@[simp]
theorem remark_3_5_involutionLoc_algebraMap (x : KDeltaHatVarR) :
    remark_3_5_involutionLoc (algebraMap KDeltaHatVarR KDeltaHatVarRLoc x) =
      algebraMap KDeltaHatVarR KDeltaHatVarRLoc (remark_3_5_involution x) :=
  NegativeJets.remark_3_5_involutionLocHom_algebraMap x

theorem remark_3_5_involutionLoc_involutive : Function.Involutive remark_3_5_involutionLoc :=
  fun x => by
    change (NegativeJets.remark_3_5_involutionLocHom.comp
      NegativeJets.remark_3_5_involutionLocHom) x = x
    rw [NegativeJets.remark_3_5_involutionLocHom_comp_self, RingHom.id_apply]

@[simp]
theorem remark_3_5_involutionLoc_dihedralAffineLineUnit :
    Units.map remark_3_5_involutionLoc.toRingHom.toMonoidHom dihedralAffineLineUnit =
      dihedralAffineLineUnit := by
  apply Units.ext
  change remark_3_5_involutionLoc (dihedralAffineLineUnit : KDeltaHatVarRLoc) =
    (dihedralAffineLineUnit : KDeltaHatVarRLoc)
  rw [dihedralAffineLineUnit_val, remark_3_5_involutionLoc_algebraMap,
    remark_3_5_involution_dihedralAffineLineClass]

/-- **Section 3.4 (evaluation on normalized jet classes)**:
applying `XiLoc ∘ remark_3_5_involutionLoc` to `[𝒳_m] [𝔸]^{-md}` yields
`[negativeJetVarietyReal C m] [𝔸]^{-md}` in `K RVar[[𝔸]⁻¹]`. -/
theorem XiLoc_remark_3_5_involutionLoc_jet_coeff (C : GermChart) (m : ℕ+) :
    XiLoc (remark_3_5_involutionLoc
        (algebraMap KDeltaHatVarR KDeltaHatVarRLoc
            (DihedralVariety.clsK (positiveJetVariety C m)) *
          ((dihedralAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KDeltaHatVarRLocˣ) :
            KDeltaHatVarRLoc))) =
      algebraMap KRVar KRVarLoc (XiR (Variety.cls (negativeJetVarietyReal C m))) *
        ((realAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KRVarLocˣ) : KRVarLoc) := by
  have hmap : ∀ {R S : Type 1} [CommRing R] [CommRing S] (φ : R →+* S) (u : Rˣ) (z : ℤ),
      φ ((u ^ z : Rˣ) : R) = (((Units.map φ.toMonoidHom u) ^ z : Sˣ) : S) := fun φ u z => by
    rw [← map_zpow (Units.map φ.toMonoidHom) u z]
    rfl
  rw [map_mul, map_mul, remark_3_5_involutionLoc_algebraMap, XiLoc_algebraMap,
    Xi_remark_3_5_involution_positiveJet]
  congr 1
  have h1 := hmap remark_3_5_involutionLoc.toRingHom dihedralAffineLineUnit (-((m : ℕ) * C.dim : ℤ))
  rw [remark_3_5_involutionLoc_dihedralAffineLineUnit] at h1
  change XiLoc (remark_3_5_involutionLoc.toRingHom
      ((dihedralAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KDeltaHatVarRLocˣ) :
        KDeltaHatVarRLoc)) = _
  rw [h1]
  have h2 := hmap XiLoc dihedralAffineLineUnit (-((m : ℕ) * C.dim : ℤ))
  rw [XiLoc_dihedralAffineLineUnit] at h2
  exact h2

section NegativeZeta

private abbrev P₀ := closedRealLaurentKummerGround.toPaperGround

variable (Θ : ReducedRESRing P₀ →+* KDeltaHatVarR)
  (hΘ : Θ (Retraction.reducedRESAffineClass P₀) = dihedralAffineLineClass)

/-- The `m`-th dihedral zeta coefficient `(η ∘ h_m^Θ ∘ ∫^◇)([𝒳]) ∈ K^{δ̂} Var_ℝ[[𝔸]⁻¹]`, before
applying `Ξ` or the Remark 3.5 involution. -/
def dihedralZetaCoeff (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) : KDeltaHatVarRLoc :=
  positiveZetaCoeff
    ((algebraMap KDeltaHatVarR KDeltaHatVarRLoc).comp Θ)
    dihedralAffineLineUnit
    (by rw [RingHom.comp_apply, hΘ, dihedralAffineLineUnit_val])
    C hC m

/-- The dihedral motivic zeta series `∑_{m ∈ ℤ^+} (η ∘ h_m^Θ ∘ ∫^◇)([𝒳]) T^m` in
`K^{δ̂} Var_ℝ[[𝔸]⁻¹]⟦T⟧`. -/
def dihedralZeta (C : GermChart) (hC : C.EtaleAtOrigin) : PowerSeries KDeltaHatVarRLoc :=
  positiveZeta
    ((algebraMap KDeltaHatVarR KDeltaHatVarRLoc).comp Θ)
    dihedralAffineLineUnit
    (by rw [RingHom.comp_apply, hΘ, dihedralAffineLineUnit_val])
    C hC

/-- **Section 3.4 (coefficients of the negative motivic zeta function `Z^{-1}(T)`)**:
evaluates `XiLoc` on the Remark 3.5 involution `remark_3_5_involutionLoc` of the `m`-th dihedral
zeta coefficient `dihedralZetaCoeff Θ hΘ C hC m`. -/
def negativeZetaCoeff (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) : KRVarLoc :=
  XiLoc (remark_3_5_involutionLoc (dihedralZetaCoeff Θ hΘ C hC m))

/-- **Section 3.4 (the negative motivic zeta function `Z^{-1}(T)`)**:
the formal power series in `K RVar[[𝔸]⁻¹]⟦T⟧` obtained by mapping each coefficient of
`dihedralZeta Θ hΘ C hC` through `XiLoc.comp remark_3_5_involutionLoc.toRingHom`. -/
def negativeZeta (C : GermChart) (hC : C.EtaleAtOrigin) : PowerSeries KRVarLoc :=
  PowerSeries.map (XiLoc.comp remark_3_5_involutionLoc.toRingHom) (dihedralZeta Θ hΘ C hC)

/-- Convenience wrapper defining `Z^{-1}(T)` for a smooth real germ `g : SmoothGerm` with a
certified chart `hP : PresentsGerm g C`. -/
def negativeZetaOfGerm (g : SmoothGerm) {C : GermChart} (hP : PresentsGerm g C) :
    PowerSeries KRVarLoc :=
  negativeZeta Θ hΘ C hP.etaleAtOrigin

@[simp]
theorem negativeZeta_coeff_zero (C : GermChart) (hC : C.EtaleAtOrigin) :
    PowerSeries.coeff 0 (negativeZeta Θ hΘ C hC) = 0 := by
  rw [negativeZeta, PowerSeries.coeff_map, dihedralZeta, positiveZeta_coeff_zero, map_zero]

@[simp]
theorem negativeZeta_coeff_pos (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (negativeZeta Θ hΘ C hC) = negativeZetaCoeff Θ hΘ C hC m := by
  rw [negativeZeta, PowerSeries.coeff_map, dihedralZeta, positiveZeta_coeff_pos]
  rfl

/-- Applying `XiLoc` directly to `dihedralZetaCoeff` recovers `positiveZetaCoeff` at
`algebraMap ∘ Ξ ∘ Θ`. -/
theorem XiLoc_dihedralZetaCoeff (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    XiLoc (dihedralZetaCoeff Θ hΘ C hC m) =
      positiveZetaCoeff
        ((algebraMap KRVar KRVarLoc).comp (Xi.comp Θ))
        realAffineLineUnit
        (by rw [RingHom.comp_apply, RingHom.comp_apply, hΘ, Xi_dihedralAffineLineClass_eq_realAffineLineClass,
          realAffineLineUnit_val])
        C hC m := by
  rw [dihedralZetaCoeff, positiveZetaCoeff_map]
  have hcomp : XiLoc.comp ((algebraMap KDeltaHatVarR KDeltaHatVarRLoc).comp Θ) =
      (algebraMap KRVar KRVarLoc).comp (Xi.comp Θ) := by
    ext x
    simp
  simp_rw [hcomp, XiLoc_dihedralAffineLineUnit]

/-- By naturality of `positiveZetaCoeff`, `negativeZetaCoeff` equals `positiveZetaCoeff` evaluated
at the twisted coefficient homomorphism `algebraMap ∘ Ξ ∘ remark_3_5_involution ∘ Θ`. -/
theorem negativeZetaCoeff_eq_positiveZetaCoeff_twisted (C : GermChart) (hC : C.EtaleAtOrigin)
    (m : ℕ+) :
    negativeZetaCoeff Θ hΘ C hC m =
      positiveZetaCoeff
        ((algebraMap KRVar KRVarLoc).comp (Xi.comp (remark_3_5_involution.toRingHom.comp Θ)))
        realAffineLineUnit
        (by
          rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hΘ,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            remark_3_5_involution_dihedralAffineLineClass, Xi_dihedralAffineLineClass_eq_realAffineLineClass,
            realAffineLineUnit_val])
        C hC m := by
  rw [negativeZetaCoeff]
  have h1 := positiveZetaCoeff_map
    ((algebraMap KDeltaHatVarR KDeltaHatVarRLoc).comp Θ)
    (XiLoc.comp remark_3_5_involutionLoc.toRingHom)
    dihedralAffineLineUnit
    (by rw [RingHom.comp_apply, hΘ, dihedralAffineLineUnit_val]) C hC m
  change (XiLoc.comp remark_3_5_involutionLoc.toRingHom) (dihedralZetaCoeff Θ hΘ C hC m) = _
  rw [dihedralZetaCoeff, h1]
  have hcomp : (XiLoc.comp remark_3_5_involutionLoc.toRingHom).comp
      ((algebraMap KDeltaHatVarR KDeltaHatVarRLoc).comp Θ) =
      (algebraMap KRVar KRVarLoc).comp (Xi.comp (remark_3_5_involution.toRingHom.comp Θ)) := by
    ext x
    simp
  have hunit : Units.map (XiLoc.comp remark_3_5_involutionLoc.toRingHom).toMonoidHom
      dihedralAffineLineUnit = realAffineLineUnit := by
    apply Units.ext
    change XiLoc (remark_3_5_involutionLoc (dihedralAffineLineUnit : KDeltaHatVarRLoc)) =
      (realAffineLineUnit : KRVarLoc)
    rw [dihedralAffineLineUnit_val, remark_3_5_involutionLoc_algebraMap,
      remark_3_5_involution_dihedralAffineLineClass, XiLoc_algebraMap,
      Xi_dihedralAffineLineClass_eq_realAffineLineClass, realAffineLineUnit_val]
  simp_rw [hcomp, hunit]

/-- By naturality of `positiveZeta`, `negativeZeta` equals `positiveZeta` evaluated at the twisted
coefficient homomorphism `algebraMap ∘ Ξ ∘ remark_3_5_involution ∘ Θ`. -/
theorem negativeZeta_eq_positiveZeta_twisted (C : GermChart) (hC : C.EtaleAtOrigin) :
    negativeZeta Θ hΘ C hC =
      positiveZeta
        ((algebraMap KRVar KRVarLoc).comp (Xi.comp (remark_3_5_involution.toRingHom.comp Θ)))
        realAffineLineUnit
        (by
          rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hΘ,
            RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            remark_3_5_involution_dihedralAffineLineClass, Xi_dihedralAffineLineClass_eq_realAffineLineClass,
            realAffineLineUnit_val])
        C hC := by
  ext n
  cases n with
  | zero =>
    rw [negativeZeta_coeff_zero, positiveZeta_coeff_zero]
  | succ k =>
    exact (negativeZeta_coeff_pos Θ hΘ C hC ⟨k + 1, Nat.succ_pos k⟩).trans
      ((negativeZetaCoeff_eq_positiveZetaCoeff_twisted Θ hΘ C hC ⟨k + 1, Nat.succ_pos k⟩).trans
        (positiveZeta_coeff_succ _ _ _ C hC k).symm)

/-- **Section 3.4**: the involution of Remark 3.5 exchanges the positive and negative zeta
functions (applying it once before `Ξ` gives `Z^{-1}(T)`; applying it twice recovers `Z^1(T)`). -/
theorem remark_3_5_involutionLoc_twice_dihedralZeta (C : GermChart) (hC : C.EtaleAtOrigin) :
    PowerSeries.map remark_3_5_involutionLoc.toRingHom
        (PowerSeries.map remark_3_5_involutionLoc.toRingHom (dihedralZeta Θ hΘ C hC)) =
      dihedralZeta Θ hΘ C hC := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact remark_3_5_involutionLoc_involutive _

/-- Whenever the `m`-th dihedral zeta coefficient equals `[𝒳_m] [𝔸]^{-md}` in
`K^{δ̂} Var_ℝ[[𝔸]⁻¹]`, the `m`-th coefficient of `Z^{-1}(T)` equals
`[negativeJetVarietyReal C m] [𝔸]^{-md}` in `K RVar[[𝔸]⁻¹]`. -/
theorem negativeZetaCoeff_eq_negativeJet_of_dihedralCoeff (C : GermChart) (hC : C.EtaleAtOrigin)
    (m : ℕ+)
    (hcoeff : dihedralZetaCoeff Θ hΘ C hC m =
      algebraMap KDeltaHatVarR KDeltaHatVarRLoc
          (DihedralVariety.clsK (positiveJetVariety C m)) *
        ((dihedralAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KDeltaHatVarRLocˣ) :
          KDeltaHatVarRLoc)) :
    negativeZetaCoeff Θ hΘ C hC m =
      algebraMap KRVar KRVarLoc (XiR (Variety.cls (negativeJetVarietyReal C m))) *
        ((realAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KRVarLocˣ) : KRVarLoc) := by
  rw [negativeZetaCoeff, hcoeff]
  exact XiLoc_remark_3_5_involutionLoc_jet_coeff C m

end NegativeZeta

end MotivicMilnor.Section3
