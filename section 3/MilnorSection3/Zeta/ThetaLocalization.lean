import MilnorSection3.Theta.Theta
import MilnorSection3.Variety.DihedralForgetful
import MilnorSection3.Variety.RealPointComparison
import MilnorSection3.Zeta.RealLemma315

/-!
# Section 3 · Localizing the realization maps at the affine line

The coefficient rings used for the Laurent evaluation and the positive motivic zeta
function invert the class of the affine line. The realization isomorphism and the
real-point map extend to these localizations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround

namespace ThetaLocalization

open Variety.AffineRealDescent
open DihedralVariety.DihedralLinearIdeal

private abbrev B := MvPolynomial (Fin 1) ℝ

private abbrev e : ℂ ⊗[ℝ] B ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
  MvPolynomial.algebraTensorAlgEquiv ℝ ℂ

/-- Complexification of the real affine line gives the complex affine line with
coefficientwise conjugation. -/
private def affineLineComplexifyIso :
    RealForm.Iso (RealForm.affine 1)
      (complexify (Variety.RealPointComparison.affineSpace ℝ 1)) where
  iso := Scheme.Spec.mapIso (ringEquivToCommRingCatIso e.toRingEquiv).op ≪≫
    (complexificationSpecIso B).symm
  overC := by
    change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (complexificationSpecIso B).inv) ≫
      complexificationSnd (specVarietyOfRealAlgebra B) = _
    rw [Category.assoc, complexificationSpecIso_inv_snd, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact e.commutes z
  commutes := by
    have hconj : e.symm.toRingHom.comp (affineConjRingHom 1) =
        (complexTensorConj B).toRingHom.comp e.symm.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro z
        change e.symm (affineConjRingHom 1 (MvPolynomial.C z)) =
          complexTensorConj B (e.symm (MvPolynomial.C z))
        rw [affineConjRingHom_C]
        change e.symm (algebraMap ℂ _ (Complex.conjAe z)) =
          complexTensorConj B (e.symm (algebraMap ℂ _ z))
        rw [e.symm.commutes, e.symm.commutes]
        change (Complex.conjAe z) ⊗ₜ[ℝ] (1 : B) =
          complexTensorConj B (z ⊗ₜ[ℝ] (1 : B))
        rw [complexTensorConj_tmul]
      · intro i
        change e.symm (affineConjRingHom 1 (MvPolynomial.X i)) =
          complexTensorConj B (e.symm (MvPolynomial.X i))
        simp only [affineConjRingHom_X, MvPolynomial.algebraTensorAlgEquiv_symm_X,
          complexTensorConj_tmul, map_one]
    have hconj' : e.toRingHom.comp (complexTensorConj B).toRingHom =
        (affineConjRingHom 1).comp e.toRingHom := by
      apply RingHom.ext
      intro t
      have h := RingHom.congr_fun hconj (e t)
      change e.symm (affineConjRingHom 1 (e t)) = complexTensorConj B (e.symm (e t)) at h
      rw [e.symm_apply_apply] at h
      change e (complexTensorConj B t) = affineConjRingHom 1 (e t)
      rw [← h, e.apply_symm_apply]
    change Spec.map (CommRingCat.ofHom (affineConjRingHom 1)) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (complexificationSpecIso B).inv =
      (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (complexificationSpecIso B).inv) ≫
        (complexificationRealStructure (specVarietyOfRealAlgebra B)).sigma.asIso.hom
    rw [Category.assoc, ← complexificationSpecIso_inv_conj, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext hconj'.symm

end ThetaLocalization

/-- The class of the affine line in the equivariant coefficient ring of Sections 3.3 and 3.4.
The complex affine line has its canonical real structure and trivial rotation action. -/
def dihedralAffineClass : DihedralVariety.K :=
  DihedralVariety.clsK (DihedralVariety.affineTrivial 1)

/-- The class of the real affine line in the coefficient ring of (3.13), presented as the
image of the affine line over `ℝ` in the quotient `KRVar`. -/
def realAffineClass : KRVar :=
  XiR (Variety.cls (Variety.RealPointComparison.affineSpace ℝ 1))

/-- The compatibility used in Theorem 3.19 already holds before inverting the affine-line
class. Taking real points of the complex affine line with its canonical real structure
gives the real affine line. -/
@[simp]
theorem Xi_dihedralAffineClass : Xi dihedralAffineClass = realAffineClass := by
  rw [dihedralAffineClass, Xi_clsK, DihedralVariety.affineTrivial_toRealForm,
    RealForm.cls_iso ThetaLocalization.affineLineComplexifyIso, realFormEquiv_symm_class_complexify]
  rfl

/-- The coefficient ring of (3.11), obtained by inverting the affine-line class in
`K^{δ̂} Var_ℝ`. -/
abbrev DihedralAffineLocalization := Localization.Away dihedralAffineClass

/-- The coefficient ring of (3.13), obtained by inverting the affine-line class in
`K RVar`. -/
abbrev RealAffineLocalization := Localization.Away realAffineClass

/-- The affine-line unit used for the Laurent evaluation in Section 3.3. -/
def dihedralAffineUnit : DihedralAffineLocalizationˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := DihedralAffineLocalization) dihedralAffineClass).unit

/-- The affine-line unit used for the dagger denominators in Notation 3.18. -/
def realAffineUnit : RealAffineLocalizationˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := RealAffineLocalization) realAffineClass).unit

/-- The affine-line unit for Section 3.3 has value equal to the localized equivariant
class of the affine line. -/
@[simp]
theorem dihedralAffineUnit_val :
    (dihedralAffineUnit : DihedralAffineLocalization) =
      algebraMap DihedralVariety.K DihedralAffineLocalization dihedralAffineClass :=
  IsUnit.unit_spec _

/-- The affine-line unit for Notation 3.18 has value equal to the localized real
class of the affine line. -/
@[simp]
theorem realAffineUnit_val :
    (realAffineUnit : RealAffineLocalization) =
      algebraMap KRVar RealAffineLocalization realAffineClass :=
  IsUnit.unit_spec _

/-- The coefficient map for (3.11) is `Θ` followed by the map to the affine localization.
Its source is the unlocalized reduced RES ring. -/
def thetaToDihedralLocalization : ReducedRESRing P →+* DihedralAffineLocalization :=
  (algebraMap DihedralVariety.K DihedralAffineLocalization).comp Theta.toRingHom

/-- The coefficient map for (3.11) sends the reduced RES affine line to the distinguished
localized unit. -/
theorem dihedralAffineUnit_eq :
    (dihedralAffineUnit : DihedralAffineLocalization) =
      thetaToDihedralLocalization (Retraction.reducedRESAffineClass P) := by
  rw [dihedralAffineUnit_val, thetaToDihedralLocalization, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Theta_reducedRESAffineClass]
  rfl

namespace ThetaLocalization

private theorem theta_map_affine_powers :
    (Submonoid.powers (Retraction.reducedRESAffineClass P)).map Theta.toMonoidHom =
      Submonoid.powers dihedralAffineClass := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers Theta_reducedRESAffineClass

end ThetaLocalization

/-- The extension of `Θ` used in Lemma 3.15, with both coefficient rings localized at the
affine-line class. Since `Θ` identifies the two affine-line classes, the extension is an
isomorphism. -/
def localizedTheta : ReducedRESAffineLoc P ≃+* DihedralAffineLocalization :=
  IsLocalization.ringEquivOfRingEquiv _ _ Theta ThetaLocalization.theta_map_affine_powers

/-- The localized realization in Lemma 3.15 agrees with the coefficient map for (3.11) on
unlocalized classes. -/
@[simp]
theorem localizedTheta_algebraMap (x : ReducedRESRing P) :
    localizedTheta (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x) =
      thetaToDihedralLocalization x :=
  IsLocalization.ringEquivOfRingEquiv_eq ThetaLocalization.theta_map_affine_powers x

namespace ThetaLocalization

/-- Specializing the general localization used in Lemma 3.15 gives the localized realization. -/
theorem thetaLocalization_eq_localizedTheta :
    thetaLocalization thetaToDihedralLocalization dihedralAffineUnit dihedralAffineUnit_eq =
      localizedTheta.toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Retraction.reducedRESAffineClass P))
  ext x
  exact (RealLemma315.thetaLocalization_class thetaToDihedralLocalization dihedralAffineUnit
    dihedralAffineUnit_eq x).trans (localizedTheta_algebraMap x).symm

end ThetaLocalization

/-- The map from equivariant to real coefficients in (3.13) and Theorem 3.19. It extends
`Ξ` by inverting the affine-line class in the source and target. -/
def localizedXi : DihedralAffineLocalization →+* RealAffineLocalization :=
  IsLocalization.Away.lift dihedralAffineClass
    (g := (algebraMap KRVar RealAffineLocalization).comp Xi) (by
      rw [RingHom.comp_apply, Xi_dihedralAffineClass]
      exact realAffineUnit_val ▸ realAffineUnit.isUnit)

/-- On unlocalized classes, the map used in (3.13) acts by the original real-point map
followed by localization. -/
@[simp]
theorem localizedXi_algebraMap (x : DihedralVariety.K) :
    localizedXi (algebraMap DihedralVariety.K DihedralAffineLocalization x) =
      algebraMap KRVar RealAffineLocalization (Xi x) :=
  IsLocalization.Away.lift_eq _ _ _

/-- The localized real-point map in Theorem 3.19 sends the affine-line unit to the
affine-line unit. -/
theorem localizedXi_dihedralAffineUnit :
    Units.map localizedXi.toMonoidHom dihedralAffineUnit = realAffineUnit := by
  apply Units.ext
  simp

/-- The composite of `Θ` and `Ξ` with target localized at the real affine line, as used
for the real coefficients in (3.13). -/
def thetaToRealLocalization : ReducedRESRing P →+* RealAffineLocalization :=
  localizedXi.comp thetaToDihedralLocalization

/-- The coefficient map of (3.13) on reduced RES classes is computed by first taking
the real realization in `KRVar` and then inverting the affine-line class. -/
@[simp]
theorem thetaToRealLocalization_apply (x : ReducedRESRing P) :
    thetaToRealLocalization x = algebraMap KRVar RealAffineLocalization (Xi (Theta x)) :=
  localizedXi_algebraMap (Theta x)

/-- The composite realization in (3.13) sends the reduced RES affine line to the real
affine-line unit. -/
theorem realAffineUnit_eq :
    (realAffineUnit : RealAffineLocalization) =
      thetaToRealLocalization (Retraction.reducedRESAffineClass P) := by
  rw [thetaToRealLocalization_apply, Theta_reducedRESAffineClass,
    ← dihedralAffineClass, Xi_dihedralAffineClass, realAffineUnit_val]

end MotivicMilnor.Section3
