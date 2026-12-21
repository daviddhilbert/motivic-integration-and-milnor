import MilnorSection3.Poincare.ConstantPuiseuxPoints
import MilnorSection3.Poincare.BaseChangeEquations

/-!
# Comparison with reduced scalar extension

For a constant Puiseux variety, forgetting the coefficient field agrees with
taking the real points of the reduced scalar extension. Both operations use
the same polynomial equations on each affine stratum.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical
open MotivicMilnor.Section3.RealConstructible (AlgFormula)

namespace MotivicMilnor.Section3.ConstantPuiseuxBaseChange

open ConstantPuiseuxPoints RealConstructible RealPuiseuxClosed

section BaseChange

open AlgebraicGeometry CategoryTheory
open Variety.RealPointComparison BaseChangeEquations

private def equationsFormula {R : Type} [Field R] {n : ℕ}
    (s : Finset (MvPolynomial (Fin n) R)) : AlgFormula R n :=
  AlgFormula.conjList (s.toList.map AlgFormula.zero)

private theorem holdsIn_equationsFormula {R K : Type} [Field R] [Field K] [Algebra R K]
    {n : ℕ} (s : Finset (MvPolynomial (Fin n) R)) (x : Fin n → K) :
    (equationsFormula s).holdsIn x ↔
      Ideal.span (s : Set (MvPolynomial (Fin n) R)) ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
  rw [Ideal.span_le]
  simp [equationsFormula, PuiseuxVarieties.Chart.holdsIn_conjList, Set.subset_def]

private def equationsAffine {R : Type} [Field R] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) : Variety.AffineObject R :=
  ⟨equationsVariety I, inferInstanceAs (IsAffine (Spec (.of (_ ⧸ I.radical))))⟩

attribute [local instance] coordinateAlgebra

private def equationsSpecCoordEquiv {R : Type} [Field R] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) :
    (MvPolynomial (Fin n) R ⧸ I.radical) ≃ₐ[R] Γ((equationsVariety I).scheme, ⊤) := by
  let A : CommRingCat := .of (MvPolynomial (Fin n) R ⧸ I.radical)
  let e := Variety.AffineRealDescent.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso A).symm
  refine { e with commutes' := fun c => ?_ }
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R ⧸ I.radical)))
  exact congrArg (fun f : CommRingCat.of R ⟶ Γ(Spec A, ⊤) => f c) hnat

private abbrev equationsPresentation {R : Type} [Field R] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) (s : Finset (MvPolynomial (Fin n) R))
    (hs : Ideal.span (s : Set (MvPolynomial (Fin n) R)) = I.radical) :
    AffineCoordPresentation (equationsAffine I) where
  arity := n
  quotient := (equationsSpecCoordEquiv I).toAlgHom.comp (Ideal.Quotient.mkₐ R I.radical)
  surjective := (equationsSpecCoordEquiv I).surjective.comp Ideal.Quotient.mk_surjective
  equations := s
  kernel := by
    rw [hs]
    ext p
    change equationsSpecCoordEquiv I (Ideal.Quotient.mkₐ R I.radical p) = 0 ↔ p ∈ I.radical
    rw [map_eq_zero_iff _ (equationsSpecCoordEquiv I).injective,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

private theorem equations_locus_class {R : Type} [Field R] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) (X : RealConstructible.Object R) (hn : X.arity = n)
    (hX : ∀ x : Fin X.arity → R, x ∈ X.domain ↔
      I ≤ RingHom.ker (MvPolynomial.aeval (fun i => x (Fin.cast hn.symm i))).toRingHom) :
    RealVariety.pointsBCRGen R (Variety.cls (equationsVariety I)) = RealConstructible.cls X := by
  obtain ⟨s, hs⟩ := I.radical.fg_of_isNoetherianRing
  let P := equationsPresentation I s hs
  rw [show equationsVariety I = (equationsAffine I).val by rfl,
    RealVariety.pointsBCRGen_cls_affine (equationsAffine I) P]
  rcases X with ⟨m, D, hD⟩
  dsimp only at hn
  subst m
  apply RealConstructible.cls_biregular
  apply RealConstructible.BiregularIso.ofEqDomain
  ext (x : Fin n → R)
  change x ∈ P.object.domain ↔ x ∈ D
  have hspan : x ∈ P.object.domain ↔
      I.radical ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    change (∀ p ∈ s, MvPolynomial.eval (x : Fin n → R) p = 0) ↔ _
    rw [← hs]
    exact Iff.trans (by simp [equationsFormula, PuiseuxVarieties.Chart.holdsIn_conjList,
      MvPolynomial.aeval_eq_eval]) (holdsIn_equationsFormula s (x : Fin n → R))
  have hker : (RingHom.ker (MvPolynomial.aeval (x : Fin n → R)).toRingHom).IsRadical :=
    (RingHom.ker_isRadical_iff_reduced_of_surjective
      (f := (MvPolynomial.aeval (x : Fin n → R)).toRingHom) (fun r => ⟨MvPolynomial.C r, by simp⟩)).mpr inferInstance
  have hrad := hker.radical_le_iff (I := I)
  have hx := hX x
  simpa only [Function.comp_def, Fin.cast_refl, MvPolynomial.aeval_eq_eval] using
    hspan.trans (hrad.trans hx.symm)

private def affineEquationsIso {R : Type} [Field R] (A : Variety.AffineObject R)
    (P : AffineCoordPresentation A) :
    Variety.Iso (equationsVariety (RingHom.ker P.quotient.toRingHom)) A.val := by
  letI := A.property
  letI : IsReduced Γ(A.val.scheme, ⊤) := coordinateAlgebra_reduced A.val
  let I := RingHom.ker P.quotient.toRingHom
  have hI : I.radical = I :=
    ((RingHom.ker_isRadical_iff_reduced_of_surjective
      (f := P.quotient.toRingHom) P.surjective).mpr inferInstance).radical
  let e := (Ideal.quotientEquivAlgOfEq R hI).trans
    (Ideal.quotientKerAlgEquivOfSurjective P.surjective)
  let i := Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  refine ⟨i ≪≫ A.val.scheme.isoSpec.symm, ?_⟩
  change (i.hom ≫ A.val.scheme.isoSpec.inv) ≫ A.val.toBase = _
  rw [Category.assoc, ← coordinateSpec_toBase A.val]
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Spec.algebraMap R Γ(A.val.scheme, ⊤) =
      Spec.algebraMap R (MvPolynomial (Fin P.arity) R ⧸ I.radical)
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext c
  exact e.symm.commutes c


private theorem pointsBCRGen_affine_equations (A : Variety.AffineObject ℝ)
    (P : AffineCoordPresentation A) :
    RealVariety.pointsBCRGen ℝ (Variety.cls A.val) =
      RealConstructible.cls (realObject (equationsFormula P.equations)) := by
  rw [RealVariety.pointsBCRGen_cls_affine A P]
  apply RealConstructible.cls_biregular
  apply RealConstructible.BiregularIso.ofEqDomain
  ext (x : Fin P.arity → ℝ)
  change (∀ p ∈ P.equations, MvPolynomial.eval x p = 0) ↔
    (equationsFormula P.equations).holds x
  simp [equationsFormula, AlgFormula.holds_conjList]

private theorem pointsBCRGen_baseChange_equations (A : Variety.AffineObject ℝ)
    (P : AffineCoordPresentation A) :
    RealVariety.pointsBCRGen RealPuiseux (Variety.cls (Variety.baseChange RealPuiseux A.val)) =
      RealConstructible.cls (constantObject (equationsFormula P.equations)).forget := by
  rw [← Variety.cls_iso (Variety.baseChangeIso RealPuiseux (affineEquationsIso A P)),
    Variety.cls_iso (Variety.baseChange_equations RealPuiseux (RingHom.ker P.quotient.toRingHom))]
  let I := extendIdeal RealPuiseux (RingHom.ker P.quotient.toRingHom)
  let D := (constantObject (equationsFormula P.equations)).forget
  refine equations_locus_class (n := P.arity) I D rfl ?_
  intro (x : Fin P.arity → RealPuiseux)
  change x ∈ (constantObject (equationsFormula P.equations)).domain ↔ _
  rw [constantObject_mem_iff, holdsIn_equationsFormula, ← P.kernel]
  rw [show I = _ from rfl, Ideal.map_le_iff_le_comap]
  simp only [IsConcreteLE.le_iff, Ideal.mem_comap, RingHom.mem_ker, Fin.cast_refl, id_eq,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_map_algebraMap]

/-- Forgetting the Laurent field of definition on a constant variety agrees with scheme-theoretic
scalar extension on the real-point quotient. The proof compares both maps on affine polynomial
presentations and uses that reduction of an equation ideal does not change its field-valued points. -/
theorem forget_constantHom (hQE : RealClosedQuantifierElimination)
    (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux) :
    letI := hQE.realClosedFieldTransfer ℝ RealPuiseux
    (PuiseuxVariety.forget hpoints).comp
        ((constantHom hQE).comp (RealVariety.pointsBCRQuotGen ℝ)) =
      RealVariety.baseChange RealPuiseux := by
  let := hQE.realClosedFieldTransfer ℝ RealPuiseux
  apply RealVariety.hom_ext_affine (k := ℝ)
  intro X hX
  let A : Variety.AffineObject ℝ := ⟨X, hX⟩
  let P := defaultAffineCoordPresentation A
  change PuiseuxVariety.forget hpoints
      (constantHom hQE (RealVariety.pointsBCRQuotGen ℝ (RealVariety.cls A.val))) =
    RealVariety.baseChange RealPuiseux (RealVariety.cls A.val)
  rw [RealVariety.pointsBCRQuotGen_cls, pointsBCRGen_affine_equations A P, constantHom_formula,
    RealVariety.baseChange_cls]
  apply hpoints.injective
  rw [PuiseuxVariety.pointsBCRQuotGen_forget_cls, RealVariety.pointsBCRQuotGen_cls]
  exact (pointsBCRGen_baseChange_equations A P).symm

end BaseChange

end MotivicMilnor.Section3.ConstantPuiseuxBaseChange
