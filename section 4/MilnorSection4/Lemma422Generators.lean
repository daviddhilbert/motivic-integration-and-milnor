import MilnorSection4.ComplexPairs
import MilnorSection2.DiamondEuler

/-! Residue and value-group generators for the complex valued-field ring. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section3
open MotivicMilnor.Section2
open Algebra.GrothendieckAddGroup
open scoped TensorProduct

namespace MotivicMilnor.Section4.Lemma422

private abbrev P := closedPuiseuxPaperGround

/-- The complex valued-field Grothendieck ring over the fixed Laurent-series ground. -/
abbrev ComplexVF := GammaGroundVFGrothendieckRing P.hc P.B_Γ

/-- The class of the lift of a complex RV object. -/
abbrev liftClass {k : ℕ} (U : GammaGroundRVObject P.hc P.B_Γ k) : ComplexVF :=
  of (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U))

/-- Lifting a product of RV objects multiplies their lift classes. -/
theorem liftClass_product {k l : ℕ} (U : GammaGroundRVObject P.hc P.B_Γ k)
    (V : GammaGroundRVObject P.hc P.B_Γ l) :
    liftClass (U.product V) = liftClass U * liftClass V := by
  change ofRingHom (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite (U.product V))) =
    ofRingHom (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U)) *
      ofRingHom (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite V))
  rw [← liftMap_class P, ← liftMap_class P, ← liftMap_class P,
    gammaGroundRVSemiringClass_product, map_mul, map_mul]

/-- Degree-zero value-group pieces are either empty or the tensor unit. -/
theorem gammaZero_class (D : GammaGroundGammaPiece P.hc P.B_Γ 0) :
    gammaGroundGammaSemiringClass (GammaGroundGammaObject.single D) =
      if D.carrier.Nonempty then 1 else 0 := by
  split_ifs with h
  · have hD : D = GammaGroundDefSet.univ P.hc P.B_Γ _ := by
      apply GammaGroundDefSet.eq_of_carrier_eq
      exact Set.eq_univ_of_forall fun x => by
        obtain ⟨y, hy⟩ := h
        have he : y = x := funext fun i => i.elim0
        exact he ▸ hy
    subst D
    exact gammaGroundGammaSemiringClass_unit
  · have hD : D = GammaGroundDefSet.empty P.hc P.B_Γ _ := by
      apply GammaGroundDefSet.eq_of_carrier_eq
      exact Set.not_nonempty_iff_eq_empty.mp h
    subst D
    exact gammaGroundGammaSemiringClass_single_empty

private def gammaLiftHom : GammaGroundGammaPositiveSemiring P.hc P.B_Γ →+* ComplexVF :=
  ofRingHom.comp ((liftMap P).comp gammaGroundGammaToRVSemiring)

private theorem gammaLiftHom_class {l : ℕ} (D : GammaGroundGammaObject P.hc P.B_Γ l) :
    gammaLiftHom (gammaGroundGammaSemiringClass D) = liftClass D.rvLift := by
  change of (liftMap P (gammaGroundGammaToRVSemiring (gammaGroundGammaSemiringClass D))) = _
  rw [gammaGroundGammaToRVSemiring_class, liftMap_class]

/-- A value-group lift with a natural-number class has the same class in the field. -/
theorem liftClass_gamma_of_class {l : ℕ} (D : GammaGroundGammaObject P.hc P.B_Γ l)
    (n : ℕ) (h : gammaGroundGammaSemiringClass D = n) :
    liftClass D.rvLift = n := by
  rw [← gammaLiftHom_class, h, map_natCast]

/-- Agreement on lifts of products of residue objects with single value-group pieces
implies agreement on the complex valued-field Grothendieck ring. -/
theorem ringHom_ext_lift {R : Type*} [Ring R] {f g : ComplexVF →+* R}
    (h : ∀ {k l : ℕ} (A : GammaGroundRESObject P.hc P.B_Γ k)
      (D : GammaGroundGammaPiece P.hc P.B_Γ l),
      f (liftClass (A.obj.product (GammaGroundGammaObject.single D).rvLift)) =
        g (liftClass (A.obj.product (GammaGroundGammaObject.single D).rvLift))) :
    f = g := by
  let F := (liftMapGroup P).comp (psiGroup P)
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (theorem_2_4_vfIntegral P x)
    obtain ⟨b, rfl⟩ := psiGroup_surjective P a
    refine ⟨b, (theorem_2_4_vfIntegral P).injective ?_⟩
    exact (RingHom.congr_fun (theorem_2_4_vfIntegral_comp_liftMapGroup P) (psiGroup P b)).trans ha
  suffices hcomp : (f.comp F).comp gammaGroundUnmeasuredTensorCompletionEquiv.toRingHom =
      (g.comp F).comp gammaGroundUnmeasuredTensorCompletionEquiv.toRingHom by
    apply RingHom.ext
    intro x
    obtain ⟨b, rfl⟩ := hsurj x
    obtain ⟨c, rfl⟩ := gammaGroundUnmeasuredTensorCompletionEquiv.surjective b
    exact RingHom.congr_fun hcomp c
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro a
  obtain ⟨s, rfl⟩ := gammaGroundUnmeasuredTensor_object_normal_form a
  change f (F (gammaGroundUnmeasuredTensorCompletionEquiv (of
    ((s.map GammaGroundUnmeasuredTensorTerm.value).sum)))) =
      g (F (gammaGroundUnmeasuredTensorCompletionEquiv (of
        ((s.map GammaGroundUnmeasuredTensorTerm.value).sum))))
  induction s with
  | nil => simp
  | cons t s ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih]
    congr 1
    rw [GammaGroundUnmeasuredTensorTerm.value, gammaGroundUnmeasuredTensorCompletionEquiv_tmul]
    change f (liftMapGroup P (psiGroup P _)) = g (liftMapGroup P (psiGroup P _))
    rw [psiGroup_apply_generators, liftMapGroup_of, liftMap_class]
    have hpieces : liftClass t.gamma.rvLift =
        ∑ i, liftClass (GammaGroundGammaObject.single (t.gamma.piece i)).rvLift := by
      calc
        _ = gammaLiftHom (gammaGroundGammaSemiringClass t.gamma) :=
          (gammaLiftHom_class t.gamma).symm
        _ = gammaLiftHom (∑ i : Fin t.gamma.tags,
            gammaGroundGammaSemiringClass (GammaGroundGammaObject.single (t.gamma.piece i))) :=
          congrArg gammaLiftHom (gammaGroundGammaSemiringClass_tag_sum t.gamma)
        _ = _ := by
          exact (_root_.map_sum gammaLiftHom.toAddMonoidHom _ _).trans
            (Finset.sum_congr rfl fun i _ => gammaLiftHom_class _)
    change f (liftClass (t.residue.obj.product t.gamma.rvLift)) =
      g (liftClass (t.residue.obj.product t.gamma.rvLift))
    rw [liftClass_product, hpieces, Finset.mul_sum]
    exact (_root_.map_sum f.toAddMonoidHom _ _).trans
      ((Finset.sum_congr rfl fun i _ => by
        change f _ = g _
        simpa only [liftClass_product] using h t.residue (t.gamma.piece i)).trans
          (_root_.map_sum g.toAddMonoidHom _ _).symm)

end MotivicMilnor.Section4.Lemma422
