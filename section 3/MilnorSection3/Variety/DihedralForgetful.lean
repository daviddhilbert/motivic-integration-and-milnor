import MilnorSection3.Variety.DihedralLinearIdeal
import MilnorSection3.Variety.RealDescentRing
import FubiniTheorems.Comparison.GeometricTheta

/-!
# Section 3 · Forgetful homomorphisms, Lemma 3.10, and diagram (3.5)

Formalization of Lemma 3.10 and the commutative diagram (3.5) from Section 3.2 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file constructs:

* the top row (`qDelta`, `forgetRotationRaw`, `linearIdeal_le_forgetRotation_ker`, `forgetRotation`,
  `Phi`, `Phi_clsK`, `Xi`, `Xi_clsK`);
* the trivial-rotation section `trivialRotation : KVarR →+* DihedralVariety.K` with
  `Phi_trivialRotation : Phi.comp trivialRotation = RingHom.id KVarR`, yielding `Phi_surjective` and
  `lemma_3_10 : Function.Surjective Xi`;
* the bottom row (`qMu`, `forgetMuRaw`, `linearActionIdeal_le_forgetMuRaw_ker`, `forgetMu`) and the
  vertical maps (`forgetRealRaw`, `forgetReal_linearIdeal_le`, `forgetReal`, `forgetRealForm`,
  `scalarExtension`, and `scalarExtension_eq_forgetRealForm_comp_realFormEquiv`);
* commutativity of diagram (3.5) as exact equalities of ring homomorphisms (`diagram_3_5_left`,
  `diagram_3_5_right`, `diagram_3_5_real`).

## Namespace conventions

* Auxiliary invariants, isomorphisms, and intermediate lemmas live in
  `MotivicMilnor.Section3.Variety.DihedralForgetful`.
* The paper-level homomorphisms, Lemma 3.10, and diagram (3.5) theorems live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

namespace Variety.DihedralForgetful

/-! ### Auxiliary invariants and isomorphisms for the forgetful and section maps -/

/-- The scissor-multiplicative dihedral invariant sending `X` to the class of its underlying real
form `X.toRealForm` in `RealForm.K` (`K^c Var_ℂ`). -/
def forgetRotationInvariant : DihedralVariety.Invariant RealForm.K where
  toFun X := RealForm.cls X.toRealForm
  iso e := RealForm.cls_iso e.toRealForm
  empty := RealForm.cls_empty _ DihedralVariety.emptyObject_isEmpty
  unit := @RealForm.cls_unit _ (inferInstanceAs (IsIso (𝟙 (Spec (.of ℂ)))))
  product X Y := by
    rw [DihedralVariety.product_toRealForm, RealForm.cls_product]
  scissor h := by
    rcases h with ⟨i, j, hi, hj, hcomp⟩
    exact RealForm.cls_scissor ⟨i.toRealForm, j.toRealForm, hi, hj, hcomp⟩

/-- Equipping a product of real forms with the trivial `μ̂`-action is canonically isomorphic to the
product of the corresponding trivial-rotation dihedral varieties. -/
def trivialActionProductIso (X Y : RealForm.Object) :
    DihedralVariety.Iso (DihedralVariety.trivialAction (RealForm.product X Y))
      (DihedralVariety.product (DihedralVariety.trivialAction X)
        (DihedralVariety.trivialAction Y)) where
  rot :=
    { iso := CategoryTheory.Iso.refl (reducedPullback X.X.toC Y.X.toC)
      overC := Category.id_comp _
      equivariant := fun η => by
        change (1 : Aut (reducedPullback X.X.toC Y.X.toC)).asIso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ (DihedralVariety.DihedralProducts.productRotAction
            (DihedralVariety.trivialAction X) (DihedralVariety.trivialAction Y) η).asIso.hom
        rw [Category.id_comp]
        change 𝟙 (reducedPullback X.X.toC Y.X.toC) = _
        apply reducedPullback_hom_ext X.X.toC Y.X.toC
        · rw [Category.id_comp]
          have h := DihedralVariety.DihedralProducts.productRotAction_fst
            (DihedralVariety.trivialAction X) (DihedralVariety.trivialAction Y) η
          change reducedPullbackFst X.X.toC Y.X.toC =
            (DihedralVariety.DihedralProducts.productRotAction
              (DihedralVariety.trivialAction X) (DihedralVariety.trivialAction Y) η).asIso.hom ≫
              reducedPullbackFst (DihedralVariety.trivialAction X).rot.toC
                (DihedralVariety.trivialAction Y).rot.toC
          rw [h]
          change reducedPullbackFst X.X.toC Y.X.toC =
            reducedPullbackFst X.X.toC Y.X.toC ≫ 𝟙 X.X.scheme
          rw [Category.comp_id]
        · rw [Category.id_comp]
          have h := DihedralVariety.DihedralProducts.productRotAction_snd
            (DihedralVariety.trivialAction X) (DihedralVariety.trivialAction Y) η
          change reducedPullbackSnd X.X.toC Y.X.toC =
            (DihedralVariety.DihedralProducts.productRotAction
              (DihedralVariety.trivialAction X) (DihedralVariety.trivialAction Y) η).asIso.hom ≫
              reducedPullbackSnd (DihedralVariety.trivialAction X).rot.toC
                (DihedralVariety.trivialAction Y).rot.toC
          rw [h]
          change reducedPullbackSnd X.X.toC Y.X.toC =
            reducedPullbackSnd X.X.toC Y.X.toC ≫ 𝟙 Y.X.scheme
          rw [Category.comp_id] }
  commutes := by
    change (RealForm.productRealStructure X Y).sigma.asIso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ (RealForm.productRealStructure X Y).sigma.asIso.hom
    rw [Category.comp_id, Category.id_comp]

/-- The scissor-multiplicative invariant on real forms equipping each real form with the trivial
`μ̂`-action in `DihedralVariety.Raw`. -/
def trivialRotationFormInvariant : RealForm.Invariant DihedralVariety.Raw where
  toFun X := DihedralVariety.cls (DihedralVariety.trivialAction X)
  iso e := DihedralVariety.cls_iso (DihedralVariety.trivialIso e)
  empty := DihedralVariety.cls_empty _ RealForm.emptyObject_isEmpty
  unit := DihedralVariety.cls_unit _ (inferInstanceAs (IsIso (𝟙 (Spec (.of ℂ)))))
  product X Y := by
    rw [DihedralVariety.cls_iso (trivialActionProductIso X Y), DihedralVariety.cls_mul]
  scissor h := by
    rcases h with ⟨i, j, hi, hj, hcomp⟩
    exact DihedralVariety.cls_scissor
      ⟨DihedralVariety.trivialMorphism i, DihedralVariety.trivialMorphism j, hi, hj, hcomp⟩

/-- The ring homomorphism `RealForm.K →+* DihedralVariety.Raw` equipping each real form with the
trivial `μ̂`-action. -/
def trivialRotationFormRaw : RealForm.K →+* DihedralVariety.Raw :=
  RealForm.lift trivialRotationFormInvariant

@[simp]
theorem trivialRotationFormRaw_cls (X : RealForm.Object) :
    trivialRotationFormRaw (RealForm.cls X) =
      DihedralVariety.cls (DihedralVariety.trivialAction X) :=
  RealForm.lift_cls trivialRotationFormInvariant X

/-- The ring homomorphism `RealForm.K →+* DihedralVariety.K` equipping each real form with the
trivial `μ̂`-action. -/
def trivialRotationForm : RealForm.K →+* DihedralVariety.K :=
  DihedralVariety.quotient.comp trivialRotationFormRaw

@[simp]
theorem trivialRotationForm_cls (X : RealForm.Object) :
    trivialRotationForm (RealForm.cls X) =
      DihedralVariety.clsK (DihedralVariety.trivialAction X) := by
  change DihedralVariety.quotient (trivialRotationFormRaw (RealForm.cls X)) = _
  rw [trivialRotationFormRaw_cls]
  rfl

/-- The `EquivariantVariety.Invariant` assigning to each `μ̂`-equivariant complex variety the class
of its underlying complex variety in `KVarC = Variety.K ℂ`. -/
def forgetMuInvariant : EquivariantVariety.Invariant KVarC where
  value X := Variety.cls (Variety.ofComplex (underlyingComplex X))
  unit X h := @Variety.cls_unit ℂ _ (Variety.ofComplex (underlyingComplex X)) h
  product P X Y h :=
    Variety.cls_productPresentation
      ({ iso := h.iso
         overBase := h.overC } :
        Variety.ProductPresentation
          (Variety.ofComplex (underlyingComplex P))
          (Variety.ofComplex (underlyingComplex X))
          (Variety.ofComplex (underlyingComplex Y)))
  iso X Y e :=
    Variety.cls_iso
      ({ iso := e.iso
         overBase := e.overC } :
        Variety.Iso
          (Variety.ofComplex (underlyingComplex X))
          (Variety.ofComplex (underlyingComplex Y)))
  empty X h := Variety.cls_empty (Variety.ofComplex (underlyingComplex X)) h
  scissor _ _ _ i j hi hj hcomp :=
    Variety.cls_scissor
      ⟨⟨i.hom, i.overC⟩, ⟨j.hom, j.overC⟩, hi, hj, hcomp⟩

/-- The `RealForm.Invariant` forgetting the real structure and sending a real form `X` to the class
of its underlying complex variety in `KVarC = Variety.K ℂ`. -/
def forgetRealFormInvariant : RealForm.Invariant KVarC where
  toFun X := Variety.cls (Variety.ofComplex X.X)
  iso e := Variety.cls_iso ⟨e.iso, e.overC⟩
  empty := Variety.cls_empty _ RealForm.emptyObject_isEmpty
  unit := @Variety.cls_unit ℂ _ _ (inferInstanceAs (IsIso (𝟙 (Spec (.of ℂ)))))
  product X Y :=
    Variety.cls_productPresentation
      ({ iso := CategoryTheory.Iso.refl (reducedPullback X.X.toC Y.X.toC)
         overBase := Category.id_comp _ } :
        Variety.ProductPresentation
          (Variety.ofComplex (RealForm.product X Y).X)
          (Variety.ofComplex X.X)
          (Variety.ofComplex Y.X))
  scissor h := by
    rcases h with ⟨i, j, hi, hj, hcomp⟩
    exact Variety.cls_scissor ⟨⟨i.hom.hom, i.hom.overC⟩, ⟨j.hom.hom, j.hom.overC⟩, hi, hj, hcomp⟩

/-- The `Variety.Invariant` on varieties over `ℝ` sending `X` to the class of its complexification
`X ⊗_ℝ ℂ` (viewed as a complex variety without its real structure) in `KVarC`. -/
def scalarExtensionInvariant : Variety.Invariant ℝ KVarC where
  toFun X := Variety.cls (Variety.ofComplex (complexify X).X)
  iso e := Variety.cls_iso ⟨(complexifyIso e).iso, (complexifyIso e).overC⟩
  empty := by
    have he : Variety.Iso (Variety.ofComplex (complexify (Variety.emptyObject ℝ)).X)
        (Variety.ofComplex RealForm.emptyObject.X) :=
      ⟨complexifyEmptyIso.iso, complexifyEmptyIso.overC⟩
    rw [Variety.cls_iso he]
    exact Variety.cls_empty _ RealForm.emptyObject_isEmpty
  unit := by
    have he : Variety.Iso (Variety.ofComplex (complexify (Variety.pointObject ℝ)).X)
        (Variety.ofComplex RealForm.pointObject.X) :=
      ⟨complexifyPointIso.iso, complexifyPointIso.overC⟩
    rw [Variety.cls_iso he]
    exact @Variety.cls_unit ℂ _ _ (inferInstanceAs (IsIso (𝟙 (Spec (.of ℂ)))))
  product X Y := by
    have he : Variety.Iso (Variety.ofComplex (complexify (Variety.product X Y)).X)
        (Variety.ofComplex (RealForm.product (complexify X) (complexify Y)).X) :=
      ⟨(complexifyProductIso X Y).iso, (complexifyProductIso X Y).overC⟩
    rw [Variety.cls_iso he]
    exact forgetRealFormInvariant.product (complexify X) (complexify Y)
  scissor h := by
    rcases complexify_closedOpen h with ⟨i, j, hi, hj, hcomp⟩
    exact Variety.cls_scissor ⟨⟨i.hom.hom, i.hom.overC⟩, ⟨j.hom.hom, j.hom.overC⟩, hi, hj, hcomp⟩

end Variety.DihedralForgetful

/-! ### Top row of diagram (3.5): `qDelta`, `forgetRotation`, `Phi`, and `Xi` -/

/-- The left horizontal quotient map `K^{♭, δ̂} Var_ℝ →+* K^{δ̂} Var_ℝ` in diagram (3.5). -/
def qDelta : DihedralVariety.Raw →+* DihedralVariety.K :=
  DihedralVariety.quotient

@[simp]
theorem qDelta_cls (X : DihedralVariety.Object) :
    qDelta (DihedralVariety.cls X) = DihedralVariety.clsK X :=
  rfl

theorem qDelta_surjective : Function.Surjective qDelta :=
  DihedralVariety.quotient_surjective

/-- The raw forgetful ring homomorphism `K^{♭, δ̂} Var_ℝ →+* K^c Var_ℂ`, forgetting the `μ̂`-action
(`X ↦ [X.toRealForm]`). -/
def forgetRotationRaw : DihedralVariety.Raw →+* RealForm.K :=
  DihedralVariety.lift Variety.DihedralForgetful.forgetRotationInvariant

@[simp]
theorem forgetRotationRaw_cls (X : DihedralVariety.Object) :
    forgetRotationRaw (DihedralVariety.cls X) = RealForm.cls X.toRealForm :=
  DihedralVariety.lift_cls Variety.DihedralForgetful.forgetRotationInvariant X

/-- The linear-action ideal lies in the kernel of `forgetRotationRaw`, since every good linear
`δ̂`-action on `𝔸^n_ℂ` induces the canonical antiholomorphic involution on `𝔸^n_ℂ`.

Formalizes the key step in the proof of Lemma 3.10 of *Motivic integration and Milnor fiber*. -/
theorem linearIdeal_le_forgetRotation_ker :
    DihedralVariety.linearIdeal ≤ RingHom.ker forgetRotationRaw := by
  apply Ideal.span_le.mpr
  rintro _ ⟨X, n, a, rfl⟩
  change forgetRotationRaw
      (DihedralVariety.cls (DihedralVariety.product X (DihedralVariety.linearObject a)) -
        DihedralVariety.cls (DihedralVariety.product X (DihedralVariety.affineTrivial n))) = 0
  rw [map_sub, forgetRotationRaw_cls, forgetRotationRaw_cls,
    DihedralVariety.product_toRealForm, DihedralVariety.product_toRealForm,
    DihedralVariety.linearObject_toRealForm_eq_affineTrivial, sub_self]

/-- The descended forgetful ring homomorphism `K^{δ̂} Var_ℝ →+* K^c Var_ℂ` forgetting the
`μ̂`-action. -/
def forgetRotation : DihedralVariety.K →+* RealForm.K :=
  DihedralVariety.liftK forgetRotationRaw (fun n a => by
    rw [forgetRotationRaw_cls, forgetRotationRaw_cls,
      DihedralVariety.linearObject_toRealForm_eq_affineTrivial])

@[simp]
theorem forgetRotation_qDelta (x : DihedralVariety.Raw) :
    forgetRotation (qDelta x) = forgetRotationRaw x :=
  rfl

@[simp]
theorem forgetRotation_clsK (X : DihedralVariety.Object) :
    forgetRotation (DihedralVariety.clsK X) = RealForm.cls X.toRealForm :=
  forgetRotationRaw_cls X

/-- The forgetful ring homomorphism `Φ : K^{δ̂} Var_ℝ →+* K Var_ℝ`.

Formalizes `Φ` in the proof of Lemma 3.10 and in diagram (3.5) of
*Motivic integration and Milnor fiber*. -/
def Phi : DihedralVariety.K →+* KVarR :=
  realFormEquiv.symm.toRingHom.comp forgetRotation

@[simp]
theorem Phi_clsK (X : DihedralVariety.Object) :
    Phi (DihedralVariety.clsK X) = realFormEquiv.symm (RealForm.cls X.toRealForm) := by
  change realFormEquiv.symm (forgetRotation (DihedralVariety.clsK X)) = _
  rw [forgetRotation_clsK]

/-- The ring homomorphism `Ξ : K^{δ̂} Var_ℝ →+* K RVar` obtained by forgetting the `μ̂`-action and
taking real points (`Ξ = Ξ_ℝ ∘ Φ`).

Formalizes `Ξ` in Lemma 3.10 and diagram (3.5) of *Motivic integration and Milnor fiber*.

Difference from the paper's wording: `KRVar` is defined by the quotient presentation
`K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩`, and `DihedralVariety.K` is built on
the affine-orbit category rather than quasi-projective varieties. -/
def Xi : DihedralVariety.K →+* KRVar :=
  XiR.comp Phi

@[simp]
theorem Xi_clsK (X : DihedralVariety.Object) :
    Xi (DihedralVariety.clsK X) = XiR (realFormEquiv.symm (RealForm.cls X.toRealForm)) := by
  change XiR (Phi (DihedralVariety.clsK X)) = _
  rw [Phi_clsK]

/-! ### Trivial-rotation section and Lemma 3.10 -/

namespace Variety.DihedralForgetful

theorem forgetRotationRaw_comp_trivialRotationFormRaw :
    forgetRotationRaw.comp trivialRotationFormRaw = RingHom.id RealForm.K := by
  apply RealForm.hom_ext
  intro X
  change forgetRotationRaw (trivialRotationFormRaw (RealForm.cls X)) = RealForm.cls X
  rw [trivialRotationFormRaw_cls, forgetRotationRaw_cls, DihedralVariety.trivialAction_toRealForm]

theorem forgetRotation_comp_trivialRotationForm :
    forgetRotation.comp trivialRotationForm = RingHom.id RealForm.K := by
  apply RealForm.hom_ext
  intro X
  change forgetRotation (qDelta (trivialRotationFormRaw (RealForm.cls X))) = RealForm.cls X
  rw [forgetRotation_qDelta]
  exact DFunLike.congr_fun forgetRotationRaw_comp_trivialRotationFormRaw (RealForm.cls X)

end Variety.DihedralForgetful

/-- The section `K Var_ℝ →+* K^{δ̂} Var_ℝ` of `Φ`: complexify a variety over `ℝ` and equip it with
the trivial `μ̂`-action. -/
def trivialRotation : KVarR →+* DihedralVariety.K :=
  Variety.DihedralForgetful.trivialRotationForm.comp realFormEquiv.toRingHom

@[simp]
theorem trivialRotation_cls (X : Variety.Object ℝ) :
    trivialRotation (Variety.cls X) =
      DihedralVariety.clsK (DihedralVariety.trivialAction (complexify X)) := by
  change Variety.DihedralForgetful.trivialRotationForm (realFormEquiv (Variety.cls X)) = _
  rw [realFormEquiv_class, Variety.DihedralForgetful.trivialRotationForm_cls]

/-- `trivialRotation` is a right inverse (section) of `Φ : K^{δ̂} Var_ℝ →+* K Var_ℝ`. -/
theorem Phi_trivialRotation :
    Phi.comp trivialRotation = RingHom.id KVarR := by
  apply RingHom.ext
  intro x
  change realFormEquiv.symm
      (forgetRotation (Variety.DihedralForgetful.trivialRotationForm (realFormEquiv x))) = x
  have h := DFunLike.congr_fun
    Variety.DihedralForgetful.forgetRotation_comp_trivialRotationForm (realFormEquiv x)
  change forgetRotation (Variety.DihedralForgetful.trivialRotationForm (realFormEquiv x)) =
    realFormEquiv x at h
  rw [h, realFormEquiv.symm_apply_apply]

/-- The forgetful homomorphism `Φ : K^{δ̂} Var_ℝ →+* K Var_ℝ` is surjective. -/
theorem Phi_surjective : Function.Surjective Phi :=
  Function.RightInverse.surjective fun x => DFunLike.congr_fun Phi_trivialRotation x

/-- **Lemma 3.10**.

Difference from the paper's wording: `KRVar` is presented as the quotient
`K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩` and `DihedralVariety.K` uses affine-orbit neighborhoods instead of
quasi-projectivity; surjectivity is proved by the paper's
exact argument, composing the surjection `Ξ_ℝ : K Var_ℝ →+* K RVar` with `Φ` and its
trivial-rotation section `trivialRotation`. -/
theorem lemma_3_10 : Function.Surjective Xi :=
  XiR_surjective.comp Phi_surjective

/-! ### Bottom row and vertical maps of diagram (3.5) -/

/-- The left horizontal quotient map `K^{♭, μ̂} Var_ℂ →+* K^{μ̂} Var_ℂ` in the bottom row of
diagram (3.5). -/
def qMu : EquivariantVariety.Ring →+* EquivariantVariety.ModifiedRing :=
  Ideal.Quotient.mk EquivariantVariety.linearActionIdeal

theorem qMu_surjective : Function.Surjective qMu :=
  Ideal.Quotient.mk_surjective

/-- The raw forgetful ring homomorphism `K^{♭, μ̂} Var_ℂ →+* K Var_ℂ`, forgetting the `μ̂`-action. -/
def forgetMuRaw : EquivariantVariety.Ring →+* KVarC :=
  EquivariantVariety.lift Variety.DihedralForgetful.forgetMuInvariant

@[simp]
theorem forgetMuRaw_objectClass (X : EquivariantVariety.Object) :
    forgetMuRaw (EquivariantVariety.objectClass X) =
      Variety.cls (Variety.ofComplex (underlyingComplex X)) :=
  EquivariantVariety.lift_objectClass Variety.DihedralForgetful.forgetMuInvariant X

/-- The complex linear-action ideal lies in the kernel of `forgetMuRaw`. -/
theorem linearActionIdeal_le_forgetMuRaw_ker :
    EquivariantVariety.linearActionIdeal ≤ RingHom.ker forgetMuRaw := by
  apply Ideal.span_le.mpr
  rintro _ ⟨r, N, ρ, rfl⟩
  change forgetMuRaw
      (EquivariantVariety.objectClass (finiteLinearAffineObject N ρ) -
        EquivariantVariety.objectClass (finiteLinearAffineObject N
          (1 : rootsOfUnity (N : ℕ) ℂ →* ((Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ))))) = 0
  rw [map_sub, forgetMuRaw_objectClass, forgetMuRaw_objectClass]
  have he :
      Variety.Iso
        (Variety.ofComplex (underlyingComplex (finiteLinearAffineObject N ρ)))
        (Variety.ofComplex (underlyingComplex (finiteLinearAffineObject N
          (1 : rootsOfUnity (N : ℕ) ℂ →* ((Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)))))) :=
    { iso := CategoryTheory.Iso.refl (Spec (.of (MvPolynomial (Fin r) ℂ)))
      overBase :=
        Category.id_comp (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin r) ℂ)))) }
  rw [Variety.cls_iso he, sub_self]

/-- The right horizontal forgetful ring homomorphism `K^{μ̂} Var_ℂ →+* K Var_ℂ` in the bottom row
of diagram (3.5). -/
def forgetMu : EquivariantVariety.ModifiedRing →+* KVarC :=
  Ideal.Quotient.lift EquivariantVariety.linearActionIdeal forgetMuRaw
    (fun _ ha => linearActionIdeal_le_forgetMuRaw_ker ha)

@[simp]
theorem forgetMu_qMu (x : EquivariantVariety.Ring) :
    forgetMu (qMu x) = forgetMuRaw x :=
  rfl

@[simp]
theorem forgetMu_qMu_objectClass (X : EquivariantVariety.Object) :
    forgetMu (qMu (EquivariantVariety.objectClass X)) =
      Variety.cls (Variety.ofComplex (underlyingComplex X)) := by
  rw [forgetMu_qMu, forgetMuRaw_objectClass]

/-- The left vertical forgetful ring homomorphism `K^{♭, δ̂} Var_ℝ →+* K^{♭, μ̂} Var_ℂ` in diagram
(3.5), forgetting the real structure. -/
def forgetRealRaw : DihedralVariety.Raw →+* EquivariantVariety.Ring :=
  DihedralVariety.forgetRealToComplexRaw

@[simp]
theorem forgetRealRaw_cls (X : DihedralVariety.Object) :
    forgetRealRaw (DihedralVariety.cls X) = EquivariantVariety.objectClass X.rot :=
  DihedralVariety.forgetRealToComplexRaw_cls X

/-- `forgetRealRaw` maps the dihedral linear-action ideal into `EquivariantVariety.linearActionIdeal`. -/
theorem forgetReal_linearIdeal_le :
    Ideal.map forgetRealRaw DihedralVariety.linearIdeal ≤
      EquivariantVariety.linearActionIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.mpr
  rintro _ ⟨X, n, a, rfl⟩
  change forgetRealRaw
      (DihedralVariety.cls (DihedralVariety.product X (DihedralVariety.linearObject a)) -
        DihedralVariety.cls (DihedralVariety.product X (DihedralVariety.affineTrivial n))) ∈
    EquivariantVariety.linearActionIdeal
  rw [map_sub, DihedralVariety.cls_mul, DihedralVariety.cls_mul, map_mul, map_mul,
    forgetRealRaw_cls, forgetRealRaw_cls, forgetRealRaw_cls, ← mul_sub]
  apply Ideal.mul_mem_left
  change EquivariantVariety.objectClass (finiteLinearAffineObject a.N a.ρ) -
      EquivariantVariety.objectClass (DihedralVariety.affineTrivial n).rot ∈
    EquivariantVariety.linearActionIdeal
  rw [← EquivariantVariety.objectClass_iso (DihedralVariety.linearObjectTrivialAtIso n a.N).rot]
  exact finite_linear_difference_mem a.N a.ρ

/-- The middle vertical forgetful ring homomorphism `K^{δ̂} Var_ℝ →+* K^{μ̂} Var_ℂ` in diagram (3.5),
forgetting the real structure. -/
def forgetReal : DihedralVariety.K →+* EquivariantVariety.ModifiedRing :=
  DihedralVariety.liftK (qMu.comp forgetRealRaw) (fun n a => by
    apply sub_eq_zero.mp
    change qMu (forgetRealRaw (DihedralVariety.cls (DihedralVariety.linearObject a))) -
        qMu (forgetRealRaw (DihedralVariety.cls (DihedralVariety.affineTrivial n))) = 0
    rw [← map_sub, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (forgetReal_linearIdeal_le (Ideal.mem_map_of_mem forgetRealRaw
        (DihedralVariety.mem_linearIdeal a))))

@[simp]
theorem forgetReal_qDelta (x : DihedralVariety.Raw) :
    forgetReal (qDelta x) = qMu (forgetRealRaw x) :=
  rfl

@[simp]
theorem forgetReal_clsK (X : DihedralVariety.Object) :
    forgetReal (DihedralVariety.clsK X) = qMu (EquivariantVariety.objectClass X.rot) := by
  change qMu (forgetRealRaw (DihedralVariety.cls X)) = _
  rw [forgetRealRaw_cls]

/-- Forgetting the real structure on `K^c Var_ℂ`: the ring homomorphism `K^c Var_ℂ →+* K Var_ℂ`
sending a real form `X` to the class of its underlying complex variety. -/
def forgetRealForm : RealForm.K →+* KVarC :=
  RealForm.lift Variety.DihedralForgetful.forgetRealFormInvariant

@[simp]
theorem forgetRealForm_cls (X : RealForm.Object) :
    forgetRealForm (RealForm.cls X) = Variety.cls (Variety.ofComplex X.X) :=
  RealForm.lift_cls Variety.DihedralForgetful.forgetRealFormInvariant X

/-- The right vertical ring homomorphism `K Var_ℝ →+* K Var_ℂ` in diagram (3.5), sending a variety
`X` over `ℝ` to the class of its complexification `X ⊗_ℝ ℂ` as a complex variety. -/
def scalarExtension : KVarR →+* KVarC :=
  Variety.lift Variety.DihedralForgetful.scalarExtensionInvariant

@[simp]
theorem scalarExtension_cls (X : Variety.Object ℝ) :
    scalarExtension (Variety.cls X) = Variety.cls (Variety.ofComplex (complexify X).X) :=
  Variety.lift_cls Variety.DihedralForgetful.scalarExtensionInvariant X

/-- Extending scalars from `ℝ` to `ℂ` (`scalarExtension : K Var_ℝ →+* K Var_ℂ`) coincides with
identifying `K Var_ℝ ≃+* K^c Var_ℂ` via `realFormEquiv` and then forgetting the real structure. -/
theorem scalarExtension_eq_forgetRealForm_comp_realFormEquiv :
    scalarExtension = forgetRealForm.comp realFormEquiv.toRingHom := by
  apply Variety.hom_ext
  intro X
  change scalarExtension (Variety.cls X) = forgetRealForm (realFormEquiv (Variety.cls X))
  rw [scalarExtension_cls, realFormEquiv_class, forgetRealForm_cls]

/-! ### Commutativity of diagram (3.5) -/

namespace Variety.DihedralForgetful

theorem forgetRealForm_comp_forgetRotation :
    forgetRealForm.comp forgetRotation = forgetMu.comp forgetReal := by
  apply DihedralVariety.homK_ext
  intro X
  change forgetRealForm (forgetRotation (DihedralVariety.clsK X)) =
    forgetMu (forgetReal (DihedralVariety.clsK X))
  rw [forgetRotation_clsK, forgetRealForm_cls, forgetReal_clsK, forgetMu_qMu_objectClass]
  rfl

end Variety.DihedralForgetful

/-- **Diagram (3.5), left square**: forgetting the real structure after descending to `K^{δ̂} Var_ℝ`
(`forgetReal.comp qDelta`) equals descending to `K^{μ̂} Var_ℂ` after raw real-structure forgetting
(`qMu.comp forgetRealRaw`). -/
theorem diagram_3_5_left :
    forgetReal.comp qDelta = qMu.comp forgetRealRaw :=
  rfl

/-- **Diagram (3.5), right square**: extending scalars after applying `Phi` (`scalarExtension.comp
Phi`) equals forgetting the `μ̂`-action after forgetting the real structure
(`forgetMu.comp forgetReal`). -/
theorem diagram_3_5_right :
    scalarExtension.comp Phi = forgetMu.comp forgetReal := by
  apply RingHom.ext
  intro x
  change scalarExtension (Phi x) = (forgetMu.comp forgetReal) x
  rw [scalarExtension_eq_forgetRealForm_comp_realFormEquiv]
  change forgetRealForm (realFormEquiv (realFormEquiv.symm (forgetRotation x))) =
    (forgetMu.comp forgetReal) x
  rw [realFormEquiv.apply_symm_apply]
  exact DFunLike.congr_fun Variety.DihedralForgetful.forgetRealForm_comp_forgetRotation x

/-- **Diagram (3.5), real-points factorization**: taking real points after passing from real
forms to dihedral varieties (`Xi.comp Phi`) equals taking real points directly on `K Var_ℝ`
(`XiR`). -/
theorem diagram_3_5_real :
    Xi = XiR.comp Phi :=
  rfl

end MotivicMilnor.Section3
