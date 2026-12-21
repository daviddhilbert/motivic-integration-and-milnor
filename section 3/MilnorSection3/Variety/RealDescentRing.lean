import MilnorSection3.Variety.RealDescentScissors
import MilnorSection3.Variety.RealPointQuotient

/-!
# Section 3 · The Grothendieck ring isomorphism `K Var_ℝ ≅ K^c Var_ℂ`

Formalization of the Grothendieck ring isomorphism `K Var_ℝ ≃+* K^c Var_ℂ` induced by extension of
scalars `X ↦ X ⊗_ℝ ℂ`, from Section 3.2 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

The ring isomorphism is proved through invariant affine pieces; no equivalence of categories by
descent is needed, and quasi-projectivity is replaced by affine neighbourhoods of conjugation
orbits. This file constructs:

* `complexificationHom : Variety.K ℝ →+* RealForm.K` (`KVarR →+* KcVarC`): the forward ring
  homomorphism induced by `X ↦ [complexify X]`;
* `realDescentHom : RealForm.K →+* Variety.K ℝ` (`KcVarC →+* KVarR`): the inverse ring homomorphism
  built by descending invariant affine presentations (`descendAffineHom.comp RealForm.toAffineK`);
* `realDescentHom_comp_complexificationHom` and `complexificationHom_comp_realDescentHom`: both
  inverse identities, proved on affine generators using `descendAffineComplexifyIso` and
  `complexifyDescendAffineIso`;
* `realFormEquiv : Variety.K ℝ ≃+* RealForm.K` (`KVarR ≃+* KcVarC`), together with
  `realFormEquiv_class`, `realFormEquiv_symm_class_affine`, and
  `realFormEquiv_symm_class_presentation`;
* concrete examples in `Variety.RealDescentRing` (empty, point, and `Spec ℂ` over `ℝ`
  having empty real locus and two distinct complex points in its complexification).

## Namespace conventions

* Paper-level ring homomorphisms and the ring isomorphism (`complexificationHom`,
  `realDescentHom`, `realFormEquiv`, `realFormEquiv_class`) live in `MotivicMilnor.Section3`.
* Acceptance tests and auxiliary checks live in `MotivicMilnor.Section3.Variety.RealDescentRing`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory

namespace MotivicMilnor.Section3

/-! ### Forward ring homomorphism `complexificationHom : K Var_ℝ →+* K^c Var_ℂ` -/

/-- The scissor-multiplicative invariant on varieties over `ℝ` sending `X` to `[complexify X]` in
`RealForm.K` (`K^c Var_ℂ`). -/
def complexificationInvariant : Variety.Invariant ℝ RealForm.K where
  toFun X := RealForm.cls (complexify X)
  iso e := RealForm.cls_iso (complexifyIso e)
  empty := by
    rw [RealForm.cls_iso complexifyEmptyIso, RealForm.cls_emptyObject]
  unit := by
    rw [RealForm.cls_iso complexifyPointIso, RealForm.cls_pointObject]
  product X Y := by
    rw [RealForm.cls_iso (complexifyProductIso X Y), RealForm.cls_product]
  scissor h := RealForm.cls_scissor (complexify_closedOpen h)

/-- The ring homomorphism `K Var_ℝ →+* K^c Var_ℂ` induced by extension of scalars `X ↦ X ⊗_ℝ ℂ`.

Formalizes the homomorphism induced by extension of scalars in Section 3.2 of
*Motivic integration and Milnor fiber*.

Note that `KVarR` is an abbreviation for `Variety.K ℝ` and `KcVarC` is an abbreviation for
`RealForm.K`, so `complexificationHom` has type `KVarR →+* KcVarC`. -/
def complexificationHom : Variety.K ℝ →+* RealForm.K :=
  Variety.lift complexificationInvariant

@[simp]
theorem complexificationHom_cls (X : Variety.Object ℝ) :
    complexificationHom (Variety.cls X) = RealForm.cls (complexify X) :=
  Variety.lift_cls complexificationInvariant X

/-! ### Inverse ring homomorphism `realDescentHom : K^c Var_ℂ →+* K Var_ℝ` -/

/-- The inverse ring homomorphism `K^c Var_ℂ →+* K Var_ℝ`, defined by decomposing a real form into
a finite invariant affine presentation (`RealForm.toAffineK`) and descending each affine piece to
a variety over `ℝ` (`descendAffineHom`).

Formalizes the inverse direction of the ring isomorphism in Section 3.2 of
*Motivic integration and Milnor fiber*.

Difference from the paper's wording: rather than constructing global scheme descent for every
quasi-projective real form first, `realDescentHom` is constructed directly at the level of
Grothendieck rings by affine real descent on finite invariant affine presentations. -/
def realDescentHom : RealForm.K →+* Variety.K ℝ :=
  descendAffineHom.comp RealForm.toAffineK

/-- On any real form `X` with finite invariant affine presentation `c`, `realDescentHom [X]` equals
the sum of the classes of the descended affine pieces of `c`. -/
theorem realDescentHom_cls_eq_presentationValue {X : RealForm.Object}
    (c : RealForm.AffinePresentation X) :
    realDescentHom (RealForm.cls X) = descendPresentationValue c :=
  (descendPresentationValue_eq c).symm

/-- On an affine real form `X`, `realDescentHom [X] = [descendAffine X]`. -/
@[simp]
theorem realDescentHom_cls_affine (X : RealForm.Object) [IsAffine X.X.scheme] :
    realDescentHom (RealForm.cls X) = Variety.cls (descendAffine X) := by
  change descendAffineHom (RealForm.toAffineK (RealForm.cls X)) = _
  rw [RealForm.toAffineK_cls_affine ⟨X, inferInstance⟩, descendAffineHom_affineCls]

/-! ### Inverse identities and the ring isomorphism `realFormEquiv` -/

/-- Left inverse identity: `realDescentHom ∘ complexificationHom = id` on `K Var_ℝ`. -/
theorem realDescentHom_comp_complexificationHom :
    realDescentHom.comp complexificationHom = RingHom.id (Variety.K ℝ) := by
  apply Variety.hom_ext_affine
  intro X hX
  have : IsAffine (complexify X).X.scheme := complexify_isAffine X
  change realDescentHom (complexificationHom (Variety.cls X)) = Variety.cls X
  rw [complexificationHom_cls, realDescentHom_cls_affine]
  exact Variety.cls_iso (descendAffineComplexifyIso X)

/-- Right inverse identity: `complexificationHom ∘ realDescentHom = id` on `K^c Var_ℂ`. -/
theorem complexificationHom_comp_realDescentHom :
    complexificationHom.comp realDescentHom = RingHom.id RealForm.K := by
  apply RealForm.hom_ext_affine
  intro X hX
  change complexificationHom (realDescentHom (RealForm.cls X)) = RealForm.cls X
  rw [realDescentHom_cls_affine, complexificationHom_cls]
  exact RealForm.cls_iso (complexifyDescendAffineIso X)

/-- The Grothendieck ring isomorphism `K Var_ℝ ≃+* K^c Var_ℂ` induced by extension of scalars
`X ↦ X ⊗_ℝ ℂ`, with inverse given by affine real descent on invariant affine presentations.

Formalizes the paper's theorem in Section 3.2 of *Motivic integration and Milnor fiber*.

Difference from the paper's wording:
* `Variety.K ℝ` (`KVarR`) and `RealForm.K` (`KcVarC`) are the Grothendieck rings of reduced
  separated finite-type schemes over `ℝ` and over `ℂ` with an algebraic real structure and
  affine-orbit neighborhoods (`RealForm.Object`), rather than restricting to quasi-projective
  varieties at the object-definition level.
* The inverse is constructed at the ring level via affine real descent and invariant affine
  presentations, without requiring the separate categorical
  gluing equivalence of quasi-projective varieties first. -/
def realFormEquiv : Variety.K ℝ ≃+* RealForm.K where
  toFun := complexificationHom
  invFun := realDescentHom
  left_inv x := DFunLike.congr_fun realDescentHom_comp_complexificationHom x
  right_inv x := DFunLike.congr_fun complexificationHom_comp_realDescentHom x
  map_mul' := complexificationHom.map_mul
  map_add' := complexificationHom.map_add

@[simp]
theorem realFormEquiv_toRingHom : realFormEquiv.toRingHom = complexificationHom := rfl

@[simp]
theorem realFormEquiv_symm_toRingHom : realFormEquiv.symm.toRingHom = realDescentHom := rfl

/-- Extension of scalars formula for `realFormEquiv`: `realFormEquiv [X] = [X ⊗_ℝ ℂ]`.

Formalizes the evaluation of the scalar-extension isomorphism `K Var_ℝ → K^c Var_ℂ` on classes
in Section 3.2 of *Motivic integration and Milnor fiber*. -/
@[simp]
theorem realFormEquiv_class (X : Variety.Object ℝ) :
    realFormEquiv (Variety.cls X) = RealForm.cls (complexify X) :=
  complexificationHom_cls X

/-- Evaluation of `realFormEquiv.symm` on an affine real form:
`realFormEquiv.symm [X] = [descendAffine X]`. -/
@[simp]
theorem realFormEquiv_symm_class_affine (X : RealForm.Object) [IsAffine X.X.scheme] :
    realFormEquiv.symm (RealForm.cls X) = Variety.cls (descendAffine X) :=
  realDescentHom_cls_affine X

/-- Evaluation of `realFormEquiv.symm` on a general real form via any finite invariant affine
presentation `c`. -/
theorem realFormEquiv_symm_class_presentation {X : RealForm.Object}
    (c : RealForm.AffinePresentation X) :
    realFormEquiv.symm (RealForm.cls X) = descendPresentationValue c :=
  realDescentHom_cls_eq_presentationValue c

@[simp]
theorem realFormEquiv_symm_class_complexify (X : Variety.Object ℝ) :
    realFormEquiv.symm (RealForm.cls (complexify X)) = Variety.cls X := by
  rw [← realFormEquiv_class, realFormEquiv.symm_apply_apply]

/-! ### Examples -/

namespace Variety.RealDescentRing

theorem realFormEquiv_empty :
    realFormEquiv (Variety.cls (Variety.emptyObject ℝ)) = 0 := by
  rw [Variety.cls_emptyObject, map_zero]

theorem realFormEquiv_point :
    realFormEquiv (Variety.cls (Variety.pointObject ℝ)) = 1 := by
  rw [Variety.cls_pointObject, map_one]

theorem realFormEquiv_symm_empty :
    realFormEquiv.symm (RealForm.cls RealForm.emptyObject) = 0 := by
  rw [RealForm.cls_emptyObject, map_zero]

theorem realFormEquiv_symm_point :
    realFormEquiv.symm (RealForm.cls RealForm.pointObject) = 1 := by
  rw [RealForm.cls_pointObject, map_one]

/-- The real locus of the complexification of `Spec ℂ` over `ℝ` is empty. -/
theorem specComplexOverReal_complexification_realPoints_isEmpty :
    IsEmpty (RealForm.Point (complexify Variety.RealPointQuotient.specComplexOverReal)) :=
  ⟨fun p => Variety.RealPointQuotient.specComplexOverReal_point_isEmpty.false
    ((complexificationPointEquiv Variety.RealPointQuotient.specComplexOverReal).symm p)⟩

/-- The complexification of `Spec ℂ` over `ℝ` has at least two distinct complex points,
corresponding to `id : ℂ →+* ℂ` and `conj : ℂ →+* ℂ`. -/
theorem specComplexOverReal_complexification_two_complex_points :
    ∃ p₁ p₂ : (complexify Variety.RealPointQuotient.specComplexOverReal).X.Point (K := ℂ),
      p₁ ≠ p₂ := by
  let S := Variety.RealPointQuotient.specComplexOverReal
  let q₁ : Variety.FieldPoint S ℂ :=
    ⟨Spec.map (CommRingCat.ofHom (RingHom.id ℂ)), by
      change Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
      rw [← Spec.map_comp]
      rfl⟩
  let q₂ : Variety.FieldPoint S ℂ :=
    ⟨Spec.map (CommRingCat.ofHom Complex.conjAe.toRingHom), by
      change Spec.map (CommRingCat.ofHom Complex.conjAe.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
      rw [← Spec.map_comp]
      congr 1
      ext r
      exact Complex.conj_ofReal r⟩
  have hne : q₁ ≠ q₂ := by
    intro h
    have hspec :
        Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) =
          Spec.map (CommRingCat.ofHom Complex.conjAe.toRingHom) :=
      congrArg Subtype.val h
    have hring :
        CommRingCat.ofHom (RingHom.id ℂ) = CommRingCat.ofHom Complex.conjAe.toRingHom :=
      Spec.map_injective hspec
    have hI := congrArg (fun m : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => m Complex.I) hring
    change Complex.I = starRingEnd ℂ Complex.I at hI
    rw [Complex.conj_I] at hI
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hI
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero h2I
  refine ⟨complexificationComplexPointEquiv S q₁, complexificationComplexPointEquiv S q₂, ?_⟩
  intro heq
  exact hne ((complexificationComplexPointEquiv S).injective heq)

end Variety.RealDescentRing

end MotivicMilnor.Section3
