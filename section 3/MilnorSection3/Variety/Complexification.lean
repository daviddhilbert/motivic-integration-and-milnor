import MilnorSection3.Variety.RealStructure

/-!
# Section 3 · Complexification of varieties over `ℝ`

Formalization of the complexification functor `X ↦ X ⊗_ℝ ℂ` from varieties over `ℝ` to complex
varieties equipped with an algebraic real structure, and the canonical bijection between `ℝ`-points
of `X` and conjugation-fixed complex points of `X ⊗_ℝ ℂ`, corresponding to the opening paragraphs
of Section 3.2 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

This file constructs:

* `specRealToComplexBase : Spec ℂ ⟶ Spec ℝ` is the base change morphism induced by `ℝ ↪ ℂ`,
  satisfying `specConj ≫ specRealToComplexBase = specRealToComplexBase`.
* `complexificationScheme X` is the reduced fibre product
  `reducedPullback X.toBase specRealToComplexBase` over `Spec ℝ`, endowed with the real structure
  `complexificationRealStructure X` acting as the identity on `X` and as `specConj` on `Spec ℂ`.
* `complexify X : RealForm.Object` equips `complexificationScheme X` with its complex variety
  structure, its real structure, and the affine-orbit property (obtained by pulling back an affine
  open of `X` along the affine morphism `complexificationFst X`).
* `complexifyMap`, `complexifyIso`, and `complexifyFunctor` provide functoriality on morphisms and
  isomorphisms.
* `complexificationComplexPointEquiv X` identifies the complex points `X(ℂ)` (`Variety.FieldPoint X ℂ`)
  with `(complexify X).X.Point (K := ℂ)`, carrying `p ↦ specConj ≫ p` to `RealForm.conjPoint`.
* `complexificationPointEquiv X : Variety.Point X ≃ RealForm.Point (complexify X)` establishes the
  natural bijection between the `ℝ`-points `X(ℝ)` and the real points of `X ⊗_ℝ ℂ`.

## Namespace conventions

* Paper-level constructions and theorems (`specRealToComplexBase`, `complexificationScheme`,
  `complexify`, `complexifyMap`, `complexifyIso`, `complexifyFunctor`,
  `complexificationComplexPointEquiv`, `complexificationPointEquiv`) live in
  `MotivicMilnor.Section3`.
* Auxiliary lemmas for descent of conjugation-fixed complex points live in
  `MotivicMilnor.Section3.Complexification`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

/-! ### Base change morphism `Spec ℂ ⟶ Spec ℝ` -/

/-- The canonical morphism `Spec ℂ ⟶ Spec ℝ` induced by the field inclusion `ℝ ↪ ℂ`. -/
def specRealToComplexBase : Spec (.of ℂ) ⟶ Spec (.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

/-- Complex conjugation on `Spec ℂ` is a morphism over `Spec ℝ`:
`specConj ≫ specRealToComplexBase = specRealToComplexBase`. -/
@[reassoc (attr := simp)]
theorem specConj_comp_specRealToComplexBase :
    specConj ≫ specRealToComplexBase = specRealToComplexBase := by
  unfold specConj specRealToComplexBase
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact Complex.conj_ofReal r

namespace Complexification

/-- `specRealToComplexBase : Spec ℂ ⟶ Spec ℝ` is an affine morphism. -/
theorem specRealToComplexBase_isAffineHom : IsAffineHom specRealToComplexBase :=
  (HasAffineProperty.iff_of_isAffine (P := @IsAffineHom)).mpr inferInstance

/-- `specRealToComplexBase : Spec ℂ ⟶ Spec ℝ` is right-cancellable (epimorphic) on morphisms
out of `Spec ℝ` into any scheme `X`. -/
theorem specRealToComplexBase_cancel {X : Scheme.{0}}
    {p₁ p₂ : Spec (.of ℝ) ⟶ X}
    (h : specRealToComplexBase ≫ p₁ = specRealToComplexBase ≫ p₂) :
    p₁ = p₂ := by
  let ptC : Spec (.of ℂ) := (default : PrimeSpectrum ℂ)
  let ptR : Spec (.of ℝ) := (default : PrimeSpectrum ℝ)
  have hpt : specRealToComplexBase ptC = ptR := Subsingleton.elim _ _
  have hval : p₁ ptR = p₂ ptR := by
    have hcomp := congrArg (fun m : Spec (.of ℂ) ⟶ X => m ptC) h
    change p₁ (specRealToComplexBase ptC) = p₂ (specRealToComplexBase ptC) at hcomp
    rwa [hpt] at hcomp
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := p₁ ptR) (U := ⊤) (by trivial)
  have hr₁ : Set.range p₁ ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : y = ptR := Subsingleton.elim _ _
    rw [hy]
    exact hxU
  have hr₂ : Set.range p₂ ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : y = ptR := Subsingleton.elim _ _
    rw [hy, ← hval]
    exact hxU
  let q₁ : Spec (.of ℝ) ⟶ Spec (.of Γ(X, U)) :=
    IsOpenImmersion.lift U.ι p₁ hr₁ ≫ hU.isoSpec.hom
  let q₂ : Spec (.of ℝ) ⟶ Spec (.of Γ(X, U)) :=
    IsOpenImmersion.lift U.ι p₂ hr₂ ≫ hU.isoSpec.hom
  have hq₁ : q₁ ≫ hU.isoSpec.inv ≫ U.ι = p₁ := by
    dsimp only [q₁]
    rw [Category.assoc, hU.isoSpec.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  have hq₂ : q₂ ≫ hU.isoSpec.inv ≫ U.ι = p₂ := by
    dsimp only [q₂]
    rw [Category.assoc, hU.isoSpec.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  have hq : specRealToComplexBase ≫ q₁ = specRealToComplexBase ≫ q₂ := by
    apply (cancel_mono (hU.isoSpec.inv ≫ U.ι)).mp
    rw [Category.assoc, hq₁, Category.assoc, hq₂, h]
  have hpre :
      Spec.preimage q₁ ≫ CommRingCat.ofHom (algebraMap ℝ ℂ) =
        Spec.preimage q₂ ≫ CommRingCat.ofHom (algebraMap ℝ ℂ) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact hq
  have hpre_eq : Spec.preimage q₁ = Spec.preimage q₂ := by
    ext a
    have ha := congrArg (fun f : CommRingCat.of Γ(X, U) ⟶ CommRingCat.of ℂ => f a) hpre
    exact Complex.ofReal_injective ha
  have hq_eq : q₁ = q₂ := Spec.preimage_injective hpre_eq
  rw [← hq₁, ← hq₂, hq_eq]

/-- Every conjugation-invariant morphism `a : Spec ℂ ⟶ X` (satisfying `specConj ≫ a = a`)
factors through `specRealToComplexBase : Spec ℂ ⟶ Spec ℝ`. -/
theorem exists_factor_of_conj_fixed {X : Scheme.{0}}
    (a : Spec (.of ℂ) ⟶ X) (ha : specConj ≫ a = a) :
    ∃ p : Spec (.of ℝ) ⟶ X, specRealToComplexBase ≫ p = a := by
  let ptC : Spec (.of ℂ) := (default : PrimeSpectrum ℂ)
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := a ptC) (U := ⊤) (by trivial)
  have hrange : Set.range a ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : y = ptC := Subsingleton.elim _ _
    rw [hy]
    exact hxU
  let q : Spec (.of ℂ) ⟶ Spec (.of Γ(X, U)) :=
    IsOpenImmersion.lift U.ι a hrange ≫ hU.isoSpec.hom
  have hq : q ≫ hU.isoSpec.inv ≫ U.ι = a := by
    dsimp only [q]
    rw [Category.assoc, hU.isoSpec.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  have hq_conj : specConj ≫ q = q := by
    apply (cancel_mono (hU.isoSpec.inv ≫ U.ι)).mp
    rw [Category.assoc, hq, ha]
  let φ : Γ(X, U) →+* ℂ := (Spec.preimage q).hom
  have hφ_conj : ∀ f : Γ(X, U), starRingEnd ℂ (φ f) = φ f := by
    have hpre :
        Spec.preimage q ≫ CommRingCat.ofHom Complex.conjAe.toRingHom = Spec.preimage q := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact hq_conj
    intro f
    exact congrArg (fun m : CommRingCat.of Γ(X, U) ⟶ CommRingCat.of ℂ => m f) hpre
  have hφ_im : ∀ f : Γ(X, U), (φ f).im = 0 := fun f =>
    Complex.conj_eq_iff_im.mp (hφ_conj f)
  let ψ : Γ(X, U) →+* ℝ :=
    { toFun := fun f => (φ f).re
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun f g => by simp
      map_mul' := fun f g => by
        rw [map_mul, Complex.mul_re, hφ_im f, hφ_im g]
        ring }
  have hψ_comp :
      CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap ℝ ℂ) = Spec.preimage q := by
    ext f
    apply Complex.ext
    · change ((φ f).re : ℂ).re = (φ f).re
      simp
    · change ((φ f).re : ℂ).im = (φ f).im
      rw [Complex.ofReal_im, hφ_im f]
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ hU.isoSpec.inv ≫ U.ι, ?_⟩
  rw [← Category.assoc]
  have hspec : specRealToComplexBase ≫ Spec.map (CommRingCat.ofHom ψ) = q := by
    unfold specRealToComplexBase
    rw [← Spec.map_comp, hψ_comp, Spec.map_preimage]
  rw [hspec, hq]

end Complexification

/-! ### Complexification of a variety over `ℝ` -/

/-- The underlying scheme of the complexification `X ⊗_ℝ ℂ` of a variety `X` over `ℝ`,
constructed as the reduced fibre product `reducedPullback X.toBase specRealToComplexBase`. -/
def complexificationScheme (X : Variety.Object ℝ) : Scheme.{0} :=
  reducedPullback X.toBase specRealToComplexBase

/-- The canonical projection `X ⊗_ℝ ℂ ⟶ X`. -/
def complexificationFst (X : Variety.Object ℝ) : complexificationScheme X ⟶ X.scheme :=
  reducedPullbackFst X.toBase specRealToComplexBase

/-- The structure morphism `X ⊗_ℝ ℂ ⟶ Spec ℂ`. -/
def complexificationSnd (X : Variety.Object ℝ) : complexificationScheme X ⟶ Spec (.of ℂ) :=
  reducedPullbackSnd X.toBase specRealToComplexBase

/-- Commutativity of the complexification pullback square:
`complexificationFst X ≫ X.toBase = complexificationSnd X ≫ specRealToComplexBase`. -/
@[reassoc]
theorem complexification_condition (X : Variety.Object ℝ) :
    complexificationFst X ≫ X.toBase = complexificationSnd X ≫ specRealToComplexBase :=
  reducedPullback_condition X.toBase specRealToComplexBase

/-- The complex variety underlying the complexification `X ⊗_ℝ ℂ` of a variety `X` over `ℝ`. -/
def complexificationComplexVariety (X : Variety.Object ℝ) : ComplexVariety := by
  have : LocallyOfFiniteType X.toBase := X.locally_finite_type
  have : IsSeparated X.toBase := X.separated
  have : QuasiCompact X.toBase := X.quasiCompact_toBase
  exact
    { scheme := complexificationScheme X
      toC := complexificationSnd X
      locally_finite_type :=
        RealStructure.reducedPullbackSnd_locallyOfFiniteType X.toBase specRealToComplexBase
      compact :=
        RealStructure.reducedPullback_compactSpace X.toBase specRealToComplexBase
      separated :=
        RealStructure.reducedPullbackSnd_isSeparated X.toBase specRealToComplexBase
      reduced := reducedPullback_isReduced X.toBase specRealToComplexBase }

/-- The canonical algebraic real structure on the complexification `X ⊗_ℝ ℂ`, acting as the
identity on the `X` factor and via `specConj` (induced by complex conjugation on `ℂ`) on the
`Spec ℂ` factor. -/
def complexificationRealStructure (X : Variety.Object ℝ) :
    RealStructure (complexificationComplexVariety X) := by
  have : AlgebraicGeometry.IsReduced (complexificationScheme X) :=
    reducedPullback_isReduced X.toBase specRealToComplexBase
  let σ : complexificationScheme X ⟶ complexificationScheme X :=
    reducedPullbackLift X.toBase specRealToComplexBase
      (complexificationFst X) (complexificationSnd X ≫ specConj) (by
        rw [Category.assoc, specConj_comp_specRealToComplexBase, complexification_condition])
  have hσ_fst : σ ≫ complexificationFst X = complexificationFst X :=
    reducedPullbackLift_fst _ _ _ _ _
  have hσ_snd : σ ≫ complexificationSnd X = complexificationSnd X ≫ specConj :=
    reducedPullbackLift_snd _ _ _ _ _
  have hσ_sq : σ ≫ σ = 𝟙 (complexificationScheme X) := by
    apply reducedPullback_hom_ext X.toBase specRealToComplexBase
    · change (σ ≫ σ) ≫ complexificationFst X = 𝟙 _ ≫ complexificationFst X
      rw [Category.assoc, hσ_fst, hσ_fst, Category.id_comp]
    · change (σ ≫ σ) ≫ complexificationSnd X = 𝟙 _ ≫ complexificationSnd X
      rw [Category.assoc, hσ_snd, ← Category.assoc, hσ_snd, Category.assoc,
        specConj_sq, Category.comp_id, Category.id_comp]
  let σAut : Aut (complexificationScheme X) :=
    Aut.of
      { hom := σ
        inv := σ
        hom_inv_id := hσ_sq
        inv_hom_id := hσ_sq }
  refine
    { sigma := σAut
      overConj := hσ_snd
      sq := ?_ }
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  exact hσ_sq

@[reassoc (attr := simp)]
theorem complexificationRealStructure_fst (X : Variety.Object ℝ) :
    (complexificationRealStructure X).sigma.asIso.hom ≫ complexificationFst X =
      complexificationFst X := by
  have : AlgebraicGeometry.IsReduced (complexificationComplexVariety X).scheme :=
    (complexificationComplexVariety X).reduced
  exact reducedPullbackLift_fst X.toBase specRealToComplexBase _ _ _

@[reassoc (attr := simp)]
theorem complexificationRealStructure_snd (X : Variety.Object ℝ) :
    (complexificationRealStructure X).sigma.asIso.hom ≫ complexificationSnd X =
      complexificationSnd X ≫ specConj := by
  have : AlgebraicGeometry.IsReduced (complexificationComplexVariety X).scheme :=
    (complexificationComplexVariety X).reduced
  exact reducedPullbackLift_snd X.toBase specRealToComplexBase _ _ _

/-- The complexification `X ⊗_ℝ ℂ` of a variety `X` over `ℝ`, as an object of `RealForm.Object`.

The affine-orbit condition `good` is proved by choosing an affine open neighborhood `U` of the
image in `X` and taking its preimage along the affine morphism `complexificationFst X`. -/
def complexify (X : Variety.Object ℝ) : RealForm.Object where
  X := complexificationComplexVariety X
  real := complexificationRealStructure X
  good z := by
    have : IsAffineHom specRealToComplexBase := Complexification.specRealToComplexBase_isAffineHom
    have : IsAffineHom (complexificationFst X) :=
      RealStructure.reducedPullbackFst_isAffineHom X.toBase specRealToComplexBase
    obtain ⟨U, hU, hxU, _⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X.scheme) (x := complexificationFst X z)
        (U := ⊤) (by trivial)
    refine ⟨complexificationFst X ⁻¹ᵁ U, hU.preimage (complexificationFst X), hxU, ?_⟩
    have hfst_z :
        complexificationFst X ((complexificationRealStructure X).sigma.asIso.hom z) =
          complexificationFst X z :=
      congrArg (fun m => m z) (complexificationRealStructure_fst X)
    change complexificationFst X ((complexificationRealStructure X).sigma.asIso.hom z) ∈ U
    rw [hfst_z]
    exact hxU

/-! ### Functoriality of complexification -/

/-- Functorial action of complexification on morphisms of varieties over `ℝ`. -/
def complexifyMap {X Y : Variety.Object ℝ} (f : Variety.Morphism X Y) :
    RealForm.Morphism (complexify X) (complexify Y) where
  hom :=
    { hom :=
        reducedPullbackMap X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
          f.hom (𝟙 (Spec (.of ℂ))) f.overBase.symm (Category.id_comp _).symm
      overC := by
        change reducedPullbackMap X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
            f.hom (𝟙 (Spec (.of ℂ))) f.overBase.symm (Category.id_comp _).symm ≫
          reducedPullbackSnd Y.toBase specRealToComplexBase =
          reducedPullbackSnd X.toBase specRealToComplexBase
        rw [reducedPullbackMap_snd, Category.comp_id] }
  commutes := by
    change (complexificationRealStructure X).sigma.asIso.hom ≫
        reducedPullbackMap X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
          f.hom (𝟙 (Spec (.of ℂ))) f.overBase.symm (Category.id_comp _).symm =
      reducedPullbackMap X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
          f.hom (𝟙 (Spec (.of ℂ))) f.overBase.symm (Category.id_comp _).symm ≫
        (complexificationRealStructure Y).sigma.asIso.hom
    apply reducedPullback_hom_ext Y.toBase specRealToComplexBase
    · rw [Category.assoc, reducedPullbackMap_fst, ← Category.assoc]
      change ((complexificationRealStructure X).sigma.asIso.hom ≫ complexificationFst X) ≫ f.hom =
        _ ≫ ((complexificationRealStructure Y).sigma.asIso.hom ≫ complexificationFst Y)
      rw [complexificationRealStructure_fst, complexificationRealStructure_fst]
      exact (reducedPullbackMap_fst X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
        f.hom (𝟙 _) f.overBase.symm (Category.id_comp _).symm).symm
    · rw [Category.assoc, reducedPullbackMap_snd, Category.comp_id, Category.assoc]
      change (complexificationRealStructure X).sigma.asIso.hom ≫ complexificationSnd X =
        reducedPullbackMap X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
          f.hom (𝟙 (Spec (.of ℂ))) f.overBase.symm (Category.id_comp _).symm ≫
        ((complexificationRealStructure Y).sigma.asIso.hom ≫ complexificationSnd Y)
      rw [complexificationRealStructure_snd, complexificationRealStructure_snd, ← Category.assoc]
      change complexificationSnd X ≫ specConj =
        (reducedPullbackMap X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
          f.hom (𝟙 (Spec (.of ℂ))) f.overBase.symm (Category.id_comp _).symm ≫
          reducedPullbackSnd Y.toBase specRealToComplexBase) ≫ specConj
      rw [reducedPullbackMap_snd, Category.comp_id]
      rfl

@[reassoc (attr := simp)]
theorem complexifyMap_fst {X Y : Variety.Object ℝ} (f : Variety.Morphism X Y) :
    (complexifyMap f).hom.hom ≫ complexificationFst Y = complexificationFst X ≫ f.hom :=
  reducedPullbackMap_fst X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
    f.hom (𝟙 (Spec (.of ℂ))) f.overBase.symm (Category.id_comp _).symm

@[reassoc (attr := simp)]
theorem complexifyMap_snd {X Y : Variety.Object ℝ} (f : Variety.Morphism X Y) :
    (complexifyMap f).hom.hom ≫ complexificationSnd Y = complexificationSnd X := by
  change reducedPullbackMap X.toBase specRealToComplexBase Y.toBase specRealToComplexBase
      f.hom (𝟙 (Spec (.of ℂ))) f.overBase.symm (Category.id_comp _).symm ≫
    reducedPullbackSnd Y.toBase specRealToComplexBase =
    reducedPullbackSnd X.toBase specRealToComplexBase
  rw [reducedPullbackMap_snd, Category.comp_id]

@[simp]
theorem complexifyMap_id (X : Variety.Object ℝ) :
    complexifyMap (Variety.Morphism.id X) = RealForm.Morphism.id (complexify X) := by
  apply RealForm.Morphism.ext
  apply reducedPullback_hom_ext X.toBase specRealToComplexBase
  · change (complexifyMap (Variety.Morphism.id X)).hom.hom ≫ complexificationFst X =
      𝟙 _ ≫ complexificationFst X
    rw [complexifyMap_fst, Variety.Morphism.id_hom, Category.comp_id, Category.id_comp]
  · change (complexifyMap (Variety.Morphism.id X)).hom.hom ≫ complexificationSnd X =
      𝟙 _ ≫ complexificationSnd X
    rw [complexifyMap_snd, Category.id_comp]

@[simp]
theorem complexifyMap_comp {X Y Z : Variety.Object ℝ}
    (g : Variety.Morphism Y Z) (f : Variety.Morphism X Y) :
    complexifyMap (g.comp f) = (complexifyMap g).comp (complexifyMap f) := by
  apply RealForm.Morphism.ext
  apply reducedPullback_hom_ext Z.toBase specRealToComplexBase
  · change (complexifyMap (g.comp f)).hom.hom ≫ complexificationFst Z =
      ((complexifyMap f).hom.hom ≫ (complexifyMap g).hom.hom) ≫ complexificationFst Z
    rw [complexifyMap_fst, Category.assoc, complexifyMap_fst, complexifyMap_fst_assoc,
      Variety.Morphism.comp_hom]
  · change (complexifyMap (g.comp f)).hom.hom ≫ complexificationSnd Z =
      ((complexifyMap f).hom.hom ≫ (complexifyMap g).hom.hom) ≫ complexificationSnd Z
    rw [complexifyMap_snd, Category.assoc, complexifyMap_snd, complexifyMap_snd]

/-- Complexification sends isomorphisms of varieties over `ℝ` to isomorphisms of real forms. -/
def complexifyIso {X Y : Variety.Object ℝ} (e : Variety.Iso X Y) :
    RealForm.Iso (complexify X) (complexify Y) where
  iso :=
    { hom := (complexifyMap e.toMorphism).hom.hom
      inv := (complexifyMap e.invMorphism).hom.hom
      hom_inv_id := by
        have h : (complexifyMap e.invMorphism).comp (complexifyMap e.toMorphism) =
            RealForm.Morphism.id (complexify X) := by
          rw [← complexifyMap_comp, e.invMorphism_comp_toMorphism, complexifyMap_id]
        exact congrArg (fun m => m.hom.hom) h
      inv_hom_id := by
        have h : (complexifyMap e.toMorphism).comp (complexifyMap e.invMorphism) =
            RealForm.Morphism.id (complexify Y) := by
          rw [← complexifyMap_comp, e.toMorphism_comp_invMorphism, complexifyMap_id]
        exact congrArg (fun m => m.hom.hom) h }
  overC := (complexifyMap e.toMorphism).hom.overC
  commutes := (complexifyMap e.toMorphism).commutes

/-- Complexification as a covariant functor `Variety.Object ℝ ⥤ RealForm.Object`. -/
def complexifyFunctor : Variety.Object ℝ ⥤ RealForm.Object where
  obj := complexify
  map f := complexifyMap f
  map_id := complexifyMap_id
  map_comp f g := complexifyMap_comp g f

/-! ### Complex points and real points of a complexification -/

/-- Canonical bijection between the complex points `X(ℂ)` of a variety `X` over `ℝ`
(`Variety.FieldPoint X ℂ`) and the complex points `(X ⊗_ℝ ℂ)(ℂ)` of its complexification. -/
def complexificationComplexPointEquiv (X : Variety.Object ℝ) :
    Variety.FieldPoint X ℂ ≃ (complexify X).X.Point (K := ℂ) where
  toFun p :=
    ⟨reducedPullbackLift X.toBase specRealToComplexBase p.val (𝟙 (Spec (.of ℂ))) (by
        rw [Category.id_comp]
        exact p.property), by
      change reducedPullbackLift X.toBase specRealToComplexBase p.val (𝟙 (Spec (.of ℂ))) _ ≫
        reducedPullbackSnd X.toBase specRealToComplexBase =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
      rw [reducedPullbackLift_snd, Variety.Basic.specMap_algebraMap_self]⟩
  invFun q :=
    ⟨q.val ≫ complexificationFst X, by
      have hq : q.val ≫ complexificationSnd X = 𝟙 (Spec (.of ℂ)) := by
        have h := q.property
        change q.val ≫ complexificationSnd X = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) at h
        rwa [Variety.Basic.specMap_algebraMap_self] at h
      rw [Category.assoc, complexification_condition, ← Category.assoc, hq, Category.id_comp]
      rfl⟩
  left_inv p := by
    apply Subtype.ext
    exact reducedPullbackLift_fst X.toBase specRealToComplexBase _ _ _
  right_inv q := by
    apply Subtype.ext
    apply reducedPullback_hom_ext X.toBase specRealToComplexBase
    · exact reducedPullbackLift_fst X.toBase specRealToComplexBase _ _ _
    · rw [reducedPullbackLift_snd]
      have h := q.property
      change q.val ≫ reducedPullbackSnd X.toBase specRealToComplexBase =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) at h
      rw [Variety.Basic.specMap_algebraMap_self] at h
      exact h.symm

/-- Complex conjugation acting directly on the complex points `X(ℂ)` (`Variety.FieldPoint X ℂ`)
of a variety `X` over `ℝ`, by precomposition with `specConj : Spec ℂ ⟶ Spec ℂ`. -/
def complexPointConj (X : Variety.Object ℝ) (p : Variety.FieldPoint X ℂ) :
    Variety.FieldPoint X ℂ :=
  ⟨specConj ≫ p.val, by
    rw [Category.assoc, p.property]
    exact specConj_comp_specRealToComplexBase⟩

@[simp]
theorem complexPointConj_val (X : Variety.Object ℝ) (p : Variety.FieldPoint X ℂ) :
    (complexPointConj X p).val = specConj ≫ p.val := rfl

/-- Complex conjugation on `X(ℂ)` is an involution. -/
theorem complexPointConj_involutive (X : Variety.Object ℝ) :
    Function.Involutive (complexPointConj X) := by
  intro p
  apply Subtype.ext
  change specConj ≫ specConj ≫ p.val = p.val
  rw [← Category.assoc, specConj_sq, Category.id_comp]

/-- Under the identification `X(ℂ) ≃ (X ⊗_ℝ ℂ)(ℂ)`, the conjugation involution `RealForm.conjPoint`
acts on a complex point `p : Spec ℂ ⟶ X` by precomposition with `specConj`. -/
@[simp]
theorem complexificationComplexPointEquiv_conj (X : Variety.Object ℝ)
    (p : Variety.FieldPoint X ℂ) :
    ((complexificationComplexPointEquiv X).symm
      (RealForm.conjPoint (complexify X) (complexificationComplexPointEquiv X p))).val =
      specConj ≫ p.val := by
  change (specConj ≫
      reducedPullbackLift X.toBase specRealToComplexBase p.val (𝟙 (Spec (.of ℂ))) _ ≫
      (complexificationRealStructure X).sigma.asIso.hom) ≫
    complexificationFst X = specConj ≫ p.val
  rw [Category.assoc, Category.assoc, complexificationRealStructure_fst]
  have hfst :
      reducedPullbackLift X.toBase specRealToComplexBase p.val (𝟙 (Spec (.of ℂ)))
        ((Category.id_comp specRealToComplexBase).trans p.property.symm).symm ≫
        complexificationFst X = p.val :=
    reducedPullbackLift_fst X.toBase specRealToComplexBase _ _ _
  rw [hfst]

/-- The bijection `complexificationComplexPointEquiv X : X(ℂ) ≃ (X ⊗_ℝ ℂ)(ℂ)` intertwines
`complexPointConj X` with `RealForm.conjPoint (complexify X)`. -/
theorem complexificationComplexPointEquiv_conj_eq (X : Variety.Object ℝ)
    (p : Variety.FieldPoint X ℂ) :
    complexificationComplexPointEquiv X (complexPointConj X p) =
      RealForm.conjPoint (complexify X) (complexificationComplexPointEquiv X p) := by
  apply (complexificationComplexPointEquiv X).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  exact (complexificationComplexPointEquiv_conj X p).symm

/-- Direct bijection between `X(ℝ)` (`Variety.Point X`) and the fixed points of complex
conjugation on `X(ℂ)` (`Variety.FieldPoint X ℂ`).

Formalizes directly the set-level content of the sentence in Section 3.2 of
*Motivic integration and Milnor fiber*. -/
def realPointEquivFixedComplexPoint (X : Variety.Object ℝ) :
    Variety.Point X ≃ {p : Variety.FieldPoint X ℂ // complexPointConj X p = p} where
  toFun p :=
    ⟨⟨specRealToComplexBase ≫ p.val, by
      rw [Category.assoc, p.property, Category.comp_id]
      rfl⟩, by
      apply Subtype.ext
      change specConj ≫ specRealToComplexBase ≫ p.val = specRealToComplexBase ≫ p.val
      rw [← Category.assoc, specConj_comp_specRealToComplexBase]⟩
  invFun p :=
    let hex := Complexification.exists_factor_of_conj_fixed p.val.val
      (congrArg Subtype.val p.property)
    ⟨Classical.choose hex, by
      apply Complexification.specRealToComplexBase_cancel
      rw [← Category.assoc, Classical.choose_spec hex, Category.comp_id]
      exact p.val.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Complexification.specRealToComplexBase_cancel
    exact Classical.choose_spec
      (Complexification.exists_factor_of_conj_fixed (specRealToComplexBase ≫ p.val)
        (by rw [← Category.assoc, specConj_comp_specRealToComplexBase]))
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Classical.choose_spec
      (Complexification.exists_factor_of_conj_fixed p.val.val (congrArg Subtype.val p.property))

namespace Complexification

/-- Given a real point `q` of `complexify X`, its projection `q ≫ complexificationFst X : Spec ℂ ⟶ X`
is fixed under precomposition by `specConj`. -/
theorem realPoint_fst_conj_fixed (X : Variety.Object ℝ) (q : RealForm.Point (complexify X)) :
    specConj ≫ (q.val.val ≫ complexificationFst X) = q.val.val ≫ complexificationFst X := by
  have hq := congrArg (fun pt => pt.val ≫ complexificationFst X) q.property
  change (specConj ≫ q.val.val ≫ (complexificationRealStructure X).sigma.asIso.hom) ≫
    complexificationFst X = q.val.val ≫ complexificationFst X at hq
  rwa [Category.assoc, Category.assoc, complexificationRealStructure_fst, ← Category.assoc] at hq

/-- Descend a real point of `complexify X` to an `ℝ`-point of `X`. -/
def descendRealPoint (X : Variety.Object ℝ) (q : RealForm.Point (complexify X)) :
    Variety.Point X :=
  let hex := exists_factor_of_conj_fixed (q.val.val ≫ complexificationFst X)
    (realPoint_fst_conj_fixed X q)
  let p : Spec (.of ℝ) ⟶ X.scheme := Classical.choose hex
  have hp_fac : specRealToComplexBase ≫ p = q.val.val ≫ complexificationFst X :=
    Classical.choose_spec hex
  ⟨p, by
    apply specRealToComplexBase_cancel
    rw [← Category.assoc, hp_fac, Category.comp_id]
    have hqC : q.val.val ≫ complexificationSnd X = 𝟙 (Spec (.of ℂ)) := by
      have h := q.val.property
      change q.val.val ≫ complexificationSnd X = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) at h
      rwa [Variety.Basic.specMap_algebraMap_self] at h
    rw [Category.assoc, complexification_condition, ← Category.assoc, hqC, Category.id_comp]⟩

theorem descendRealPoint_fac (X : Variety.Object ℝ) (q : RealForm.Point (complexify X)) :
    specRealToComplexBase ≫ (descendRealPoint X q).val =
      q.val.val ≫ complexificationFst X :=
  Classical.choose_spec
    (exists_factor_of_conj_fixed (q.val.val ≫ complexificationFst X)
      (realPoint_fst_conj_fixed X q))

end Complexification

/-- The canonical bijection between the `ℝ`-points `X(ℝ)` of a variety `X` over `ℝ` and the real
points (conjugation-fixed complex points) of its complexification `X ⊗_ℝ ℂ`:
`Variety.Point X ≃ RealForm.Point (complexify X)`.

Formalizes the paper's statement in Section 3.2 of *Motivic integration and Milnor fiber*.

(Here formalized at the level of underlying sets of points; the real-variety structure / sheaf of
regular functions in the sense of [BCR] is developed in subsequent files.) -/
def complexificationPointEquiv (X : Variety.Object ℝ) :
    Variety.Point X ≃ RealForm.Point (complexify X) where
  toFun p :=
    let pC : Variety.FieldPoint X ℂ :=
      ⟨specRealToComplexBase ≫ p.val, by
        rw [Category.assoc, p.property, Category.comp_id]
        rfl⟩
    ⟨complexificationComplexPointEquiv X pC, by
      apply (complexificationComplexPointEquiv X).symm.injective
      apply Subtype.ext
      rw [complexificationComplexPointEquiv_conj, Equiv.symm_apply_apply]
      change specConj ≫ specRealToComplexBase ≫ p.val = specRealToComplexBase ≫ p.val
      rw [← Category.assoc, specConj_comp_specRealToComplexBase]⟩
  invFun := Complexification.descendRealPoint X
  left_inv p := by
    apply Subtype.ext
    apply Complexification.specRealToComplexBase_cancel
    rw [Complexification.descendRealPoint_fac]
    exact reducedPullbackLift_fst X.toBase specRealToComplexBase _ _ _
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    apply reducedPullback_hom_ext X.toBase specRealToComplexBase
    · change reducedPullbackLift X.toBase specRealToComplexBase _ _ _ ≫
        reducedPullbackFst X.toBase specRealToComplexBase =
        q.val.val ≫ reducedPullbackFst X.toBase specRealToComplexBase
      rw [reducedPullbackLift_fst]
      exact Complexification.descendRealPoint_fac X q
    · change reducedPullbackLift X.toBase specRealToComplexBase _ _ _ ≫
        reducedPullbackSnd X.toBase specRealToComplexBase =
        q.val.val ≫ reducedPullbackSnd X.toBase specRealToComplexBase
      rw [reducedPullbackLift_snd]
      have h := q.val.property
      change q.val.val ≫ reducedPullbackSnd X.toBase specRealToComplexBase =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) at h
      rw [Variety.Basic.specMap_algebraMap_self] at h
      exact h.symm

/-- Explicit characterization of the forward map of `complexificationPointEquiv` on the first
projection. -/
@[reassoc (attr := simp)]
theorem complexificationPointEquiv_fst (X : Variety.Object ℝ) (p : Variety.Point X) :
    (complexificationPointEquiv X p).val.val ≫ complexificationFst X =
      specRealToComplexBase ≫ p.val :=
  reducedPullbackLift_fst X.toBase specRealToComplexBase _ _ _

/-- Explicit characterization of the inverse map of `complexificationPointEquiv`: precomposing
with `specRealToComplexBase` recovers the projection to `X`. -/
@[reassoc (attr := simp)]
theorem complexificationPointEquiv_symm_fst (X : Variety.Object ℝ)
    (q : RealForm.Point (complexify X)) :
    specRealToComplexBase ≫ ((complexificationPointEquiv X).symm q).val =
      q.val.val ≫ complexificationFst X := by
  have h := congrArg (fun r => r.val.val ≫ complexificationFst X)
    ((complexificationPointEquiv X).apply_symm_apply q)
  rw [complexificationPointEquiv_fst] at h
  exact h

/-- Naturality of `complexificationPointEquiv` with respect to morphisms of varieties over `ℝ`. -/
theorem complexificationPointEquiv_naturality {X Y : Variety.Object ℝ}
    (f : Variety.Morphism X Y) (p : Variety.Point X) :
    RealForm.pointMap (complexifyMap f) (complexificationPointEquiv X p) =
      complexificationPointEquiv Y (Variety.pointMap f p) := by
  apply Subtype.ext
  apply Subtype.ext
  apply reducedPullback_hom_ext Y.toBase specRealToComplexBase
  · change ((complexificationPointEquiv X p).val.val ≫ (complexifyMap f).hom.hom) ≫
      complexificationFst Y =
      (complexificationPointEquiv Y (Variety.pointMap f p)).val.val ≫ complexificationFst Y
    rw [Category.assoc, complexifyMap_fst, ← Category.assoc, complexificationPointEquiv_fst,
      complexificationPointEquiv_fst, Variety.pointMap_val, Category.assoc]
  · change ((complexificationPointEquiv X p).val.val ≫ (complexifyMap f).hom.hom) ≫
      complexificationSnd Y =
      (complexificationPointEquiv Y (Variety.pointMap f p)).val.val ≫ complexificationSnd Y
    rw [Category.assoc, complexifyMap_snd]
    have h₁ : (complexificationPointEquiv X p).val.val ≫ complexificationSnd X =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) :=
      (complexificationPointEquiv X p).val.property
    have h₂ : (complexificationPointEquiv Y (Variety.pointMap f p)).val.val ≫
        complexificationSnd Y = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) :=
      (complexificationPointEquiv Y (Variety.pointMap f p)).val.property
    rw [h₁, h₂]

end MotivicMilnor.Section3
