import MilnorSection3.Variety.DihedralObject
import MilnorSection3.Variety.Products
import FubiniTheorems.Corollaries.VarietyProductMaps
import FubiniTheorems.Decomposition.ReducedPullbackActions

/-!
# Section 3 · Products, unit, and empty object for dihedral varieties

Foundation for the multiplicative and base-object structure on `DihedralVariety.Object`
(complexified varieties over `ℝ` with good `δ̂`-actions, Definition 3.4 of
*Motivic integration and Milnor fiber*, G. Fichou and Y. Yin).

This file constructs:

* `DihedralVariety.emptyObject`: the empty dihedral variety `∅`, its initiality (`emptyTo`,
  `emptyTo_unique`), uniqueness up to equivariant isomorphism (`isoEmptyOfIsEmpty`,
  `isoOfIsEmpty`), and emptiness of its real points;
* `DihedralVariety.pointObject`: the unit (point) dihedral variety `Spec ℂ` with trivial `μ̂`-action
  and conjugation `specConjAut` (so its `δ̂`-action equals `deltaHatBaseAction`), its terminality
  (`toPoint`, `toPoint_unique`), uniqueness up to equivariant isomorphism (`isoPointOfIsIso`), and
  singleton identification of its real points;
* `DihedralVariety.product X Y`: the reduced fibre product `reducedPullback X.rot.toC Y.rot.toC`
  over `Spec ℂ` with the diagonal `δ̂`-action (`product_action`), common finite-level factorization,
  inherited affine-orbit goodness, projections (`productFst`, `productSnd`), universal property
  (`productLift`, `product_hom_ext`, `productLift_unique`), functoriality (`productMap`,
  `productIso`, immersion and range preservation, affineness), structural isomorphisms
  (`productSymm`, `productAssoc`, `productPointLeft`, `productPointRight`, `productEmptyLeft`,
  `productEmptyRight`), and compatibility with `RealForm.product` and real points;
* `DihedralVariety.ProductPresentation P X Y`: arbitrary equivariant product presentations,
  canonical isomorphism `toProductIso`, conversion `toRealForm`, and functorial maps between
  presentations.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralProducts`.
* The dihedral product constructions and theorems live in `MotivicMilnor.Section3.DihedralVariety`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace DihedralVariety

namespace DihedralProducts

/-! ### Auxiliary lemmas for diagonal actions on reduced products -/

/-- The diagonal `μ̂`-action on `reducedPullback X.rot.toC Y.rot.toC` over `Spec ℂ`. -/
def productRotAction (X Y : Object) :
    CompatibleRoots ℂ →* Aut (reducedPullback X.rot.toC Y.rot.toC) :=
  reducedPullbackSchemeAction X.rot.toC Y.rot.toC X.rot.action Y.rot.action 1
    (fun h => by simpa using X.rot.overC h)
    (fun h => by simpa using Y.rot.overC h)

@[reassoc (attr := simp)]
theorem productRotAction_fst (X Y : Object) (η : muHat) :
    (productRotAction X Y η).asIso.hom ≫ reducedPullbackFst X.rot.toC Y.rot.toC =
      reducedPullbackFst X.rot.toC Y.rot.toC ≫ (X.rot.action η).asIso.hom :=
  reducedPullbackSchemeAction_fst _ _ _ _ _ _ _ η

@[reassoc (attr := simp)]
theorem productRotAction_snd (X Y : Object) (η : muHat) :
    (productRotAction X Y η).asIso.hom ≫ reducedPullbackSnd X.rot.toC Y.rot.toC =
      reducedPullbackSnd X.rot.toC Y.rot.toC ≫ (Y.rot.action η).asIso.hom :=
  reducedPullbackSchemeAction_snd _ _ _ _ _ _ _ η

/-- The diagonal `μ̂`-action on a reduced product factors through a common finite level `N₁ * N₂`. -/
theorem productRotAction_finite_level (X Y : Object) :
    ∃ M : ℕ+, ∃ ρ : rootsOfUnity (M : ℕ) ℂ →* Aut (reducedPullback X.rot.toC Y.rot.toC),
      productRotAction X Y = ρ.comp (finiteRootProjection M) := by
  obtain ⟨N₁, ρ₁, hρ₁, hρ₁C⟩ := X.rot.finite_level_overC
  obtain ⟨N₂, ρ₂, hρ₂, hρ₂C⟩ := Y.rot.finite_level_overC
  let M : ℕ+ := N₁ * N₂
  have h₁ : (N₁ : ℕ) ∣ (M : ℕ) := ⟨(N₂ : ℕ), rfl⟩
  have h₂ : (N₂ : ℕ) ∣ (M : ℕ) := ⟨(N₁ : ℕ), mul_comm (N₁ : ℕ) (N₂ : ℕ)⟩
  let ρ₁' : rootsOfUnity (M : ℕ) ℂ →* Aut X.rot.scheme := ρ₁.comp (muHatTransition h₁)
  let ρ₂' : rootsOfUnity (M : ℕ) ℂ →* Aut Y.rot.scheme := ρ₂.comp (muHatTransition h₂)
  have hXeq : ρ₁'.comp (finiteRootProjection M) = X.rot.action := by
    apply MonoidHom.ext
    intro η
    rw [hρ₁]
    change ρ₁ (muHatTransition h₁ (finiteRootProjection M η)) = ρ₁ (finiteRootProjection N₁ η)
    rw [← DihedralObject.muHatProj_eq_finiteRootProjection M,
      ← DihedralObject.muHatProj_eq_finiteRootProjection N₁,
      muHat_compatible η h₁]
  have hYeq : ρ₂'.comp (finiteRootProjection M) = Y.rot.action := by
    apply MonoidHom.ext
    intro η
    rw [hρ₂]
    change ρ₂ (muHatTransition h₂ (finiteRootProjection M η)) = ρ₂ (finiteRootProjection N₂ η)
    rw [← DihedralObject.muHatProj_eq_finiteRootProjection M,
      ← DihedralObject.muHatProj_eq_finiteRootProjection N₂,
      muHat_compatible η h₂]
  have hρ₁'C : ∀ g, (ρ₁' g).asIso.hom ≫ X.rot.toC = X.rot.toC ≫ (1 : Aut (Spec (.of ℂ))).asIso.hom :=
    fun g => by
      change (ρ₁ (muHatTransition h₁ g)).asIso.hom ≫ X.rot.toC = X.rot.toC ≫ 𝟙 _
      rw [Category.comp_id]
      exact hρ₁C (muHatTransition h₁ g)
  have hρ₂'C : ∀ g, (ρ₂' g).asIso.hom ≫ Y.rot.toC = Y.rot.toC ≫ (1 : Aut (Spec (.of ℂ))).asIso.hom :=
    fun g => by
      change (ρ₂ (muHatTransition h₂ g)).asIso.hom ≫ Y.rot.toC = Y.rot.toC ≫ 𝟙 _
      rw [Category.comp_id]
      exact hρ₂C (muHatTransition h₂ g)
  refine ⟨M, reducedPullbackSchemeAction X.rot.toC Y.rot.toC ρ₁' ρ₂' 1 hρ₁'C hρ₂'C, ?_⟩
  rw [← reducedPullbackSchemeAction_comp (π := finiteRootProjection M)]
  apply MonoidHom.ext
  intro η
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply reducedPullback_hom_ext X.rot.toC Y.rot.toC
  · rw [productRotAction_fst, reducedPullbackSchemeAction_fst]
    have hη := congrArg (fun φ : CompatibleRoots ℂ →* Aut X.rot.scheme => (φ η).asIso.hom) hXeq
    rw [hη]
  · rw [productRotAction_snd, reducedPullbackSchemeAction_snd]
    have hη := congrArg (fun φ : CompatibleRoots ℂ →* Aut Y.rot.scheme => (φ η).asIso.hom) hYeq
    rw [hη]

/-- The underlying `EquivariantVariety.Object` of the reduced product of two dihedral varieties. -/
def productRot (X Y : Object) : EquivariantVariety.Object := by
  have : LocallyOfFiniteType X.rot.toC := X.rot.locally_finite_type
  have : LocallyOfFiniteType Y.rot.toC := Y.rot.locally_finite_type
  have : CompactSpace X.rot.scheme := X.rot.compact
  have : CompactSpace Y.rot.scheme := Y.rot.compact
  have : IsSeparated X.rot.toC := X.rot.separated
  have : IsSeparated Y.rot.toC := Y.rot.separated
  have : QuasiCompact X.rot.toC := X.quasiCompact_toC
  have : LocallyOfFiniteType (reducedPullbackFst X.rot.toC Y.rot.toC) :=
    RealStructure.reducedPullbackFst_locallyOfFiniteType X.rot.toC Y.rot.toC
  have : IsSeparated (reducedPullbackFst X.rot.toC Y.rot.toC) :=
    RealStructure.reducedPullbackFst_isSeparated X.rot.toC Y.rot.toC
  refine
    { scheme := reducedPullback X.rot.toC Y.rot.toC
      toC := reducedPullbackFst X.rot.toC Y.rot.toC ≫ X.rot.toC
      locally_finite_type := inferInstance
      compact := RealStructure.reducedPullback_compactSpace X.rot.toC Y.rot.toC
      separated := inferInstance
      reduced := reducedPullback_isReduced X.rot.toC Y.rot.toC
      action := productRotAction X Y
      overC := fun η => by
        rw [← Category.assoc, productRotAction_fst, Category.assoc, X.rot.overC η]
      finite_level := productRotAction_finite_level X Y
      good := fun z => ?_ }
  obtain ⟨U, hU, hUx⟩ := X.rot.good (reducedPullbackFst X.rot.toC Y.rot.toC z)
  obtain ⟨V, hV, hVy⟩ := Y.rot.good (reducedPullbackSnd X.rot.toC Y.rot.toC z)
  refine ⟨reducedPullbackFst X.rot.toC Y.rot.toC ⁻¹ᵁ U ⊓
      reducedPullbackSnd X.rot.toC Y.rot.toC ⁻¹ᵁ V,
    RealStructure.reducedPullback_isAffineOpen_inf X.rot.toC Y.rot.toC hU hV,
    fun η => ?_⟩
  have hfst_z :
      reducedPullbackFst X.rot.toC Y.rot.toC (schemePointAction (productRotAction X Y) η z) =
        schemePointAction X.rot.action η (reducedPullbackFst X.rot.toC Y.rot.toC z) :=
    congrArg (fun m => m z) (productRotAction_fst X Y η)
  have hsnd_z :
      reducedPullbackSnd X.rot.toC Y.rot.toC (schemePointAction (productRotAction X Y) η z) =
        schemePointAction Y.rot.action η (reducedPullbackSnd X.rot.toC Y.rot.toC z) :=
    congrArg (fun m => m z) (productRotAction_snd X Y η)
  exact ⟨by change reducedPullbackFst X.rot.toC Y.rot.toC _ ∈ U; rw [hfst_z]; exact hUx η,
    by change reducedPullbackSnd X.rot.toC Y.rot.toC _ ∈ V; rw [hsnd_z]; exact hVy η⟩

end DihedralProducts

/-! ### The empty dihedral variety -/

/-- The empty dihedral variety `∅`, with trivial `δ̂`-action. -/
def emptyObject : Object where
  rot :=
    { scheme := (∅ : Scheme.{0})
      toC := Scheme.emptyTo (Spec (.of ℂ))
      locally_finite_type := inferInstance
      compact := inferInstance
      separated := inferInstance
      reduced := isReduced_of_isOpenImmersion (Scheme.emptyTo (Spec (.of ℂ)))
      action := 1
      overC := fun _ => by simp
      finite_level := ⟨1, 1, rfl⟩
      good := fun x => (inferInstance : IsEmpty (∅ : Scheme.{0})).elim x }
  real :=
    { sigma := 1
      overConj := Scheme.empty_ext _ _
      sq := mul_one 1 }
  inversion := fun _ => by simp
  good := fun x => (inferInstance : IsEmpty (∅ : Scheme.{0})).elim x

/-- The underlying scheme of `emptyObject` is empty. -/
theorem emptyObject_isEmpty : IsEmpty emptyObject.rot.scheme :=
  inferInstanceAs (IsEmpty (∅ : Scheme.{0}))

/-- The empty dihedral variety is affine. -/
theorem emptyObject_isAffine : IsAffine emptyObject.rot.scheme :=
  @isAffine_of_isEmpty _ emptyObject_isEmpty

/-- The empty dihedral variety has no real points. -/
theorem emptyObject_realPoint_isEmpty : IsEmpty (RealForm.Point emptyObject.toRealForm) :=
  ⟨fun p => emptyObject_isEmpty.false (p.val.val (default : PrimeSpectrum ℂ))⟩

/-- The unique `δ̂`-equivariant morphism from `emptyObject` to any dihedral variety `X`. -/
def emptyTo (X : Object) : Morphism emptyObject X where
  rot :=
    { hom := Scheme.emptyTo X.rot.scheme
      overC := Scheme.empty_ext _ _
      equivariant := fun _ => Scheme.empty_ext _ _ }
  commutes := Scheme.empty_ext _ _

/-- Any morphism out of `emptyObject` equals `emptyTo`. -/
theorem emptyTo_unique {X : Object} (f : Morphism emptyObject X) : f = emptyTo X := by
  ext
  exact Scheme.empty_ext _ _

/-- Every dihedral variety with empty underlying scheme is canonically isomorphic to
`emptyObject`. -/
def isoEmptyOfIsEmpty (X : Object) (h : IsEmpty X.rot.scheme) : Iso X emptyObject := by
  letI : IsEmpty X.rot.scheme := h
  let e : X.rot.scheme ≅ (∅ : Scheme.{0}) :=
    (isInitialOfIsEmpty (X := X.rot.scheme)).uniqueUpToIso emptyIsInitial
  refine
    { rot :=
        { iso := e
          overC := (isInitialOfIsEmpty (X := X.rot.scheme)).hom_ext _ _
          equivariant := fun _ => (isInitialOfIsEmpty (X := X.rot.scheme)).hom_ext _ _ }
      commutes := (isInitialOfIsEmpty (X := X.rot.scheme)).hom_ext _ _ }

/-- Any two dihedral varieties with empty underlying schemes are equivariantly isomorphic. -/
def isoOfIsEmpty {X Y : Object} (hX : IsEmpty X.rot.scheme) (hY : IsEmpty Y.rot.scheme) :
    Iso X Y :=
  (isoEmptyOfIsEmpty X hX).trans (isoEmptyOfIsEmpty Y hY).symm

/-! ### The unit (point) dihedral variety `Spec ℂ` -/

/-- The unit (point) dihedral variety `Spec ℂ`, with trivial `μ̂`-action and canonical complex
conjugation `specConjAut`. -/
def pointObject : Object where
  rot :=
    { scheme := Spec (.of ℂ)
      toC := 𝟙 (Spec (.of ℂ))
      locally_finite_type := inferInstance
      compact := inferInstance
      separated := inferInstance
      reduced := inferInstance
      action := 1
      overC := fun _ => by simp
      finite_level := ⟨1, 1, rfl⟩
      good := fun _ => ⟨⊤, isAffineOpen_top _, fun _ => trivial⟩ }
  real :=
    { sigma := specConjAut
      overConj := by
        change specConj ≫ 𝟙 (Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) ≫ specConj
        rw [Category.comp_id, Category.id_comp]
      sq := specConjAut_sq }
  inversion := fun _ => by
    change specConjAut * 1 * specConjAut = 1
    rw [mul_one, specConjAut_sq]
  good := fun _ => ⟨⊤, isAffineOpen_top _, fun _ => trivial, fun _ => trivial⟩

/-- The unit dihedral variety `pointObject` is affine. -/
theorem pointObject_isAffine : IsAffine pointObject.rot.scheme :=
  inferInstanceAs (IsAffine (Spec (.of ℂ)))

/-- The full `δ̂`-action on `pointObject` is `deltaHatBaseAction`. -/
theorem pointObject_action : pointObject.action = deltaHatBaseAction := by
  apply MonoidHom.ext
  intro g
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · rw [Object.action_inl]
    change (1 : Aut (Spec (.of ℂ))) = deltaHatBaseAction (deltaHatInl η)
    rw [deltaHatBaseAction_inl]
  · rw [map_mul, Object.action_inl, Object.action_conj]
    change (1 : Aut (Spec (.of ℂ))) * specConjAut =
      deltaHatBaseAction (deltaHatInl η * deltaHatConj)
    rw [map_mul, deltaHatBaseAction_inl, deltaHatBaseAction_conj]

/-- The unique `δ̂`-equivariant morphism from any dihedral variety `X` to `pointObject`. -/
def toPoint (X : Object) : Morphism X pointObject where
  rot :=
    { hom := X.rot.toC
      overC := Category.comp_id _
      equivariant := fun η => by
        change (X.rot.action η).asIso.hom ≫ X.rot.toC = X.rot.toC ≫ 𝟙 _
        rw [X.rot.overC η, Category.comp_id] }
  commutes := X.real.overConj

/-- Every morphism into `pointObject` equals `toPoint`. -/
theorem toPoint_unique {X : Object} (f : Morphism X pointObject) : f = toPoint X := by
  ext
  simpa only [toPoint, pointObject, Category.comp_id] using f.rot.overC

/-- Any dihedral variety whose structure morphism `X.rot.toC : X.rot.scheme ⟶ Spec ℂ` is an
isomorphism is canonically `δ̂`-equivariantly isomorphic to `pointObject`. -/
def isoPointOfIsIso (X : Object) [IsIso X.rot.toC] : Iso X pointObject where
  rot :=
    { iso := asIso X.rot.toC
      overC := Category.comp_id _
      equivariant := fun η => by
        change (X.rot.action η).asIso.hom ≫ X.rot.toC = X.rot.toC ≫ 𝟙 _
        rw [X.rot.overC η, Category.comp_id] }
  commutes := X.real.overConj

/-- The real points of `pointObject` form a singleton. -/
def pointObject_realPointEquiv : RealForm.Point pointObject.toRealForm ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ :=
    ⟨⟨𝟙 (Spec (.of ℂ)), by
        change 𝟙 _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
        rw [Category.id_comp, Variety.Basic.specMap_algebraMap_self]⟩,
      by
        apply Subtype.ext
        change specConj ≫ 𝟙 (Spec (.of ℂ)) ≫ specConj = 𝟙 (Spec (.of ℂ))
        rw [Category.id_comp, specConj_sq]⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    let m : Spec (.of ℂ) ⟶ Spec (.of ℂ) := p.val.val
    have hp : m ≫ 𝟙 (Spec (.of ℂ)) = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) :=
      p.val.property
    rw [Category.comp_id, Variety.Basic.specMap_algebraMap_self] at hp
    exact hp.symm
  right_inv _ := rfl

/-! ### Reduced products of dihedral varieties with the diagonal `δ̂`-action -/

/-- The reduced fibre product `X ×_{Spec ℂ} Y` of two dihedral varieties, equipped with the
diagonal `δ̂`-action and inherited affine-orbit neighborhoods. -/
def product (X Y : Object) : Object where
  rot := DihedralProducts.productRot X Y
  real := RealForm.productRealStructure X.toRealForm Y.toRealForm
  inversion η := by
    let σ : reducedPullback X.rot.toC Y.rot.toC ⟶ reducedPullback X.rot.toC Y.rot.toC :=
      (RealForm.productRealStructure X.toRealForm Y.toRealForm).sigma.asIso.hom
    have hσ_fst : σ ≫ reducedPullbackFst X.rot.toC Y.rot.toC =
        reducedPullbackFst X.rot.toC Y.rot.toC ≫ X.real.sigma.asIso.hom :=
      RealForm.productRealStructure_fst X.toRealForm Y.toRealForm
    have hσ_snd : σ ≫ reducedPullbackSnd X.rot.toC Y.rot.toC =
        reducedPullbackSnd X.rot.toC Y.rot.toC ≫ Y.real.sigma.asIso.hom :=
      RealForm.productRealStructure_snd X.toRealForm Y.toRealForm
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    apply reducedPullback_hom_ext X.rot.toC Y.rot.toC
    · change (σ ≫ (DihedralProducts.productRotAction X Y η).asIso.hom ≫ σ) ≫
          reducedPullbackFst X.rot.toC Y.rot.toC =
        (DihedralProducts.productRotAction X Y η⁻¹).asIso.hom ≫
          reducedPullbackFst X.rot.toC Y.rot.toC
      rw [Category.assoc, Category.assoc, hσ_fst,
        ← Category.assoc ((DihedralProducts.productRotAction X Y η).asIso.hom),
        DihedralProducts.productRotAction_fst, Category.assoc, ← Category.assoc σ,
        hσ_fst, Category.assoc]
      exact (congrArg (fun m => reducedPullbackFst X.rot.toC Y.rot.toC ≫ m)
        (X.inversion_hom η)).trans (DihedralProducts.productRotAction_fst X Y η⁻¹).symm
    · change (σ ≫ (DihedralProducts.productRotAction X Y η).asIso.hom ≫ σ) ≫
          reducedPullbackSnd X.rot.toC Y.rot.toC =
        (DihedralProducts.productRotAction X Y η⁻¹).asIso.hom ≫
          reducedPullbackSnd X.rot.toC Y.rot.toC
      rw [Category.assoc, Category.assoc, hσ_snd,
        ← Category.assoc ((DihedralProducts.productRotAction X Y η).asIso.hom),
        DihedralProducts.productRotAction_snd, Category.assoc, ← Category.assoc σ,
        hσ_snd, Category.assoc]
      exact (congrArg (fun m => reducedPullbackSnd X.rot.toC Y.rot.toC ≫ m)
        (Y.inversion_hom η)).trans (DihedralProducts.productRotAction_snd X Y η⁻¹).symm
  good z := by
    let z' : reducedPullback X.rot.toC Y.rot.toC := z
    obtain ⟨U, hU, hUx, hUσx⟩ := X.good (reducedPullbackFst X.rot.toC Y.rot.toC z')
    obtain ⟨V, hV, hVy, hVσy⟩ := Y.good (reducedPullbackSnd X.rot.toC Y.rot.toC z')
    refine ⟨reducedPullbackFst X.rot.toC Y.rot.toC ⁻¹ᵁ U ⊓
        reducedPullbackSnd X.rot.toC Y.rot.toC ⁻¹ᵁ V,
      RealStructure.reducedPullback_isAffineOpen_inf X.rot.toC Y.rot.toC hU hV,
      fun η => ?_, fun η => ?_⟩
    · have hfst_z :
          reducedPullbackFst X.rot.toC Y.rot.toC
              (schemePointAction (DihedralProducts.productRotAction X Y) η z') =
            schemePointAction X.rot.action η (reducedPullbackFst X.rot.toC Y.rot.toC z') :=
        congrArg (fun m : reducedPullback X.rot.toC Y.rot.toC ⟶ X.rot.scheme => m z')
          (DihedralProducts.productRotAction_fst X Y η)
      have hsnd_z :
          reducedPullbackSnd X.rot.toC Y.rot.toC
              (schemePointAction (DihedralProducts.productRotAction X Y) η z') =
            schemePointAction Y.rot.action η (reducedPullbackSnd X.rot.toC Y.rot.toC z') :=
        congrArg (fun m : reducedPullback X.rot.toC Y.rot.toC ⟶ Y.rot.scheme => m z')
          (DihedralProducts.productRotAction_snd X Y η)
      exact ⟨by
          change reducedPullbackFst X.rot.toC Y.rot.toC
            (schemePointAction (DihedralProducts.productRotAction X Y) η z') ∈ U
          rw [hfst_z]; exact hUx η,
        by
          change reducedPullbackSnd X.rot.toC Y.rot.toC
            (schemePointAction (DihedralProducts.productRotAction X Y) η z') ∈ V
          rw [hsnd_z]; exact hVy η⟩
    · let σz : reducedPullback X.rot.toC Y.rot.toC :=
        (RealForm.productRealStructure X.toRealForm Y.toRealForm).sigma.asIso.hom z'
      have hfst_σ :
          reducedPullbackFst X.rot.toC Y.rot.toC σz =
            X.real.sigma.asIso.hom (reducedPullbackFst X.rot.toC Y.rot.toC z') :=
        congrArg (fun m : reducedPullback X.rot.toC Y.rot.toC ⟶ X.rot.scheme => m z')
          (RealForm.productRealStructure_fst X.toRealForm Y.toRealForm)
      have hsnd_σ :
          reducedPullbackSnd X.rot.toC Y.rot.toC σz =
            Y.real.sigma.asIso.hom (reducedPullbackSnd X.rot.toC Y.rot.toC z') :=
        congrArg (fun m : reducedPullback X.rot.toC Y.rot.toC ⟶ Y.rot.scheme => m z')
          (RealForm.productRealStructure_snd X.toRealForm Y.toRealForm)
      have hfst_z :
          reducedPullbackFst X.rot.toC Y.rot.toC
              (schemePointAction (DihedralProducts.productRotAction X Y) η σz) =
            schemePointAction X.rot.action η
              (X.real.sigma.asIso.hom (reducedPullbackFst X.rot.toC Y.rot.toC z')) := by
        rw [← hfst_σ]
        exact congrArg (fun m : reducedPullback X.rot.toC Y.rot.toC ⟶ X.rot.scheme => m σz)
          (DihedralProducts.productRotAction_fst X Y η)
      have hsnd_z :
          reducedPullbackSnd X.rot.toC Y.rot.toC
              (schemePointAction (DihedralProducts.productRotAction X Y) η σz) =
            schemePointAction Y.rot.action η
              (Y.real.sigma.asIso.hom (reducedPullbackSnd X.rot.toC Y.rot.toC z')) := by
        rw [← hsnd_σ]
        exact congrArg (fun m : reducedPullback X.rot.toC Y.rot.toC ⟶ Y.rot.scheme => m σz)
          (DihedralProducts.productRotAction_snd X Y η)
      exact ⟨by
          change reducedPullbackFst X.rot.toC Y.rot.toC
            (schemePointAction (DihedralProducts.productRotAction X Y) η σz) ∈ U
          rw [hfst_z]; exact hUσx η,
        by
          change reducedPullbackSnd X.rot.toC Y.rot.toC
            (schemePointAction (DihedralProducts.productRotAction X Y) η σz) ∈ V
          rw [hsnd_z]; exact hVσy η⟩

/-- Forgetting the `μ̂`-action sends `DihedralVariety.product X Y` to
`RealForm.product X.toRealForm Y.toRealForm`. -/
@[simp]
theorem product_toRealForm (X Y : Object) :
    (product X Y).toRealForm = RealForm.product X.toRealForm Y.toRealForm :=
  rfl

/-- The reduced product of two affine dihedral varieties is affine. -/
theorem product_isAffine (X Y : Object) [IsAffine X.rot.scheme] [IsAffine Y.rot.scheme] :
    IsAffine (product X Y).rot.scheme :=
  Variety.Products.reducedPullback_isAffine X.rot.toC Y.rot.toC

/-- The full `δ̂`-action on `product X Y` is the diagonal pullback action
`reducedPullbackSchemeAction` covering `deltaHatBaseAction` on `Spec ℂ`. -/
theorem product_action (X Y : Object) :
    (product X Y).action =
      reducedPullbackSchemeAction X.rot.toC Y.rot.toC X.action Y.action deltaHatBaseAction
        X.action_overBase Y.action_overBase := by
  let σ : reducedPullback X.rot.toC Y.rot.toC ⟶ reducedPullback X.rot.toC Y.rot.toC :=
    (RealForm.productRealStructure X.toRealForm Y.toRealForm).sigma.asIso.hom
  have hσ_fst : σ ≫ reducedPullbackFst X.rot.toC Y.rot.toC =
      reducedPullbackFst X.rot.toC Y.rot.toC ≫ X.real.sigma.asIso.hom :=
    RealForm.productRealStructure_fst X.toRealForm Y.toRealForm
  have hσ_snd : σ ≫ reducedPullbackSnd X.rot.toC Y.rot.toC =
      reducedPullbackSnd X.rot.toC Y.rot.toC ≫ Y.real.sigma.asIso.hom :=
    RealForm.productRealStructure_snd X.toRealForm Y.toRealForm
  apply MonoidHom.ext
  intro g
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply reducedPullback_hom_ext X.rot.toC Y.rot.toC
  · rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
    · rw [Object.action_inl]
      change (DihedralProducts.productRotAction X Y η).asIso.hom ≫
          reducedPullbackFst X.rot.toC Y.rot.toC =
        (reducedPullbackSchemeAction X.rot.toC Y.rot.toC X.action Y.action deltaHatBaseAction
            X.action_overBase Y.action_overBase (deltaHatInl η)).asIso.hom ≫
          reducedPullbackFst X.rot.toC Y.rot.toC
      rw [DihedralProducts.productRotAction_fst, reducedPullbackSchemeAction_fst, Object.action_inl]
    · rw [map_mul, Object.action_inl, Object.action_conj]
      change (σ ≫ (DihedralProducts.productRotAction X Y η).asIso.hom) ≫
          reducedPullbackFst X.rot.toC Y.rot.toC =
        (reducedPullbackSchemeAction X.rot.toC Y.rot.toC X.action Y.action deltaHatBaseAction
            X.action_overBase Y.action_overBase (deltaHatInl η * deltaHatConj)).asIso.hom ≫
          reducedPullbackFst X.rot.toC Y.rot.toC
      rw [Category.assoc, DihedralProducts.productRotAction_fst, ← Category.assoc, hσ_fst,
        Category.assoc, reducedPullbackSchemeAction_fst, map_mul, Object.action_inl,
        Object.action_conj]
      rfl
  · rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
    · rw [Object.action_inl]
      change (DihedralProducts.productRotAction X Y η).asIso.hom ≫
          reducedPullbackSnd X.rot.toC Y.rot.toC =
        (reducedPullbackSchemeAction X.rot.toC Y.rot.toC X.action Y.action deltaHatBaseAction
            X.action_overBase Y.action_overBase (deltaHatInl η)).asIso.hom ≫
          reducedPullbackSnd X.rot.toC Y.rot.toC
      rw [DihedralProducts.productRotAction_snd, reducedPullbackSchemeAction_snd, Object.action_inl]
    · rw [map_mul, Object.action_inl, Object.action_conj]
      change (σ ≫ (DihedralProducts.productRotAction X Y η).asIso.hom) ≫
          reducedPullbackSnd X.rot.toC Y.rot.toC =
        (reducedPullbackSchemeAction X.rot.toC Y.rot.toC X.action Y.action deltaHatBaseAction
            X.action_overBase Y.action_overBase (deltaHatInl η * deltaHatConj)).asIso.hom ≫
          reducedPullbackSnd X.rot.toC Y.rot.toC
      rw [Category.assoc, DihedralProducts.productRotAction_snd, ← Category.assoc, hσ_snd,
        Category.assoc, reducedPullbackSchemeAction_snd, map_mul, Object.action_inl,
        Object.action_conj]
      rfl

/-- The first projection `product X Y ⟶ X`. -/
def productFst (X Y : Object) : Morphism (product X Y) X where
  rot :=
    { hom := reducedPullbackFst X.rot.toC Y.rot.toC
      overC := rfl
      equivariant := DihedralProducts.productRotAction_fst X Y }
  commutes := RealForm.productRealStructure_fst X.toRealForm Y.toRealForm

/-- The second projection `product X Y ⟶ Y`. -/
def productSnd (X Y : Object) : Morphism (product X Y) Y where
  rot :=
    { hom := reducedPullbackSnd X.rot.toC Y.rot.toC
      overC := (reducedPullback_condition X.rot.toC Y.rot.toC).symm
      equivariant := DihedralProducts.productRotAction_snd X Y }
  commutes := RealForm.productRealStructure_snd X.toRealForm Y.toRealForm

@[simp]
theorem productFst_hom (X Y : Object) :
    (productFst X Y).rot.hom = reducedPullbackFst X.rot.toC Y.rot.toC := rfl

@[simp]
theorem productSnd_hom (X Y : Object) :
    (productSnd X Y).rot.hom = reducedPullbackSnd X.rot.toC Y.rot.toC := rfl

/-- Universal pairing morphism `W ⟶ product X Y` of dihedral varieties. -/
def productLift {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    Morphism W (product X Y) := by
  have : AlgebraicGeometry.IsReduced W.rot.scheme := W.rot.reduced
  have hcond : f.rot.hom ≫ X.rot.toC = g.rot.hom ≫ Y.rot.toC := by
    rw [f.rot.overC, g.rot.overC]
  let L : W.rot.scheme ⟶ reducedPullback X.rot.toC Y.rot.toC :=
    reducedPullbackLift X.rot.toC Y.rot.toC f.rot.hom g.rot.hom hcond
  have hL_fst : L ≫ reducedPullbackFst X.rot.toC Y.rot.toC = f.rot.hom :=
    reducedPullbackLift_fst _ _ _ _ _
  have hL_snd : L ≫ reducedPullbackSnd X.rot.toC Y.rot.toC = g.rot.hom :=
    reducedPullbackLift_snd _ _ _ _ _
  refine
    { rot :=
        { hom := L
          overC := by
            change L ≫ (reducedPullbackFst X.rot.toC Y.rot.toC ≫ X.rot.toC) = W.rot.toC
            rw [← Category.assoc, hL_fst, f.rot.overC]
          equivariant := fun η => by
            change (W.rot.action η).asIso.hom ≫ L =
              L ≫ (DihedralProducts.productRotAction X Y η).asIso.hom
            apply reducedPullback_hom_ext X.rot.toC Y.rot.toC
            · rw [Category.assoc, hL_fst, f.rot.equivariant η, Category.assoc,
                DihedralProducts.productRotAction_fst, ← Category.assoc, hL_fst]
            · rw [Category.assoc, hL_snd, g.rot.equivariant η, Category.assoc,
                DihedralProducts.productRotAction_snd, ← Category.assoc, hL_snd] }
      commutes := by
        let σ : reducedPullback X.rot.toC Y.rot.toC ⟶ reducedPullback X.rot.toC Y.rot.toC :=
          (RealForm.productRealStructure X.toRealForm Y.toRealForm).sigma.asIso.hom
        have hσ_fst : σ ≫ reducedPullbackFst X.rot.toC Y.rot.toC =
            reducedPullbackFst X.rot.toC Y.rot.toC ≫ X.sigma.asIso.hom :=
          RealForm.productRealStructure_fst X.toRealForm Y.toRealForm
        have hσ_snd : σ ≫ reducedPullbackSnd X.rot.toC Y.rot.toC =
            reducedPullbackSnd X.rot.toC Y.rot.toC ≫ Y.sigma.asIso.hom :=
          RealForm.productRealStructure_snd X.toRealForm Y.toRealForm
        have hf : W.sigma.asIso.hom ≫ f.rot.hom = f.rot.hom ≫ X.sigma.asIso.hom := f.commutes
        have hg : W.sigma.asIso.hom ≫ g.rot.hom = g.rot.hom ≫ Y.sigma.asIso.hom := g.commutes
        change W.sigma.asIso.hom ≫ L = L ≫ σ
        apply reducedPullback_hom_ext X.rot.toC Y.rot.toC
        · rw [Category.assoc, hL_fst, hf, Category.assoc, hσ_fst, ← Category.assoc, hL_fst]
        · rw [Category.assoc, hL_snd, hg, Category.assoc, hσ_snd, ← Category.assoc, hL_snd] }

@[simp]
theorem productLift_fst {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    (productFst X Y).comp (productLift f g) = f := by
  have : AlgebraicGeometry.IsReduced W.rot.scheme := W.rot.reduced
  ext
  exact reducedPullbackLift_fst X.rot.toC Y.rot.toC f.rot.hom g.rot.hom
    (by rw [f.rot.overC, g.rot.overC])

@[simp]
theorem productLift_snd {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    (productSnd X Y).comp (productLift f g) = g := by
  have : AlgebraicGeometry.IsReduced W.rot.scheme := W.rot.reduced
  ext
  exact reducedPullbackLift_snd X.rot.toC Y.rot.toC f.rot.hom g.rot.hom
    (by rw [f.rot.overC, g.rot.overC])

@[reassoc (attr := simp)]
theorem productLift_hom_fst {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    (productLift f g).rot.hom ≫ (productFst X Y).rot.hom = f.rot.hom :=
  congrArg (fun m => m.rot.hom) (productLift_fst f g)

@[reassoc (attr := simp)]
theorem productLift_hom_snd {W X Y : Object} (f : Morphism W X) (g : Morphism W Y) :
    (productLift f g).rot.hom ≫ (productSnd X Y).rot.hom = g.rot.hom :=
  congrArg (fun m => m.rot.hom) (productLift_snd f g)

/-- Two morphisms into `product X Y` agree as soon as their compositions with both projections
agree. -/
theorem product_hom_ext {W X Y : Object} {a b : Morphism W (product X Y)}
    (hL : (productFst X Y).comp a = (productFst X Y).comp b)
    (hR : (productSnd X Y).comp a = (productSnd X Y).comp b) : a = b := by
  ext
  exact reducedPullback_hom_ext X.rot.toC Y.rot.toC a.rot.hom b.rot.hom
    (congrArg (fun m => m.rot.hom) hL) (congrArg (fun m => m.rot.hom) hR)

/-- Uniqueness in the universal property of `product X Y`. -/
theorem productLift_unique {W X Y : Object} (f : Morphism W X) (g : Morphism W Y)
    (m : Morphism W (product X Y))
    (hL : (productFst X Y).comp m = f) (hR : (productSnd X Y).comp m = g) :
    m = productLift f g :=
  product_hom_ext (hL.trans (productLift_fst f g).symm) (hR.trans (productLift_snd f g).symm)

/-- Functorial action of `product` on morphisms of dihedral varieties. -/
def productMap {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    Morphism (product X Y) (product X' Y') where
  rot :=
    { hom :=
        reducedPullbackMap X.rot.toC Y.rot.toC X'.rot.toC Y'.rot.toC
          f.rot.hom g.rot.hom f.rot.overC.symm g.rot.overC.symm
      overC := by
        change reducedPullbackMap X.rot.toC Y.rot.toC X'.rot.toC Y'.rot.toC
            f.rot.hom g.rot.hom f.rot.overC.symm g.rot.overC.symm ≫
          (reducedPullbackFst X'.rot.toC Y'.rot.toC ≫ X'.rot.toC) =
          reducedPullbackFst X.rot.toC Y.rot.toC ≫ X.rot.toC
        rw [← Category.assoc, reducedPullbackMap_fst, Category.assoc, f.rot.overC]
      equivariant := fun η => by
        change (DihedralProducts.productRotAction X Y η).asIso.hom ≫
            reducedPullbackMap X.rot.toC Y.rot.toC X'.rot.toC Y'.rot.toC
              f.rot.hom g.rot.hom f.rot.overC.symm g.rot.overC.symm =
          reducedPullbackMap X.rot.toC Y.rot.toC X'.rot.toC Y'.rot.toC
              f.rot.hom g.rot.hom f.rot.overC.symm g.rot.overC.symm ≫
            (DihedralProducts.productRotAction X' Y' η).asIso.hom
        apply reducedPullback_hom_ext X'.rot.toC Y'.rot.toC
        · rw [Category.assoc, reducedPullbackMap_fst, ← Category.assoc,
            DihedralProducts.productRotAction_fst, Category.assoc, f.rot.equivariant η,
            Category.assoc, DihedralProducts.productRotAction_fst, ← Category.assoc,
            ← Category.assoc, reducedPullbackMap_fst]
        · rw [Category.assoc, reducedPullbackMap_snd, ← Category.assoc,
            DihedralProducts.productRotAction_snd, Category.assoc, g.rot.equivariant η,
            Category.assoc, DihedralProducts.productRotAction_snd, ← Category.assoc,
            ← Category.assoc, reducedPullbackMap_snd] }
  commutes := (RealForm.productMap f.toRealForm g.toRealForm).commutes

@[simp]
theorem productMap_fst {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (productFst X' Y').comp (productMap f g) = f.comp (productFst X Y) := by
  ext
  exact reducedPullbackMap_fst X.rot.toC Y.rot.toC X'.rot.toC Y'.rot.toC
    f.rot.hom g.rot.hom f.rot.overC.symm g.rot.overC.symm

@[simp]
theorem productMap_snd {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (productSnd X' Y').comp (productMap f g) = g.comp (productSnd X Y) := by
  ext
  exact reducedPullbackMap_snd X.rot.toC Y.rot.toC X'.rot.toC Y'.rot.toC
    f.rot.hom g.rot.hom f.rot.overC.symm g.rot.overC.symm

@[reassoc (attr := simp)]
theorem productMap_hom_fst {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (productMap f g).rot.hom ≫ (productFst X' Y').rot.hom = (productFst X Y).rot.hom ≫ f.rot.hom :=
  congrArg (fun m => m.rot.hom) (productMap_fst f g)

@[reassoc (attr := simp)]
theorem productMap_hom_snd {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (productMap f g).rot.hom ≫ (productSnd X' Y').rot.hom = (productSnd X Y).rot.hom ≫ g.rot.hom :=
  congrArg (fun m => m.rot.hom) (productMap_snd f g)

@[simp]
theorem productMap_id (X Y : Object) :
    productMap (Morphism.id X) (Morphism.id Y) = Morphism.id (product X Y) := by
  apply product_hom_ext <;> simp

@[simp]
theorem productMap_comp {X X' X'' Y Y' Y'' : Object}
    (f' : Morphism X' X'') (f : Morphism X X')
    (g' : Morphism Y' Y'') (g : Morphism Y Y') :
    productMap (f'.comp f) (g'.comp g) = (productMap f' g').comp (productMap f g) := by
  apply product_hom_ext
  · ext
    simp only [Morphism.comp_hom, Category.assoc, productMap_hom_fst, productMap_hom_fst_assoc]
  · ext
    simp only [Morphism.comp_hom, Category.assoc, productMap_hom_snd, productMap_hom_snd_assoc]

/-- The reduced product of two equivariant immersions is an immersion. -/
theorem productMap_immersion {X X' Y Y' : Object}
    (f : Morphism X X') (g : Morphism Y Y')
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    IsImmersion (productMap f g).rot.hom :=
  reducedPullbackMap_immersion X.rot.toC Y.rot.toC X'.rot.toC Y'.rot.toC
    f.rot.hom g.rot.hom f.rot.overC.symm g.rot.overC.symm

/-- The scheme-point range of `productMap f g` is the intersection of the preimages of the ranges
of `f` and `g`. -/
theorem productMap_range {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    Set.range (productMap f g).rot.hom =
      (productFst X' Y').rot.hom ⁻¹' Set.range f.rot.hom ∩
        (productSnd X' Y').rot.hom ⁻¹' Set.range g.rot.hom :=
  reducedPullbackMap_range X.rot.toC Y.rot.toC X'.rot.toC Y'.rot.toC
    f.rot.hom g.rot.hom f.rot.overC.symm g.rot.overC.symm

/-- Functorial action of `product` on isomorphisms of dihedral varieties. -/
def productIso {X X' Y Y' : Object} (eX : Iso X X') (eY : Iso Y Y') :
    Iso (product X Y) (product X' Y') where
  rot :=
    { iso :=
        { hom := (productMap eX.toMorphism eY.toMorphism).rot.hom
          inv := (productMap eX.invMorphism eY.invMorphism).rot.hom
          hom_inv_id := by
            have h : (productMap eX.invMorphism eY.invMorphism).comp
                (productMap eX.toMorphism eY.toMorphism) = Morphism.id (product X Y) := by
              rw [← productMap_comp, eX.invMorphism_comp_toMorphism, eY.invMorphism_comp_toMorphism,
                productMap_id]
            exact congrArg (fun m => m.rot.hom) h
          inv_hom_id := by
            have h : (productMap eX.toMorphism eY.toMorphism).comp
                (productMap eX.invMorphism eY.invMorphism) = Morphism.id (product X' Y') := by
              rw [← productMap_comp, eX.toMorphism_comp_invMorphism, eY.toMorphism_comp_invMorphism,
                productMap_id]
            exact congrArg (fun m => m.rot.hom) h }
      overC := (productMap eX.toMorphism eY.toMorphism).rot.overC
      equivariant := (productMap eX.toMorphism eY.toMorphism).rot.equivariant }
  commutes := (productMap eX.toMorphism eY.toMorphism).commutes

/-! ### Symmetry, associativity, unit, and empty-product isomorphisms -/

/-- Symmetry isomorphism `X × Y ≅ Y × X` of dihedral varieties. -/
def productSymm (X Y : Object) : Iso (product X Y) (product Y X) where
  rot :=
    { iso :=
        { hom := (productLift (productSnd X Y) (productFst X Y)).rot.hom
          inv := (productLift (productSnd Y X) (productFst Y X)).rot.hom
          hom_inv_id := by
            have h : (productLift (productSnd Y X) (productFst Y X)).comp
                (productLift (productSnd X Y) (productFst X Y)) = Morphism.id (product X Y) := by
              apply product_hom_ext
              · rw [← Morphism.comp_assoc, productLift_fst, productLift_snd, Morphism.comp_id]
              · rw [← Morphism.comp_assoc, productLift_snd, productLift_fst, Morphism.comp_id]
            exact congrArg (fun m => m.rot.hom) h
          inv_hom_id := by
            have h : (productLift (productSnd X Y) (productFst X Y)).comp
                (productLift (productSnd Y X) (productFst Y X)) = Morphism.id (product Y X) := by
              apply product_hom_ext
              · rw [← Morphism.comp_assoc, productLift_fst, productLift_snd, Morphism.comp_id]
              · rw [← Morphism.comp_assoc, productLift_snd, productLift_fst, Morphism.comp_id]
            exact congrArg (fun m => m.rot.hom) h }
      overC := (productLift (productSnd X Y) (productFst X Y)).rot.overC
      equivariant := (productLift (productSnd X Y) (productFst X Y)).rot.equivariant }
  commutes := (productLift (productSnd X Y) (productFst X Y)).commutes

@[simp]
theorem productSymm_fst (X Y : Object) :
    (productFst Y X).comp (productSymm X Y).toMorphism = productSnd X Y :=
  productLift_fst (productSnd X Y) (productFst X Y)

@[simp]
theorem productSymm_snd (X Y : Object) :
    (productSnd Y X).comp (productSymm X Y).toMorphism = productFst X Y :=
  productLift_snd (productSnd X Y) (productFst X Y)

/-- Associativity isomorphism `(X × Y) × Z ≅ X × (Y × Z)` of dihedral varieties. -/
def productAssoc (X Y Z : Object) :
    Iso (product (product X Y) Z) (product X (product Y Z)) :=
  let fwd : Morphism (product (product X Y) Z) (product X (product Y Z)) :=
    productLift
      ((productFst X Y).comp (productFst (product X Y) Z))
      (productLift ((productSnd X Y).comp (productFst (product X Y) Z))
        (productSnd (product X Y) Z))
  let bwd : Morphism (product X (product Y Z)) (product (product X Y) Z) :=
    productLift
      (productLift (productFst X (product Y Z))
        ((productFst Y Z).comp (productSnd X (product Y Z))))
      ((productSnd Y Z).comp (productSnd X (product Y Z)))
  { rot :=
      { iso :=
          { hom := fwd.rot.hom
            inv := bwd.rot.hom
            hom_inv_id := by
              have h : bwd.comp fwd = Morphism.id (product (product X Y) Z) := by
                apply product_hom_ext
                · apply product_hom_ext
                  · dsimp only [fwd, bwd]
                    rw [← Morphism.comp_assoc (productFst (product X Y) Z), productLift_fst,
                      ← Morphism.comp_assoc (productFst X Y), productLift_fst,
                      ← Morphism.comp_assoc, productLift_fst, Morphism.comp_id]
                  · dsimp only [fwd, bwd]
                    rw [← Morphism.comp_assoc (productFst (product X Y) Z), productLift_fst,
                      ← Morphism.comp_assoc (productSnd X Y), productLift_snd,
                      Morphism.comp_assoc, productLift_snd, ← Morphism.comp_assoc, productLift_fst,
                      Morphism.comp_id]
                · dsimp only [fwd, bwd]
                  rw [← Morphism.comp_assoc (productSnd (product X Y) Z), productLift_snd,
                    Morphism.comp_assoc, productLift_snd, productLift_snd, Morphism.comp_id]
              exact congrArg (fun m => m.rot.hom) h
            inv_hom_id := by
              have h : fwd.comp bwd = Morphism.id (product X (product Y Z)) := by
                apply product_hom_ext
                · dsimp only [fwd, bwd]
                  rw [← Morphism.comp_assoc (productFst X (product Y Z)), productLift_fst,
                    Morphism.comp_assoc, productLift_fst, productLift_fst, Morphism.comp_id]
                · apply product_hom_ext
                  · dsimp only [fwd, bwd]
                    rw [← Morphism.comp_assoc (productSnd X (product Y Z)), productLift_snd,
                      ← Morphism.comp_assoc (productFst Y Z), productLift_fst,
                      Morphism.comp_assoc, productLift_fst, productLift_snd, Morphism.comp_id]
                  · dsimp only [fwd, bwd]
                    rw [← Morphism.comp_assoc (productSnd X (product Y Z)), productLift_snd,
                      ← Morphism.comp_assoc (productSnd Y Z), productLift_snd,
                      productLift_snd, Morphism.comp_id]
              exact congrArg (fun m => m.rot.hom) h }
        overC := fwd.rot.overC
        equivariant := fwd.rot.equivariant }
    commutes := fwd.commutes }

/-- Left unit isomorphism `pointObject × X ≅ X` of dihedral varieties. -/
def productPointLeft (X : Object) : Iso (product pointObject X) X :=
  let fwd : Morphism (product pointObject X) X := productSnd pointObject X
  let bwd : Morphism X (product pointObject X) := productLift (toPoint X) (Morphism.id X)
  { rot :=
      { iso :=
          { hom := fwd.rot.hom
            inv := bwd.rot.hom
            hom_inv_id := by
              have h : bwd.comp fwd = Morphism.id (product pointObject X) := by
                apply product_hom_ext
                · exact (toPoint_unique _).trans (toPoint_unique _).symm
                · dsimp only [fwd, bwd]
                  rw [← Morphism.comp_assoc, productLift_snd, Morphism.id_comp, Morphism.comp_id]
              exact congrArg (fun m => m.rot.hom) h
            inv_hom_id := by
              have h : fwd.comp bwd = Morphism.id X := by
                dsimp only [fwd, bwd]
                exact productLift_snd (toPoint X) (Morphism.id X)
              exact congrArg (fun m => m.rot.hom) h }
        overC := fwd.rot.overC
        equivariant := fwd.rot.equivariant }
    commutes := fwd.commutes }

/-- Right unit isomorphism `X × pointObject ≅ X` of dihedral varieties. -/
def productPointRight (X : Object) : Iso (product X pointObject) X :=
  (productSymm X pointObject).trans (productPointLeft X)

/-- Left empty-product isomorphism `emptyObject × X ≅ emptyObject`. -/
def productEmptyLeft (X : Object) : Iso (product emptyObject X) emptyObject :=
  isoEmptyOfIsEmpty (product emptyObject X)
    ⟨fun z => emptyObject_isEmpty.false ((productFst emptyObject X).rot.hom z)⟩

/-- Right empty-product isomorphism `X × emptyObject ≅ emptyObject`. -/
def productEmptyRight (X : Object) : Iso (product X emptyObject) emptyObject :=
  (productSymm X emptyObject).trans (productEmptyLeft X)

/-! ### Arbitrary equivariant product presentations -/

/-- A presentation of a dihedral variety `P` as the reduced fibre product of two dihedral varieties
`X` and `Y` over `Spec ℂ`, compatible with both the `μ̂`-actions and the real structures. -/
structure ProductPresentation (P X Y : Object) where
  /-- The underlying `μ̂`-equivariant product presentation. -/
  rot : EquivariantVariety.ProductPresentation P.rot X.rot Y.rot
  /-- First projection commutes with the real structures. -/
  fst_real :
    P.real.sigma.asIso.hom ≫ rot.fst.hom =
      rot.fst.hom ≫ X.real.sigma.asIso.hom
  /-- Second projection commutes with the real structures. -/
  snd_real :
    P.real.sigma.asIso.hom ≫ rot.snd.hom =
      rot.snd.hom ≫ Y.real.sigma.asIso.hom

namespace ProductPresentation

/-- The first projection morphism `P ⟶ X` of a dihedral product presentation. -/
def fst {P X Y : Object} (c : ProductPresentation P X Y) : Morphism P X where
  rot := c.rot.fst
  commutes := c.fst_real

/-- The second projection morphism `P ⟶ Y` of a dihedral product presentation. -/
def snd {P X Y : Object} (c : ProductPresentation P X Y) : Morphism P Y where
  rot := c.rot.snd
  commutes := c.snd_real

theorem hom_ext {P X Y : Object} (c : ProductPresentation P X Y) {W : Scheme.{0}}
    (a b : W ⟶ P.rot.scheme)
    (hL : a ≫ c.fst.rot.hom = b ≫ c.fst.rot.hom)
    (hR : a ≫ c.snd.rot.hom = b ≫ c.snd.rot.hom) : a = b :=
  c.rot.hom_ext a b hL hR

/-- Forget the `μ̂`-action on a dihedral product presentation, obtaining a
`RealForm.ProductPresentation`. -/
def toRealForm {P X Y : Object} (c : ProductPresentation P X Y) :
    RealForm.ProductPresentation P.toRealForm X.toRealForm Y.toRealForm where
  iso := c.rot.iso
  overC := c.rot.overC
  fst_commutes := c.fst_real
  snd_commutes := c.snd_real

/-- Every dihedral product presentation `P` of `X` and `Y` is canonically `δ̂`-equivariantly
isomorphic to `product X Y`. -/
def toProductIso {P X Y : Object} (c : ProductPresentation P X Y) : Iso P (product X Y) where
  rot :=
    { iso := c.rot.iso
      overC := c.rot.overC
      equivariant := fun η => by
        change (P.rot.action η).asIso.hom ≫ c.rot.iso.hom =
          c.rot.iso.hom ≫ (DihedralProducts.productRotAction X Y η).asIso.hom
        apply reducedPullback_hom_ext X.rot.toC Y.rot.toC
        · rw [Category.assoc, c.rot.fst_equivariant η, Category.assoc, Category.assoc,
            DihedralProducts.productRotAction_fst]
        · rw [Category.assoc, c.rot.snd_equivariant η, Category.assoc, Category.assoc,
            DihedralProducts.productRotAction_snd] }
  commutes := (c.toRealForm.toProductIso).commutes

/-- Functorial morphism between arbitrary dihedral product presentations. -/
def map {P X Y Q X' Y' : Object}
    (c : ProductPresentation P X Y) (d : ProductPresentation Q X' Y')
    (f : Morphism X' X) (g : Morphism Y' Y) : Morphism Q P where
  rot := c.rot.map d.rot f.rot g.rot
  commutes := by
    apply c.hom_ext
    · change (Q.real.sigma.asIso.hom ≫ c.rot.mapHom d.rot f.rot g.rot) ≫ c.rot.fst.hom =
        (c.rot.mapHom d.rot f.rot g.rot ≫ P.real.sigma.asIso.hom) ≫ c.rot.fst.hom
      rw [Category.assoc, c.rot.mapHom_fst, ← Category.assoc, d.fst_real, Category.assoc,
        f.commutes, Category.assoc, c.fst_real, ← Category.assoc, ← Category.assoc,
        c.rot.mapHom_fst]
    · change (Q.real.sigma.asIso.hom ≫ c.rot.mapHom d.rot f.rot g.rot) ≫ c.rot.snd.hom =
        (c.rot.mapHom d.rot f.rot g.rot ≫ P.real.sigma.asIso.hom) ≫ c.rot.snd.hom
      rw [Category.assoc, c.rot.mapHom_snd, ← Category.assoc, d.snd_real, Category.assoc,
        g.commutes, Category.assoc, c.snd_real, ← Category.assoc, ← Category.assoc,
        c.rot.mapHom_snd]

theorem map_immersion {P X Y Q X' Y' : Object}
    (c : ProductPresentation P X Y) (d : ProductPresentation Q X' Y')
    (f : Morphism X' X) (g : Morphism Y' Y)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    IsImmersion (c.map d f g).rot.hom :=
  c.rot.map_immersion d.rot f.rot g.rot

theorem map_range {P X Y Q X' Y' : Object}
    (c : ProductPresentation P X Y) (d : ProductPresentation Q X' Y')
    (f : Morphism X' X) (g : Morphism Y' Y) :
    Set.range (c.map d f g).rot.hom =
      c.fst.rot.hom ⁻¹' Set.range f.rot.hom ∩ c.snd.rot.hom ⁻¹' Set.range g.rot.hom :=
  c.rot.map_range d.rot f.rot g.rot

end ProductPresentation

/-- The canonical dihedral product presentation of `product X Y`. -/
def productPresentation (X Y : Object) : ProductPresentation (product X Y) X Y where
  rot :=
    { iso := CategoryTheory.Iso.refl _
      overC := Category.id_comp _
      fst_equivariant := fun η => by
        change (DihedralProducts.productRotAction X Y η).asIso.hom ≫
            (𝟙 _ ≫ reducedPullbackFst X.rot.toC Y.rot.toC) =
          (𝟙 _ ≫ reducedPullbackFst X.rot.toC Y.rot.toC) ≫ (X.rot.action η).asIso.hom
        rw [Category.id_comp]
        exact DihedralProducts.productRotAction_fst X Y η
      snd_equivariant := fun η => by
        change (DihedralProducts.productRotAction X Y η).asIso.hom ≫
            (𝟙 _ ≫ reducedPullbackSnd X.rot.toC Y.rot.toC) =
          (𝟙 _ ≫ reducedPullbackSnd X.rot.toC Y.rot.toC) ≫ (Y.rot.action η).asIso.hom
        rw [Category.id_comp]
        exact DihedralProducts.productRotAction_snd X Y η }
  fst_real := by
    change (RealForm.productRealStructure X.toRealForm Y.toRealForm).sigma.asIso.hom ≫
        (𝟙 _ ≫ reducedPullbackFst X.rot.toC Y.rot.toC) =
      (𝟙 _ ≫ reducedPullbackFst X.rot.toC Y.rot.toC) ≫ X.real.sigma.asIso.hom
    rw [Category.id_comp]
    exact RealForm.productRealStructure_fst X.toRealForm Y.toRealForm
  snd_real := by
    change (RealForm.productRealStructure X.toRealForm Y.toRealForm).sigma.asIso.hom ≫
        (𝟙 _ ≫ reducedPullbackSnd X.rot.toC Y.rot.toC) =
      (𝟙 _ ≫ reducedPullbackSnd X.rot.toC Y.rot.toC) ≫ Y.real.sigma.asIso.hom
    rw [Category.id_comp]
    exact RealForm.productRealStructure_snd X.toRealForm Y.toRealForm

/-- Real points commute with reduced products of dihedral varieties:
`(X × Y)(ℝ) ≃ X(ℝ) × Y(ℝ)`. -/
def pointProductEquiv (X Y : Object) :
    RealForm.Point (product X Y).toRealForm ≃
      RealForm.Point X.toRealForm × RealForm.Point Y.toRealForm :=
  RealForm.pointProductEquiv X.toRealForm Y.toRealForm

end DihedralVariety

end MotivicMilnor.Section3
