import MilnorSection3.Variety.RealAlgebraicSets
import MilnorSection3.Variety.RealDescentScissors

/-!
# Section 3 · Real-point comparison `K Var_ℝ →+* RealConstructible.K ℝ` and `[Fichou, Corollary 1.11]`

Formalization of the comparison between the quotient Grothendieck ring `KRVar = K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩`
(constructed in `RealPointQuotient.lean`) and the independent Bochnak–Coste–Roy ([BCR]) presentation
`RealConstructible.K ℝ` (constructed in `RealAlgebraicSets.lean`), corresponding to the second
paragraph of Section 3.2 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

## What is proved unconditionally vs. taken as a named literature hypothesis

`KRVar` is defined as the quotient of `KVarR` by the ideal of the varieties without real points,
and the nontrivial kernel inclusion of [Fichou, Corollary 1.11] is isolated as a named hypothesis:

### Proved unconditionally (field-polymorphically over any field `k`, specialized to `k = ℝ`):

* **Affine coordinate algebras and real loci** (`Variety.RealPointComparison`): for any affine
  variety `X` over `k`, its coordinate algebra `Γ(X.scheme, ⊤)` is finitely generated over `k` and
  admits a finite polynomial presentation `P : FiniteAffinePresentation k Γ(X.scheme, ⊤)` whose
  zero locus `P.object : RealConstructible.Object k` is independent of the choice of presentation
  up to biregular isomorphism (`affineRealLocus_biregularIso_independent`) and invariant under
  variety isomorphisms (`affineRealLocus_biregularIso_of_iso`).
* **Compatibility with products and affine closed-open scissors**: reduced products of affine
  varieties map to Cartesian products up to biregular isomorphism
  (`affineRealLocus_biregularIso_product`), closed immersions induce biregular isomorphisms onto
  Zariski-closed constructible loci (`affineRealLocus_biregularIso_of_closedImmersion`), and open
  immersions of affine varieties induce biregular isomorphisms onto Zariski-open constructible loci
  (`affineRealLocus_biregularIso_of_openImmersion`, via basic-open localization isomorphisms).
* **The homomorphism `pointsBCRGen k` and `pointsBCR`** (`RealVariety.pointsBCRGen`,
  `pointsBCR : KVarR →+* RealConstructible.K ℝ`): constructed via `Variety.affineRingEquiv`, with
  explicit evaluation on every affine variety (`pointsBCR_cls_affine`), affine space
  (`pointsBCR_cls_affineSpace`), and locally closed basic cell subvariety
  (`pointsBCR_cls_basicCellVariety`).
* **Vanishing on varieties without real points and factorization through `KRVar`**:
  `pointsBCR_cls_eq_zero_of_isEmpty_point`, `emptyPointIdeal_le_ker_pointsBCR`, and
  `pointsBCRQuot : KRVar →+* RealConstructible.K ℝ` with `pointsBCRQuot (XiR z) = pointsBCR z`.
* **Surjectivity (`real_points_surjective_hom`, `pointsBCRQuot_surjective`)**: every algebraically
  constructible subset of `k^n` is a finite disjoint union of locally closed basic cells
  `V(A) ∩ D(g)`, each realized as the `k`-point locus of an affine locally closed subvariety
  `basicCellVariety A g` of `𝔸^n_k`.

### Taken as a named literature hypothesis (`GFMACorollary111`):

* `GFMACorollary111 : Prop` records the reverse kernel inclusion
  `RingHom.ker pointsBCR ≤ RealVariety.emptyPointIdeal ℝ`, citing G. Fichou,
  *On Grothendieck rings and algebraically constructible functions*, Math. Ann. 369 (2017),
  761–795, Corollary 1.11 (`[Fichou, Corollary 1.11]`).
* From `h : GFMACorollary111` we deduce the paper's kernel theorem
  (`real_points_kernel : RingHom.ker pointsBCR = RealVariety.emptyPointIdeal ℝ`) and the ring
  isomorphism `bcrEquiv h : KRVar ≃+* RealConstructible.K ℝ` satisfying
  `bcrEquiv h (XiR (Variety.cls X)) = pointsBCR (Variety.cls X)`.

## Namespace conventions

* Auxiliary affine-coordinate, polynomial-presentation, and locally-closed-cell lemmas live in
  `MotivicMilnor.Section3.Variety.RealPointComparison`.
* Field-polymorphic comparison maps live in `MotivicMilnor.Section3.RealVariety`.
* Paper-level statements (`pointsBCR`, `pointsBCRQuot`, `real_points_surjective_hom`,
  `GFMACorollary111`, `real_points_kernel`, `bcrEquiv`, `bcrEquiv_XiR`, `bcrEquiv_XiR_cls`) live
  in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open TensorProduct DiamondIntegral.Section5

namespace MotivicMilnor.Section3

namespace Variety.RealPointComparison

/-! ### Field-polymorphic affine coordinate algebras, points, and morphisms -/

section AffineCoords

variable {k : Type} [Field k]

/-- The `k`-algebra structure on global sections `Γ(X.scheme, ⊤)` of a variety `X` over `k`,
induced by `X.toBase : X.scheme ⟶ Spec k`. -/
@[instance_reducible]
def coordinateAlgebra (X : Variety.Object k) : Algebra k Γ(X.scheme, ⊤) :=
  (Variety.AffineRealDescent.baseToGlobalSections X.toBase).toAlgebra

attribute [local instance] coordinateAlgebra

theorem coordinateSpec_toBase (X : Variety.Object k) [IsAffine X.scheme] :
    Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.scheme, ⊤))) = X.scheme.isoSpec.inv ≫ X.toBase :=
  Variety.AffineRealDescent.specMap_baseToGlobalSections X.toBase

theorem coordinateIso_overBase (X : Variety.Object k) [IsAffine X.scheme] :
    X.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.scheme, ⊤))) =
      X.toBase := by
  rw [coordinateSpec_toBase, ← Category.assoc, X.scheme.isoSpec.hom_inv_id, Category.id_comp]

theorem coordinateAlgebra_finiteType (X : Variety.Object k) [IsAffine X.scheme] :
    Algebra.FiniteType k Γ(X.scheme, ⊤) := by
  have : LocallyOfFiniteType X.toBase := X.locally_finite_type
  exact Variety.AffineRealDescent.finiteType_globalSections_of_locallyOfFiniteType X.toBase

theorem coordinateAlgebra_reduced (X : Variety.Object k) :
    IsReduced Γ(X.scheme, ⊤) :=
  X.reduced.component_reduced ⊤

/-- The contravariant `k`-algebra homomorphism `Γ(Y, ⊤) →ₐ[k] Γ(X, ⊤)` induced by a morphism
`f : X ⟶ Y` of varieties over `k`. -/
def affineAlgebraMap {X Y : Variety.Object k} (f : Variety.Morphism X Y) :
    Γ(Y.scheme, ⊤) →ₐ[k] Γ(X.scheme, ⊤) where
  toRingHom := f.hom.appTop.hom
  commutes' c :=
    Variety.AffineRealDescent.appTop_comp_baseToGlobalSections f.hom X.toBase Y.toBase f.overBase c

@[simp]
theorem affineAlgebraMap_toRingHom {X Y : Variety.Object k} (f : Variety.Morphism X Y) :
    (affineAlgebraMap f).toRingHom = f.hom.appTop.hom := rfl

@[simp]
theorem affineAlgebraMap_apply {X Y : Variety.Object k} (f : Variety.Morphism X Y)
    (a : Γ(Y.scheme, ⊤)) :
    affineAlgebraMap f a = f.hom.appTop a := rfl

theorem affineAlgebraMap_id (X : Variety.Object k) :
    affineAlgebraMap (Variety.Morphism.id X) = AlgHom.id k Γ(X.scheme, ⊤) := by
  ext a
  change (Scheme.Hom.appTop (𝟙 X.scheme)) a = a
  rw [Scheme.Hom.id_appTop]
  rfl

theorem affineAlgebraMap_comp {X Y Z : Variety.Object k}
    (g : Variety.Morphism Y Z) (f : Variety.Morphism X Y) :
    affineAlgebraMap (g.comp f) = (affineAlgebraMap f).comp (affineAlgebraMap g) := by
  ext a
  change (f.hom ≫ g.hom).appTop a = f.hom.appTop (g.hom.appTop a)
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- An isomorphism of varieties over `k` induces a `k`-algebra isomorphism on global sections. -/
def affineAlgebraEquiv {X Y : Variety.Object k} (e : Variety.Iso X Y) :
    Γ(Y.scheme, ⊤) ≃ₐ[k] Γ(X.scheme, ⊤) :=
  AlgEquiv.ofAlgHom (affineAlgebraMap e.toMorphism) (affineAlgebraMap e.invMorphism)
    (by rw [← affineAlgebraMap_comp, e.invMorphism_comp_toMorphism, affineAlgebraMap_id])
    (by rw [← affineAlgebraMap_comp, e.toMorphism_comp_invMorphism, affineAlgebraMap_id])

/-- For any morphism `f : X ⟶ Y` between affine varieties, `Spec.map (affineAlgebraMap f)` agrees
with `f` up to `isoSpec`. -/
theorem specMap_affineAlgebraMap {X Y : Variety.Object k} [IsAffine X.scheme] [IsAffine Y.scheme]
    (f : Variety.Morphism X Y) :
    Spec.map (CommRingCat.ofHom (affineAlgebraMap f).toRingHom) =
      X.scheme.isoSpec.inv ≫ f.hom ≫ Y.scheme.isoSpec.hom := by
  change Spec.map f.hom.appTop = X.scheme.isoSpec.inv ≫ f.hom ≫ Y.scheme.isoSpec.hom
  rw [Iso.eq_inv_comp, Scheme.isoSpec_hom_naturality f.hom]

/-- A closed immersion of affine varieties induces a surjective homomorphism on global sections. -/
theorem affineAlgebraMap_surjective_of_closedImmersion {X Y : Variety.Object k}
    [IsAffine X.scheme] [IsAffine Y.scheme]
    (i : Variety.Morphism Y X) [IsClosedImmersion i.hom] :
    Function.Surjective (affineAlgebraMap i) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine i.hom).2

/-- Auxiliary lemma: `Spec.map` on `k`-algebra homomorphisms is injective. -/
theorem specMapAlgHom_injective {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {f g : A →ₐ[k] B}
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) = Spec.map (CommRingCat.ofHom g.toRingHom)) :
    f = g := by
  apply AlgHom.toRingHom_injective
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- Canonical identification between `k`-rational points `Variety.Point X` of an affine variety `X`
over `k` and `k`-algebra homomorphisms `Γ(X.scheme, ⊤) →ₐ[k] k`. -/
def affinePointEquiv (X : Variety.Object k) [IsAffine X.scheme] :
    Variety.Point X ≃ (Γ(X.scheme, ⊤) →ₐ[k] k) where
  toFun p :=
    { toRingHom := (p.val.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      commutes' := fun c => by
        have hcomp :
            ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toBase.appTop) ≫
                (p.val.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) =
              𝟙 (CommRingCat.of k) := by
          rw [Category.assoc, ← Category.assoc X.toBase.appTop, ← Scheme.Hom.comp_appTop,
            p.property, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
        exact congrArg (fun m : CommRingCat.of k ⟶ CommRingCat.of k => m c) hcomp }
  invFun α :=
    ⟨Spec.map (CommRingCat.ofHom α.toRingHom) ≫ X.scheme.isoSpec.inv, by
      rw [Category.assoc, ← coordinateSpec_toBase X, ← Spec.map_comp]
      have hmap :
          CommRingCat.ofHom (algebraMap k Γ(X.scheme, ⊤)) ≫ CommRingCat.ofHom α.toRingHom =
            𝟙 (CommRingCat.of k) := by
        ext c
        exact α.commutes c
      rw [hmap, Spec.map_id]⟩
  left_inv p := by
    apply Subtype.ext
    change Spec.map (p.val.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) ≫ X.scheme.isoSpec.inv = p.val
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_hom (.of k),
      Scheme.isoSpec_hom_naturality p.val, Category.assoc,
      X.scheme.isoSpec.hom_inv_id, Category.comp_id]
  right_inv α := by
    apply specMapAlgHom_injective
    let pval : Spec (.of k) ⟶ X.scheme :=
      Spec.map (CommRingCat.ofHom α.toRingHom) ≫ X.scheme.isoSpec.inv
    change Spec.map (pval.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) =
      Spec.map (CommRingCat.ofHom α.toRingHom)
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_hom (.of k), Scheme.isoSpec_hom_naturality pval]
    dsimp only [pval]
    rw [Category.assoc, X.scheme.isoSpec.inv_hom_id]
    exact Category.comp_id _

theorem specMap_affinePointEquiv (X : Variety.Object k) [IsAffine X.scheme] (p : Variety.Point X) :
    Spec.map (CommRingCat.ofHom (affinePointEquiv X p).toRingHom) =
      p.val ≫ X.scheme.isoSpec.hom := by
  change Spec.map (p.val.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) = p.val ≫ X.scheme.isoSpec.hom
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_hom (.of k), Scheme.isoSpec_hom_naturality p.val]

/-- Naturality of `affinePointEquiv` with respect to morphisms of affine varieties over `k`. -/
theorem affinePointEquiv_map {X Y : Variety.Object k} [IsAffine X.scheme] [IsAffine Y.scheme]
    (f : Variety.Morphism X Y) (p : Variety.Point X) :
    affinePointEquiv Y (Variety.pointMap f p) =
      (affinePointEquiv X p).comp (affineAlgebraMap f) := by
  ext a
  change ((p.val ≫ f.hom).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) a =
    (p.val.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) (f.hom.appTop a)
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- For two affine varieties `X, Y` over `k`, the canonical `k`-algebra map
`Γ(X, ⊤) ⊗[k] Γ(Y, ⊤) →ₐ[k] Γ(X ×_k Y, ⊤)` induced by the two projections is surjective. -/
theorem affineAlgebraMap_product_surjective (X Y : Variety.Object k)
    [IsAffine X.scheme] [IsAffine Y.scheme] :
    Function.Surjective
      (Algebra.TensorProduct.lift
        (affineAlgebraMap (Variety.productFst X Y))
        (affineAlgebraMap (Variety.productSnd X Y))
        (fun _ _ => Commute.all _ _)) := by
  let A := Γ(X.scheme, ⊤)
  let B := Γ(Y.scheme, ⊤)
  let _ : IsAffine (Variety.product X Y).scheme := Variety.product_isAffine X Y
  let fA : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let fB : Spec (.of B) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k B))
  let ePullHom : pullback X.toBase Y.toBase ⟶ pullback fA fB :=
    pullback.lift
      (pullback.fst X.toBase Y.toBase ≫ X.scheme.isoSpec.hom)
      (pullback.snd X.toBase Y.toBase ≫ Y.scheme.isoSpec.hom)
      (by rw [Category.assoc, coordinateIso_overBase X, Category.assoc, coordinateIso_overBase Y,
            pullback.condition])
  let ePullInv : pullback fA fB ⟶ pullback X.toBase Y.toBase :=
    pullback.lift
      (pullback.fst fA fB ≫ X.scheme.isoSpec.inv)
      (pullback.snd fA fB ≫ Y.scheme.isoSpec.inv)
      (by rw [Category.assoc, ← coordinateSpec_toBase X, Category.assoc, ← coordinateSpec_toBase Y,
            pullback.condition])
  let ePull : pullback X.toBase Y.toBase ≅ pullback fA fB :=
    { hom := ePullHom
      inv := ePullInv
      hom_inv_id := by
        apply pullback.hom_ext
        · dsimp only [ePullHom, ePullInv]
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, X.scheme.isoSpec.hom_inv_id, Category.comp_id, Category.id_comp]
        · dsimp only [ePullHom, ePullInv]
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, Y.scheme.isoSpec.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · dsimp only [ePullHom, ePullInv]
          rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, X.scheme.isoSpec.inv_hom_id]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        · dsimp only [ePullHom, ePullInv]
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, Y.scheme.isoSpec.inv_hom_id]
          exact (Category.comp_id _).trans (Category.id_comp _).symm }
  let eAll : pullback X.toBase Y.toBase ≅ Spec (.of (A ⊗[k] B)) :=
    ePull ≪≫ pullbackSpecIso k A B
  let ψ : (Variety.product X Y).scheme ⟶ Spec (.of (A ⊗[k] B)) :=
    schemeReductionMap (pullback X.toBase Y.toBase) ≫ eAll.hom
  have hred_cl : IsClosedImmersion (schemeReductionMap (pullback X.toBase Y.toBase)) :=
    schemeReductionMap_isClosedImmersion _
  have heAll_iso : IsIso eAll.hom := Iso.isIso_hom eAll
  have heAll_cl : IsClosedImmersion eAll.hom := MorphismProperty.of_isIso (@IsClosedImmersion) eAll.hom
  have hψ_cl : IsClosedImmersion ψ :=
    MorphismProperty.comp_mem _ _ _ hred_cl heAll_cl
  have hψ_surj : Function.Surjective ψ.appTop :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine ψ).2
  let μHom : CommRingCat.of (A ⊗[k] B) ⟶ Γ((Variety.product X Y).scheme, ⊤) :=
    (Scheme.ΓSpecIso (.of (A ⊗[k] B))).inv ≫ ψ.appTop
  have hμ_surj : Function.Surjective μHom :=
    hψ_surj.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (A ⊗[k] B))).inv).2
  have hSpec_μ : Spec.map μHom = (Variety.product X Y).scheme.isoSpec.inv ≫ ψ := by
    dsimp only [μHom]
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv (.of (A ⊗[k] B)),
      Scheme.isoSpec_inv_naturality ψ]
  have hψ_fst : ψ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom) =
      (Variety.productFst X Y).hom ≫ X.scheme.isoSpec.hom := by
    have hincl :
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom) =
          (pullbackSpecIso k A B).inv ≫ pullback.fst fA fB :=
      (pullbackSpecIso_inv_fst k A B).symm
    dsimp only [ψ, eAll, Iso.trans_hom]
    rw [Category.assoc, Category.assoc, hincl, Iso.hom_inv_id_assoc]
    have heFst : ePull.hom ≫ pullback.fst fA fB =
        pullback.fst X.toBase Y.toBase ≫ X.scheme.isoSpec.hom :=
      pullback.lift_fst _ _ _
    rw [heFst, ← Category.assoc]
    rfl
  have hψ_snd : ψ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom) =
      (Variety.productSnd X Y).hom ≫ Y.scheme.isoSpec.hom := by
    have hincl :
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom) =
          (pullbackSpecIso k A B).inv ≫ pullback.snd fA fB :=
      (pullbackSpecIso_inv_snd k A B).symm
    dsimp only [ψ, eAll, Iso.trans_hom]
    rw [Category.assoc, Category.assoc, hincl, Iso.hom_inv_id_assoc]
    have heSnd : ePull.hom ≫ pullback.snd fA fB =
        pullback.snd X.toBase Y.toBase ≫ Y.scheme.isoSpec.hom :=
      pullback.lift_snd _ _ _
    rw [heSnd, ← Category.assoc]
    rfl
  have hμ_left : ∀ a : A, μHom (a ⊗ₜ[k] (1 : B)) = affineAlgebraMap (Variety.productFst X Y) a := by
    have hcomp :
        CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom ≫
            μHom =
          CommRingCat.ofHom (affineAlgebraMap (Variety.productFst X Y)).toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp, hSpec_μ, Category.assoc, hψ_fst,
        ← specMap_affineAlgebraMap (Variety.productFst X Y)]
    intro a
    exact congrArg (fun m : CommRingCat.of A ⟶ Γ((Variety.product X Y).scheme, ⊤) => m a) hcomp
  have hμ_right : ∀ b : B, μHom ((1 : A) ⊗ₜ[k] b) = affineAlgebraMap (Variety.productSnd X Y) b := by
    have hcomp :
        CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom ≫
            μHom =
          CommRingCat.ofHom (affineAlgebraMap (Variety.productSnd X Y)).toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp, hSpec_μ, Category.assoc, hψ_snd,
        ← specMap_affineAlgebraMap (Variety.productSnd X Y)]
    intro b
    exact congrArg (fun m : CommRingCat.of B ⟶ Γ((Variety.product X Y).scheme, ⊤) => m b) hcomp
  have hμ_eq : ∀ t : A ⊗[k] B,
      Algebra.TensorProduct.lift
        (affineAlgebraMap (Variety.productFst X Y))
        (affineAlgebraMap (Variety.productSnd X Y))
        (fun _ _ => Commute.all _ _) t = μHom t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      have hsplit : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [Algebra.TensorProduct.lift_tmul, hsplit, map_mul, hμ_left a, hμ_right b]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]
  intro c
  obtain ⟨t, ht⟩ := hμ_surj c
  exact ⟨t, (hμ_eq t).trans ht⟩

/-- Local fraction representation for an open immersion `j : Z ⟶ X` of affine varieties over `k`:
at every `k`-point `p₀ ∈ Z(k)`, there is a global section `f ∈ Γ(X, ⊤)` nonvanishing at `j(p₀)`
such that every `b ∈ Γ(Z, ⊤)` satisfies `(j* f)^m · b = j* a` for some `a ∈ Γ(X, ⊤)` and `m : ℕ`. -/
theorem affineOpenImmersion_local_fraction {X Z : Variety.Object k}
    [IsAffine X.scheme] [IsAffine Z.scheme]
    (j : Variety.Morphism Z X) [IsOpenImmersion j.hom] (p₀ : Variety.Point Z) :
    ∃ f : Γ(X.scheme, ⊤),
      affinePointEquiv X (Variety.pointMap j p₀) f ≠ 0 ∧
      ∀ b : Γ(Z.scheme, ⊤), ∃ (a : Γ(X.scheme, ⊤)) (m : ℕ),
        affineAlgebraMap j a = (affineAlgebraMap j f) ^ m * b := by
  let A : CommRingCat.{0} := Γ(X.scheme, ⊤)
  let B : CommRingCat.{0} := Γ(Z.scheme, ⊤)
  let φRing : A ⟶ B := j.hom.appTop
  let φ : Spec B ⟶ Spec A := Spec.map φRing
  have hφ_eq : φ = Z.scheme.isoSpec.inv ≫ j.hom ≫ X.scheme.isoSpec.hom :=
    specMap_affineAlgebraMap j
  have hφ_open : IsOpenImmersion φ := by
    rw [hφ_eq]
    infer_instance
  let q₀ : Variety.Point X := Variety.pointMap j p₀
  let u₀ : Spec A := (q₀.val ≫ X.scheme.isoSpec.hom) (default : PrimeSpectrum k)
  have hu₀_range : u₀ ∈ Set.range φ := by
    refine ⟨(p₀.val ≫ Z.scheme.isoSpec.hom) (default : PrimeSpectrum k), ?_⟩
    have hcomp : (p₀.val ≫ Z.scheme.isoSpec.hom) ≫ φ = q₀.val ≫ X.scheme.isoSpec.hom := by
      rw [hφ_eq]
      simp only [Category.assoc, Z.scheme.isoSpec.hom_inv_id_assoc]
      rfl
    exact congrArg (fun m : Spec (.of k) ⟶ Spec A => m (default : PrimeSpectrum k)) hcomp
  obtain ⟨_, ⟨f, rfl⟩, hfu₀, hf_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
      φ.isOpenEmbedding.isOpen_range u₀ hu₀_range
  refine ⟨f, ?_, ?_⟩
  · have hα_spec :
        Spec.map (CommRingCat.ofHom (affinePointEquiv X q₀).toRingHom) =
          q₀.val ≫ X.scheme.isoSpec.hom :=
      specMap_affinePointEquiv X q₀
    have hu₀_eq : u₀ =
        PrimeSpectrum.comap (affinePointEquiv X q₀).toRingHom (default : PrimeSpectrum k) :=
      congrArg (fun m : Spec (.of k) ⟶ Spec A => m (default : PrimeSpectrum k)) hα_spec.symm
    have hnotmem : f ∉ u₀.asIdeal := hfu₀
    rw [hu₀_eq] at hnotmem
    intro h0
    apply hnotmem
    change (affinePointEquiv X q₀) f ∈ (default : PrimeSpectrum k).asIdeal
    rw [h0]
    exact Ideal.zero_mem _
  · let Uf : (Spec A).Opens := PrimeSpectrum.basicOpen f
    let Vf : (Spec B).Opens := PrimeSpectrum.basicOpen (φRing f)
    have hpre : φ ⁻¹ᵁ Uf = Vf := by
      ext p
      rfl
    have hφU_iso : IsIso (φ ∣_ Uf) := by
      apply isIso_of_isOpenImmersion_of_opensRange_eq_top
      rw [Opens.ext_iff]
      ext u
      simp only [Scheme.Hom.coe_opensRange, Opens.coe_top, Set.mem_univ, iff_true]
      obtain ⟨w, hw⟩ := hf_sub u.property
      have hw_mem : w ∈ φ ⁻¹ᵁ Uf := by
        change φ w ∈ Uf
        rw [hw]
        exact u.property
      refine ⟨⟨w, hw_mem⟩, Subtype.ext ?_⟩
      change Uf.ι ((φ ∣_ Uf) ⟨w, hw_mem⟩) = u.val
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
      exact hw
    have hφU_appTop : IsIso (φ ∣_ Uf).appTop := inferInstance
    have hφ_appLE : IsIso (φ.appLE Uf Vf (le_of_eq hpre.symm)) :=
      (Variety.RealDescentScissors.isIso_morphismRestrict_appTop_iff_appLE φ Uf Vf hpre).mp
        hφU_appTop
    have hsurj :=
      ((Variety.RealDescentScissors.specMap_basicOpen_isIso_iff φRing f hpre).mp hφ_appLE).2
    intro b
    exact hsurj b

end AffineCoords

/-! ### Finite polynomial presentations of affine varieties and their real loci -/

section PolynomialPresentations

variable {k : Type} [Field k]

/-- A finite polynomial presentation of a commutative `k`-algebra `A`: a surjective `k`-algebra
homomorphism `k[X₁, ..., Xₙ] ↠ A` together with a finite generating set of its kernel. -/
structure FiniteAffinePresentation (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] where
  /-- Number of polynomial generators. -/
  arity : ℕ
  /-- Surjective coordinate-presentation homomorphism `k[X₁, ..., Xₙ] ↠ A`. -/
  quotient : MvPolynomial (Fin arity) k →ₐ[k] A
  /-- Surjectivity of `quotient`. -/
  surjective : Function.Surjective quotient
  /-- Finite set of defining polynomial equations. -/
  equations : Finset (MvPolynomial (Fin arity) k)
  /-- `equations` generates `ker quotient`. -/
  kernel : RingHom.ker quotient.toRingHom =
    Ideal.span (equations : Set (MvPolynomial (Fin arity) k))

/-- Every finitely generated `k`-algebra admits a `FiniteAffinePresentation`. -/
theorem exists_finiteAffinePresentation (A : Type) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : Nonempty (FiniteAffinePresentation k A) := by
  obtain ⟨n, φ, hφ⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType k A)
  obtain ⟨s, hs⟩ := (RingHom.ker φ.toRingHom).fg_of_isNoetherianRing
  exact ⟨⟨n, φ, hφ, s, hs.symm⟩⟩

/-- A chosen finite polynomial presentation of a finitely generated `k`-algebra `A`. -/
def defaultFiniteAffinePresentation (A : Type) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : FiniteAffinePresentation k A :=
  Classical.choice (exists_finiteAffinePresentation (k := k) A)

namespace FiniteAffinePresentation

variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The `k`-point zero locus `{x ∈ k^n | ∀ f ∈ P.equations, f(x) = 0}` cut out by `P`. -/
def locus (P : FiniteAffinePresentation k A) : Set (Fin P.arity → k) :=
  {x | ∀ f ∈ P.equations, MvPolynomial.eval x f = 0}

theorem locus_isAlgConstructible (P : FiniteAffinePresentation k A) :
    RealConstructible.IsAlgConstructible P.locus :=
  RealConstructible.isAlgConstructible_finset_zeroSet P.equations

/-- The `k`-point zero locus of `P` bundled as a `RealConstructible.Object k`. -/
def object (P : FiniteAffinePresentation k A) : RealConstructible.Object k where
  arity := P.arity
  domain := P.locus
  constructible := P.locus_isAlgConstructible

/-- The coordinate tuple `(α (P.quotient (Xᵢ)))ᵢ` of an algebra point `α : A →ₐ[k] k`. -/
def coords (P : FiniteAffinePresentation k A) (α : A →ₐ[k] k) : Fin P.arity → k :=
  fun i => α (P.quotient (MvPolynomial.X i))

theorem eval_coords (P : FiniteAffinePresentation k A) (α : A →ₐ[k] k)
    (p : MvPolynomial (Fin P.arity) k) :
    MvPolynomial.eval (P.coords α) p = α (P.quotient p) := by
  have h : MvPolynomial.aeval (P.coords α) = α.comp P.quotient := by
    ext i
    simp [coords]
  have h1 : MvPolynomial.eval (P.coords α) p = MvPolynomial.aeval (P.coords α) p := by
    rw [MvPolynomial.aeval_def]
    rfl
  rw [h1, h]
  rfl

/-- Canonical bijection `(A →ₐ[k] k) ≃ P.locus` identifying `k`-algebra homomorphisms with points
of the zero locus of `P.equations`. -/
def pointEquiv (P : FiniteAffinePresentation k A) : (A →ₐ[k] k) ≃ P.locus where
  toFun α := ⟨P.coords α, fun f hf => by
    rw [P.eval_coords α f]
    have hfker : f ∈ RingHom.ker P.quotient.toRingHom := by
      rw [P.kernel]
      exact Ideal.subset_span hf
    change α (P.quotient f) = 0
    rw [show P.quotient f = 0 from hfker, map_zero]⟩
  invFun x :=
    AlgHom.liftOfSurjective P.quotient P.surjective (MvPolynomial.aeval x.val) (by
      intro p hp
      have hker : RingHom.ker P.quotient.toRingHom ≤
          RingHom.ker (MvPolynomial.aeval x.val).toRingHom := by
        rw [P.kernel, Ideal.span_le]
        intro f hf
        change MvPolynomial.aeval x.val f = 0
        have heq : MvPolynomial.aeval x.val f = MvPolynomial.eval x.val f := by
          rw [MvPolynomial.aeval_def]
          rfl
        rw [heq]
        exact x.property f hf
      exact hker hp)
  left_inv α := by
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := P.surjective a
    rw [AlgHom.liftOfSurjective_apply]
    have heq : MvPolynomial.aeval (P.coords α) p = MvPolynomial.eval (P.coords α) p := by
      rw [MvPolynomial.aeval_def]
      rfl
    rw [heq, P.eval_coords]
  right_inv x := by
    apply Subtype.ext
    funext i
    change AlgHom.liftOfSurjective P.quotient P.surjective (MvPolynomial.aeval x.val) _
      (P.quotient (MvPolynomial.X i)) = x.val i
    rw [AlgHom.liftOfSurjective_apply, MvPolynomial.aeval_X]

@[simp]
theorem pointEquiv_apply_val (P : FiniteAffinePresentation k A) (α : A →ₐ[k] k) :
    (P.pointEquiv α).val = P.coords α := rfl

theorem eval_pointEquiv_symm (P : FiniteAffinePresentation k A) (x : P.locus)
    (p : MvPolynomial (Fin P.arity) k) :
    P.pointEquiv.symm x (P.quotient p) = MvPolynomial.eval x.val p := by
  have h := P.eval_coords (P.pointEquiv.symm x) p
  have hval : P.coords (P.pointEquiv.symm x) = x.val :=
    congrArg Subtype.val (P.pointEquiv.apply_symm_apply x)
  rw [hval] at h
  exact h.symm

/-- Every `k`-algebra homomorphism `ψ : B →ₐ[k] A` induces a globally polynomial (hence regular)
coordinate map `P.locus → Q.locus`. -/
theorem algHom_regular (P : FiniteAffinePresentation k A) (Q : FiniteAffinePresentation k B)
    (ψ : B →ₐ[k] A) :
    RealConstructible.Regular P.locus
      (fun x : P.locus => (Q.pointEquiv ((P.pointEquiv.symm x).comp ψ)).val) := by
  choose g hg using fun j : Fin Q.arity => P.surjective (ψ (Q.quotient (MvPolynomial.X j)))
  apply RealConstructible.regular_of_poly P.locus g
  intro x j
  change (P.pointEquiv.symm x) (ψ (Q.quotient (MvPolynomial.X j))) = _
  rw [← hg j, P.eval_pointEquiv_symm x (g j)]

/-- Any `k`-algebra isomorphism `e : B ≃ₐ[k] A` induces a biregular isomorphism between the
zero loci of `P` and `Q`. -/
def biregularIsoOfAlgEquiv (P : FiniteAffinePresentation k A) (Q : FiniteAffinePresentation k B)
    (e : B ≃ₐ[k] A) : RealConstructible.BiregularIso P.object Q.object where
  equiv :=
    let eHom : (A →ₐ[k] k) ≃ (B →ₐ[k] k) :=
      { toFun := fun α => α.comp e.toAlgHom
        invFun := fun β => β.comp e.symm.toAlgHom
        left_inv := fun α => by ext a; simp
        right_inv := fun β => by ext b; simp }
    P.pointEquiv.symm.trans (eHom.trans Q.pointEquiv)
  regular_toFun := P.algHom_regular Q e.toAlgHom
  regular_invFun := Q.algHom_regular P e.symm.toAlgHom

/-- For any surjective `k`-algebra homomorphism `ψ : B →ₐ[k] A`, the induced image of `P.locus`
inside `Q.locus` is Zariski-closed (hence algebraically constructible) and biregularly isomorphic
to `P.object`. -/
theorem surjective_image_constructible_and_biregular
    (P : FiniteAffinePresentation k A) (Q : FiniteAffinePresentation k B)
    (ψ : B →ₐ[k] A) (hψ : Function.Surjective ψ) :
    let S : Set (Fin Q.arity → k) :=
      {y | ∃ α : A →ₐ[k] k, Q.coords (α.comp ψ) = y}
    ∃ (hS : RealConstructible.IsAlgConstructible S),
      S ⊆ Q.locus ∧
      ∃ e : RealConstructible.BiregularIso P.object ⟨Q.arity, S, hS⟩,
        ∀ α : A →ₐ[k] k, (e.equiv (P.pointEquiv α)).val = Q.coords (α.comp ψ) := by
  intro S
  let ψQ : MvPolynomial (Fin Q.arity) k →ₐ[k] A := ψ.comp Q.quotient
  have hψQ_surj : Function.Surjective ψQ := hψ.comp Q.surjective
  obtain ⟨G, hG⟩ := (RingHom.ker ψQ.toRingHom).fg_of_isNoetherianRing
  have hSeq : S = {y : Fin Q.arity → k | ∀ g ∈ G, MvPolynomial.eval y g = 0} := by
    ext y
    constructor
    · rintro ⟨α, rfl⟩ g hg
      have hgker : g ∈ RingHom.ker ψQ.toRingHom := by
        rw [← hG]
        exact Ideal.subset_span hg
      rw [Q.eval_coords (α.comp ψ) g]
      change α (ψQ g) = 0
      rw [show ψQ g = 0 from hgker, map_zero]
    · intro hy
      have hker : RingHom.ker ψQ.toRingHom ≤
          RingHom.ker (MvPolynomial.aeval y).toRingHom := by
        rw [← hG, Ideal.span_le]
        intro g hg
        change MvPolynomial.aeval y g = 0
        have heq : MvPolynomial.aeval y g = MvPolynomial.eval y g := by
          rw [MvPolynomial.aeval_def]
          rfl
        rw [heq]
        exact hy g hg
      let α : A →ₐ[k] k := AlgHom.liftOfSurjective ψQ hψQ_surj (MvPolynomial.aeval y) hker
      refine ⟨α, funext fun j => ?_⟩
      change α (ψQ (MvPolynomial.X j)) = y j
      rw [AlgHom.liftOfSurjective_apply, MvPolynomial.aeval_X]
  have hS : RealConstructible.IsAlgConstructible S := by
    rw [hSeq]
    exact RealConstructible.isAlgConstructible_finset_zeroSet G
  have hSQ : S ⊆ Q.locus := by
    rintro y ⟨α, rfl⟩
    exact (Q.pointEquiv (α.comp ψ)).property
  have hψ_inj : Function.Injective (fun α : A →ₐ[k] k => α.comp ψ) := by
    intro α₁ α₂ h
    ext a
    obtain ⟨b, rfl⟩ := hψ a
    exact AlgHom.congr_fun h b
  let eqv : P.locus ≃ S :=
    { toFun := fun x => ⟨Q.coords ((P.pointEquiv.symm x).comp ψ), ⟨P.pointEquiv.symm x, rfl⟩⟩
      invFun := fun y => P.pointEquiv (Classical.choose y.property)
      left_inv := fun x => by
        let hxmem : Q.coords ((P.pointEquiv.symm x).comp ψ) ∈ S := ⟨P.pointEquiv.symm x, rfl⟩
        let α₁ : A →ₐ[k] k := Classical.choose hxmem
        have hch : Q.coords (α₁.comp ψ) = Q.coords ((P.pointEquiv.symm x).comp ψ) :=
          Classical.choose_spec hxmem
        have h1 : Q.pointEquiv (α₁.comp ψ) =
            Q.pointEquiv ((P.pointEquiv.symm x).comp ψ) := Subtype.ext hch
        have h2 : α₁ = P.pointEquiv.symm x :=
          hψ_inj (Q.pointEquiv.injective h1)
        change P.pointEquiv α₁ = x
        rw [h2, P.pointEquiv.apply_symm_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change Q.coords ((P.pointEquiv.symm (P.pointEquiv (Classical.choose y.property))).comp ψ) =
          y.val
        rw [P.pointEquiv.symm_apply_apply]
        exact Classical.choose_spec y.property }
  have hreg_fwd : RealConstructible.Regular P.locus (fun x => (eqv x).val) :=
    P.algHom_regular Q ψ
  have hreg_bwd : RealConstructible.Regular S (fun y => (eqv.symm y).val) := by
    choose h hh using fun i : Fin P.arity => hψQ_surj (P.quotient (MvPolynomial.X i))
    apply RealConstructible.regular_of_poly S h
    intro y i
    let α := Classical.choose y.property
    have hα : Q.coords (α.comp ψ) = y.val := Classical.choose_spec y.property
    change α (P.quotient (MvPolynomial.X i)) = MvPolynomial.eval y.val (h i)
    rw [← hh i, ← hα, Q.eval_coords (α.comp ψ) (h i)]
    rfl
  refine ⟨hS, hSQ, ⟨eqv, hreg_fwd, hreg_bwd⟩, fun α => ?_⟩
  change Q.coords ((P.pointEquiv.symm (P.pointEquiv α)).comp ψ) = Q.coords (α.comp ψ)
  rw [P.pointEquiv.symm_apply_apply]

end FiniteAffinePresentation

end PolynomialPresentations

/-! ### Real loci of affine varieties and verification of `Variety.AffineInvariant` -/

section AffineRealLoci

variable {k : Type} [Field k]

attribute [local instance] coordinateAlgebra

/-- A finite polynomial presentation of the coordinate algebra `Γ(X.val.scheme, ⊤)` of an
affine variety `X` over `k`. -/
abbrev AffineCoordPresentation (X : Variety.AffineObject k) :=
  @FiniteAffinePresentation k _ Γ(X.val.scheme, ⊤) _ (coordinateAlgebra X.val)

/-- The `k`-point zero locus of an `AffineCoordPresentation X`, as a `RealConstructible.Object k`
(without requiring callers to have `coordinateAlgebra` as a local instance). -/
def AffineCoordPresentation.object {X : Variety.AffineObject k}
    (P : AffineCoordPresentation X) : RealConstructible.Object k :=
  FiniteAffinePresentation.object P

private theorem ofEqDomain_equiv_val {n : ℕ} {D E : Set (Fin n → k)}
    (hD : RealConstructible.IsAlgConstructible D)
    (hE : RealConstructible.IsAlgConstructible E) (h : D = E) (u : D) :
    ((RealConstructible.BiregularIso.ofEqDomain hD hE h).equiv u).val = u.val := by
  subst h
  rfl

/-- A chosen finite polynomial presentation of the coordinate algebra of an affine variety `X`. -/
def defaultAffineCoordPresentation (X : Variety.AffineObject k) :
    AffineCoordPresentation X :=
  letI := X.property
  letI := coordinateAlgebra_finiteType X.val
  defaultFiniteAffinePresentation (k := k) Γ(X.val.scheme, ⊤)

/-- The `k`-point locus of an affine variety `X` with respect to a presentation `P` of its
coordinate algebra. -/
def affineRealLocus (X : Variety.AffineObject k)
    (P : FiniteAffinePresentation k Γ(X.val.scheme, ⊤)) : RealConstructible.Object k :=
  P.object

/-- The chosen `k`-point locus of an affine variety `X`. -/
def defaultAffineRealLocus (X : Variety.AffineObject k) : RealConstructible.Object k :=
  (defaultAffineCoordPresentation X).object

/-- Canonical bijection `Variety.Point X.val ≃ P.locus` for any presentation `P` of `X`. -/
def affinePointLocusEquiv (X : Variety.AffineObject k)
    (P : FiniteAffinePresentation k Γ(X.val.scheme, ⊤)) :
    Variety.Point X.val ≃ P.locus :=
  letI := X.property
  (affinePointEquiv X.val).trans P.pointEquiv

/-- Independence of the real locus of an affine variety from the chosen embedding/presentation,
up to biregular isomorphism. -/
def affineRealLocus_biregularIso_independent (X : Variety.AffineObject k)
    (P₁ P₂ : FiniteAffinePresentation k Γ(X.val.scheme, ⊤)) :
    RealConstructible.BiregularIso P₁.object P₂.object :=
  P₁.biregularIsoOfAlgEquiv P₂ (AlgEquiv.refl)

/-- An isomorphism of affine varieties induces a biregular isomorphism of their real loci. -/
def affineRealLocus_biregularIso_of_iso {X Y : Variety.AffineObject k}
    (e : Variety.Iso X.val Y.val)
    (P : FiniteAffinePresentation k Γ(X.val.scheme, ⊤))
    (Q : FiniteAffinePresentation k Γ(Y.val.scheme, ⊤)) :
    RealConstructible.BiregularIso P.object Q.object :=
  P.biregularIsoOfAlgEquiv Q (affineAlgebraEquiv e)

/-- The real locus of a reduced product of affine varieties is biregularly isomorphic to the
Cartesian product of their real loci. -/
def affineRealLocus_biregularIso_product (X Y : Variety.AffineObject k)
    (P : FiniteAffinePresentation k Γ(X.val.scheme, ⊤))
    (Q : FiniteAffinePresentation k Γ(Y.val.scheme, ⊤))
    (R : FiniteAffinePresentation k Γ((Variety.product X.val Y.val).scheme, ⊤)) :
    RealConstructible.BiregularIso R.object (RealConstructible.product P.object Q.object) := by
  letI := X.property
  letI := Y.property
  letI : IsAffine (Variety.product X.val Y.val).scheme := Variety.product_isAffine X.val Y.val
  let eqv : R.locus ≃ (RealConstructible.product P.object Q.object).domain :=
    (affinePointLocusEquiv (Variety.affineProduct X Y) R).symm.trans
      ((Variety.pointProductEquiv X.val Y.val).trans
        ((Equiv.prodCongr (affinePointLocusEquiv X P) (affinePointLocusEquiv Y Q)).trans
          (RealConstructible.productDomainEquiv P.object Q.object).symm))
  have heqv_toFun : ∀ z : R.locus,
      (eqv z).val = Variety.RealAlgebraicSets.tupleProdEquiv P.arity Q.arity k
        (P.coords ((R.pointEquiv.symm z).comp (affineAlgebraMap (Variety.productFst X.val Y.val))),
         Q.coords ((R.pointEquiv.symm z).comp (affineAlgebraMap (Variety.productSnd X.val Y.val)))) := by
    intro z
    let p : Variety.Point (Variety.product X.val Y.val) :=
      (affinePointEquiv (Variety.product X.val Y.val)).symm (R.pointEquiv.symm z)
    have hp1 : affinePointEquiv X.val (Variety.pointMap (Variety.productFst X.val Y.val) p) =
        (R.pointEquiv.symm z).comp (affineAlgebraMap (Variety.productFst X.val Y.val)) := by
      rw [affinePointEquiv_map, (affinePointEquiv _).apply_symm_apply]
    have hp2 : affinePointEquiv Y.val (Variety.pointMap (Variety.productSnd X.val Y.val) p) =
        (R.pointEquiv.symm z).comp (affineAlgebraMap (Variety.productSnd X.val Y.val)) := by
      rw [affinePointEquiv_map, (affinePointEquiv _).apply_symm_apply]
    change Variety.RealAlgebraicSets.tupleProdEquiv P.arity Q.arity k
      ((P.pointEquiv (affinePointEquiv X.val
          (Variety.pointMap (Variety.productFst X.val Y.val) p))).val,
       (Q.pointEquiv (affinePointEquiv Y.val
          (Variety.pointMap (Variety.productSnd X.val Y.val) p))).val) = _
    rw [hp1, hp2]
    rfl
  have hreg_fwd : RealConstructible.Regular R.locus (fun z => (eqv z).val) := by
    choose g₁ hg₁ using fun i : Fin P.arity =>
      R.surjective (affineAlgebraMap (Variety.productFst X.val Y.val) (P.quotient (MvPolynomial.X i)))
    choose g₂ hg₂ using fun j : Fin Q.arity =>
      R.surjective (affineAlgebraMap (Variety.productSnd X.val Y.val) (Q.quotient (MvPolynomial.X j)))
    apply RealConstructible.regular_of_poly R.locus (Fin.append g₁ g₂)
    intro z l
    rw [heqv_toFun z]
    refine Fin.addCases ?_ ?_ l
    · intro i
      rw [Variety.RealAlgebraicSets.tupleProdEquiv_apply_castAdd, Fin.append_left]
      change (R.pointEquiv.symm z)
        (affineAlgebraMap (Variety.productFst X.val Y.val) (P.quotient (MvPolynomial.X i))) = _
      rw [← hg₁ i, R.eval_pointEquiv_symm z (g₁ i)]
    · intro j
      rw [Variety.RealAlgebraicSets.tupleProdEquiv_apply_natAdd, Fin.append_right]
      change (R.pointEquiv.symm z)
        (affineAlgebraMap (Variety.productSnd X.val Y.val) (Q.quotient (MvPolynomial.X j))) = _
      rw [← hg₂ j, R.eval_pointEquiv_symm z (g₂ j)]
  have hreg_bwd :
      RealConstructible.Regular (RealConstructible.product P.object Q.object).domain
        (fun w => (eqv.symm w).val) := by
    let π₁ := affineAlgebraMap (Variety.productFst X.val Y.val)
    let π₂ := affineAlgebraMap (Variety.productSnd X.val Y.val)
    let Φ : MvPolynomial (Fin (P.arity + Q.arity)) k →ₐ[k]
        Γ((Variety.product X.val Y.val).scheme, ⊤) :=
      MvPolynomial.aeval
        (Fin.append (fun i => π₁ (P.quotient (MvPolynomial.X i)))
          (fun j => π₂ (Q.quotient (MvPolynomial.X j))))
    have hΦ_surj : Function.Surjective Φ := by
      have hμ_surj := affineAlgebraMap_product_surjective X.val Y.val
      have hlift : ∀ t : Γ(X.val.scheme, ⊤) ⊗[k] Γ(Y.val.scheme, ⊤),
          ∃ p : MvPolynomial (Fin (P.arity + Q.arity)) k,
            Φ p = Algebra.TensorProduct.lift π₁ π₂ (fun _ _ => Commute.all _ _) t := by
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          obtain ⟨pa, rfl⟩ := P.surjective a
          obtain ⟨pb, rfl⟩ := Q.surjective b
          refine ⟨MvPolynomial.rename (Fin.castAdd Q.arity) pa *
              MvPolynomial.rename (Fin.natAdd P.arity) pb, ?_⟩
          rw [map_mul, Algebra.TensorProduct.lift_tmul]
          congr 1
          · have h1 : Φ.comp (MvPolynomial.rename (Fin.castAdd Q.arity)) = π₁.comp P.quotient := by
              ext i
              simp [Φ]
            exact AlgHom.congr_fun h1 pa
          · have h2 : Φ.comp (MvPolynomial.rename (Fin.natAdd P.arity)) = π₂.comp Q.quotient := by
              ext j
              simp [Φ]
            exact AlgHom.congr_fun h2 pb
        | add t₁ t₂ ih₁ ih₂ =>
          obtain ⟨p₁, hp₁⟩ := ih₁
          obtain ⟨p₂, hp₂⟩ := ih₂
          exact ⟨p₁ + p₂, by rw [map_add, map_add, hp₁, hp₂]⟩
      intro c
      obtain ⟨t, ht⟩ := hμ_surj c
      obtain ⟨p, hp⟩ := hlift t
      exact ⟨p, hp.trans ht⟩
    choose h hh using fun l : Fin R.arity => hΦ_surj (R.quotient (MvPolynomial.X l))
    apply RealConstructible.regular_of_poly _ h
    intro w l
    let z := eqv.symm w
    have hzw : eqv z = w := eqv.apply_symm_apply w
    let γ : Γ((Variety.product X.val Y.val).scheme, ⊤) →ₐ[k] k := R.pointEquiv.symm z
    have hγ_coords : ∀ r : Fin (P.arity + Q.arity), (γ.comp Φ) (MvPolynomial.X r) = w.val r := by
      intro r
      have hwval : w.val = (eqv z).val := congrArg Subtype.val hzw.symm
      rw [hwval, heqv_toFun z]
      refine Fin.addCases ?_ ?_ r
      · intro i
        rw [Variety.RealAlgebraicSets.tupleProdEquiv_apply_castAdd]
        change γ (Φ (MvPolynomial.X (Fin.castAdd Q.arity i))) = _
        simp [Φ, γ, π₁, FiniteAffinePresentation.coords]
      · intro j
        rw [Variety.RealAlgebraicSets.tupleProdEquiv_apply_natAdd]
        change γ (Φ (MvPolynomial.X (Fin.natAdd P.arity j))) = _
        simp [Φ, γ, π₂, FiniteAffinePresentation.coords]
    have hγΦ : γ.comp Φ = MvPolynomial.aeval w.val := by
      ext r
      simpa using hγ_coords r
    change (eqv.symm w).val l = MvPolynomial.eval w.val (h l)
    have hl1 : (eqv.symm w).val l = γ (R.quotient (MvPolynomial.X l)) := by
      have h' := congrArg (fun u : R.locus => u.val l) (R.pointEquiv.apply_symm_apply z)
      exact h'.symm
    rw [hl1, ← hh l]
    have h2 : γ (Φ (h l)) = MvPolynomial.aeval w.val (h l) := AlgHom.congr_fun hγΦ (h l)
    rw [h2, MvPolynomial.aeval_def]
    rfl
  exact ⟨eqv, hreg_fwd, hreg_bwd⟩

/-- A closed immersion `i : Y ⟶ X` of affine varieties induces a biregular isomorphism from the
real locus of `Y` onto the Zariski-closed constructible image of `Y(k)` in the real locus of `X`. -/
theorem affineRealLocus_biregularIso_of_closedImmersion {X Y : Variety.AffineObject k}
    (i : Variety.Morphism Y.val X.val) [IsClosedImmersion i.hom]
    (P : FiniteAffinePresentation k Γ(Y.val.scheme, ⊤))
    (Q : FiniteAffinePresentation k Γ(X.val.scheme, ⊤)) :
    let S : Set (Fin Q.arity → k) :=
      {x | ∃ q : Variety.Point Y.val,
        (affinePointLocusEquiv X Q (Variety.pointMap i q)).val = x}
    ∃ (hS : RealConstructible.IsAlgConstructible S),
      S ⊆ Q.locus ∧
      ∃ e : RealConstructible.BiregularIso P.object ⟨Q.arity, S, hS⟩,
        ∀ q : Variety.Point Y.val,
          (e.equiv (affinePointLocusEquiv Y P q)).val =
            (affinePointLocusEquiv X Q (Variety.pointMap i q)).val := by
  let _ := X.property
  let _ := Y.property
  have hsurj : Function.Surjective (affineAlgebraMap i) :=
    affineAlgebraMap_surjective_of_closedImmersion i
  obtain ⟨hS', hS'Q, e', he'⟩ :=
    P.surjective_image_constructible_and_biregular Q (affineAlgebraMap i) hsurj
  intro S
  have hSeq : S = {y | ∃ α : Γ(Y.val.scheme, ⊤) →ₐ[k] k,
      Q.coords (α.comp (affineAlgebraMap i)) = y} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨affinePointEquiv Y.val q, ?_⟩
      change Q.coords ((affinePointEquiv Y.val q).comp (affineAlgebraMap i)) =
        Q.coords (affinePointEquiv X.val (Variety.pointMap i q))
      rw [affinePointEquiv_map]
    · rintro ⟨α, rfl⟩
      refine ⟨(affinePointEquiv Y.val).symm α, ?_⟩
      change Q.coords (affinePointEquiv X.val
        (Variety.pointMap i ((affinePointEquiv Y.val).symm α))) = _
      rw [affinePointEquiv_map, (affinePointEquiv Y.val).apply_symm_apply]
  have hS : RealConstructible.IsAlgConstructible S := by
    rw [hSeq]
    exact hS'
  have hSQ : S ⊆ Q.locus := by
    rw [hSeq]
    exact hS'Q
  refine ⟨hS, hSQ, e'.trans (RealConstructible.BiregularIso.ofEqDomain hS' hS hSeq.symm),
    fun q => ?_⟩
  change ((RealConstructible.BiregularIso.ofEqDomain hS' hS hSeq.symm).equiv
      (e'.equiv (P.pointEquiv (affinePointEquiv Y.val q)))).val =
    Q.coords (affinePointEquiv X.val (Variety.pointMap i q))
  rw [ofEqDomain_equiv_val, he', affinePointEquiv_map]

/-- An open immersion `j : Z ⟶ X` of affine varieties induces a biregular isomorphism from the
real locus of `Z` onto the Zariski-open constructible image of `Z(k)` in the real locus of `X`. -/
theorem affineRealLocus_biregularIso_of_openImmersion {X Z : Variety.AffineObject k}
    (j : Variety.Morphism Z.val X.val) [IsOpenImmersion j.hom]
    (P : FiniteAffinePresentation k Γ(Z.val.scheme, ⊤))
    (Q : FiniteAffinePresentation k Γ(X.val.scheme, ⊤)) :
    let S : Set (Fin Q.arity → k) :=
      {x | ∃ q : Variety.Point Z.val,
        (affinePointLocusEquiv X Q (Variety.pointMap j q)).val = x}
    ∃ (hS : RealConstructible.IsAlgConstructible S),
      S ⊆ Q.locus ∧
      ∃ e : RealConstructible.BiregularIso P.object ⟨Q.arity, S, hS⟩,
        ∀ q : Variety.Point Z.val,
          (e.equiv (affinePointLocusEquiv Z P q)).val =
            (affinePointLocusEquiv X Q (Variety.pointMap j q)).val := by
  let _ := X.property
  let _ := Z.property
  intro S
  -- First show `S` is constructible as `Q.locus \ S_Y`, where `Y` is the closed complement of `j`.
  let Ycl : Closeds X.val.scheme :=
    ⟨(Set.range j.hom)ᶜ, j.hom.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let Y : Variety.AffineObject k :=
    ⟨Variety.closedObject X.val Ycl, Variety.closedObject_isAffine X.val Ycl⟩
  let i : Variety.Morphism Y.val X.val := Variety.closedInclusion X.val Ycl
  have hi_cl : IsClosedImmersion i.hom := Variety.closedInclusion_isClosedImmersion X.val Ycl
  have hcomp : Set.range j.hom = (Set.range i.hom)ᶜ := by
    rw [Variety.closedInclusion_range]
    exact (compl_compl (Set.range j.hom)).symm
  obtain ⟨hSY, _, _, _⟩ :=
    affineRealLocus_biregularIso_of_closedImmersion (X := X) (Y := Y) i
      (defaultAffineCoordPresentation Y) Q
  have hS_eq_sdiff :
      S = Q.locus \ {x | ∃ q : Variety.Point Y.val,
        (affinePointLocusEquiv X Q (Variety.pointMap i q)).val = x} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(affinePointLocusEquiv X Q (Variety.pointMap j q)).property, ?_⟩
      rintro ⟨r, hr⟩
      have heq_pt : Variety.pointMap i r = Variety.pointMap j q :=
        (affinePointLocusEquiv X Q).injective (Subtype.ext hr)
      have hmemj : (Variety.pointMap j q).val (default : PrimeSpectrum k) ∈ Set.range j.hom :=
        ⟨q.val (default : PrimeSpectrum k), rfl⟩
      rw [hcomp] at hmemj
      apply hmemj
      rw [← heq_pt]
      exact ⟨r.val (default : PrimeSpectrum k), rfl⟩
    · rintro ⟨hxQ, hnotY⟩
      let p : Variety.Point X.val := (affinePointLocusEquiv X Q).symm ⟨x, hxQ⟩
      have hp_val : (affinePointLocusEquiv X Q p).val = x :=
        congrArg Subtype.val ((affinePointLocusEquiv X Q).apply_symm_apply ⟨x, hxQ⟩)
      rcases hsum : (Variety.pointClosedOpenEquiv i j hcomp).symm p with r | q
      · exfalso
        apply hnotY
        refine ⟨r, ?_⟩
        have hr : Variety.pointMap i r = p := by
          have h := (Variety.pointClosedOpenEquiv i j hcomp).apply_symm_apply p
          rw [hsum] at h
          simpa using h
        rw [hr, hp_val]
      · refine ⟨q, ?_⟩
        have hq : Variety.pointMap j q = p := by
          have h := (Variety.pointClosedOpenEquiv i j hcomp).apply_symm_apply p
          rw [hsum] at h
          simpa using h
        rw [hq, hp_val]
  have hS : RealConstructible.IsAlgConstructible S := by
    rw [hS_eq_sdiff]
    exact Q.locus_isAlgConstructible.sdiff hSY
  have hSQ : S ⊆ Q.locus := by
    rw [hS_eq_sdiff]
    exact Set.sdiff_subset
  have hj_inj : Function.Injective (Variety.pointMap j) :=
    Variety.pointMap_injective_of_immersion j
  let eqv : P.locus ≃ S :=
    { toFun := fun z =>
        ⟨(affinePointLocusEquiv X Q
            (Variety.pointMap j ((affinePointLocusEquiv Z P).symm z))).val,
          ⟨(affinePointLocusEquiv Z P).symm z, rfl⟩⟩
      invFun := fun x => affinePointLocusEquiv Z P (Classical.choose x.property)
      left_inv := fun z => by
        let q₀ := (affinePointLocusEquiv Z P).symm z
        let q₁ := Classical.choose (⟨q₀, rfl⟩ :
          (affinePointLocusEquiv X Q (Variety.pointMap j q₀)).val ∈ S)
        have hq₁ : (affinePointLocusEquiv X Q (Variety.pointMap j q₁)).val =
            (affinePointLocusEquiv X Q (Variety.pointMap j q₀)).val :=
          Classical.choose_spec (⟨q₀, rfl⟩ :
            (affinePointLocusEquiv X Q (Variety.pointMap j q₀)).val ∈ S)
        have hq_eq : q₁ = q₀ :=
          hj_inj ((affinePointLocusEquiv X Q).injective (Subtype.ext hq₁))
        change affinePointLocusEquiv Z P q₁ = z
        rw [hq_eq]
        exact (affinePointLocusEquiv Z P).apply_symm_apply z
      right_inv := fun x => by
        apply Subtype.ext
        let q₁ := Classical.choose x.property
        have hq₁ : (affinePointLocusEquiv X Q (Variety.pointMap j q₁)).val = x.val :=
          Classical.choose_spec x.property
        change (affinePointLocusEquiv X Q
          (Variety.pointMap j ((affinePointLocusEquiv Z P).symm
            (affinePointLocusEquiv Z P q₁)))).val = x.val
        rw [(affinePointLocusEquiv Z P).symm_apply_apply, hq₁] }
  have hreg_fwd : RealConstructible.Regular P.locus (fun z => (eqv z).val) := by
    apply (P.algHom_regular Q (affineAlgebraMap j)).congr
    intro z
    change Q.coords ((P.pointEquiv.symm z).comp (affineAlgebraMap j)) =
      (affinePointLocusEquiv X Q
        (Variety.pointMap j ((affinePointLocusEquiv Z P).symm z))).val
    dsimp only [affinePointLocusEquiv, Equiv.trans_apply, Equiv.symm_trans_apply,
      FiniteAffinePresentation.pointEquiv_apply_val]
    rw [affinePointEquiv_map, (affinePointEquiv Z.val).apply_symm_apply]
  have hreg_bwd : RealConstructible.Regular S (fun x => (eqv.symm x).val) := by
    intro x
    let p₀ : Variety.Point Z.val := Classical.choose x.property
    have hp₀ : (affinePointLocusEquiv X Q (Variety.pointMap j p₀)).val = x.val :=
      Classical.choose_spec x.property
    obtain ⟨f, hf_ne, hfrac⟩ := affineOpenImmersion_local_fraction j p₀
    obtain ⟨d, hd⟩ := Q.surjective f
    choose a m ham using fun l : Fin P.arity => hfrac (P.quotient (MvPolynomial.X l))
    choose num hnum using fun l : Fin P.arity => Q.surjective (a l)
    refine ⟨d, ?_, num, fun l => d ^ m l, ?_⟩
    · rw [← hp₀]
      change MvPolynomial.eval (Q.coords (affinePointEquiv X.val (Variety.pointMap j p₀))) d ≠ 0
      rw [Q.eval_coords, hd]
      exact hf_ne
    · intro y hyd l
      let p : Variety.Point Z.val := Classical.choose y.property
      have hp : (affinePointLocusEquiv X Q (Variety.pointMap j p)).val = y.val :=
        Classical.choose_spec y.property
      have hα_d : affinePointEquiv Z.val p (affineAlgebraMap j f) = MvPolynomial.eval y.val d := by
        rw [← hp]
        change affinePointEquiv Z.val p (affineAlgebraMap j f) =
          MvPolynomial.eval (Q.coords (affinePointEquiv X.val (Variety.pointMap j p))) d
        rw [Q.eval_coords, hd, affinePointEquiv_map]
        rfl
      have hα_a : affinePointEquiv Z.val p (affineAlgebraMap j (a l)) =
          MvPolynomial.eval y.val (num l) := by
        rw [← hp]
        change affinePointEquiv Z.val p (affineAlgebraMap j (a l)) =
          MvPolynomial.eval (Q.coords (affinePointEquiv X.val (Variety.pointMap j p))) (num l)
        rw [Q.eval_coords, hnum l, affinePointEquiv_map]
        rfl
      have hpow_ne : MvPolynomial.eval y.val (d ^ m l) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero (m l) hyd
      refine ⟨hpow_ne, ?_⟩
      have heq_mul := congrArg (affinePointEquiv Z.val p) (ham l)
      rw [map_mul, map_pow, hα_a, hα_d] at heq_mul
      have hl_val : (eqv.symm y).val l = affinePointEquiv Z.val p (P.quotient (MvPolynomial.X l)) :=
        rfl
      dsimp only
      rw [hl_val, map_pow]
      exact (eq_div_iff_mul_eq (pow_ne_zero (m l) hyd)).mpr (by rw [mul_comm, ← heq_mul])
  refine ⟨hS, hSQ, ⟨eqv, hreg_fwd, hreg_bwd⟩, fun q => ?_⟩
  change (affinePointLocusEquiv X Q
    (Variety.pointMap j ((affinePointLocusEquiv Z P).symm
      (affinePointLocusEquiv Z P q)))).val = _
  rw [(affinePointLocusEquiv Z P).symm_apply_apply]

/-- Closed-open scissors on affine varieties translate into additivity of real-locus classes in
`RealConstructible.K k`. -/
theorem affineRealLocus_scissor {X Y Z : Variety.AffineObject k}
    (h : Variety.ClosedOpen X.val Y.val Z.val) :
    RealConstructible.cls (defaultAffineRealLocus X) =
      RealConstructible.cls (defaultAffineRealLocus Y) +
        RealConstructible.cls (defaultAffineRealLocus Z) := by
  obtain ⟨i, j, hi, hj, hcomp⟩ := h
  let P_X := defaultAffineCoordPresentation X
  let P_Y := defaultAffineCoordPresentation Y
  let P_Z := defaultAffineCoordPresentation Z
  obtain ⟨hSY, hSYX, eY, _⟩ := affineRealLocus_biregularIso_of_closedImmersion i P_Y P_X
  obtain ⟨hSZ, hSZX, eZ, _⟩ := affineRealLocus_biregularIso_of_openImmersion j P_Z P_X
  let SY : Set (Fin P_X.arity → k) :=
    {x | ∃ q : Variety.Point Y.val,
      (affinePointLocusEquiv X P_X (Variety.pointMap i q)).val = x}
  let SZ : Set (Fin P_X.arity → k) :=
    {x | ∃ q : Variety.Point Z.val,
      (affinePointLocusEquiv X P_X (Variety.pointMap j q)).val = x}
  have hinter : P_X.object.domain ∩ SY = SY := Set.inter_eq_right.mpr hSYX
  have hsdiff : P_X.object.domain \ SY = SZ := by
    ext x
    constructor
    · rintro ⟨hx, hnotY⟩
      let p : Variety.Point X.val := (affinePointLocusEquiv X P_X).symm ⟨x, hx⟩
      have hp : (affinePointLocusEquiv X P_X p).val = x :=
        congrArg Subtype.val ((affinePointLocusEquiv X P_X).apply_symm_apply ⟨x, hx⟩)
      rcases hsum : (Variety.pointClosedOpenEquiv i j hcomp).symm p with r | q
      · exfalso
        apply hnotY
        refine ⟨r, ?_⟩
        have hr : Variety.pointMap i r = p := by
          have hh := (Variety.pointClosedOpenEquiv i j hcomp).apply_symm_apply p
          rw [hsum] at hh
          simpa using hh
        rw [hr, hp]
      · refine ⟨q, ?_⟩
        have hq : Variety.pointMap j q = p := by
          have hh := (Variety.pointClosedOpenEquiv i j hcomp).apply_symm_apply p
          rw [hsum] at hh
          simpa using hh
        rw [hq, hp]
    · rintro ⟨q, rfl⟩
      refine ⟨(affinePointLocusEquiv X P_X (Variety.pointMap j q)).property, ?_⟩
      rintro ⟨r, hr⟩
      have heq_pt : Variety.pointMap i r = Variety.pointMap j q :=
        (affinePointLocusEquiv X P_X).injective (Subtype.ext hr)
      have hmemj : (Variety.pointMap j q).val (default : PrimeSpectrum k) ∈ Set.range j.hom :=
        ⟨q.val (default : PrimeSpectrum k), rfl⟩
      rw [hcomp] at hmemj
      apply hmemj
      rw [← heq_pt]
      exact ⟨r.val (default : PrimeSpectrum k), rfl⟩
  change RealConstructible.cls P_X.object =
    RealConstructible.cls P_Y.object + RealConstructible.cls P_Z.object
  rw [RealConstructible.cls_cut P_X.object SY hSY]
  congr 1
  · exact (RealConstructible.cls_biregular
      (eY.trans (RealConstructible.BiregularIso.ofEqDomain hSY
        (P_X.object.inter SY hSY).constructible hinter.symm))).symm
  · exact (RealConstructible.cls_biregular
      (eZ.trans (RealConstructible.BiregularIso.ofEqDomain hSZ
        (P_X.object.sdiff SY hSY).constructible hsdiff.symm))).symm

/-- The `Variety.AffineInvariant` assigning to each affine variety over `k` the class of its
`k`-point locus in `RealConstructible.K k`. -/
def pointsBCRAffineInvariant (k : Type) [Field k] :
    Variety.AffineInvariant k (RealConstructible.K k) where
  toFun X := RealConstructible.cls (defaultAffineRealLocus X)
  iso {X Y} e := RealConstructible.cls_biregular
    (affineRealLocus_biregularIso_of_iso e
      (defaultAffineCoordPresentation X) (defaultAffineCoordPresentation Y))
  empty := by
    apply RealConstructible.cls_of_isEmpty
    refine ⟨fun x => ?_⟩
    exact (Variety.emptyObject_point_isEmpty k).false
      ((affinePointLocusEquiv (Variety.affineEmptyObject k)
        (defaultAffineCoordPresentation (Variety.affineEmptyObject k))).symm x)
  unit := by
    let P := defaultAffineCoordPresentation (Variety.affinePointObject k)
    let p₀ : Variety.Point (Variety.pointObject k) := ⟨𝟙 (Spec (.of k)), Category.id_comp _⟩
    let x₀ : P.locus := affinePointLocusEquiv (Variety.affinePointObject k) P p₀
    apply RealConstructible.cls_singleton P.object x₀.val
    ext x
    constructor
    · intro hx
      have huniq : (⟨x, hx⟩ : P.locus) = x₀ := by
        apply (affinePointLocusEquiv (Variety.affinePointObject k) P).symm.injective
        rw [(affinePointLocusEquiv (Variety.affinePointObject k) P).symm_apply_apply]
        apply Subtype.ext
        have hprop := ((affinePointLocusEquiv (Variety.affinePointObject k) P).symm ⟨x, hx⟩).property
        simpa only [Variety.affinePointObject, Variety.pointObject, Category.comp_id] using hprop
      exact congrArg Subtype.val huniq
    · intro hx
      rw [Set.mem_singleton_iff.mp hx]
      exact x₀.property
  product X Y := RealConstructible.cls_biregular
    (affineRealLocus_biregularIso_product X Y
      (defaultAffineCoordPresentation X)
      (defaultAffineCoordPresentation Y)
      (defaultAffineCoordPresentation (Variety.affineProduct X Y))) |>.trans
      (RealConstructible.cls_product _ _)
  scissor h := affineRealLocus_scissor h

end AffineRealLoci

/-! ### Affine space `𝔸^n_k` and locally closed subvarieties realizing basic cells -/

section AffineSpaceAndCells

variable {k : Type} [Field k]

attribute [local instance] coordinateAlgebra

/-- Affine `n`-space `𝔸^n_k = Spec k[X₁, ..., Xₙ]` as a `Variety.Object k`. -/
def affineSpace (k : Type) [Field k] (n : ℕ) : Variety.Object k where
  scheme := Spec (.of (MvPolynomial (Fin n) k))
  toBase := Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))
  locally_finite_type := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  compact := inferInstance
  separated := inferInstance
  reduced := inferInstance

theorem affineSpace_isAffine (k : Type) [Field k] (n : ℕ) : IsAffine (affineSpace k n).scheme :=
  inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin n) k))))

attribute [local instance] affineSpace_isAffine

/-- Affine `n`-space bundled as a `Variety.AffineObject k`. -/
def affineSpaceAffine (k : Type) [Field k] (n : ℕ) : Variety.AffineObject k :=
  ⟨affineSpace k n, affineSpace_isAffine k n⟩

/-- Canonical `k`-algebra isomorphism `k[X₁, ..., Xₙ] ≃ₐ[k] Γ(𝔸^n_k, ⊤)`. -/
def affineSpaceCoordEquiv (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k ≃ₐ[k] Γ((affineSpace k n).scheme, ⊤) :=
  let eRing : MvPolynomial (Fin n) k ≃+* Γ((affineSpace k n).scheme, ⊤) :=
    Variety.AffineRealDescent.commRingCatIsoToRingEquiv
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).symm
  { eRing with
    commutes' := fun c => by
      have hnat :
          CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)) ≫
              (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv =
            (Scheme.ΓSpecIso (.of k)).inv ≫ (affineSpace k n).toBase.appTop :=
        Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))
      exact congrArg (fun m : CommRingCat.of k ⟶ Γ((affineSpace k n).scheme, ⊤) => m c) hnat }

/-- The canonical polynomial presentation of `𝔸^n_k` with zero equations and locus `Set.univ`. -/
def affineSpacePresentation (k : Type) [Field k] (n : ℕ) :
    AffineCoordPresentation (affineSpaceAffine k n) where
  arity := n
  quotient := (affineSpaceCoordEquiv k n).toAlgHom
  surjective := (affineSpaceCoordEquiv k n).surjective
  equations := ∅
  kernel := by
    rw [Finset.coe_empty, Ideal.span_empty]
    ext p
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    exact map_eq_zero_iff (affineSpaceCoordEquiv k n).toAlgHom (affineSpaceCoordEquiv k n).injective

theorem affineSpacePresentation_locus (k : Type) [Field k] (n : ℕ) :
    (affineSpacePresentation k n).locus = Set.univ := by
  ext x
  simp [FiniteAffinePresentation.locus, affineSpacePresentation]

/-- On `𝔸^n_k`, a `k`-point `p : Spec k ⟶ 𝔸^n_k` with coordinate tuple `x : Fin n → k` equals
`Spec.map (MvPolynomial.eval x)`. -/
theorem affineSpace_point_val_eq (n : ℕ) (p : Variety.Point (affineSpace k n)) :
    p.val =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval (affinePointLocusEquiv (affineSpaceAffine k n)
          (affineSpacePresentation k n) p).val)) := by
  let x : Fin n → k :=
    (affinePointLocusEquiv (affineSpaceAffine k n) (affineSpacePresentation k n) p).val
  have h1 : Spec.map (CommRingCat.ofHom (affinePointEquiv (affineSpace k n) p).toRingHom) =
      p.val ≫ (affineSpace k n).scheme.isoSpec.hom :=
    specMap_affinePointEquiv (affineSpace k n) p
  have h2 :
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv ≫
          CommRingCat.ofHom (affinePointEquiv (affineSpace k n) p).toRingHom =
        CommRingCat.ofHom (MvPolynomial.eval x) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro f
    exact ((affineSpacePresentation k n).eval_coords (affinePointEquiv (affineSpace k n) p) f).symm
  have hinv : (affineSpace k n).scheme.isoSpec.inv =
      Spec.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv :=
    Scheme.isoSpec_Spec_inv (.of (MvPolynomial (Fin n) k))
  calc
    p.val = p.val ≫ (affineSpace k n).scheme.isoSpec.hom ≫ (affineSpace k n).scheme.isoSpec.inv := by
      rw [Iso.hom_inv_id, Category.comp_id]
    _ = (p.val ≫ (affineSpace k n).scheme.isoSpec.hom) ≫
          Spec.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv := by
      rw [Category.assoc, hinv]
    _ = Spec.map (CommRingCat.ofHom (affinePointEquiv (affineSpace k n) p).toRingHom) ≫
          Spec.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv := by
      rw [h1]
    _ = Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by
      rw [← Spec.map_comp, h2]

/-- The affine locally closed subvariety `V(A) ∩ D(g)` of `𝔸^n_k` realizing the basic polynomial
cell `RealConstructible.basicCell A g`. -/
def basicCellVariety {n : ℕ}
    (A : Finset (MvPolynomial (Fin n) k)) (g : MvPolynomial (Fin n) k) :
    Variety.AffineObject k :=
  let Z : Closeds (affineSpace k n).scheme :=
    ⟨PrimeSpectrum.zeroLocus (A : Set (MvPolynomial (Fin n) k)),
      PrimeSpectrum.isClosed_zeroLocus _⟩
  let U : (affineSpace k n).scheme.Opens :=
    (affineSpace k n).scheme.basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv g)
  have hU : IsAffineOpen U :=
    (isAffineOpen_top (affineSpace k n).scheme).basicOpen _
  Variety.AffinePresentation.closedInterAffineOpen (affineSpaceAffine k n) Z U hU

/-- The canonical immersion `basicCellVariety A g ⟶ 𝔸^n_k`. -/
def basicCellInclusion {n : ℕ}
    (A : Finset (MvPolynomial (Fin n) k)) (g : MvPolynomial (Fin n) k) :
    Variety.Morphism (basicCellVariety A g).val (affineSpace k n) :=
  let Z : Closeds (affineSpace k n).scheme :=
    ⟨PrimeSpectrum.zeroLocus (A : Set (MvPolynomial (Fin n) k)),
      PrimeSpectrum.isClosed_zeroLocus _⟩
  let U : (affineSpace k n).scheme.Opens :=
    (affineSpace k n).scheme.basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv g)
  have hU : IsAffineOpen U :=
    (isAffineOpen_top (affineSpace k n).scheme).basicOpen _
  Variety.AffinePresentation.closedInterAffineOpenInclusion (affineSpaceAffine k n) Z U hU

theorem basicCellInclusion_isImmersion {n : ℕ}
    (A : Finset (MvPolynomial (Fin n) k)) (g : MvPolynomial (Fin n) k) :
    IsImmersion (basicCellInclusion A g).hom :=
  Variety.AffinePresentation.closedInterAffineOpenInclusion_isImmersion
    (affineSpaceAffine k n) _ _ _

/-- The `k`-point locus of `basicCellVariety A g` is biregularly isomorphic to
`RealConstructible.basicCell A g`. -/
theorem basicCellVariety_biregularIso {n : ℕ}
    (A : Finset (MvPolynomial (Fin n) k)) (g : MvPolynomial (Fin n) k) :
    Nonempty (RealConstructible.BiregularIso
      (defaultAffineRealLocus (basicCellVariety A g))
      ⟨n, RealConstructible.basicCell A g, RealConstructible.isAlgConstructible_basicCell A g⟩) := by
  let Z : Closeds (affineSpace k n).scheme :=
    ⟨PrimeSpectrum.zeroLocus (A : Set (MvPolynomial (Fin n) k)),
      PrimeSpectrum.isClosed_zeroLocus _⟩
  let U : (affineSpace k n).scheme.Opens :=
    (affineSpace k n).scheme.basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv g)
  have hU : IsAffineOpen U :=
    (isAffineOpen_top (affineSpace k n).scheme).basicOpen _
  let Zaff : Variety.AffineObject k :=
    Variety.AffinePresentation.closedAffine (affineSpaceAffine k n) Z
  let i : Variety.Morphism Zaff.val (affineSpace k n) :=
    Variety.closedInclusion (affineSpace k n) Z
  have hi_cl : IsClosedImmersion i.hom :=
    Variety.closedInclusion_isClosedImmersion (affineSpace k n) Z
  let V : Zaff.val.scheme.Opens := i.hom ⁻¹ᵁ U
  let j : Variety.Morphism (basicCellVariety A g).val Zaff.val :=
    Variety.openInclusion Zaff.val V
  have hj_op : IsOpenImmersion j.hom := Variety.openInclusion_isOpenImmersion Zaff.val V
  let P_A := affineSpacePresentation k n
  let P_Z := defaultAffineCoordPresentation Zaff
  let P_W := defaultAffineCoordPresentation (basicCellVariety A g)
  obtain ⟨hSZ, hSZsub, eZ, heZ⟩ :=
    affineRealLocus_biregularIso_of_closedImmersion (X := affineSpaceAffine k n) (Y := Zaff)
      i P_Z P_A
  obtain ⟨hSW, hSWsub, eW, heW⟩ :=
    affineRealLocus_biregularIso_of_openImmersion (X := Zaff) (Z := basicCellVariety A g)
      j P_W P_Z
  -- Show that `eZ` maps the image of `Point (basicCellVariety A g)` in `P_Z.locus` onto
  -- `RealConstructible.basicCell A g`.
  let SW : Set (Fin P_Z.arity → k) :=
    {z | ∃ q : Variety.Point (basicCellVariety A g).val,
      (affinePointLocusEquiv Zaff P_Z (Variety.pointMap j q)).val = z}
  let SZ : Set (Fin n → k) :=
    {x | ∃ r : Variety.Point Zaff.val,
      (affinePointLocusEquiv (affineSpaceAffine k n) P_A (Variety.pointMap i r)).val = x}
  have hU_eq : (U : Set (affineSpace k n).scheme) =
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (MvPolynomial (Fin n) k))) :=
    congrArg (fun W : (affineSpace k n).scheme.Opens => (W : Set (affineSpace k n).scheme))
      (AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin n) k)) g)
  have hrange_basic :
      Set.range (basicCellInclusion A g).hom =
        (Z : Set (affineSpace k n).scheme) ∩ (U : Set (affineSpace k n).scheme) :=
    Variety.AffinePresentation.closedInterAffineOpenInclusion_range
      (affineSpaceAffine k n) Z U hU
  have hpt_cell : ∀ p : Variety.Point (affineSpace k n),
      p.val (default : PrimeSpectrum k) ∈ Set.range (basicCellInclusion A g).hom ↔
        (affinePointLocusEquiv (affineSpaceAffine k n) P_A p).val ∈
          RealConstructible.basicCell A g := by
    intro p
    rw [hrange_basic, Set.mem_inter_iff, hU_eq, affineSpace_point_val_eq n p]
    let x := (affinePointLocusEquiv (affineSpaceAffine k n) P_A p).val
    change PrimeSpectrum.comap (MvPolynomial.eval x) (default : PrimeSpectrum k) ∈
        PrimeSpectrum.zeroLocus (A : Set (MvPolynomial (Fin n) k)) ∧
      PrimeSpectrum.comap (MvPolynomial.eval x) (default : PrimeSpectrum k) ∈
        PrimeSpectrum.basicOpen g ↔
      (∀ f ∈ A, MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x g ≠ 0
    have hbot : (default : PrimeSpectrum k).asIdeal = ⊥ :=
      Ideal.eq_bot_of_prime (default : PrimeSpectrum k).asIdeal
    constructor
    · rintro ⟨hzero, hnz⟩
      refine ⟨fun f hf => ?_, ?_⟩
      · have hmem : MvPolynomial.eval x f ∈ (default : PrimeSpectrum k).asIdeal :=
          hzero (Finset.mem_coe.mpr hf)
        exact Ideal.mem_bot.mp (hbot ▸ hmem)
      · intro hg0
        apply hnz
        change MvPolynomial.eval x g ∈ (default : PrimeSpectrum k).asIdeal
        rw [hg0]
        exact Ideal.zero_mem _
    · rintro ⟨hzero, hnz⟩
      refine ⟨fun f hf => ?_, ?_⟩
      · change MvPolynomial.eval x f ∈ (default : PrimeSpectrum k).asIdeal
        rw [hzero f (Finset.mem_coe.mp hf)]
        exact Ideal.zero_mem _
      · intro hgmem
        exact hnz (Ideal.mem_bot.mp (hbot ▸ hgmem))
  have hcell_sub_SZ : RealConstructible.basicCell A g ⊆ SZ := by
    intro x hx
    let p : Variety.Point (affineSpace k n) :=
      (affinePointLocusEquiv (affineSpaceAffine k n) P_A).symm
        ⟨x, by rw [affineSpacePresentation_locus]; trivial⟩
    have hp_val : (affinePointLocusEquiv (affineSpaceAffine k n) P_A p).val = x :=
      congrArg Subtype.val ((affinePointLocusEquiv (affineSpaceAffine k n) P_A).apply_symm_apply _)
    have hp_range : p.val (default : PrimeSpectrum k) ∈ Set.range (basicCellInclusion A g).hom :=
      (hpt_cell p).mpr (by rw [hp_val]; exact hx)
    have hmemZ : p.val (default : PrimeSpectrum k) ∈ Set.range i.hom := by
      rw [hrange_basic] at hp_range
      change p.val (default : PrimeSpectrum k) ∈
        Set.range (Variety.closedInclusion (affineSpace k n) Z).hom
      rw [Variety.closedInclusion_range]
      exact hp_range.1
    obtain ⟨r, hr⟩ := (Variety.mem_range_pointMap_of_immersion_iff i p).mpr hmemZ
    exact ⟨r, by rw [hr, hp_val]⟩
  have hmatch : ∀ z : P_Z.object.domain,
      z.val ∈ SW ↔ (eZ.equiv z).val ∈ RealConstructible.basicCell A g := by
    intro z
    let r : Variety.Point Zaff.val := (affinePointLocusEquiv Zaff P_Z).symm z
    have hr_eq : affinePointLocusEquiv Zaff P_Z r = z :=
      (affinePointLocusEquiv Zaff P_Z).apply_symm_apply z
    have heZ_val : (eZ.equiv z).val =
        (affinePointLocusEquiv (affineSpaceAffine k n) P_A (Variety.pointMap i r)).val := by
      rw [← hr_eq]
      exact heZ r
    rw [heZ_val, ← hpt_cell (Variety.pointMap i r)]
    have hbasic : basicCellInclusion A g = i.comp j := rfl
    have h_imm := basicCellInclusion_isImmersion A g
    rw [← Variety.mem_range_pointMap_of_immersion_iff (basicCellInclusion A g)]
    constructor
    · rintro ⟨q, hq⟩
      have hjq : Variety.pointMap j q = r := by
        apply (affinePointLocusEquiv Zaff P_Z).injective
        rw [hr_eq]
        exact Subtype.ext hq
      refine ⟨q, ?_⟩
      rw [hbasic, Variety.pointMap_comp, hjq]
    · rintro ⟨q, hq⟩
      rw [hbasic, Variety.pointMap_comp] at hq
      have hjq : Variety.pointMap j q = r :=
        Variety.pointMap_injective_of_immersion i hq
      refine ⟨q, ?_⟩
      rw [hjq, hr_eq]
  have eRestr := eZ.restrict hSW (RealConstructible.isAlgConstructible_basicCell A g)
    hSWsub hcell_sub_SZ hmatch
  exact ⟨eW.trans eRestr⟩

end AffineSpaceAndCells

end Variety.RealPointComparison

/-! ### Field-polymorphic comparison maps `pointsBCRGen` and `pointsBCRQuotGen` -/

namespace RealVariety

section GeneralField

variable {k : Type} [Field k]

/-- The ring homomorphism `Variety.K k →+* RealConstructible.K k` induced by taking `k`-points
`X ↦ X(k)` on affine charts via `Variety.affineRingEquiv k`. -/
def pointsBCRGen (k : Type) [Field k] : Variety.K k →+* RealConstructible.K k :=
  (Variety.affineLift (Variety.RealPointComparison.pointsBCRAffineInvariant k)).comp
    (Variety.affineRingEquiv k).symm.toRingHom

/-- On an affine variety `X` over `k` with any finite polynomial presentation `P` of its coordinate
algebra, `pointsBCRGen k (Variety.cls X)` equals `RealConstructible.cls P.object`. -/
theorem pointsBCRGen_cls_affine (X : Variety.AffineObject k)
    (P : Variety.RealPointComparison.AffineCoordPresentation X) :
    pointsBCRGen k (Variety.cls X.val) =
      RealConstructible.cls (Variety.RealPointComparison.AffineCoordPresentation.object P) := by
  change Variety.affineLift (Variety.RealPointComparison.pointsBCRAffineInvariant k)
    ((Variety.affineRingEquiv k).symm (Variety.cls X.val)) = _
  change Variety.affineLift (Variety.RealPointComparison.pointsBCRAffineInvariant k)
    (Variety.toAffineK k (Variety.cls X.val)) = _
  rw [Variety.toAffineK_cls_affine X, Variety.affineLift_affineCls]
  exact RealConstructible.cls_biregular
    (Variety.RealPointComparison.affineRealLocus_biregularIso_independent X
      (Variety.RealPointComparison.defaultAffineCoordPresentation X) P)

/-- On affine `n`-space `𝔸^n_k`, `pointsBCRGen k` sends `[𝔸^n_k]` to `[k^n]`. -/
theorem pointsBCRGen_cls_affineSpace (k : Type) [Field k] (n : ℕ) :
    pointsBCRGen k (Variety.cls (Variety.RealPointComparison.affineSpace k n)) =
      RealConstructible.cls (RealConstructible.affineSpaceObject k n) := by
  change pointsBCRGen k (Variety.cls (Variety.RealPointComparison.affineSpaceAffine k n).val) = _
  rw [pointsBCRGen_cls_affine (Variety.RealPointComparison.affineSpaceAffine k n)
    (Variety.RealPointComparison.affineSpacePresentation k n)]
  exact RealConstructible.cls_biregular
    (RealConstructible.BiregularIso.ofEqDomain _ _
      (Variety.RealPointComparison.affineSpacePresentation_locus k n))

/-- On the affine locally closed basic-cell subvariety `V(A) ∩ D(g)` of `𝔸^n_k`, `pointsBCRGen k`
returns the class of `RealConstructible.basicCell A g`. -/
theorem pointsBCRGen_cls_basicCellVariety {n : ℕ}
    (A : Finset (MvPolynomial (Fin n) k)) (g : MvPolynomial (Fin n) k) :
    pointsBCRGen k (Variety.cls (Variety.RealPointComparison.basicCellVariety A g).val) =
      RealConstructible.cls
        ⟨n, RealConstructible.basicCell A g,
          RealConstructible.isAlgConstructible_basicCell A g⟩ := by
  rw [pointsBCRGen_cls_affine (Variety.RealPointComparison.basicCellVariety A g)
    (Variety.RealPointComparison.defaultAffineCoordPresentation _)]
  obtain ⟨e⟩ := Variety.RealPointComparison.basicCellVariety_biregularIso A g
  exact RealConstructible.cls_biregular e

/-- Every variety over `k` without `k`-rational points maps to `0` under `pointsBCRGen k`. -/
theorem pointsBCRGen_cls_eq_zero_of_isEmpty_point (X : Variety.Object k)
    (h : IsEmpty (Variety.Point X)) :
    pointsBCRGen k (Variety.cls X) = 0 := by
  let c := Variety.defaultAffinePresentation X
  let _ := c.presentation.finite
  rw [← c.value_eq_cls]
  change pointsBCRGen k (∑ i, Variety.cls (c.presentation.piece i)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  let A : Variety.AffineObject k := ⟨c.presentation.piece i, c.affine i⟩
  rw [pointsBCRGen_cls_affine A (Variety.RealPointComparison.defaultAffineCoordPresentation A)]
  apply RealConstructible.cls_of_isEmpty
  refine ⟨fun x => ?_⟩
  let q := (Variety.RealPointComparison.affinePointLocusEquiv A
    (Variety.RealPointComparison.defaultAffineCoordPresentation A)).symm x
  exact h.false (Variety.pointMap (c.presentation.inclusion i) q)

/-- The ideal of varieties without `k`-points is contained in `RingHom.ker (pointsBCRGen k)`. -/
theorem emptyPointIdeal_le_ker_pointsBCRGen (k : Type) [Field k] :
    emptyPointIdeal k ≤ RingHom.ker (pointsBCRGen k) := by
  rw [emptyPointIdeal, Ideal.span_le]
  rintro _ ⟨X, hX, rfl⟩
  exact pointsBCRGen_cls_eq_zero_of_isEmpty_point X hX

/-- Factorization of `pointsBCRGen k` through the real-point quotient `RealVariety.K k`. -/
def pointsBCRQuotGen (k : Type) [Field k] : K k →+* RealConstructible.K k :=
  lift (pointsBCRGen k) pointsBCRGen_cls_eq_zero_of_isEmpty_point

@[simp]
theorem pointsBCRQuotGen_realPoints (k : Type) [Field k] (z : Variety.K k) :
    pointsBCRQuotGen k (realPoints k z) = pointsBCRGen k z := rfl

@[simp]
theorem pointsBCRQuotGen_cls (X : Variety.Object k) :
    pointsBCRQuotGen k (cls X) = pointsBCRGen k (Variety.cls X) := rfl

/-- `pointsBCRGen k : Variety.K k →+* RealConstructible.K k` is surjective: every algebraically
constructible set is a finite disjoint union of `k`-point loci of locally closed subvarieties of
`𝔸^n_k`. -/
theorem pointsBCRGen_surjective (k : Type) [Field k] :
    Function.Surjective (pointsBCRGen k) := by
  apply RealConstructible.surjective_of_cls_mem_range
  intro X
  obtain ⟨ι, hfin, A, g, hsub, hdisj, hcov⟩ :=
    RealConstructible.exists_basicCell_partition X.constructible
  let P : RealConstructible.ConstructiblePartition X :=
    { index := ι
      finite := hfin
      piece := fun i => RealConstructible.basicCell (A i) (g i)
      constructible := fun i => RealConstructible.isAlgConstructible_basicCell (A i) (g i)
      subset := hsub
      disjoint := hdisj
      cover := hcov }
  let _ := hfin
  rw [RealConstructible.cls_partition X P]
  refine ⟨∑ i : ι, Variety.cls (Variety.RealPointComparison.basicCellVariety (A i) (g i)).val, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => pointsBCRGen_cls_basicCellVariety (A i) (g i)

/-- The factored homomorphism `pointsBCRQuotGen k : RealVariety.K k →+* RealConstructible.K k`
is surjective. -/
theorem pointsBCRQuotGen_surjective (k : Type) [Field k] :
    Function.Surjective (pointsBCRQuotGen k) := by
  intro y
  obtain ⟨z, rfl⟩ := pointsBCRGen_surjective k y
  exact ⟨realPoints k z, rfl⟩

end GeneralField

end RealVariety

/-! ### Paper-level specialization to `k = ℝ` and `[Fichou, Corollary 1.11]` -/

/-- The ring homomorphism `K Var_ℝ →+* RealConstructible.K ℝ` induced by taking real points
`X ↦ X(ℝ)`.

Formalizes the homomorphism taking real points in Section 3.2 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

Difference from the paper's wording: the target `K RVar` is modeled here by the positive scissor
ring `RealConstructible.K ℝ` of algebraically constructible subsets of `ℝ^n` modulo piecewise
biregular isomorphisms and constructible cuts. -/
def pointsBCR : KVarR →+* RealConstructible.K ℝ :=
  RealVariety.pointsBCRGen ℝ

/-- Explicit evaluation of `pointsBCR` on an affine variety over `ℝ` via any finite polynomial
embedding `P` of its coordinate algebra. -/
theorem pointsBCR_cls_affine (X : Variety.AffineObject ℝ)
    (P : Variety.RealPointComparison.AffineCoordPresentation X) :
    pointsBCR (Variety.cls X.val) =
      RealConstructible.cls (Variety.RealPointComparison.AffineCoordPresentation.object P) :=
  RealVariety.pointsBCRGen_cls_affine X P

/-- Every variety over `ℝ` without real points maps to `0` under `pointsBCR`. -/
theorem pointsBCR_cls_eq_zero_of_isEmpty_point (X : Variety.Object ℝ)
    (h : IsEmpty (Variety.Point X)) :
    pointsBCR (Variety.cls X) = 0 :=
  RealVariety.pointsBCRGen_cls_eq_zero_of_isEmpty_point X h

/-- The ideal of varieties over `ℝ` without real points lies in `RingHom.ker pointsBCR`. -/
theorem emptyPointIdeal_le_ker_pointsBCR :
    RealVariety.emptyPointIdeal ℝ ≤ RingHom.ker pointsBCR :=
  RealVariety.emptyPointIdeal_le_ker_pointsBCRGen ℝ

/-- Factorization of `pointsBCR : K Var_ℝ →+* RealConstructible.K ℝ` through the quotient ring
`KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ`. -/
def pointsBCRQuot : KRVar →+* RealConstructible.K ℝ :=
  RealVariety.pointsBCRQuotGen ℝ

@[simp]
theorem pointsBCRQuot_XiR (z : KVarR) : pointsBCRQuot (XiR z) = pointsBCR z := rfl

@[simp]
theorem pointsBCRQuot_XiR_cls (X : Variety.Object ℝ) :
    pointsBCRQuot (XiR (Variety.cls X)) = pointsBCR (Variety.cls X) := rfl

/-- The real-points map `pointsBCR : K Var_ℝ →+* RealConstructible.K ℝ` is a surjective ring
homomorphism.

This is proved unconditionally by decomposing every algebraically constructible subset of `ℝ^n`
into finitely many disjoint locally closed basic cells `V(A) ∩ D(g)` and realizing each cell as
the real locus of an affine locally closed subvariety of `𝔸^n_ℝ`. -/
theorem real_points_surjective_hom : Function.Surjective pointsBCR :=
  RealVariety.pointsBCRGen_surjective ℝ

/-- The factored comparison homomorphism `pointsBCRQuot : KRVar →+* RealConstructible.K ℝ` is
unconditionally surjective. -/
theorem pointsBCRQuot_surjective : Function.Surjective pointsBCRQuot :=
  RealVariety.pointsBCRQuotGen_surjective ℝ

/-- Named literature hypothesis isolating the nontrivial kernel inclusion of
`[Fichou, Corollary 1.11]` (G. Fichou, *On Grothendieck rings and algebraically constructible
functions*, Math. Ann. 369 (2017), 761–795, Corollary 1.11).

Both surjectivity (`real_points_surjective_hom`) and the easy inclusion
`RealVariety.emptyPointIdeal ℝ ≤ RingHom.ker pointsBCR` (`emptyPointIdeal_le_ker_pointsBCR`) are
proved unconditionally in this file; only the reverse inclusion
`RingHom.ker pointsBCR ≤ RealVariety.emptyPointIdeal ℝ` (lifting piecewise biregular isomorphisms
of real loci to scissor relations in `K Var_ℝ` modulo varieties without real points) is taken from
`[Fichou, Corollary 1.11]`. -/
structure GFMACorollary111 : Prop where
  /-- Reverse kernel inclusion from `[Fichou, Corollary 1.11]`: every element of `K Var_ℝ` whose
  image in `RealConstructible.K ℝ` vanishes lies in the ideal generated by varieties without real
  points. -/
  kernel : RingHom.ker pointsBCR ≤ RealVariety.emptyPointIdeal ℝ

/-- The kernel of the real-points homomorphism `pointsBCR : K Var_ℝ →+* RealConstructible.K ℝ`
equals the ideal generated by the classes of varieties over `ℝ` without real points, assuming
`GFMACorollary111`.

Formalizes the kernel statement in Section 3.2 of *Motivic integration and Milnor fiber*.

Difference from the paper's wording: the reverse inclusion
`RingHom.ker pointsBCR ≤ RealVariety.emptyPointIdeal ℝ` is taken via the explicit named literature
hypothesis `h : GFMACorollary111`; the inclusion `RealVariety.emptyPointIdeal ℝ ≤ RingHom.ker pointsBCR`
and surjectivity (`real_points_surjective_hom`) are proved unconditionally. -/
theorem real_points_kernel (h : GFMACorollary111) :
    RingHom.ker pointsBCR = RealVariety.emptyPointIdeal ℝ :=
  le_antisymm h.kernel emptyPointIdeal_le_ker_pointsBCR

/-- Under `GFMACorollary111`, the comparison homomorphism
`pointsBCRQuot : KRVar →+* RealConstructible.K ℝ` is injective. -/
theorem pointsBCRQuot_injective (h : GFMACorollary111) :
    Function.Injective pointsBCRQuot := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := XiR_surjective x
  obtain ⟨b, rfl⟩ := XiR_surjective y
  have hmem : a - b ∈ RingHom.ker pointsBCR := by
    change pointsBCR (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  have hmem' : a - b ∈ RealVariety.emptyPointIdeal ℝ := h.kernel hmem
  have hzero : XiR (a - b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem'
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

/-- Ring isomorphism `KRVar ≃+* RealConstructible.K ℝ` identifying the quotient presentation
`KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ` with the independent Bochnak–Coste–Roy
presentation `RealConstructible.K ℝ`, conditional on `GFMACorollary111`.

Formalizes the identification of the quotient with `K RVar` from Section 3.2 of
*Motivic integration and Milnor fiber*. -/
def bcrEquiv (h : GFMACorollary111) : KRVar ≃+* RealConstructible.K ℝ :=
  RingEquiv.ofBijective pointsBCRQuot ⟨pointsBCRQuot_injective h, pointsBCRQuot_surjective⟩

@[simp]
theorem bcrEquiv_XiR (h : GFMACorollary111) (z : KVarR) :
    bcrEquiv h (XiR z) = pointsBCR z := rfl

@[simp]
theorem bcrEquiv_XiR_cls (h : GFMACorollary111) (X : Variety.Object ℝ) :
    bcrEquiv h (XiR (Variety.cls X)) = pointsBCR (Variety.cls X) := rfl

/-! ### Examples -/

namespace Variety.RealPointComparison

/-- The empty variety over `ℝ` maps to `0` under `pointsBCR`. -/
theorem pointsBCR_emptyObject :
    pointsBCR (Variety.cls (Variety.emptyObject ℝ)) = 0 := by
  rw [Variety.cls_emptyObject, map_zero]

/-- The point variety `Spec ℝ` maps to `1` under `pointsBCR`. -/
theorem pointsBCR_pointObject :
    pointsBCR (Variety.cls (Variety.pointObject ℝ)) = 1 := by
  rw [Variety.cls_pointObject, map_one]

/-- `Spec ℂ` viewed as a variety over `ℝ` has no real points and maps to `0` under `pointsBCR`. -/
theorem pointsBCR_specComplexOverReal :
    pointsBCR (Variety.cls Variety.RealPointQuotient.specComplexOverReal) = 0 :=
  pointsBCR_cls_eq_zero_of_isEmpty_point
    Variety.RealPointQuotient.specComplexOverReal
    Variety.RealPointQuotient.specComplexOverReal_point_isEmpty

/-- The real affine line `𝔸^1_ℝ` maps to the class of `ℝ^1` in `RealConstructible.K ℝ`. -/
theorem pointsBCR_affineLine :
    pointsBCR (Variety.cls (affineSpace ℝ 1)) =
      RealConstructible.cls (RealConstructible.affineSpaceObject ℝ 1) :=
  RealVariety.pointsBCRGen_cls_affineSpace ℝ 1

end Variety.RealPointComparison

end MotivicMilnor.Section3
