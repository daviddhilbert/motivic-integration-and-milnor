import MilnorSection3.Variety.Scissors
import MilnorSection3.Variety.RealStructure

/-!
# Base change of varieties and Remark 3.24

Extension of scalars is implemented as a reduced fibre product. Its compatibility with products
and closed-open decompositions supplies the Grothendieck-ring map used in Remark 3.24 of the paper.
Reduction allows these constructions over arbitrary fields, including the characteristic-zero
fields in the remark.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3.Variety

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]

/-- The scalar extension of a variety, as used in Remark 3.24. The underlying scheme is the
reduced pullback of its structure map along the map of spectra of the fields. -/
def baseChange (X : Object k) : Object K := by
  letI : LocallyOfFiniteType X.toBase := X.locally_finite_type
  letI : IsSeparated X.toBase := X.separated
  letI : QuasiCompact X.toBase := X.quasiCompact_toBase
  exact
    { scheme := reducedPullback X.toBase (Spec.algebraMap k K)
      toBase := reducedPullbackSnd X.toBase (Spec.algebraMap k K)
      locally_finite_type := RealStructure.reducedPullbackSnd_locallyOfFiniteType _ _
      compact := Products.reducedPullback_compactSpace _ _
      separated := RealStructure.reducedPullbackSnd_isSeparated _ _
      reduced := reducedPullback_isReduced _ _ }

/-- The projection from the scalar extension in Remark 3.24 to the original variety. -/
def baseChangeFst (X : Object k) : (baseChange K X).scheme ⟶ X.scheme :=
  reducedPullbackFst X.toBase (Spec.algebraMap k K)

namespace BaseChangeGeometry

@[reassoc]
theorem condition (X : Object k) :
    baseChangeFst K X ≫ X.toBase = (baseChange K X).toBase ≫ Spec.algebraMap k K :=
  reducedPullback_condition _ _

theorem hom_ext {W : Scheme.{0}} {X : Object k} (f g : W ⟶ (baseChange K X).scheme)
    (hfst : f ≫ baseChangeFst K X = g ≫ baseChangeFst K X)
    (hsnd : f ≫ (baseChange K X).toBase = g ≫ (baseChange K X).toBase) :
    f = g :=
  reducedPullback_hom_ext _ _ f g hfst hsnd

/-- A reduced scheme over the extension field maps to the base change whenever its map to
the original variety commutes with the maps to the original base. -/
def liftToBaseChange {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W] {X : Object k}
    (a : W ⟶ X.scheme) (b : W ⟶ Spec (.of K)) (h : a ≫ X.toBase = b ≫ Spec.algebraMap k K) :
    W ⟶ (baseChange K X).scheme :=
  reducedPullbackLift _ _ a b h

@[reassoc (attr := simp)]
theorem lift_fst {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W] {X : Object k}
    (a : W ⟶ X.scheme) (b : W ⟶ Spec (.of K)) (h : a ≫ X.toBase = b ≫ Spec.algebraMap k K) :
    liftToBaseChange K a b h ≫ baseChangeFst K X = a :=
  reducedPullbackLift_fst _ _ _ _ _

@[reassoc (attr := simp)]
theorem lift_toBase {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W] {X : Object k}
    (a : W ⟶ X.scheme) (b : W ⟶ Spec (.of K)) (h : a ≫ X.toBase = b ≫ Spec.algebraMap k K) :
    liftToBaseChange K a b h ≫ (baseChange K X).toBase = b :=
  reducedPullbackLift_snd _ _ _ _ _

end BaseChangeGeometry

open BaseChangeGeometry

/-- The points of the scalar extension in Remark 3.24 agree with the extension-field points
of the original variety. -/
def baseChangePointEquiv (X : Object k) :
    Point (baseChange K X) ≃ FieldPoint X K where
  toFun p := ⟨p.val ≫ baseChangeFst K X, by
    rw [Category.assoc, condition, ← Category.assoc, p.property, Category.id_comp]⟩
  invFun p :=
    ⟨liftToBaseChange K p.val (𝟙 _) (by simpa only [Category.id_comp] using p.property),
      lift_toBase K _ _ _⟩
  left_inv p := by
    apply Subtype.ext
    apply BaseChangeGeometry.hom_ext K
    · exact lift_fst K _ _ _
    · exact (lift_toBase K _ _ _).trans p.property.symm
  right_inv p := Subtype.ext (lift_fst K _ _ _)

/-- Extension of a morphism of varieties along the field extension in Remark 3.24. -/
def baseChangeMap {X Y : Object k} (f : Morphism X Y) :
    Morphism (baseChange K X) (baseChange K Y) where
  hom := reducedPullbackMap X.toBase (Spec.algebraMap k K) Y.toBase (Spec.algebraMap k K)
    f.hom (𝟙 _) f.overBase.symm (Category.id_comp _).symm
  overBase := (reducedPullbackMap_snd _ _ _ _ f.hom (𝟙 _) f.overBase.symm
    (Category.id_comp _).symm).trans (Category.comp_id _)

namespace BaseChangeGeometry

@[reassoc (attr := simp)]
theorem map_fst {X Y : Object k} (f : Morphism X Y) :
    (baseChangeMap K f).hom ≫ baseChangeFst K Y = baseChangeFst K X ≫ f.hom :=
  reducedPullbackMap_fst _ _ _ _ f.hom (𝟙 _) f.overBase.symm (Category.id_comp _).symm

@[simp]
theorem map_id (X : Object k) : baseChangeMap K (Morphism.id X) = Morphism.id (baseChange K X) := by
  apply Morphism.ext
  apply BaseChangeGeometry.hom_ext K
  · simp
  · simp

@[simp]
theorem map_comp {X Y Z : Object k} (f : Morphism X Y) (g : Morphism Y Z) :
    baseChangeMap K (g.comp f) = (baseChangeMap K g).comp (baseChangeMap K f) := by
  apply Morphism.ext
  apply BaseChangeGeometry.hom_ext K
  · simp
  · simp

end BaseChangeGeometry

/-- Isomorphisms of varieties extend through the field extension in Remark 3.24. -/
def baseChangeIso {X Y : Object k} (e : Iso X Y) : Iso (baseChange K X) (baseChange K Y) where
  iso :=
    { hom := (baseChangeMap K e.toMorphism).hom
      inv := (baseChangeMap K e.invMorphism).hom
      hom_inv_id := by
        change ((baseChangeMap K e.invMorphism).comp (baseChangeMap K e.toMorphism)).hom = _
        rw [← map_comp, e.invMorphism_comp_toMorphism, map_id, Morphism.id_hom]
      inv_hom_id := by
        change ((baseChangeMap K e.toMorphism).comp (baseChangeMap K e.invMorphism)).hom = _
        rw [← map_comp, e.toMorphism_comp_invMorphism, map_id, Morphism.id_hom] }
  overBase := (baseChangeMap K e.toMorphism).overBase

/-- The empty variety stays empty under the scalar extension in Remark 3.24. -/
def baseChangeEmptyIso : Iso (baseChange K (emptyObject k)) (emptyObject K) := by
  letI := emptyObject_isEmpty k
  exact isoEmptyOfIsEmpty _ (Function.isEmpty (baseChangeFst K (emptyObject k)))

/-- The point variety extends to the point variety over the larger field in Remark 3.24. -/
def baseChangePointIso : Iso (baseChange K (pointObject k)) (pointObject K) := by
  let X := pointObject k
  let f : (baseChange K X).scheme ⟶ Spec (.of K) := (baseChange K X).toBase
  let g : Spec (.of K) ⟶ (baseChange K X).scheme :=
    liftToBaseChange K (X := X) (Spec.algebraMap k K) (𝟙 _) (by
      change Spec.algebraMap k K ≫ 𝟙 _ = 𝟙 _ ≫ Spec.algebraMap k K
      simp)
  have hg : g ≫ f = 𝟙 _ := lift_toBase K _ _ _
  have hf : f ≫ Spec.algebraMap k K = baseChangeFst K X := by
    simpa only [f, X, pointObject, Category.comp_id] using (condition K X).symm
  exact
    { iso :=
        { hom := f
          inv := g
          hom_inv_id := by
            apply BaseChangeGeometry.hom_ext K
            · rw [Category.assoc, Category.id_comp]
              change f ≫ liftToBaseChange K (X := X) _ _ _ ≫ baseChangeFst K X = _
              rw [lift_fst, hf]
            · rw [Category.assoc, Category.id_comp]
              change f ≫ g ≫ f = f
              rw [hg, Category.comp_id]
          inv_hom_id := hg }
      overBase := Category.comp_id _ }

/-- The scalar extension in Remark 3.24 commutes with reduced products of varieties. -/
def baseChangeProductIso (X Y : Object k) :
    Iso (baseChange K (product X Y)) (product (baseChange K X) (baseChange K Y)) := by
  let L := baseChange K (product X Y)
  let R := product (baseChange K X) (baseChange K Y)
  let p := productFst (baseChange K X) (baseChange K Y)
  let q := productSnd (baseChange K X) (baseChange K Y)
  let f : Morphism L R :=
    productLift (baseChangeMap K (productFst X Y)) (baseChangeMap K (productSnd X Y))
  let a : R.scheme ⟶ X.scheme := p.hom ≫ baseChangeFst K X
  let b : R.scheme ⟶ Y.scheme := q.hom ≫ baseChangeFst K Y
  have ha : a ≫ X.toBase = R.toBase ≫ Spec.algebraMap k K := by
    simp only [a, Category.assoc, condition, Morphism.overBase_assoc]
    rfl
  have hb : b ≫ Y.toBase = R.toBase ≫ Spec.algebraMap k K := by
    simp only [b, Category.assoc, condition, Morphism.overBase_assoc]
    rfl
  letI : AlgebraicGeometry.IsReduced R.scheme := R.reduced
  let d : R.scheme ⟶ (product X Y).scheme :=
    reducedPullbackLift X.toBase Y.toBase a b (ha.trans hb.symm)
  have d_fst : d ≫ (productFst X Y).hom = a := reducedPullbackLift_fst _ _ _ _ _
  have d_snd : d ≫ (productSnd X Y).hom = b := reducedPullbackLift_snd _ _ _ _ _
  have hd : d ≫ (product X Y).toBase = R.toBase ≫ Spec.algebraMap k K := by
    change d ≫ (productFst X Y).hom ≫ X.toBase = _
    rw [← Category.assoc, d_fst, ha]
  let g : R.scheme ⟶ L.scheme := liftToBaseChange K d R.toBase hd
  have forward_fst : f.hom ≫ p.hom = (baseChangeMap K (productFst X Y)).hom :=
    productLift_hom_fst _ _
  have forward_snd : f.hom ≫ q.hom = (baseChangeMap K (productSnd X Y)).hom :=
    productLift_hom_snd _ _
  have inverse_fst : g ≫ baseChangeFst K (product X Y) = d := lift_fst K _ _ _
  have inverse_toBase : g ≫ L.toBase = R.toBase := lift_toBase K _ _ _
  refine
    { iso :=
        { hom := f.hom
          inv := g
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      overBase := f.overBase }
  · apply BaseChangeGeometry.hom_ext K
    · rw [Category.assoc, inverse_fst, Category.id_comp]
      apply reducedPullback_hom_ext X.toBase Y.toBase
      · change (f.hom ≫ d) ≫ (productFst X Y).hom =
          baseChangeFst K (product X Y) ≫ (productFst X Y).hom
        rw [Category.assoc, d_fst]
        change f.hom ≫ p.hom ≫ baseChangeFst K X = _
        rw [← Category.assoc, forward_fst, map_fst]
      · change (f.hom ≫ d) ≫ (productSnd X Y).hom =
          baseChangeFst K (product X Y) ≫ (productSnd X Y).hom
        rw [Category.assoc, d_snd]
        change f.hom ≫ q.hom ≫ baseChangeFst K Y = _
        rw [← Category.assoc, forward_snd, map_fst]
    · rw [Category.assoc, inverse_toBase, Category.id_comp]
      exact f.overBase
  · apply reducedPullback_hom_ext (baseChange K X).toBase (baseChange K Y).toBase
    · change (g ≫ f.hom) ≫ p.hom = 𝟙 R.scheme ≫ p.hom
      rw [Category.assoc, forward_fst, Category.id_comp]
      apply BaseChangeGeometry.hom_ext K
      · rw [Category.assoc, map_fst, ← Category.assoc, inverse_fst, d_fst]
      · rw [Category.assoc, Morphism.overBase, inverse_toBase, p.overBase]
    · change (g ≫ f.hom) ≫ q.hom = 𝟙 R.scheme ≫ q.hom
      rw [Category.assoc, forward_snd, Category.id_comp]
      apply BaseChangeGeometry.hom_ext K
      · rw [Category.assoc, map_fst, ← Category.assoc, inverse_fst, d_snd]
      · rw [Category.assoc, Morphism.overBase, inverse_toBase, q.overBase]

namespace BaseChangeGeometry

/-- Extending scalars preserves immersions of reduced varieties. -/
theorem map_isImmersion {X Y : Object k} (f : Morphism X Y) [IsImmersion f.hom] :
    IsImmersion (baseChangeMap K f).hom :=
  reducedPullbackMap_immersion _ _ _ _ f.hom (𝟙 _) f.overBase.symm (Category.id_comp _).symm

/-- The image after extending scalars is the preimage of the original image. -/
theorem map_range {X Y : Object k} (f : Morphism X Y) :
    Set.range (baseChangeMap K f).hom = baseChangeFst K Y ⁻¹' Set.range f.hom := by
  have h := reducedPullbackMap_range X.toBase (Spec.algebraMap k K) Y.toBase (Spec.algebraMap k K)
    f.hom (𝟙 _) f.overBase.symm (Category.id_comp _).symm
  change Set.range (baseChangeMap K f).hom =
    baseChangeFst K Y ⁻¹' Set.range f.hom ∩
      (baseChange K Y).toBase ⁻¹' Set.range (𝟙 (Spec (.of K))) at h
  rw [h]
  ext z
  simp

/-- Extending scalars preserves closed immersions. -/
theorem map_isClosedImmersion {X Y : Object k} (f : Morphism X Y) [IsClosedImmersion f.hom] :
    IsClosedImmersion (baseChangeMap K f).hom := by
  have := map_isImmersion K f
  apply immersion_closed_of_range
  rw [map_range]
  exact f.hom.isClosedEmbedding.isClosed_range.preimage (baseChangeFst K Y).continuous

/-- Extending scalars preserves open immersions. -/
theorem map_isOpenImmersion {X Y : Object k} (f : Morphism X Y) [IsOpenImmersion f.hom] :
    IsOpenImmersion (baseChangeMap K f).hom := by
  have := map_isImmersion K f
  apply immersion_open_of_range
  rw [map_range]
  exact f.hom.isOpenEmbedding.isOpen_range.preimage (baseChangeFst K Y).continuous

end BaseChangeGeometry

/-- Closed-open scissor decompositions remain closed-open decompositions under the scalar
extension in Remark 3.24. -/
theorem baseChange_closedOpen {X Y Z : Object k} (h : ClosedOpen X Y Z) :
    ClosedOpen (baseChange K X) (baseChange K Y) (baseChange K Z) := by
  obtain ⟨i, j, hi, hj, hcomp⟩ := h
  refine ⟨baseChangeMap K i, baseChangeMap K j,
    map_isClosedImmersion K i, map_isOpenImmersion K j, ?_⟩
  rw [map_range K j, map_range K i, hcomp]
  rfl

end MotivicMilnor.Section3.Variety
