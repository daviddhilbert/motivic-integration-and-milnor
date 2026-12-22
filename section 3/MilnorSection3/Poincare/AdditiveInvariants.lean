import MilnorSection3.Poincare.PresentationInputs
import MilnorSection3.Poincare.BaseChangeDimension

/-!
# Additive invariants and the rational-point quotient

Additive invariants that vanish on varieties without rational points descend to the rational-point
quotient. With a density hypothesis for rational points, compactification reduces this vanishing
to smooth projective varieties. Additive generators of the quotient suffice to test multiplicativity.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Opposite

namespace MotivicMilnor.Section3.AdditiveInvariants

variable {k : Type} [Field k]

private theorem isEmpty_point_of_morphism {Y X : Variety.Object k} (f : Variety.Morphism Y X)
    (hX : IsEmpty (Variety.Point X)) : IsEmpty (Variety.Point Y) :=
  ⟨fun y => hX.false (Variety.pointMap f y)⟩

/-- An additive invariant vanishing on varieties without rational points descends to the
rational-point quotient. -/
theorem exists_descent {A : Type*} [AddCommGroup A] (φ : Variety.K k →+ A)
    (hφ : ∀ X : Variety.Object k, IsEmpty (Variety.Point X) → φ (Variety.cls X) = 0) :
    ∃ β : RealVariety.K k →+ A, ∀ X : Variety.Object k,
      β (RealVariety.cls X) = φ (Variety.cls X) := by
  let H := AddSubgroup.closure (RealVariety.emptyPointRelations k)
  have mul_cls_mem (X : Variety.Object k) : H ≤ H.comap (AddMonoidHom.mulLeft (Variety.cls X)) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨Y, hY, rfl⟩
    change Variety.cls X * Variety.cls Y ∈ H
    rw [← Variety.cls_product]
    exact AddSubgroup.subset_closure
      ⟨Variety.product X Y, isEmpty_point_of_morphism (Variety.productSnd X Y) hY, rfl⟩
  let I : Ideal (Variety.K k) :=
    { H with
      smul_mem' := fun r a ha => by
        change r * a ∈ H
        have hle : AddSubgroup.closure {z : Variety.K k |
            ∃ X : Variety.Object k, IsAffine X.scheme ∧ z = Variety.cls X} ≤
            H.comap (AddMonoidHom.mulRight a) := by
          rw [AddSubgroup.closure_le]
          rintro _ ⟨X, _, rfl⟩
          exact mul_cls_mem X ha
        rw [Variety.addSubgroup_closure_affine_eq_top] at hle
        exact hle (AddSubgroup.mem_top r) }
  have hI : RealVariety.emptyPointIdeal k ≤ I :=
    Ideal.span_le.mpr AddSubgroup.subset_closure
  have hker : H ≤ φ.ker := (AddSubgroup.closure_le _).mpr (by
    rintro _ ⟨X, hX, rfl⟩
    exact hφ X hX)
  exact ⟨QuotientAddGroup.lift (RealVariety.emptyPointIdeal k).toAddSubgroup φ
    (fun _ ha => hker (hI ha)), fun _ => rfl⟩

/-- If smooth projective classes generate the Grothendieck group of varieties, the classes of
smooth projective varieties with rational points generate the rational-point quotient additively. -/
theorem closure_cls_eq_top
    (h : AddSubgroup.closure (Set.range fun X : SmoothProjective k => Variety.cls X.X) = ⊤) :
    AddSubgroup.closure {z : RealVariety.K k |
      ∃ X : SmoothProjective k, Nonempty (Variety.Point X.X) ∧ z = RealVariety.cls X.X} = ⊤ := by
  let H := AddSubgroup.closure {z : RealVariety.K k |
    ∃ X : SmoothProjective k, Nonempty (Variety.Point X.X) ∧ z = RealVariety.cls X.X}
  change H = ⊤
  have hle : AddSubgroup.closure (Set.range fun X : SmoothProjective k => Variety.cls X.X) ≤
      H.comap (RealVariety.realPoints k).toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    change RealVariety.cls X.X ∈ H
    by_cases hX : Nonempty (Variety.Point X.X)
    · exact AddSubgroup.subset_closure ⟨X, hX, rfl⟩
    · rw [RealVariety.cls_eq_zero_of_isEmpty_point X.X (not_nonempty_iff.mp hX)]
      exact H.zero_mem
  rw [h] at hle
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨w, rfl⟩ := RealVariety.realPoints_surjective k z
  exact hle (AddSubgroup.mem_top w)

private theorem dim_eq_iSup_coheight (X : Scheme) :
    topologicalKrullDim X = ⨆ x : X, (Order.coheight x : WithBot ℕ∞) := by
  change Order.krullDim (IrreducibleCloseds X) = _
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_iSup_coheight]

private theorem dim_le_of_affine_opens (X : Scheme) (d : WithBot ℕ∞)
    (h : ∀ (U : X.Opens), IsAffineOpen U → Nonempty U → topologicalKrullDim U.toScheme ≤ d) :
    topologicalKrullDim X ≤ d := by
  rw [dim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  let f := X.affineCover.f (X.affineCover.idx x)
  let U := f.opensRange
  let y : U.toScheme := ⟨x, X.affineCover.covers x⟩
  calc
    (Order.coheight x : WithBot ℕ∞) = Order.coheight y :=
      congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
        (U.ι.isOpenEmbedding.coheight_eq (x := y) U.ι)
    _ ≤ topologicalKrullDim U.toScheme := by
      rw [dim_eq_iSup_coheight]
      exact le_iSup (fun z : U.toScheme => (Order.coheight z : WithBot ℕ∞)) y
    _ ≤ d := h U (isAffineOpen_opensRange f) ⟨y⟩

private def baseSections (X : Variety.Object k) (U : X.scheme.Opens) :
    CommRingCat.of k ⟶ Γ(X.scheme, U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ X.toBase.appLE ⊤ U (by simp)

private theorem baseSections_finiteType (X : Variety.Object k) (U : X.scheme.Opens)
    (hU : IsAffineOpen U) : (baseSections X U).hom.FiniteType := by
  let : LocallyOfFiniteType X.toBase := X.locally_finite_type
  have h :=
    X.toBase.finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU (by simp)
  exact h.comp (RingHom.FiniteType.of_surjective _
    ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of k)).inv).mp
      inferInstance).surjective)

private abbrev baseFunctionField (X : Variety.Object k) [IsIntegral X.scheme] :
    Algebra k X.scheme.functionField :=
  let : Nonempty (⊤ : X.scheme.Opens) := ⟨⟨genericPoint X.scheme, trivial⟩⟩
  ((baseSections X ⊤) ≫ X.scheme.germToFunctionField ⊤).hom.toAlgebra

-- All nonempty affine opens use the same function field with the same base field action.
private theorem dim_affine_open_eq_trdeg (X : Variety.Object k) [IsIntegral X.scheme]
    (U : X.scheme.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    let : Algebra k X.scheme.functionField := baseFunctionField X
    topologicalKrullDim U.toScheme = (Algebra.trdeg k X.scheme.functionField).toNat := by
  let : Nonempty (⊤ : X.scheme.Opens) := ⟨⟨genericPoint X.scheme, trivial⟩⟩
  let : Algebra k X.scheme.functionField := baseFunctionField X
  let : Algebra k Γ(X.scheme, U) := (baseSections X U).hom.toAlgebra
  let : Algebra.FiniteType k Γ(X.scheme, U) :=
    RingHom.finiteType_algebraMap.mp (baseSections_finiteType X U hU)
  let : IsFractionRing Γ(X.scheme, U) X.scheme.functionField :=
    functionField_isFractionRing_of_isAffineOpen _ U hU
  let : IsScalarTower k Γ(X.scheme, U) X.scheme.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    change ((baseSections X ⊤) ≫ X.scheme.germToFunctionField ⊤).hom =
      ((baseSections X U) ≫ X.scheme.germToFunctionField U).hom
    congr 1
    have hres : baseSections X ⊤ ≫ X.scheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
        baseSections X U := by
      unfold baseSections
      rw [Category.assoc]
      congr 1
      exact X.toBase.appLE_map _ _
    rw [← hres, Category.assoc]
    congr 1
    exact (X.scheme.presheaf.germ_res _ _ _).symm
  have htr : Algebra.trdeg k (FractionRing Γ(X.scheme, U)) =
      Algebra.trdeg k X.scheme.functionField := by
    exact ((FractionRing.algEquiv (A := Γ(X.scheme, U)) X.scheme.functionField).restrictScalars k).trdeg_eq
  calc
    topologicalKrullDim U.toScheme = ringKrullDim Γ(X.scheme, U) :=
      (hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    _ = _ := by
      rw [SpecialTransformations.Section4.AffineKrullDimension.ringKrullDim_eq_trdeg_toNat k,
        htr]

private theorem dim_eq_trdeg (X : Variety.Object k) [IsIntegral X.scheme] :
    let : Algebra k X.scheme.functionField := baseFunctionField X
    topologicalKrullDim X.scheme = (Algebra.trdeg k X.scheme.functionField).toNat := by
  refine le_antisymm (dim_le_of_affine_opens X.scheme _ fun U hU hne => ?_) ?_
  · exact (dim_affine_open_eq_trdeg X U hU).le
  · let x : X.scheme := genericPoint X.scheme
    let f := X.scheme.affineCover.f (X.scheme.affineCover.idx x)
    let U := f.opensRange
    let : Nonempty U := ⟨⟨x, X.scheme.affineCover.covers x⟩⟩
    rw [← dim_affine_open_eq_trdeg X U (isAffineOpen_opensRange f)]
    exact U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem dim_open_eq (X : Variety.Object k) [IsIntegral X.scheme]
    (U : X.scheme.Opens) (hU : (U : Set X.scheme).Nonempty) :
    topologicalKrullDim (Variety.openObject X U).scheme = topologicalKrullDim X.scheme := by
  change topologicalKrullDim U.toScheme = topologicalKrullDim X.scheme
  refine le_antisymm U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le ?_
  obtain ⟨x, hx⟩ := hU
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.scheme.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  change X.scheme.Opens at V
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  calc
    topologicalKrullDim X.scheme = topologicalKrullDim V.toScheme :=
      (dim_eq_trdeg X).trans (dim_affine_open_eq_trdeg X V hV).symm
    _ ≤ topologicalKrullDim U.toScheme :=
      (X.scheme.homOfLE (show V ≤ U from hVU)).isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem krullDim_lt_of_proper_closed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IrreducibleSpace X] {f : Y → X}
    (hf : Topology.IsClosedEmbedding f) (hproper : Set.range f ≠ Set.univ)
    {n : ℕ} (hdim : topologicalKrullDim X = n) :
    topologicalKrullDim Y < topologicalKrullDim X := by
  rw [hdim]
  refine Order.krullDim_lt_coe_iff.mpr ?_
  intro p
  let q := p.map (IrreducibleCloseds.map f hf.continuous)
    (IrreducibleCloseds.map_strictMono_of_isInducing hf.isInducing)
  let whole : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hlast : q.last < whole := by
    refine lt_of_le_of_ne (Set.subset_univ _) fun heq => hproper ?_
    have hsubset : (q.last : Set X) ⊆ Set.range f :=
      closure_minimal (Set.image_subset_range f _) hf.isClosed_range
    rw [heq] at hsubset
    exact Set.eq_univ_of_univ_subset hsubset
  let r := q.snoc whole hlast
  have hr : (r.length : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    Order.le_krullDim_iff.mpr ⟨r, rfl⟩
  rw [hdim] at hr
  have hbound : p.length + 1 ≤ n := by exact_mod_cast hr
  omega

private theorem dim_closed_complement_lt {k : Type} [Field k] (T : Variety.Object k)
    [IrreducibleSpace T.scheme] (U : T.scheme.Opens) (hU : (U : Set T.scheme).Nonempty)
    {n : ℕ} (hdim : topologicalKrullDim T.scheme = n) :
    topologicalKrullDim (Variety.closedObject T
      ⟨(U : Set T.scheme)ᶜ, U.isOpen.isClosed_compl⟩).scheme < topologicalKrullDim T.scheme := by
  let Z : Closeds T.scheme := ⟨(U : Set T.scheme)ᶜ, U.isOpen.isClosed_compl⟩
  have := Variety.closedInclusion_isClosedImmersion T Z
  apply krullDim_lt_of_proper_closed (Variety.closedInclusion T Z).hom.isClosedEmbedding _ hdim
  rw [Variety.closedInclusion_range]
  exact Set.compl_ne_univ.mpr hU

private theorem smoothLocus_nonempty [CharZero k] (T : Variety.Object k)
    [IsIntegral T.scheme] (U : T.scheme.Opens)
    (hU : ∀ V : T.scheme.Opens, Smooth (V.ι ≫ T.toBase) → V ≤ U) :
    (U : Set T.scheme).Nonempty := by
  have := T.locally_finite_type
  let V := T.toBase.smoothLocus
  have hV : Smooth (V.ι ≫ T.toBase) := by
    apply (Scheme.Hom.smoothLocus_eq_top_iff).mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro x _
    exact x.property
  exact ⟨genericPoint T.scheme, hU V hV (T.toBase.genericPoint_mem_smoothLocus_of_perfectField)⟩

private def isoOpenImage {Y X : Variety.Object k}
    (j : Variety.Morphism Y X) [IsOpenImmersion j.hom] :
    Variety.Iso Y (Variety.openObject X j.hom.opensRange) where
  iso := j.hom.isoOpensRange
  overBase := by
    change j.hom.isoOpensRange.hom ≫ (j.hom.opensRange.ι ≫ X.toBase) = Y.toBase
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, j.overBase]

private theorem cls_open_closed_complement (X : Variety.Object k) (U : X.scheme.Opens) :
    Variety.cls X = Variety.cls (Variety.closedObject X ⟨(U : Set X.scheme)ᶜ, U.isOpen.isClosed_compl⟩)
      + Variety.cls (Variety.openObject X U) := by
  let Z : Closeds X.scheme := ⟨(U : Set X.scheme)ᶜ, U.isOpen.isClosed_compl⟩
  have hZ : Variety.closedComplementOpen X Z = U := by
    apply Opens.ext
    exact compl_compl _
  simpa only [Variety.closedComplementObject, hZ] using Variety.cls_closeds X Z

private theorem exists_integral_affine_open (X : Variety.Object k) [Nonempty X.scheme] :
    ∃ U : X.scheme.Opens, (U : Set X.scheme).Nonempty ∧
      IsAffine (Variety.openObject X U).scheme ∧ IsIntegral (Variety.openObject X U).scheme := by
  have := X.noetherian
  obtain ⟨x⟩ := (inferInstance : Nonempty X.scheme)
  obtain ⟨V, hVopen, ⟨y, hy⟩, hV⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _
      (irreducibleComponent_mem_irreducibleComponents x)
  obtain ⟨U, hUaff, hyU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⟨V, hVopen⟩) hy
  have hUnonempty : (U : Set X.scheme).Nonempty := ⟨y, hyU⟩
  have hUirr : IsIrreducible (U : Set X.scheme) :=
    isIrreducible_irreducibleComponent.isPreirreducible.subset_irreducible
      hUnonempty U.isOpen Set.Subset.rfl (hUV.trans hV)
  let Y := Variety.openObject X U
  have : IrreducibleSpace Y.scheme := Subtype.irreducibleSpace hUirr
  have := Y.reduced
  exact ⟨U, hUnonempty, Variety.openObject_isAffine X U hUaff,
    isIntegral_of_irreducibleSpace_of_isReduced Y.scheme⟩

private theorem map_eq_zero_of_integral_affine {A : Type*} [AddCommGroup A]
    (φ : Variety.K k →+ A) (T : Variety.Object k) (hT : IsEmpty (Variety.Point T))
    (h : ∀ Y : Variety.Object k, IsAffine Y.scheme → IsIntegral Y.scheme →
      topologicalKrullDim Y.scheme ≤ topologicalKrullDim T.scheme →
      IsEmpty (Variety.Point Y) → φ (Variety.cls Y) = 0) :
    φ (Variety.cls T) = 0 := by
  classical
  have := T.noetherian
  -- Remove an integral affine open from each nonempty reduced closed subvariety.
  have hv : ∀ Z : Closeds T.scheme, φ (Variety.cls (Variety.closedObject T Z)) = 0 := by
    intro Z
    refine wellFounded_lt.induction (C := fun W => φ (Variety.cls (Variety.closedObject T W)) = 0) Z ?_
    intro Z ih
    let X := Variety.closedObject T Z
    let f := Variety.closedInclusion T Z
    have hf : IsClosedImmersion f.hom := Variety.closedInclusion_isClosedImmersion T Z
    have hfr : Set.range f.hom = (Z : Set T.scheme) := Variety.closedInclusion_range T Z
    by_cases he : IsEmpty X.scheme
    · rw [Variety.cls_empty X he, map_zero]
    have : Nonempty X.scheme := not_isEmpty_iff.mp he
    obtain ⟨U, ⟨x, hx⟩, hUa, hUi⟩ := exists_integral_affine_open X
    let Y := Variety.openObject X U
    let g := Variety.openInclusion X U
    have hg : IsOpenImmersion g.hom := Variety.openInclusion_isOpenImmersion X U
    have hy : φ (Variety.cls Y) = 0 :=
      h Y hUa hUi
        (g.hom.isEmbedding.isInducing.topologicalKrullDim_le.trans
          f.hom.isEmbedding.isInducing.topologicalKrullDim_le)
        (isEmpty_point_of_morphism (f.comp g) hT)
    let C : Closeds X.scheme := ⟨(U : Set X.scheme)ᶜ, U.isOpen.isClosed_compl⟩
    let gC := Variety.closedInclusion X C
    have hgC : IsClosedImmersion gC.hom := Variety.closedInclusion_isClosedImmersion X C
    have : IsClosedImmersion (f.comp gC).hom := by
      change IsClosedImmersion (gC.hom ≫ f.hom)
      infer_instance
    let Z' : Closeds T.scheme :=
      ⟨Set.range (f.comp gC).hom, (f.comp gC).hom.isClosedEmbedding.isClosed_range⟩
    have hZ' : Z' < Z := by
      refine lt_of_le_not_ge ?_ ?_
      · rintro _ ⟨y, rfl⟩
        change f.hom (gC.hom y) ∈ (Z : Set T.scheme)
        rw [← hfr]
        exact ⟨gC.hom y, rfl⟩
      · intro hle
        have hxZ : f.hom x ∈ (Z : Set T.scheme) := hfr ▸ Set.mem_range_self x
        obtain ⟨y, heq⟩ := hle hxZ
        have hyx : gC.hom y = x := f.hom.isClosedEmbedding.injective heq
        have hxC : x ∈ (C : Set X.scheme) := by
          rw [← Variety.closedInclusion_range X C]
          exact ⟨y, hyx⟩
        exact hxC hx
    have hC : φ (Variety.cls (Variety.closedObject X C)) = 0 := by
      have : IsClosedImmersion (Variety.closedInclusion T Z').hom :=
        Variety.closedInclusion_isClosedImmersion T Z'
      rw [Variety.cls_immersed_eq (f.comp gC) (Variety.closedInclusion T Z')
        (Variety.closedInclusion_range T Z').symm]
      exact ih Z' hZ'
    rw [cls_open_closed_complement X U, map_add, hC, hy, add_zero]
  have : IsClosedImmersion (Variety.closedInclusion T ⊤).hom :=
    Variety.closedInclusion_isClosedImmersion T ⊤
  have : IsImmersion (Variety.Morphism.id T).hom :=
    inferInstanceAs (IsImmersion (𝟙 T.scheme))
  have htop : Variety.cls (Variety.closedObject T ⊤) = Variety.cls T := by
    apply Variety.cls_immersed_eq (Variety.closedInclusion T ⊤) (Variety.Morphism.id T)
    rw [Variety.closedInclusion_range, Variety.Morphism.id_hom]
    exact Set.range_id.symm
  rw [← htop]
  exact hv ⊤

/-- In characteristic zero, smooth projective compactification and density of rational points
on smooth projective varieties that have them extend vanishing from smooth projective varieties
without rational points to all varieties without rational points. -/
theorem map_eq_zero_of_isEmpty_point [CharZero k] {A : Type*} [AddCommGroup A]
    (hC : SmoothCompactification k) (φ : Variety.K k →+ A)
    (h0 : ∀ X : SmoothProjective k, IsEmpty (Variety.Point X.X) → φ (Variety.cls X.X) = 0)
    (hdense : ∀ (X : SmoothProjective k) (U : X.X.scheme.Opens), (U : Set X.X.scheme).Nonempty →
      IsEmpty (Variety.Point (Variety.openObject X.X U)) → IsEmpty (Variety.Point X.X))
    (T : Variety.Object k) (hT : IsEmpty (Variety.Point T)) : φ (Variety.cls T) = 0 := by
  suffices h : ∀ d : WithBot ℕ∞, ∀ Y : Variety.Object k,
      topologicalKrullDim Y.scheme ≤ d → IsEmpty (Variety.Point Y) → φ (Variety.cls Y) = 0 by
    exact h _ T le_rfl hT
  intro d
  refine (wellFounded_lt (α := WithBot ℕ∞)).induction
    (C := fun m => ∀ Y : Variety.Object k,
      topologicalKrullDim Y.scheme ≤ m → IsEmpty (Variety.Point Y) → φ (Variety.cls Y) = 0) d ?_
  intro d ih Y hYdim hY
  apply map_eq_zero_of_integral_affine φ Y hY
  intro S hSaff hSint hSdim hS
  have hSd := hSdim.trans hYdim
  obtain ⟨U, X, j, hj, hU⟩ := hC S hSaff hSint
  obtain ⟨u, hu⟩ := smoothLocus_nonempty S U hU
  have hUne : (U : Set S.scheme).Nonempty := ⟨u, hu⟩
  let V := j.hom.opensRange
  let e := isoOpenImage j
  have hV : (V : Set X.X.scheme).Nonempty := ⟨j.hom ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩⟩
  have hUpt := isEmpty_point_of_morphism (Variety.openInclusion S U) hS
  have hXpt := hdense X V hV (isEmpty_point_of_morphism e.invMorphism hUpt)
  have := X.X.reduced
  have := X.irreducible
  have : IsIntegral X.X.scheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hXS : topologicalKrullDim X.X.scheme = topologicalKrullDim S.scheme := calc
    _ = topologicalKrullDim (Variety.openObject X.X V).scheme := (dim_open_eq X.X V hV).symm
    _ = topologicalKrullDim (Variety.openObject S U).scheme :=
      (e.iso.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm
    _ = _ := dim_open_eq S U hUne
  obtain ⟨n, hn⟩ : ∃ n : ℕ, topologicalKrullDim S.scheme = n := ⟨_, dim_eq_trdeg S⟩
  have hSclosed : φ (Variety.cls (Variety.closedObject S
      ⟨(U : Set S.scheme)ᶜ, U.isOpen.isClosed_compl⟩)) = 0 :=
    ih _ ((dim_closed_complement_lt S U hUne hn).trans_le hSd) _ le_rfl
      (isEmpty_point_of_morphism (Variety.closedInclusion S _) hS)
  have hXclosed : φ (Variety.cls (Variety.closedObject X.X
      ⟨(V : Set X.X.scheme)ᶜ, V.isOpen.isClosed_compl⟩)) = 0 :=
    ih _ ((dim_closed_complement_lt X.X V hV (hXS.trans hn)).trans_le (hXS.le.trans hSd))
      _ le_rfl (isEmpty_point_of_morphism (Variety.closedInclusion X.X _) hXpt)
  have hVzero : φ (Variety.cls (Variety.openObject X.X V)) = 0 := by
    have h := h0 X hXpt
    rwa [cls_open_closed_complement X.X V, map_add, hXclosed, zero_add] at h
  rw [cls_open_closed_complement S U, map_add, hSclosed, zero_add, Variety.cls_iso e, hVzero]

/-- A unital additive map that preserves products of additive generators is a ring homomorphism. -/
theorem ringHom_of_generators {B : Type*} [CommRing B] (S : Set (RealVariety.K k))
    (hS : AddSubgroup.closure S = ⊤) (β : RealVariety.K k →+ B) (h1 : β 1 = 1)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, β (x * y) = β x * β y) :
    ∃ β' : RealVariety.K k →+* B, ∀ z, β' z = β z := by
  have left (x : RealVariety.K k) (hx : x ∈ S) : ∀ y, β (x * y) = β x * β y := by
    have heq : β.comp (AddMonoidHom.mulLeft x) = (AddMonoidHom.mulLeft (β x)).comp β :=
      AddMonoidHom.eq_of_eqOn_dense hS (fun y hy => hmul x hx y hy)
    exact DFunLike.congr_fun heq
  have mul (x y : RealVariety.K k) : β (x * y) = β x * β y := by
    have heq : β.comp (AddMonoidHom.mulRight y) = (AddMonoidHom.mulRight (β y)).comp β :=
      AddMonoidHom.eq_of_eqOn_dense hS (fun z hz => left z hz y)
    exact DFunLike.congr_fun heq x
  exact ⟨{ β with map_one' := h1, map_mul' := mul }, fun _ => rfl⟩

end MotivicMilnor.Section3.AdditiveInvariants
