import MilnorSection3.Poincare.BaseChangeCompact
import MilnorSection3.Poincare.PresentationInputs

/-!
# Products of nonsingular algebraic sets

The coordinate ring of a product is the tensor product of the coordinate rings. Krull
dimension and Jacobian rank are additive, so closed bounded nonsingular algebraic sets
are closed under products. Their mod-two Poincaré polynomials multiply by Künneth.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DiamondIntegral.Section5
open scoped TensorProduct

namespace MotivicMilnor.Section3.AlgebraicSets

open MvPolynomial

variable {R : Type} [Field R] {n m l : ℕ}
  {V : Set (Fin n → R)} {W : Set (Fin m → R)}

/-- The product of two sets, with the coordinates of the first factor first. -/
def productSet (V : Set (Fin n → R)) (W : Set (Fin m → R)) : Set (Fin (n + m) → R) :=
  {z | z ∘ Fin.castAdd m ∈ V ∧ z ∘ Fin.natAdd n ∈ W}

private theorem leftIdeal_le :
    (vanishingIdeal V).map (rename (Fin.castAdd m)).toRingHom ≤
      vanishingIdeal (productSet V W) := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change rename (Fin.castAdd m) p ∈ vanishingIdeal (productSet V W)
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hp ⊢
  intro z hz
  rw [aeval_rename]
  exact hp _ hz.1

private theorem rightIdeal_le :
    (vanishingIdeal W).map (rename (Fin.natAdd n)).toRingHom ≤
      vanishingIdeal (productSet V W) := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change rename (Fin.natAdd n) p ∈ vanishingIdeal (productSet V W)
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hp ⊢
  intro z hz
  rw [aeval_rename]
  exact hp _ hz.2

/-- A product of algebraic sets is algebraic in the combined coordinates. -/
theorem isAlgebraicSet_productSet (hV : IsAlgebraicSet V) (hW : IsAlgebraicSet W) :
    IsAlgebraicSet (productSet V W) := by
  refine Set.Subset.antisymm (fun z hz => ?_)
    (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  rw [MvPolynomial.mem_zeroLocus_iff] at hz
  refine ⟨?_, ?_⟩
  · rw [← hV, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have h := hz (rename (Fin.castAdd m) p)
      (leftIdeal_le (Ideal.mem_map_of_mem _ hp))
    simpa only [aeval_rename] using h
  · rw [← hW, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have h := hz (rename (Fin.natAdd n) p)
      (rightIdeal_le (Ideal.mem_map_of_mem _ hp))
    simpa only [aeval_rename] using h

private def coordinateBlockHom (V : Set (Fin n → R)) (f : Fin n → Fin l)
    (I : Ideal (MvPolynomial (Fin l) R))
    (hI : (vanishingIdeal V).map (rename f).toRingHom ≤ I) :
    coordinateRing V →ₐ[R] MvPolynomial (Fin l) R ⧸ I :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R I).comp (rename f)) fun _p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI (Ideal.mem_map_of_mem _ hp))

private theorem coordinateBlockHom_mk (f : Fin n → Fin l)
    (I : Ideal (MvPolynomial (Fin l) R))
    (hI : (vanishingIdeal V).map (rename f).toRingHom ≤ I)
    (p : MvPolynomial (Fin n) R) :
    coordinateBlockHom V f I hI (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (rename f p) := rfl

private def tensorToQuotient (I : Ideal (MvPolynomial (Fin (n + m)) R))
    (hV : (vanishingIdeal V).map (rename (Fin.castAdd m)).toRingHom ≤ I)
    (hW : (vanishingIdeal W).map (rename (Fin.natAdd n)).toRingHom ≤ I) :
    coordinateRing V ⊗[R] coordinateRing W →ₐ[R] MvPolynomial (Fin (n + m)) R ⧸ I :=
  Algebra.TensorProduct.lift (coordinateBlockHom V _ I hV) (coordinateBlockHom W _ I hW)
    (fun _ _ => Commute.all _ _)

private theorem tensorToQuotient_tmul (I : Ideal (MvPolynomial (Fin (n + m)) R))
    (hV : (vanishingIdeal V).map (rename (Fin.castAdd m)).toRingHom ≤ I)
    (hW : (vanishingIdeal W).map (rename (Fin.natAdd n)).toRingHom ≤ I)
    (p : MvPolynomial (Fin n) R) (q : MvPolynomial (Fin m) R) :
    tensorToQuotient I hV hW
        (Ideal.Quotient.mk _ p ⊗ₜ[R] Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) := by
  rw [tensorToQuotient, Algebra.TensorProduct.lift_tmul, coordinateBlockHom_mk,
    coordinateBlockHom_mk, map_mul]

private def polynomialToCoordinateTensor (V : Set (Fin n → R)) (W : Set (Fin m → R)) :
    MvPolynomial (Fin (n + m)) R →ₐ[R] coordinateRing V ⊗[R] coordinateRing W :=
  aeval (Fin.append (fun i => Ideal.Quotient.mk (vanishingIdeal V) (X i) ⊗ₜ[R] 1)
    (fun j => 1 ⊗ₜ[R] Ideal.Quotient.mk (vanishingIdeal W) (X j)))

private theorem tensorToQuotient_comp (I : Ideal (MvPolynomial (Fin (n + m)) R))
    (hV : (vanishingIdeal V).map (rename (Fin.castAdd m)).toRingHom ≤ I)
    (hW : (vanishingIdeal W).map (rename (Fin.natAdd n)).toRingHom ≤ I) :
    (tensorToQuotient I hV hW).comp (polynomialToCoordinateTensor V W) =
      Ideal.Quotient.mkₐ R I := by
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [AlgHom.comp_apply, polynomialToCoordinateTensor, aeval_X, Fin.append_left]
    rw [← (Ideal.Quotient.mk (vanishingIdeal W)).map_one, tensorToQuotient_tmul,
      rename_X, map_one, mul_one]
    rfl
  · simp only [AlgHom.comp_apply, polynomialToCoordinateTensor, aeval_X, Fin.append_right]
    rw [← (Ideal.Quotient.mk (vanishingIdeal V)).map_one, tensorToQuotient_tmul,
      rename_X, map_one, one_mul]
    rfl

private def coordinateEvaluation (x : V) : coordinateRing V →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (aeval x.val) fun _p hp =>
    MvPolynomial.mem_vanishingIdeal_iff.mp hp _ x.property

private theorem coordinateEvaluation_mk (x : V) (p : MvPolynomial (Fin n) R) :
    coordinateEvaluation x (Ideal.Quotient.mk _ p) = eval x.val p := rfl

private theorem coordinateEvaluation_detects_zero (a : coordinateRing V)
    (h : ∀ x : V, coordinateEvaluation x a = 0) : a = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (MvPolynomial.mem_vanishingIdeal_iff.mpr fun x hx => h ⟨x, hx⟩)

private def productPoint (x : V) (y : W) : productSet V W :=
  ⟨Fin.append x.val y.val, by
    refine ⟨?_, ?_⟩
    · have h : Fin.append x.val y.val ∘ Fin.castAdd m = x.val :=
        funext fun i => Fin.append_left _ _ _
      rw [h]
      exact x.property
    · have h : Fin.append x.val y.val ∘ Fin.natAdd n = y.val :=
        funext fun i => Fin.append_right _ _ _
      rw [h]
      exact y.property⟩

private theorem coordinateEvaluation_tensorToQuotient (x : V) (y : W)
    (a : coordinateRing V) (b : coordinateRing W) :
    coordinateEvaluation (productPoint x y)
        (tensorToQuotient _ leftIdeal_le rightIdeal_le (a ⊗ₜ[R] b)) =
      coordinateEvaluation x a * coordinateEvaluation y b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [tensorToQuotient_tmul, coordinateEvaluation_mk, map_mul, eval_rename, eval_rename,
    coordinateEvaluation_mk, coordinateEvaluation_mk]
  have hleft : (productPoint x y).val ∘ Fin.castAdd m = x.val :=
    funext fun i => Fin.append_left _ _ _
  have hright : (productPoint x y).val ∘ Fin.natAdd n = y.val :=
    funext fun i => Fin.append_right _ _ _
  rw [hleft, hright]

private theorem tensorToProduct_injective :
    Function.Injective
      (tensorToQuotient (vanishingIdeal (productSet V W)) leftIdeal_le rightIdeal_le) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  let basis := Module.Free.chooseBasis R (coordinateRing W)
  obtain ⟨a, rfl⟩ := TensorProduct.eq_repr_basis_right basis t
  have ha (x : V) : ∑ i ∈ a.support, coordinateEvaluation x (a i) • basis i = 0 := by
    apply coordinateEvaluation_detects_zero
    intro y
    have h := congrArg (coordinateEvaluation (productPoint x y)) ht
    simp only [Finsupp.sum, map_sum, map_zero, coordinateEvaluation_tensorToQuotient] at h
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  have hzero (i) (hi : i ∈ a.support) : a i = 0 := by
    apply coordinateEvaluation_detects_zero
    intro x
    exact linearIndependent_iff'.mp basis.linearIndependent _ _ (ha x) i hi
  exact Finset.sum_eq_zero fun i hi => by simp only [hzero i hi, TensorProduct.zero_tmul]

/-- The tensor product of the two coordinate rings is the coordinate ring of the product. -/
def coordinateRingProductEquiv (V : Set (Fin n → R)) (W : Set (Fin m → R)) :
    coordinateRing V ⊗[R] coordinateRing W ≃ₐ[R] coordinateRing (productSet V W) :=
  AlgEquiv.ofBijective (tensorToQuotient _ leftIdeal_le rightIdeal_le)
    ⟨tensorToProduct_injective, fun a => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨polynomialToCoordinateTensor V W p,
        DFunLike.congr_fun (tensorToQuotient_comp _ leftIdeal_le rightIdeal_le) p⟩⟩

/-- A pure tensor maps to the product of its polynomial representatives in the two coordinate blocks. -/
theorem coordinateRingProductEquiv_tmul (p : MvPolynomial (Fin n) R)
    (q : MvPolynomial (Fin m) R) :
    coordinateRingProductEquiv V W
        (Ideal.Quotient.mk _ p ⊗ₜ[R] Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (rename (Fin.castAdd m) p * rename (Fin.natAdd n) q) :=
  tensorToQuotient_tmul _ leftIdeal_le rightIdeal_le p q

/-- The vanishing ideal of the product is generated by the two vanishing ideals in disjoint coordinate blocks. -/
theorem vanishingIdeal_productSet :
    vanishingIdeal (productSet V W) =
      (vanishingIdeal V).map (rename (Fin.castAdd m)).toRingHom ⊔
      (vanishingIdeal W).map (rename (Fin.natAdd n)).toRingHom := by
  refine le_antisymm (fun p hp => ?_) (sup_le leftIdeal_le rightIdeal_le)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h : polynomialToCoordinateTensor V W p = 0 := by
    apply tensorToProduct_injective (V := V) (W := W)
    rw [map_zero]
    exact (DFunLike.congr_fun (tensorToQuotient_comp _ leftIdeal_le rightIdeal_le) p).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  rw [← Ideal.Quotient.mkₐ_eq_mk R,
    ← DFunLike.congr_fun (tensorToQuotient_comp (V := V) (W := W) _ le_sup_left le_sup_right) p,
    AlgHom.comp_apply, h, map_zero]

private def specVarietyProductIso {R A B C : Type} [Field R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] [IsReduced A]
    [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [IsReduced B]
    [CommRing C] [Algebra R C] [Algebra.FiniteType R C] [IsReduced C]
    (e : A ⊗[R] B ≃ₐ[R] C) :
    Variety.Iso (Variety.product (specVarietyOfAlgebra (k := R) A) (specVarietyOfAlgebra B))
      (specVarietyOfAlgebra C) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let g := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let tensorIso : pullback f g ≅ Spec (.of (A ⊗[R] B)) := pullbackSpecIso R A B
  let specIso : Spec (.of (A ⊗[R] B)) ≅ Spec (.of C) := Scheme.Spec.mapIso
    (Variety.AffineRealDescent.ringEquivToCommRingCatIso e.symm.toRingEquiv).op
  letI : AlgebraicGeometry.IsReduced (pullback f g) :=
    isReduced_of_isOpenImmersion (tensorIso ≪≫ specIso).hom
  refine ⟨Variety.AffineRealDescent.schemeReductionIsoOfIsReduced (pullback f g) ≪≫
    tensorIso ≪≫ specIso, ?_⟩
  have hspec : specIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (A ⊗[R] B))) := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R C)) = _
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact e.symm.commutes r
  change (schemeReductionMap (pullback f g) ≫ tensorIso.hom ≫ specIso.hom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R C)) =
      (schemeReductionMap (pullback f g) ≫ pullback.fst f g) ≫ f
  simp only [Category.assoc, hspec, tensorIso, pullbackSpecIso_hom_base, f, g]

/-- The class of a product is the product of the classes in the real-point Grothendieck ring. -/
theorem algebraicSetClass_productSet (V : Set (Fin n → R)) (W : Set (Fin m → R)) :
    algebraicSetClass (productSet V W) = algebraicSetClass V * algebraicSetClass W :=
  (RealVariety.cls_iso (specVarietyProductIso (coordinateRingProductEquiv V W))).symm.trans
    (RealVariety.cls_product (algebraicSetVariety V) (algebraicSetVariety W))

/-- The Krull dimension of the tensor product of two finite-type algebras over a field
is the sum of their Krull dimensions. -/
private theorem ringKrullDim_tensorProduct_add (k A B : Type) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] :
    ringKrullDim (A ⊗[k] B) = ringKrullDim A + ringKrullDim B := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (A ⊗[k] B) := subsingleton_iff_zero_eq_one.mp (by
      change 0 = (1 : A) ⊗ₜ[k] (1 : B)
      rw [Subsingleton.elim (1 : A) 0, TensorProduct.zero_tmul])
    simp [ringKrullDim_eq_bot_of_subsingleton]
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton (A ⊗[k] B) := subsingleton_iff_zero_eq_one.mp (by
      change 0 = (1 : A) ⊗ₜ[k] (1 : B)
      rw [Subsingleton.elim (1 : B) 0, TensorProduct.tmul_zero])
    simp [ringKrullDim_eq_bot_of_subsingleton]
  obtain ⟨d, f, hf, hfFinite⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨e, g, hg, hgFinite⟩ := exists_finite_inj_algHom_of_fg k B
  have hTensorFinite : (Algebra.TensorProduct.map f g).Finite :=
    RingHom.Finite.tensorProductMap hfFinite hgFinite
  have hTensorInjective : Function.Injective (Algebra.TensorProduct.map f g) :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hf hg
  rw [← hTensorFinite.to_isIntegral.ringKrullDim_eq_of_injective hTensorInjective,
    ← hfFinite.to_isIntegral.ringKrullDim_eq_of_injective hf,
    ← hgFinite.to_isIntegral.ringKrullDim_eq_of_injective hg,
    ringKrullDim_eq_of_ringEquiv (MvPolynomial.tensorEquivSum k (Fin d) (Fin e) k).toRingEquiv]
  simp [ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card, Nat.cast_add]

/-- The dimension of the product is the sum of the dimensions of the factors. -/
theorem dim_productSet (V : Set (Fin n → R)) (W : Set (Fin m → R)) :
    dim (productSet V W) = dim V + dim W :=
  (ringKrullDim_eq_of_ringEquiv (coordinateRingProductEquiv V W).toRingEquiv).symm.trans
    (ringKrullDim_tensorProduct_add R (coordinateRing V) (coordinateRing W))

private def splitCoordinates : (Fin (n + m) → R) ≃ₗ[R] (Fin n → R) × (Fin m → R) where
  toFun z := (z ∘ Fin.castAdd m, z ∘ Fin.natAdd n)
  invFun z := Fin.append z.1 z.2
  left_inv z := Fin.append_castAdd_natAdd
  right_inv z := by
    apply Prod.ext <;> funext j <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem castAdd_ne_natAdd (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private theorem pderiv_rename_eq_zero {ι κ : Type} (f : ι → κ) (j : κ)
    (hj : j ∉ Set.range f) (p : MvPolynomial ι R) :
    pderiv j (rename f p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i, _, hi⟩ := mem_vars_rename f p h
  exact hj ⟨i, hi⟩

private theorem splitCoordinates_gradient_left (z : Fin (n + m) → R)
    (p : MvPolynomial (Fin n) R) :
    splitCoordinates (gradient ((rename (Fin.castAdd m)).toRingHom p) z) =
      LinearMap.inl R (Fin n → R) (Fin m → R) (gradient p (z ∘ Fin.castAdd m)) := by
  apply Prod.ext
  · funext j
    change eval z (pderiv (Fin.castAdd m j) (rename (Fin.castAdd m) p)) =
      eval (z ∘ Fin.castAdd m) (pderiv j p)
    rw [pderiv_rename (Fin.castAdd_injective n m), eval_rename]
  · funext j
    change eval z (pderiv (Fin.natAdd n j) (rename (Fin.castAdd m) p)) = 0
    rw [pderiv_rename_eq_zero _ _ (fun ⟨i, hi⟩ => castAdd_ne_natAdd i j hi), map_zero]

private theorem splitCoordinates_gradient_right (z : Fin (n + m) → R)
    (q : MvPolynomial (Fin m) R) :
    splitCoordinates (gradient ((rename (Fin.natAdd n)).toRingHom q) z) =
      LinearMap.inr R (Fin n → R) (Fin m → R) (gradient q (z ∘ Fin.natAdd n)) := by
  apply Prod.ext
  · funext j
    change eval z (pderiv (Fin.castAdd m j) (rename (Fin.natAdd n) q)) = 0
    rw [pderiv_rename_eq_zero _ _ (fun ⟨i, hi⟩ => castAdd_ne_natAdd j i hi.symm), map_zero]
  · funext j
    change eval z (pderiv (Fin.natAdd n j) (rename (Fin.natAdd n) q)) =
      eval (z ∘ Fin.natAdd n) (pderiv j q)
    rw [pderiv_rename (Fin.natAdd_injective m n), eval_rename]

/-- The Jacobian rank at a product point is the sum of the ranks in the two factors. -/
private theorem jacobianRank_productSet
    {V : Set (Fin n → R)} {W : Set (Fin m → R)} {z : Fin (n + m) → R}
    (hz : z ∈ productSet V W) :
    jacobianRank (productSet V W) z =
      jacobianRank V (z ∘ Fin.castAdd m) + jacobianRank W (z ∘ Fin.natAdd n) := by
  let s := ((rename (Fin.castAdd m)).toRingHom '' (vanishingIdeal V : Set (MvPolynomial (Fin n) R))) ∪
    ((rename (Fin.natAdd n)).toRingHom '' (vanishingIdeal W : Set (MvPolynomial (Fin m) R)))
  have hs : vanishingIdeal (productSet V W) = Ideal.span s := by
    dsimp only [s]
    rw [vanishingIdeal_productSet, Ideal.span_union, ← Ideal.map_span, ← Ideal.map_span,
      Ideal.span_eq, Ideal.span_eq]
  have hz' : z ∈ zeroLocus R (Ideal.span s) := by
    rw [← hs]
    exact zeroLocus_vanishingIdeal_le _ hz
  let e : (Fin (n + m) → R) ≃ₗ[R] (Fin n → R) × (Fin m → R) := splitCoordinates
  let sV := (fun p => gradient p (z ∘ Fin.castAdd m)) '' (vanishingIdeal V : Set _)
  let sW := (fun q => gradient q (z ∘ Fin.natAdd n)) '' (vanishingIdeal W : Set _)
  have hblocks :
      e '' ((fun p => gradient p z) '' s) =
        LinearMap.inl R (Fin n → R) (Fin m → R) '' sV ∪
        LinearMap.inr R (Fin n → R) (Fin m → R) '' sW := by
    simp only [s, sV, sW, Set.image_union, Set.image_image, e, splitCoordinates_gradient_left,
      splitCoordinates_gradient_right]
  unfold jacobianRank
  rw [hs, BaseChangeCompact.span_gradient_ideal_span _ _ hz',
    ← e.finrank_map_eq, ← Submodule.span_image_linearEquiv e, hblocks,
    LinearMap.span_inl_union_inr]
  rw [LinearEquiv.finrank_eq (Submodule.prodEquiv (Submodule.span R sV)
    (Submodule.span R sW)), Module.finrank_prod]

private theorem isCoordinateBounded_productSet [LinearOrder R] [IsStrictOrderedRing R]
    (hV : IsCoordinateBounded V) (hW : IsCoordinateBounded W) :
    IsCoordinateBounded (productSet V W) := by
  obtain ⟨a, ha, hVa⟩ := hV
  obtain ⟨b, _, hWb⟩ := hW
  refine ⟨max a b, ha.trans (le_max_left _ _), fun z hz => ?_⟩
  exact Fin.addCases
    (fun i => (hVa _ hz.1 i).trans (le_max_left _ _))
    (fun j => (hWb _ hz.2 j).trans (le_max_right _ _))

/-- The product of closed bounded nonsingular algebraic sets is closed, bounded, and nonsingular. -/
theorem IsClosedBoundedNonsingularAlgebraicSet.productSet
    [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R]
    (hV : IsClosedBoundedNonsingularAlgebraicSet V)
    (hW : IsClosedBoundedNonsingularAlgebraicSet W) :
    IsClosedBoundedNonsingularAlgebraicSet (AlgebraicSets.productSet V W) := by
  have hAlgebraic := isAlgebraicSet_productSet hV.algebraic hW.algebraic
  refine ⟨hAlgebraic, hAlgebraic.isClosed,
    isCoordinateBounded_productSet hV.isBounded hW.isBounded, ?_⟩
  obtain ⟨d, hd, hrV⟩ := hV.pureDim
  obtain ⟨e, he, hrW⟩ := hW.pureDim
  refine ⟨d + e, ?_, fun z hz => ?_⟩
  · rw [dim_productSet, hd, he]
    norm_cast
  · rw [jacobianRank_productSet hz]
    have hLeft := hrV _ hz.1
    have hRight := hrW _ hz.2
    omega

end MotivicMilnor.Section3.AlgebraicSets

namespace MotivicMilnor.Section3.Theorem323

open AlgebraicSets Semialgebraic SemialgebraicHomology

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R]
  [OrderTopology R] [IsRealClosed R] [TarskiSeidenberg R]

private theorem coeff_poincareF2_of_closedBounded (H : HomologyTheorems R)
    {X : Object R} (hX : X.IsClosedBounded) (i : ℕ) :
    (poincareF2 X).coeff i = (bettiF2 X i : ℤ) := by
  rw [coeff_poincareF2]
  split_ifs with hi
  · rfl
  · let := H.vanishesAboveAmbient X hX i (Nat.lt_of_not_ge hi)
    simp [bettiF2, Module.finrank_zero_of_subsingleton]

private theorem poincareF2_prod (H : HomologyTheorems R) {X Y : Object R}
    (hX : X.IsClosedBounded) (hY : Y.IsClosedBounded) (hXY : (X.prod Y).IsClosedBounded) :
    poincareF2 (X.prod Y) = poincareF2 X * poincareF2 Y := by
  ext i
  rw [coeff_poincareF2_of_closedBounded H hXY, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, H.kunneth X Y hX hY i, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_poincareF2_of_closedBounded H hX, coeff_poincareF2_of_closedBounded H hY,
    Nat.cast_mul]

/-- The Poincaré polynomial of a product of closed bounded nonsingular algebraic sets is
the product of their Poincaré polynomials. -/
theorem poincareF2_productSet (H : HomologyTheorems R) {n m : ℕ} {V : Set (Fin n → R)}
    {W : Set (Fin m → R)} (hV : IsClosedBoundedNonsingularAlgebraicSet V)
    (hW : IsClosedBoundedNonsingularAlgebraicSet W) :
    poincareF2 (isAlgebraicSet_productSet hV.algebraic hW.algebraic).toSemialgebraic =
      poincareF2 hV.algebraic.toSemialgebraic * poincareF2 hW.algebraic.toSemialgebraic := by
  have hProduct := hV.productSet hW
  change poincareF2 (hV.algebraic.toSemialgebraic.prod hW.algebraic.toSemialgebraic) = _
  exact poincareF2_prod H ⟨hV.isClosed, hV.isBounded⟩ ⟨hW.isClosed, hW.isBounded⟩
    ⟨hProduct.isClosed, hProduct.isBounded⟩

end MotivicMilnor.Section3.Theorem323
