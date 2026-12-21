import MilnorSection3.Poincare.AlgebraicSets
import MilnorSection3.Poincare.BaseChangeReal

/-!
# Section 3.5 · Base change in affine coordinates

The extension in Remark 3.24 is described in affine coordinates by extending coefficients in
the defining equations. Reduced affine schemes use the radical of the defining ideal. An
algebraic set uses its vanishing ideal, which also specifies its scheme and Grothendieck class.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DiamondIntegral.Section5
open scoped TensorProduct

namespace MotivicMilnor.Section3

namespace BaseChangeEquations

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] {n : ℕ}

/-- The extension of a polynomial ideal along the map on coefficients. -/
abbrev extendIdeal (I : Ideal (MvPolynomial (Fin n) k)) : Ideal (MvPolynomial (Fin n) K) :=
  I.map (MvPolynomial.map (algebraMap k K))

/-- The reduced affine scheme cut out by a polynomial ideal. -/
def equationsVariety (I : Ideal (MvPolynomial (Fin n) k)) : Variety.Object k := by
  letI : IsReduced (MvPolynomial (Fin n) k ⧸ I.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical I)
  letI : Algebra.FiniteType k (MvPolynomial (Fin n) k ⧸ I.radical) :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin n) k) inferInstance inferInstance
  exact AlgebraicSets.specVarietyOfAlgebra (MvPolynomial (Fin n) k ⧸ I.radical)

/-- Tensoring a polynomial quotient by a coefficient field gives the quotient by the
extended ideal. -/
def tensorQuotientEquiv (I : Ideal (MvPolynomial (Fin n) k)) :
    K ⊗[k] (MvPolynomial (Fin n) k ⧸ I) ≃ₐ[K]
      MvPolynomial (Fin n) K ⧸ extendIdeal K I := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k K
  let j : MvPolynomial (Fin n) k →ₐ[k] K ⊗[k] MvPolynomial (Fin n) k :=
    Algebra.TensorProduct.includeRight
  have hj : e.toRingHom.comp j.toRingHom = MvPolynomial.map (algebraMap k K) := by
    apply RingHom.ext
    intro p
    change e (1 ⊗ₜ[k] p) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  let e₁ := Algebra.TensorProduct.tensorQuotientEquiv (R := k) K (MvPolynomial (Fin n) k) K I
  have hI : extendIdeal K I = Ideal.map e.toRingHom (Ideal.map j.toRingHom I) := by
    rw [Ideal.map_map, hj]
  exact e₁.trans (Ideal.quotientEquivAlg _ _ e hI)

/-- Taking the radical after extending an ideal absorbs any radical taken before extension. -/
theorem extendIdeal_radical (I : Ideal (MvPolynomial (Fin n) k)) :
    (extendIdeal K I.radical).radical = (extendIdeal K I).radical := by
  apply le_antisymm
  · exact (Ideal.radical_isRadical _).radical_le_iff.mpr
      (Ideal.map_radical_le (MvPolynomial.map (algebraMap k K)))
  · exact Ideal.radical_mono (Ideal.map_mono Ideal.le_radical)

/-- The quotient by the radical has the same spectrum of prime ideals as the original
polynomial quotient. -/
theorem spec_factor_radical_surjective (I : Ideal (MvPolynomial (Fin n) K)) :
    Function.Surjective
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (S := I) Ideal.le_radical))) := by
  let f := Ideal.Quotient.factor (S := I) Ideal.le_radical
  rw [← Set.range_eq_univ]
  change Set.range (PrimeSpectrum.comap f) = _
  rw [range_comap_of_surjective _ _ (Ideal.Quotient.factor_surjective Ideal.le_radical),
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk I.radical p = 0 at hx
  obtain ⟨m, hm⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hx
  exact ⟨m, Ideal.mem_bot.mpr (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)⟩

set_option backward.isDefEq.respectTransparency true in
/-- A basis of the coefficient extension expands any polynomial into a finite sum of scalar
multiples of polynomials over the original field. -/
private theorem exists_basis_sum {ι : Type} (b : Module.Basis ι k K)
    (p : MvPolynomial (Fin n) K) :
    ∃ (s : Finset ι) (q : ι → MvPolynomial (Fin n) k),
      p = ∑ i ∈ s, MvPolynomial.C (b i) * MvPolynomial.map (algebraMap k K) (q i) := by
  classical
  let A := MvPolynomial (Fin n) k
  let e₁ : K ⊗[k] A ≃ₗ[k] ι →₀ A :=
    (b.repr.rTensor A).trans (TensorProduct.finsuppScalarLeft k A ι)
  let e₂ := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k K
  let q := e₁ (e₂.symm p)
  have hp : e₂.symm p = e₁.symm q := (e₁.symm_apply_apply _).symm
  refine ⟨q.support, q, ?_⟩
  have hq : (∑ i ∈ q.support, Finsupp.single i (q i)) = q := Finsupp.sum_single q
  let e : (ι →₀ A) ≃+ MvPolynomial (Fin n) K := e₁.symm.toAddEquiv.trans e₂.toRingEquiv.toAddEquiv
  calc
    p = e q := by
      change p = e₂ (e₁.symm q)
      rw [← hp, e₂.apply_symm_apply]
    _ = e (∑ i ∈ q.support, Finsupp.single i (q i)) := congrArg e hq.symm
    _ = ∑ i ∈ q.support, e (Finsupp.single i (q i)) :=
      map_sum e.toAddMonoidHom (fun i : ι => Finsupp.single i (q i)) q.support
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change e₂ (e₁.symm (Finsupp.single i (q i))) = _
      have ht : e₁.symm (Finsupp.single i (q i)) = b i ⊗ₜ[k] q i := by simp [e₁]
      rw [ht]
      change MvPolynomial.algebraTensorAlgEquiv k K (b i ⊗ₜ[k] (q i : MvPolynomial (Fin n) k)) = _
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- The ideal of equations of the images of ground-field points is the extended vanishing
ideal. Linear independence of the coefficient basis detects all the vanishing conditions. -/
theorem map_vanishingIdeal_image (V : Set (Fin n → k)) :
    (AlgebraicSets.vanishingIdeal V).map (MvPolynomial.map (algebraMap k K)) =
      AlgebraicSets.vanishingIdeal ((fun x : Fin n → k => algebraMap k K ∘ x) '' V) := by
  let f : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) K := MvPolynomial.map (algebraMap k K)
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx, map_zero]
  · intro p hp
    let b := Module.Free.chooseBasis k K
    obtain ⟨s, q, rfl⟩ := exists_basis_sum K b p
    apply Ideal.sum_mem
    intro i hi
    have hq : q i ∈ AlgebraicSets.vanishingIdeal V := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      have he := MvPolynomial.mem_vanishingIdeal_iff.mp hp _ ⟨x, hx, rfl⟩
      simp only [MvPolynomial.aeval_eq_eval, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map,
        ← MvPolynomial.eval₂_comp] at he
      have hl : ∑ j ∈ s, MvPolynomial.eval x (q j) • b j = 0 := by
        convert he using 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Algebra.smul_def, mul_comm]
      exact (linearIndependent_iff'.mp b.linearIndependent) s _ hl i hi
    exact (Ideal.map f (AlgebraicSets.vanishingIdeal V)).mul_mem_left _ (Ideal.mem_map_of_mem f hq)


/-- An equation ideal evaluated in the extension and its coefficient extension have the
same zero locus. -/
theorem zeroLocus_extendIdeal (I : Ideal (MvPolynomial (Fin n) k)) :
    MvPolynomial.zeroLocus K (extendIdeal K I) = MvPolynomial.zeroLocus K I := by
  ext x
  change extendIdeal K I ≤ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) K →ₐ[K] K) ↔
    I ≤ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] K)
  rw [Ideal.map_le_iff_le_comap]
  simp only [IsConcreteLE.le_iff, Ideal.mem_comap, RingHom.mem_ker,
    MvPolynomial.aeval_map_algebraMap]

end BaseChangeEquations

namespace Variety

open BaseChangeEquations

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] {n : ℕ}

/-- Affine base change for Remark 3.24. The reduced variety cut out by a polynomial ideal
extends to the reduced variety cut out by its images under the coefficient map. The radical
implements the convention that the schemes representing varieties are reduced. -/
def baseChange_equations (I : Ideal (MvPolynomial (Fin n) k)) :
    Iso (baseChange K (equationsVariety I)) (equationsVariety (extendIdeal K I)) := by
  let A := MvPolynomial (Fin n) k ⧸ I.radical
  let J := extendIdeal K I.radical
  let e := tensorQuotientEquiv K I.radical
  let f : Spec (.of (MvPolynomial (Fin n) K ⧸ J.radical)) ⟶
      Spec (.of (MvPolynomial (Fin n) K ⧸ J)) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor Ideal.le_radical))
  let p : pullback (Spec.algebraMap k A) (Spec.algebraMap k K) ≅
      Spec (.of (MvPolynomial (Fin n) K ⧸ J)) :=
    pullbackSymmetry _ _ ≪≫ pullbackSpecIso k K A ≪≫
      Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  let g : (baseChange K (equationsVariety I)).scheme ⟶
      Spec (.of (MvPolynomial (Fin n) K ⧸ J)) :=
    schemeReductionMap _ ≫ p.hom
  letI : AlgebraicGeometry.IsReduced (baseChange K (equationsVariety I)).scheme :=
    (baseChange K (equationsVariety I)).reduced
  letI : AlgebraicGeometry.IsReduced (equationsVariety J).scheme := (equationsVariety J).reduced
  letI : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective Ideal.le_radical)
  letI : IsClosedImmersion g := by
    have := schemeReductionMap_isClosedImmersion (pullback (Spec.algebraMap k A) (Spec.algebraMap k K))
    change IsClosedImmersion (schemeReductionMap _ ≫ p.hom)
    infer_instance
  have h : Set.range g = Set.range f := by
    rw [Set.range_eq_univ.mpr (spec_factor_radical_surjective K J)]
    exact Set.range_eq_univ.mpr
      ((Scheme.homeoOfIso p).surjective.comp (schemeReductionMap_surjective _))
  have hp : p.hom ≫ Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ J) = pullback.snd _ _ := by
    have he : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ J) =
        Spec.algebraMap K (K ⊗[k] A) := by
      rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
      congr 1
      ext x
      exact e.symm.commutes x
    change (pullbackSymmetry _ _).hom ≫ (pullbackSpecIso k K A).hom ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ J) = pullback.snd _ _
    rw [he, pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst]
  have hf : f ≫ Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ J) =
      Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ J.radical) := by
    rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    congr 1
  have hj : (equationsVariety J).toBase = f ≫
      Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ J) := hf.symm
  have hJ : J.radical = (extendIdeal K I).radical := extendIdeal_radical K I
  have hIso : Iso (baseChange K (equationsVariety I)) (equationsVariety J) :=
    ⟨reducedImmersionIso g f h, by
      rw [hj, ← Category.assoc, reducedImmersionIso_fac]
      change (schemeReductionMap _ ≫ p.hom) ≫
        Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ J) = (baseChange K (equationsVariety I)).toBase
      rw [Category.assoc, hp]
      rfl⟩
  exact hIso.trans (by
    let eJ := Ideal.quotientEquivAlgOfEq K hJ
    refine ⟨Scheme.Spec.mapIso eJ.symm.toRingEquiv.toCommRingCatIso.op, ?_⟩
    change Spec.map (CommRingCat.ofHom eJ.symm.toRingHom) ≫
      Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ (extendIdeal K I).radical) =
        Spec.algebraMap K (MvPolynomial (Fin n) K ⧸ J.radical)
    rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    congr 1)

end Variety

namespace AlgebraicSets

open BaseChangeEquations

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] {n : ℕ}

/-- The affine set over the extended field in Remark 3.24. The equations are those in the
original vanishing ideal, evaluated in the new field. -/
def extend (V : Set (Fin n → k)) : Set (Fin n → K) :=
  MvPolynomial.zeroLocus K (vanishingIdeal V)

/-- The extended affine set in Remark 3.24 is algebraic over the new field. -/
theorem extend_isAlgebraic (V : Set (Fin n → k)) : IsAlgebraicSet (extend K V) := by
  have h : extend K V = MvPolynomial.zeroLocus K (extendIdeal K (vanishingIdeal V)) :=
    (zeroLocus_extendIdeal K _).symm
  change MvPolynomial.zeroLocus K (vanishingIdeal (extend K V)) = extend K V
  rw [h]
  exact le_antisymm
    (MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus _))
    (MvPolynomial.zeroLocus_vanishingIdeal_le _)

/-- The vanishing ideal of the extended set in Remark 3.24 is the extended vanishing ideal.
Ground-field points are Zariski dense in the extended affine scheme, as follows by expanding
equations in a basis of the coefficient extension. -/
theorem vanishingIdeal_extend (V : Set (Fin n → k)) :
    vanishingIdeal (extend K V) = extendIdeal K (vanishingIdeal V) := by
  have h : extend K V = MvPolynomial.zeroLocus K (extendIdeal K (vanishingIdeal V)) :=
    (zeroLocus_extendIdeal K _).symm
  rw [h]
  refine le_antisymm ?_ (MvPolynomial.le_vanishingIdeal_zeroLocus _)
  have hImage : ((fun x : Fin n → k => algebraMap k K ∘ x) '' V) ⊆
      MvPolynomial.zeroLocus K (extendIdeal K (vanishingIdeal V)) :=
    MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.mpr (map_vanishingIdeal_image K V).le
  exact (MvPolynomial.vanishingIdeal_anti_mono hImage).trans (map_vanishingIdeal_image K V).ge

/-- Closedness of the affine extension in Remark 3.24 follows from polynomial continuity in
the order topology. -/
theorem extend_isClosed [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
    [OrderTopology K] (V : Set (Fin n → k)) : IsClosed (extend K V) :=
  (extend_isAlgebraic K V).isClosed

end AlgebraicSets

namespace BaseChangeEquations

/-- The affine variety of a vanishing ideal is the reduced affine variety cut out by that ideal. -/
def algebraicSetEquationsIso {k : Type} [Field k] {n : ℕ} (V : Set (Fin n → k)) :
    Variety.Iso (equationsVariety (AlgebraicSets.vanishingIdeal V))
      (AlgebraicSets.algebraicSetVariety V) := by
  let e := Ideal.quotientEquivAlgOfEq k (AlgebraicSets.vanishingIdeal_isRadical V).radical
  refine ⟨Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op, ?_⟩
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Spec.algebraMap k (AlgebraicSets.coordinateRing V) =
      Spec.algebraMap k (MvPolynomial (Fin n) k ⧸ (AlgebraicSets.vanishingIdeal V).radical)
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1

end BaseChangeEquations

namespace AlgebraicSets

open BaseChangeEquations

/-- The variety of the extended algebraic set in Remark 3.24 is the base change of the variety
of the original set. The coordinate rings use the vanishing ideals of their respective point
sets. -/
def baseChange_algebraicSetIso {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
    {n : ℕ} (V : Set (Fin n → k)) :
    Variety.Iso (Variety.baseChange K (algebraicSetVariety V)) (algebraicSetVariety (extend K V)) :=
  (Variety.baseChangeIso K (algebraicSetEquationsIso V).symm).trans <|
    (Variety.baseChange_equations K (vanishingIdeal V)).trans (by
      rw [← vanishingIdeal_extend K V]
      exact algebraicSetEquationsIso (extend K V))

end AlgebraicSets

namespace RealVariety

/-- On the class of an affine algebraic set, the scalar extension in Remark 3.24 gives the
class of the algebraic set defined by the same equations over the extended real closed field.
In particular this applies to the closed bounded nonsingular sets that normalize the virtual
Poincaré polynomial. -/
@[simp]
theorem baseChange_algebraicSetClass {R : Type} (S : Type) [Field R] [Field S]
    [LinearOrder R] [LinearOrder S] [IsStrictOrderedRing R] [IsStrictOrderedRing S]
    [IsRealClosed R] [IsRealClosed S] [Algebra R S] [Semialgebraic.RealClosedFieldTransfer R S]
    {n : ℕ} (V : Set (Fin n → R)) :
    baseChange S (AlgebraicSets.algebraicSetClass V) =
      AlgebraicSets.algebraicSetClass (AlgebraicSets.extend S V) := by
  rw [AlgebraicSets.algebraicSetClass, baseChange_cls]
  exact cls_iso (AlgebraicSets.baseChange_algebraicSetIso S V)

end RealVariety

end MotivicMilnor.Section3
