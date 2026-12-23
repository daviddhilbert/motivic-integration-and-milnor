import MilnorSection3.Variety.RealPointComparison

/-!
# Section 3 · Immersions of affine varieties into affine spaces, on points

* `affinePt x`: the point of the scheme `𝔸^n_k` below `x : Fin n → k`.
* `mem_range_basicCellInclusion_iff`: the `k`-points of the variety `V(A) ∩ D(g)`.
* `exists_presentation_immersion`: a presentation of the coordinate algebra of an affine variety
  embeds the variety in an affine space.
* `exists_fraction_immersion`: quotients of polynomials that include the coordinate functions
  embed a cell `V(A) ∩ D(g)` in a larger affine space.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace MotivicMilnor.Section3.Variety.RealPointComparison

variable {k : Type} [Field k]

attribute [local instance] coordinateAlgebra affineSpace_isAffine

/-- The point of the scheme `𝔸^n_k` below a tuple `x : Fin n → k`. -/
def affinePt {n : ℕ} (x : Fin n → k) : (affineSpace k n).scheme :=
  PrimeSpectrum.comap (MvPolynomial.eval x) (default : PrimeSpectrum k)

/-- The `k`-point of `𝔸^n_k` with coordinates `x`. -/
def affinePoint {n : ℕ} (x : Fin n → k) : Variety.Point (affineSpace k n) :=
  ⟨Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)), by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (MvPolynomial.eval x).comp (algebraMap k (MvPolynomial (Fin n) k)) =
        RingHom.id k := by
      ext c
      simp [MvPolynomial.algebraMap_eq]
    rw [h]
    exact Spec.map_id _⟩

@[simp]
theorem affinePoint_val_default {n : ℕ} (x : Fin n → k) :
    (affinePoint x).val (default : PrimeSpectrum k) = affinePt x := rfl

/-- Every `k`-point of `𝔸^n_k` is given by its coordinates. -/
theorem exists_affinePoint_eq {n : ℕ} (p : Variety.Point (affineSpace k n)) :
    ∃ x : Fin n → k, p = affinePoint x :=
  ⟨_, Subtype.ext (affineSpace_point_val_eq n p)⟩

theorem asIdeal_affinePt {n : ℕ} (x : Fin n → k) (f : MvPolynomial (Fin n) k) :
    f ∈ (affinePt x : PrimeSpectrum (MvPolynomial (Fin n) k)).asIdeal ↔
      MvPolynomial.eval x f = 0 := by
  have hbot : (default : PrimeSpectrum k).asIdeal = ⊥ :=
    Ideal.eq_bot_of_prime (default : PrimeSpectrum k).asIdeal
  change MvPolynomial.eval x f ∈ (default : PrimeSpectrum k).asIdeal ↔ _
  rw [hbot, Ideal.mem_bot]

theorem affinePt_injective {n : ℕ} :
    Function.Injective (affinePt : (Fin n → k) → (affineSpace k n).scheme) := by
  intro x y hxy
  funext i
  have h : MvPolynomial.X i - MvPolynomial.C (x i) ∈
      (affinePt y : PrimeSpectrum (MvPolynomial (Fin n) k)).asIdeal := by
    rw [← hxy, asIdeal_affinePt]
    simp
  rw [asIdeal_affinePt] at h
  simpa [sub_eq_zero, eq_comm] using h

/-- The subset of `𝔸^n_k` underlying the variety `V(A) ∩ D(g)`. -/
theorem range_basicCellInclusion {n : ℕ} (A : Finset (MvPolynomial (Fin n) k))
    (g : MvPolynomial (Fin n) k) :
    Set.range (basicCellInclusion A g).hom =
      (PrimeSpectrum.zeroLocus (A : Set (MvPolynomial (Fin n) k)) ∩
        (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (MvPolynomial (Fin n) k))) :
        Set (PrimeSpectrum (MvPolynomial (Fin n) k))) := by
  let Z : Closeds (affineSpace k n).scheme :=
    ⟨PrimeSpectrum.zeroLocus (A : Set (MvPolynomial (Fin n) k)),
      PrimeSpectrum.isClosed_zeroLocus _⟩
  let U : (affineSpace k n).scheme.Opens :=
    (affineSpace k n).scheme.basicOpen
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv g)
  have hU : IsAffineOpen U :=
    (isAffineOpen_top (affineSpace k n).scheme).basicOpen _
  have hU_eq : (U : Set (affineSpace k n).scheme) =
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (MvPolynomial (Fin n) k))) :=
    congrArg (fun W : (affineSpace k n).scheme.Opens => (W : Set (affineSpace k n).scheme))
      (AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin n) k)) g)
  have h := Variety.AffinePresentation.closedInterAffineOpenInclusion_range
    (affineSpaceAffine k n) Z U hU
  rw [hU_eq] at h
  exact h

/-- The point below `x` lies in the variety `V(A) ∩ D(g)` exactly when `x` lies in the cell. -/
theorem mem_range_basicCellInclusion_iff {n : ℕ} (A : Finset (MvPolynomial (Fin n) k))
    (g : MvPolynomial (Fin n) k) (x : Fin n → k) :
    affinePt x ∈ Set.range (basicCellInclusion A g).hom ↔
      x ∈ RealConstructible.basicCell A g := by
  rw [range_basicCellInclusion]
  change (A : Set (MvPolynomial (Fin n) k)) ⊆
      (affinePt x : PrimeSpectrum (MvPolynomial (Fin n) k)).asIdeal ∧
    g ∉ (affinePt x : PrimeSpectrum (MvPolynomial (Fin n) k)).asIdeal ↔
    (∀ f ∈ A, MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x g ≠ 0
  rw [asIdeal_affinePt]
  refine and_congr_left fun _ => forall₂_congr fun f _ => ?_
  exact asIdeal_affinePt x f

/-- The morphism `X ⟶ 𝔸^N_k` from an affine variety given by an algebra homomorphism on
coordinates. -/
def toAffineSpace (X : Variety.Object k) [IsAffine X.scheme] {N : ℕ}
    (ψ : MvPolynomial (Fin N) k →ₐ[k] Γ(X.scheme, ⊤)) : Variety.Morphism X (affineSpace k N) where
  hom := X.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom)
  overBase := by
    change (X.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin N) k))) = _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : ψ.toRingHom.comp (algebraMap k (MvPolynomial (Fin N) k)) =
        algebraMap k Γ(X.scheme, ⊤) := ψ.comp_algebraMap
    rw [h]
    exact coordinateIso_overBase X

/-- The morphism of an algebra homomorphism `ψ` sends a `k`-point `q` to the point whose
coordinates are the values of `ψ` on the variables at `q`. -/
theorem pointMap_toAffineSpace (X : Variety.Object k) [IsAffine X.scheme] {N : ℕ}
    (ψ : MvPolynomial (Fin N) k →ₐ[k] Γ(X.scheme, ⊤)) (q : Variety.Point X) :
    Variety.pointMap (toAffineSpace X ψ) q =
      affinePoint fun l => affinePointEquiv X q (ψ (MvPolynomial.X l)) := by
  apply Subtype.ext
  change q.val ≫ X.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) = Spec.map _
  rw [← Category.assoc, ← specMap_affinePointEquiv, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  have h : (affinePointEquiv X q).comp ψ =
      MvPolynomial.aeval fun l => affinePointEquiv X q (ψ (MvPolynomial.X l)) := by
    ext l
    simp
  exact congrArg AlgHom.toRingHom h

/-- A morphism from an affine variety to an affine space is given by its action on
coordinates. -/
theorem eq_toAffineSpace (X : Variety.Object k) [IsAffine X.scheme] {N : ℕ}
    (f : Variety.Morphism X (affineSpace k N)) :
    f = toAffineSpace X ((affineAlgebraMap f).comp (affineSpaceCoordEquiv k N).toAlgHom) := by
  apply Variety.Morphism.ext
  change f.hom = X.scheme.isoSpec.hom ≫
    Spec.map ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) k))).inv ≫ f.hom.appTop)
  have hinv : (affineSpace k N).scheme.isoSpec.inv =
      Spec.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) k))).inv :=
    Scheme.isoSpec_Spec_inv (.of (MvPolynomial (Fin N) k))
  rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, ← hinv, Iso.hom_inv_id,
    Category.comp_id]

/-- A presentation of the coordinate algebra of an affine variety `X` embeds `X` in an affine
space, with the zero locus of the presentation as its set of `k`-points. -/
theorem exists_presentation_immersion (X : Variety.AffineObject k)
    (P : AffineCoordPresentation X) :
    ∃ τ : Variety.Morphism X.val (affineSpace k P.arity), IsImmersion τ.hom ∧
      ∀ z : Fin P.arity → k, affinePt z ∈ Set.range τ.hom ↔ z ∈ P.object.domain := by
  let _ := X.property
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom P.quotient.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ P.surjective
  have himm : IsImmersion (toAffineSpace X.val P.quotient).hom :=
    inferInstanceAs (IsImmersion (X.val.scheme.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom P.quotient.toRingHom)))
  refine ⟨toAffineSpace X.val P.quotient, himm, fun z => ?_⟩
  rw [← affinePoint_val_default, ← Variety.mem_range_pointMap_of_immersion_iff]
  constructor
  · rintro ⟨q, hq⟩
    rw [pointMap_toAffineSpace] at hq
    have hz : (fun l => affinePointEquiv X.val q (P.quotient (MvPolynomial.X l))) = z :=
      affinePt_injective (congrArg
        (fun p : Variety.Point (affineSpace k P.arity) => p.val (default : PrimeSpectrum k)) hq)
    rw [← hz]
    exact (P.pointEquiv (affinePointEquiv X.val q)).property
  · intro hz
    refine ⟨(affinePointEquiv X.val).symm (P.pointEquiv.symm ⟨z, hz⟩), ?_⟩
    rw [pointMap_toAffineSpace, Equiv.apply_symm_apply]
    exact congrArg affinePoint (congrArg Subtype.val (P.pointEquiv.apply_symm_apply ⟨z, hz⟩))

/-- A global section whose nonvanishing locus is everything is a unit. -/
theorem isUnit_of_basicOpen_eq_top {X : Scheme.{0}} (f : Γ(X, ⊤)) (h : X.basicOpen f = ⊤) :
    IsUnit f := by
  apply X.toRingedSpace.isUnit_of_isUnit_germ ⊤ f
  intro x hx
  have hxf : x ∈ X.basicOpen f := h.symm ▸ hx
  exact (X.toRingedSpace.mem_basicOpen f x hx).mp hxf

/-- The function `g` is a unit on the variety `V(A) ∩ D(g)`. -/
theorem isUnit_basicCell {n : ℕ} (A : Finset (MvPolynomial (Fin n) k))
    (g : MvPolynomial (Fin n) k) :
    IsUnit (affineAlgebraMap (basicCellInclusion A g) (affineSpaceCoordEquiv k n g)) := by
  apply isUnit_of_basicOpen_eq_top
  change (basicCellVariety A g).val.scheme.basicOpen
    ((basicCellInclusion A g).hom.appTop
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv g)) = ⊤
  rw [← Scheme.preimage_basicOpen_top]
  apply TopologicalSpace.Opens.ext
  apply Set.eq_univ_of_forall
  intro w
  have hw : (basicCellInclusion A g).hom w ∈ Set.range (basicCellInclusion A g).hom := ⟨w, rfl⟩
  rw [range_basicCellInclusion] at hw
  have hU := AlgebraicGeometry.basicOpen_eq_of_affine
    (R := CommRingCat.of (MvPolynomial (Fin n) k)) g
  change (basicCellInclusion A g).hom w ∈ (affineSpace k n).scheme.basicOpen
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv g)
  exact hU ▸ hw.2

/-- Let `P l / Q`, for `l : Fin N`, be quotients of polynomials on the cell `V(A) ∩ D(g)`, where
`Q` divides `g`. If the coordinate functions are among these quotients, they define an immersion
of the variety `V(A) ∩ D(g)` in `𝔸^N_k`. -/
theorem exists_fraction_immersion {n N : ℕ} (A : Finset (MvPolynomial (Fin n) k))
    (g Q : MvPolynomial (Fin n) k) (hQ : Q ∣ g) (P : Fin N → MvPolynomial (Fin n) k)
    (e : Fin n → Fin N) (hP : ∀ i, P (e i) = MvPolynomial.X i * Q) :
    ∃ τ : Variety.Morphism (basicCellVariety A g).val (affineSpace k N), IsImmersion τ.hom ∧
      ∀ z : Fin N → k, affinePt z ∈ Set.range τ.hom ↔
        ∃ x ∈ RealConstructible.basicCell A g,
          ∀ l, z l = MvPolynomial.eval x (P l) / MvPolynomial.eval x Q := by
  let _ := (basicCellVariety A g).property
  let W := (basicCellVariety A g).val
  let i := basicCellInclusion A g
  have hi : IsImmersion i.hom := basicCellInclusion_isImmersion A g
  let ι : MvPolynomial (Fin n) k →ₐ[k] Γ(W.scheme, ⊤) :=
    (affineAlgebraMap i).comp (affineSpaceCoordEquiv k n).toAlgHom
  have hιi : i = toAffineSpace W ι := eq_toAffineSpace W i
  have hu : IsUnit (ι Q) := isUnit_of_dvd_unit (map_dvd ι hQ) (isUnit_basicCell A g)
  obtain ⟨u, hu⟩ := hu
  let ψ : MvPolynomial (Fin N) k →ₐ[k] Γ(W.scheme, ⊤) :=
    MvPolynomial.aeval fun l => ι (P l) * (↑u⁻¹ : Γ(W.scheme, ⊤))
  have hψX : ∀ l, ψ (MvPolynomial.X l) = ι (P l) * (↑u⁻¹ : Γ(W.scheme, ⊤)) :=
    fun l => MvPolynomial.aeval_X _ l
  let τ := toAffineSpace W ψ
  have hψe : ψ.comp (MvPolynomial.rename e) = ι := by
    ext l
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, hψX, hP, map_mul, ← hu, mul_assoc,
      Units.mul_inv, mul_one]
  have hτ : IsImmersion τ.hom := by
    let π : (affineSpace k N).scheme ⟶ (affineSpace k n).scheme :=
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) e).toRingHom)
    have hcomp : τ.hom ≫ π = i.hom := by
      rw [hιi]
      change (W.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := k) e).toRingHom) =
          W.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ι.toRingHom)
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      exact congrArg AlgHom.toRingHom hψe
    have : IsImmersion (τ.hom ≫ π) := hcomp ▸ hi
    exact IsImmersion.of_comp τ.hom π
  -- coordinates of the image of a point of the cell
  have hpt : ∀ (q : Variety.Point W) (x : Fin n → k), Variety.pointMap i q = affinePoint x →
      Variety.pointMap τ q = affinePoint fun l =>
        MvPolynomial.eval x (P l) / MvPolynomial.eval x Q := by
    intro q x hqx
    let β := affinePointEquiv W q
    have hx : (fun l => β (ι (MvPolynomial.X l))) = x := by
      rw [hιi, pointMap_toAffineSpace] at hqx
      exact affinePt_injective (congrArg
        (fun p : Variety.Point (affineSpace k n) => p.val (default : PrimeSpectrum k)) hqx)
    have hβ : ∀ f, β (ι f) = MvPolynomial.eval x f := by
      intro f
      have h : β.comp ι = MvPolynomial.aeval x := by
        ext l
        rw [MvPolynomial.aeval_X, ← hx]
        rfl
      exact (DFunLike.congr_fun h f).trans (by rw [MvPolynomial.aeval_def]; rfl)
    rw [pointMap_toAffineSpace]
    congr 1
    funext l
    change β (ψ (MvPolynomial.X l)) = _
    have hinv : β (↑u⁻¹ : Γ(W.scheme, ⊤)) = (MvPolynomial.eval x Q)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hβ Q, ← hu, ← map_mul, Units.inv_mul, map_one]
    rw [hψX, map_mul, hβ, hinv, div_eq_mul_inv]
  refine ⟨τ, hτ, fun z => ?_⟩
  rw [← affinePoint_val_default, ← Variety.mem_range_pointMap_of_immersion_iff]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨x, hx⟩ := exists_affinePoint_eq (Variety.pointMap i q)
    refine ⟨x, ?_, ?_⟩
    · rw [← mem_range_basicCellInclusion_iff, ← affinePoint_val_default, ← hx]
      exact ⟨q.val (default : PrimeSpectrum k), rfl⟩
    · have h := (hpt q x hx).symm.trans hq
      intro l
      exact (congrFun (affinePt_injective (congrArg
        (fun p : Variety.Point (affineSpace k N) => p.val (default : PrimeSpectrum k)) h)) l).symm
  · rintro ⟨x, hx, hz⟩
    rw [← mem_range_basicCellInclusion_iff, ← affinePoint_val_default,
      ← Variety.mem_range_pointMap_of_immersion_iff] at hx
    obtain ⟨q, hq⟩ := hx
    exact ⟨q, (hpt q x hq).trans (congrArg affinePoint (funext hz).symm)⟩

end MotivicMilnor.Section3.Variety.RealPointComparison
