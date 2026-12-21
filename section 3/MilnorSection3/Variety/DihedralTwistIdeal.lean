import MilnorSection3.Variety.DihedralTwist
import MilnorSection3.Variety.DihedralLinearIdeal
import MilnorSection3.Variety.DihedralForgetful

/-!
# Section 3 · Remark 3.5 on `K^{δ̂} Var_ℝ`: preservation of the linear-action ideal

Formalization of the remainder of Remark 3.5 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin), descending the ring involution `twistRaw ξ` from `K^{♭, δ̂} Var_ℝ` to
`K^{δ̂} Var_ℝ`.

This file proves:

* `antilinearInvolution_linearly_conjugate_conj`: every antilinear involution `s` of `ℂ^n`
  (additive, `s (z • v) = conj z • s v`, `s ∘ s = id`) is linearly conjugate to coordinatewise
  complex conjugation, by extracting a `ℂ`-basis of `s`-fixed vectors from the spanning family
  `e_j + s e_j`, `i (e_j − s e_j)`;
* on complex points of `(𝔸^n_ℂ, ĥ)^φ`, the twisted real structure acts as `x ↦ conj (ρ(ξ_N) x)`
  (`DihedralVariety.affineComplexPointEquiv_conjPoint_twist_linearObject`), which is an antilinear
  involution of `ℂ^n`;
* conjugating this antilinear involution to coordinatewise conjugation and transporting `ρ` yields
  an explicit good linear `δ̂`-action `a.twist ξ` of the same finite level `a.N` together with a
  dihedral isomorphism `twistLinearObjectIso ξ a : Iso (twist ξ (linearObject a))
  (linearObject (a.twist ξ))`, and the identity isomorphism
  `twistAffineTrivialIso ξ n : Iso (twist ξ (affineTrivial n)) (affineTrivial n)`;
* `twistRaw ξ` maps each generator (3.2) to a generator of the same form (`twistRaw_linearRelation`,
  `twistRaw_mem_linearRelations`) and maps `linearIdeal` onto itself (`twistRaw_linearIdeal`);
* the induced ring involution `DihedralVariety.twistK ξ : DihedralVariety.K ≃+* DihedralVariety.K`
  satisfying `twistK ξ (clsK 𝐗) = clsK (twist ξ 𝐗)`, `twistK ξ ∘ qDelta = qDelta ∘ twistRaw ξ`,
  involutivity (`twistK_involutive`), and independence of the topological generator
  (`twistK_eq_of_isTopologicalGenerator`);
* the natural ring involution `remark_3_5_involution : KDeltaHatVarR ≃+* KDeltaHatVarR` built with
  `windingRootSystem`, with `remark_3_5_involution_eq` showing it equals `DihedralVariety.twistK ξ`
  for every topological generator `ξ` of `μ̂`.

## Namespace conventions

* Auxiliary lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralTwistIdeal`.
* Dihedral-variety constructions (`GoodLinearAction.twist`, `twistLinearObjectIso`,
  `twistAffineTrivialIso`, `twistRaw_linearIdeal`, `twistK`) live in
  `MotivicMilnor.Section3.DihedralVariety`.
* Paper-level statements (`antilinearInvolution_linearly_conjugate_conj`,
  `remark_3_5_involution`, `remark_3_5_involution_eq`, `remark_3_5_involution_clsK`,
  `remark_3_5_involution_involutive`, `remark_3_5_involution_comp_qDelta`) live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace DihedralVariety

namespace DihedralTwistIdeal

/-! ### Auxiliary linear algebra for antilinear involutions of `ℂ^n` -/

/-- Coordinatewise complex conjugation on `ℂ^n`. -/
def conjVec {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => Complex.conjAe (v i)

@[simp]
theorem conjVec_apply {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    conjVec v i = Complex.conjAe (v i) :=
  rfl

@[simp]
theorem conjVec_conjVec {n : ℕ} (v : Fin n → ℂ) :
    conjVec (conjVec v) = v := by
  funext i
  exact Complex.conj_conj (v i)

theorem conjVec_involutive (n : ℕ) : Function.Involutive (@conjVec n) :=
  conjVec_conjVec

theorem conjVec_add {n : ℕ} (u v : Fin n → ℂ) :
    conjVec (u + v) = conjVec u + conjVec v := by
  funext i
  exact map_add Complex.conjAe (u i) (v i)

theorem conjVec_smul {n : ℕ} (z : ℂ) (v : Fin n → ℂ) :
    conjVec (z • v) = Complex.conjAe z • conjVec v := by
  funext i
  exact map_mul Complex.conjAe z (v i)

theorem conjVec_pi_single_one (n : ℕ) (j : Fin n) :
    conjVec (Pi.single j (1 : ℂ) : Fin n → ℂ) = Pi.single j (1 : ℂ) :=
  DihedralLinearIdeal.conj_pi_single_one n j

theorem antilinear_zero {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v) :
    s 0 = 0 := by
  have h := hs_smul 0 0
  simpa only [zero_smul, map_zero] using h

theorem antilinear_neg {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v)
    (v : Fin n → ℂ) :
    s (-v) = -s v := by
  have h := hs_smul (-1 : ℂ) v
  simpa only [neg_one_smul, map_neg, map_one] using h

theorem antilinear_sub {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_add : ∀ u v, s (u + v) = s u + s v)
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v)
    (u v : Fin n → ℂ) :
    s (u - v) = s u - s v := by
  rw [sub_eq_add_neg, hs_add, antilinear_neg s hs_smul, ← sub_eq_add_neg]

theorem antilinear_sum {n : ℕ} {ι : Type*} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_add : ∀ u v, s (u + v) = s u + s v)
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v)
    (t : Finset ι) (f : ι → (Fin n → ℂ)) :
    s (∑ i ∈ t, f i) = ∑ i ∈ t, s (f i) := by
  refine Finset.induction_on t ?_ ?_
  · simp [antilinear_zero s hs_smul]
  · intro a t ha ih
    rw [Finset.sum_insert ha, hs_add, ih, Finset.sum_insert ha]

theorem fixed_add_self {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_add : ∀ u v, s (u + v) = s u + s v)
    (hs_inv : Function.Involutive s) (v : Fin n → ℂ) :
    s (v + s v) = v + s v := by
  rw [hs_add, hs_inv v, add_comm]

theorem fixed_I_smul_sub_self {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_add : ∀ u v, s (u + v) = s u + s v)
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v)
    (hs_inv : Function.Involutive s) (v : Fin n → ℂ) :
    s (Complex.I • (v - s v)) = Complex.I • (v - s v) := by
  rw [hs_smul, antilinear_sub s hs_add hs_smul, hs_inv v]
  change (starRingEnd ℂ Complex.I) • (s v - v) = Complex.I • (v - s v)
  rw [Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- The vectors fixed by an antilinear involution `s` of `ℂ^n` span `ℂ^n` over `ℂ`, since each
standard basis vector `e_j` is a `ℂ`-linear combination of `e_j + s e_j` and `i (e_j − s e_j)`. -/
theorem span_fixed_eq_top {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_add : ∀ u v, s (u + v) = s u + s v)
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v)
    (hs_inv : Function.Involutive s) :
    Submodule.span ℂ {v : Fin n → ℂ | s v = v} = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have he_mem : ∀ j : Fin n,
      (Pi.single j (1 : ℂ) : Fin n → ℂ) ∈ Submodule.span ℂ {w : Fin n → ℂ | s w = w} := by
    intro j
    let e : Fin n → ℂ := Pi.single j (1 : ℂ)
    have hu : e + s e ∈ Submodule.span ℂ {w : Fin n → ℂ | s w = w} :=
      Submodule.subset_span (fixed_add_self s hs_add hs_inv e)
    have hw : Complex.I • (e - s e) ∈ Submodule.span ℂ {w : Fin n → ℂ | s w = w} :=
      Submodule.subset_span (fixed_I_smul_sub_self s hs_add hs_smul hs_inv e)
    have hcomb : ((2 : ℂ)⁻¹) • ((e + s e) + (-Complex.I) • (Complex.I • (e - s e))) = e := by
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      have hadd : (e + s e) + (e - s e) = (2 : ℂ) • e := by
        rw [two_smul]
        abel
      rw [hadd, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    change e ∈ Submodule.span ℂ {w : Fin n → ℂ | s w = w}
    rw [← hcomb]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hu (Submodule.smul_mem _ _ hw))
  have hv : v = ∑ j : Fin n, v j • (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (v j) (he_mem j)

/-- Every antilinear involution `s` of `ℂ^n` admits a `ℂ`-basis of `s`-fixed vectors. -/
theorem exists_fixed_basis {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_add : ∀ u v, s (u + v) = s u + s v)
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v)
    (hs_inv : Function.Involutive s) :
    ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ), ∀ j : Fin n, s (b j) = b j := by
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℂ ({v : Fin n → ℂ | s v = v} : Set (Fin n → ℂ))
  have ht_top : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : t → (Fin n → ℂ))) := by
    rw [Subtype.range_coe, ht_span, span_fixed_eq_top s hs_add hs_smul hs_inv]
  let b₀ : Module.Basis t ℂ (Fin n → ℂ) := Module.Basis.mk ht_li ht_top
  have : Finite t := Module.Finite.finite_basis b₀
  let : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fin_fun, Fintype.card_fin]
  let e : t ≃ Fin n := Fintype.equivOfCardEq hcard
  refine ⟨b₀.reindex e, fun j => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact ht_sub (e.symm j).property

/-- In a `ℂ`-basis of `s`-fixed vectors, the antilinear involution `s` becomes coordinatewise
complex conjugation. -/
theorem basis_equivFun_antilinear {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_add : ∀ u v, s (u + v) = s u + s v)
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v)
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (hb : ∀ j : Fin n, s (b j) = b j)
    (v : Fin n → ℂ) :
    b.equivFun (s v) = conjVec (b.equivFun v) := by
  have hv : ∑ j : Fin n, b.equivFun v j • b j = v := b.sum_equivFun v
  have hsv : s v = ∑ j : Fin n, Complex.conjAe (b.equivFun v j) • b j := by
    conv_lhs => rw [← hv]
    rw [antilinear_sum s hs_add hs_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs_smul, hb j]
  rw [hsv, map_sum]
  funext i
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, conjVec_apply,
    Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Conjugation of `ℂ`-linear maps and polynomial coordinate changes -/

/-- Conjugate a `ℂ`-linear endomorphism `f` of `ℂ^n` by coordinatewise complex conjugation:
`v ↦ conj (f (conj v))`. -/
def conjLinearMap {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v := conjVec (f (conjVec v))
  map_add' u v := by
    rw [conjVec_add, map_add, conjVec_add]
  map_smul' z v := by
    simp only [RingHom.id_apply]
    rw [conjVec_smul, map_smul, conjVec_smul]
    have hz : Complex.conjAe (Complex.conjAe z) = z := Complex.conj_conj z
    rw [hz]

@[simp]
theorem conjLinearMap_apply {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ) :
    conjLinearMap f v = conjVec (f (conjVec v)) :=
  rfl

/-- Commutation of coefficientwise polynomial conjugation with `linearPolynomialMap`. -/
theorem affineConjRingHom_comp_linearPolynomialMap_eq {n : ℕ}
    (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    (DihedralLinearIdeal.affineConjRingHom n).comp (linearPolynomialMap f).toRingHom =
      (linearPolynomialMap (conjLinearMap f)).toRingHom.comp
        (DihedralLinearIdeal.affineConjRingHom n) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    change DihedralLinearIdeal.affineConjRingHom n ((linearPolynomialMap f) (MvPolynomial.C z)) =
      (linearPolynomialMap (conjLinearMap f))
        (DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.C z))
    rw [linearPolynomialMap, MvPolynomial.aeval_C, DihedralLinearIdeal.affineConjRingHom_algebraMap,
      DihedralLinearIdeal.affineConjRingHom_C, linearPolynomialMap, MvPolynomial.aeval_C]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      DihedralLinearIdeal.affineConjRingHom_X, linearPolynomialMap, MvPolynomial.aeval_X,
      map_sum, map_mul, DihedralLinearIdeal.affineConjRingHom_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    change Complex.conjAe (f (Pi.single j 1) i) = conjVec (f (conjVec (Pi.single j 1))) i
    rw [conjVec_pi_single_one n j, conjVec_apply]

/-! ### The twisted real structure on `ℂ^n` for a `GoodLinearAction` -/

/-- On complex points `ℂ^n`, the twisted real structure of `twist ξ (linearObject a)` acts as
`v ↦ conj (a.ρ (π_{a.N} ξ) v)`. -/
def twistedConj {n : ℕ} (ξ : muHat) (a : GoodLinearAction n) (v : Fin n → ℂ) : Fin n → ℂ :=
  conjVec (a.ρ (finiteRootProjection a.N ξ) v)

theorem twistedConj_add {n : ℕ} (ξ : muHat) (a : GoodLinearAction n) (u v : Fin n → ℂ) :
    twistedConj ξ a (u + v) = twistedConj ξ a u + twistedConj ξ a v := by
  unfold twistedConj
  rw [map_add, conjVec_add]

theorem twistedConj_smul {n : ℕ} (ξ : muHat) (a : GoodLinearAction n)
    (z : ℂ) (v : Fin n → ℂ) :
    twistedConj ξ a (z • v) = Complex.conjAe z • twistedConj ξ a v := by
  unfold twistedConj
  rw [map_smul, conjVec_smul]

theorem twistedConj_involutive {n : ℕ} (ξ : muHat) (a : GoodLinearAction n) :
    Function.Involutive (twistedConj ξ a) := by
  intro v
  unfold twistedConj
  have h := a.compatible_fun (finiteRootProjection a.N ξ)
    (conjVec (a.ρ (finiteRootProjection a.N ξ) v))
  change conjVec (a.ρ (finiteRootProjection a.N ξ) (conjVec (a.ρ (finiteRootProjection a.N ξ) v))) =
    a.ρ (finiteRootProjection a.N ξ)⁻¹
      (conjVec (conjVec (a.ρ (finiteRootProjection a.N ξ) v))) at h
  rw [h, conjVec_conjVec]
  change (a.ρ (finiteRootProjection a.N ξ)⁻¹ * a.ρ (finiteRootProjection a.N ξ)) v = v
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

/-- The dihedral inversion relation for `twistedConj ξ a` and `a.ρ`:
`s (ρ(ζ) (s v)) = ρ(ζ⁻¹) v`. -/
theorem twistedConj_inversion {n : ℕ} (ξ : muHat) (a : GoodLinearAction n)
    (ζ : rootsOfUnity (a.N : ℕ) ℂ) (v : Fin n → ℂ) :
    twistedConj ξ a (a.ρ ζ (twistedConj ξ a v)) = a.ρ ζ⁻¹ v := by
  unfold twistedConj
  set ζ₀ : rootsOfUnity (a.N : ℕ) ℂ := finiteRootProjection a.N ξ
  have h1 : a.ρ ζ₀ (a.ρ ζ (conjVec (a.ρ ζ₀ v))) = a.ρ (ζ₀ * ζ) (conjVec (a.ρ ζ₀ v)) := by
    rw [map_mul]
    rfl
  rw [h1]
  have h2 := a.compatible_fun (ζ₀ * ζ) (conjVec (a.ρ ζ₀ v))
  change conjVec (a.ρ (ζ₀ * ζ) (conjVec (a.ρ ζ₀ v))) =
    a.ρ (ζ₀ * ζ)⁻¹ (conjVec (conjVec (a.ρ ζ₀ v))) at h2
  rw [h2, conjVec_conjVec]
  change (a.ρ (ζ₀ * ζ)⁻¹ * a.ρ ζ₀) v = a.ρ ζ⁻¹ v
  rw [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- Compatibility of `twistedConj ξ a` with `a.ρ`: `s (ρ(ζ) v) = ρ(ζ⁻¹) (s v)`. -/
theorem twistedConj_compatible {n : ℕ} (ξ : muHat) (a : GoodLinearAction n)
    (ζ : rootsOfUnity (a.N : ℕ) ℂ) (v : Fin n → ℂ) :
    twistedConj ξ a (a.ρ ζ v) = a.ρ ζ⁻¹ (twistedConj ξ a v) := by
  have h := twistedConj_inversion ξ a ζ (twistedConj ξ a v)
  rwa [twistedConj_involutive ξ a v] at h

/-- If `g : ℂ^n ≃ₗ[ℂ] ℂ^n` conjugates `twistedConj ξ a` to coordinatewise conjugation, then
`conjLinearMap g ∘ a.ρ(π_{a.N} ξ) = g`. -/
theorem conjLinearMap_comp_rho_eq {n : ℕ} (ξ : muHat) (a : GoodLinearAction n)
    (g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hg : ∀ v : Fin n → ℂ, g (twistedConj ξ a v) = conjVec (g v)) :
    (conjLinearMap g.toLinearMap).comp (a.ρ (finiteRootProjection a.N ξ)).toLinearMap =
      g.toLinearMap := by
  apply LinearMap.ext
  intro v
  change conjVec (g (twistedConj ξ a v)) = g v
  rw [hg v, conjVec_conjVec]

/-- The `μ̂`-equivariant polynomial identity for transporting `a.ρ` along `g`:
`linearPolynomialMap (a.ρ ζ) ∘ linearPolynomialMap g = linearPolynomialMap g ∘ linearPolynomialMap (g (a.ρ ζ) g⁻¹)`. -/
theorem twistLinear_equivariant_algHom {n : ℕ} (a : GoodLinearAction n)
    (g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (ζ : rootsOfUnity (a.N : ℕ) ℂ) :
    (linearPolynomialMap (a.ρ ζ).toLinearMap).comp (linearPolynomialMap g.toLinearMap) =
      (linearPolynomialMap g.toLinearMap).comp
        (linearPolynomialMap (((MulAut.conj g) (a.ρ ζ)).toLinearMap)) := by
  rw [← linearPolynomialMap_comp, ← linearPolynomialMap_comp]
  refine congrArg linearPolynomialMap (LinearMap.ext fun v => ?_)
  change g (a.ρ ζ v) = g (a.ρ ζ (g.symm (g v)))
  rw [g.symm_apply_apply]

end DihedralTwistIdeal

end DihedralVariety

/-! ### Deliverable 1: antilinear involutions of `ℂ^n` -/

/-- **Remark 3.5** (linear conjugation of antilinear involutions of `ℂ^n`).

Every antilinear involution `s` of `ℂ^n` (additive, `s (z • v) = conj z • s v`, `s ∘ s = id`)
is linearly conjugate to coordinatewise complex conjugation: there exists a `ℂ`-linear automorphism
`g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)` with `g (s v) = conj (g v)` for all `v : Fin n → ℂ`.

Lean form: `ℂ^n` is modeled as `Fin n → ℂ`, complex conjugation is `Complex.conjAe`, and the
standard antilinear involution is coordinatewise conjugation `v ↦ fun i => Complex.conjAe (v i)`. -/
theorem antilinearInvolution_linearly_conjugate_conj {n : ℕ}
    (s : (Fin n → ℂ) → (Fin n → ℂ))
    (hs_add : ∀ u v, s (u + v) = s u + s v)
    (hs_smul : ∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v)
    (hs_inv : Function.Involutive s) :
    ∃ g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      ∀ v : Fin n → ℂ, g (s v) = fun i => Complex.conjAe (g v i) := by
  obtain ⟨b, hb⟩ := DihedralVariety.DihedralTwistIdeal.exists_fixed_basis s hs_add hs_smul hs_inv
  refine ⟨b.equivFun, fun v => ?_⟩
  exact DihedralVariety.DihedralTwistIdeal.basis_equivFun_antilinear s hs_add hs_smul b hb v

/-- Bundled conjugate-linear (`→ₛₗ[starRingEnd ℂ]`) form of
`antilinearInvolution_linearly_conjugate_conj`. -/
theorem antilinearInvolution_linearly_conjugate_conj_semilinear {n : ℕ}
    (s : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ))
    (hs_inv : Function.Involutive s) :
    ∃ g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      ∀ v : Fin n → ℂ, g (s v) = fun i => Complex.conjAe (g v i) :=
  antilinearInvolution_linearly_conjugate_conj s s.map_add (fun z v => s.map_smulₛₗ z v) hs_inv

/-! ### Deliverable 2: twisting linear objects and `affineTrivial n` -/

namespace DihedralVariety

open DihedralTwistIdeal

/-- On complex points identified with `Fin n → ℂ`, the real structure of `twist ξ (linearObject a)`
acts as `x ↦ conj (a.ρ (π_{a.N} ξ) x)`. -/
theorem affineComplexPointEquiv_conjPoint_twist_linearObject {n : ℕ} (ξ : muHat)
    (a : GoodLinearAction n) (p : (RealForm.affine n).X.Point (K := ℂ)) :
    RealForm.affineComplexPointEquiv n
        (RealForm.conjPoint (twist ξ (linearObject a)).toRealForm p) =
      fun i => Complex.conjAe
        (a.ρ (finiteRootProjection a.N ξ) (RealForm.affineComplexPointEquiv n p) i) := by
  set x : Fin n → ℂ := RealForm.affineComplexPointEquiv n p
  have hp : p = (RealForm.affineComplexPointEquiv n).symm x :=
    ((RealForm.affineComplexPointEquiv n).symm_apply_apply p).symm
  have hconj : RealForm.conjPoint (twist ξ (linearObject a)).toRealForm
        ((RealForm.affineComplexPointEquiv n).symm x) =
      (RealForm.affineComplexPointEquiv n).symm
        (fun i => Complex.conjAe (a.ρ (finiteRootProjection a.N ξ) x i)) := by
    apply Subtype.ext
    change specConj ≫ ((RealForm.affineComplexPointEquiv n).symm x).val ≫
        (((linearObject a).rot.action ξ).asIso.hom ≫ (RealStructure.affine n).sigma.asIso.hom) = _
    calc specConj ≫ ((RealForm.affineComplexPointEquiv n).symm x).val ≫
          (((linearObject a).rot.action ξ).asIso.hom ≫ (RealStructure.affine n).sigma.asIso.hom)
        = specConj ≫
          (((RealForm.affineComplexPointEquiv n).symm x).val ≫
            ((linearObject a).rot.action ξ).asIso.hom) ≫
          (RealStructure.affine n).sigma.asIso.hom := by
            rw [Category.assoc]
      _ = specConj ≫
          ((RealForm.affineComplexPointEquiv n).symm
            (a.ρ (finiteRootProjection a.N ξ) x)).val ≫
          (RealStructure.affine n).sigma.asIso.hom := by
            rw [linearObject_rot_point_apply a ξ x]
      _ = _ := congrArg Subtype.val
            (RealForm.conjPoint_affineComplexPointEquiv_symm n
              (a.ρ (finiteRootProjection a.N ξ) x))
  rw [hp, hconj, (RealForm.affineComplexPointEquiv n).apply_symm_apply]

/-- Transport a `GoodLinearAction` `a` along a `ℂ`-linear automorphism `g : ℂ^n ≃ₗ[ℂ] ℂ^n` that
conjugates the twisted real structure `x ↦ conj (a.ρ(ξ_N) x)` to coordinatewise complex
conjugation, obtaining a `GoodLinearAction` of the same finite level `a.N`. -/
def GoodLinearAction.twistOfConj {n : ℕ} (ξ : muHat) (a : GoodLinearAction n)
    (g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hg : ∀ v : Fin n → ℂ, g (twistedConj ξ a v) = conjVec (g v)) :
    GoodLinearAction n where
  N := a.N
  ρ := (MulAut.conj g).toMonoidHom.comp a.ρ
  compatible ζ y i := by
    change conjVec (g (a.ρ ζ (g.symm y))) i = g (a.ρ ζ⁻¹ (g.symm (conjVec y))) i
    have hginv : g.symm (conjVec y) = twistedConj ξ a (g.symm y) := by
      apply g.injective
      rw [g.apply_symm_apply, hg (g.symm y), g.apply_symm_apply]
    rw [hginv, ← hg (a.ρ ζ (g.symm y)), twistedConj_compatible ξ a ζ (g.symm y)]

@[simp]
theorem GoodLinearAction.twistOfConj_N {n : ℕ} (ξ : muHat) (a : GoodLinearAction n)
    (g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hg : ∀ v : Fin n → ℂ, g (twistedConj ξ a v) = conjVec (g v)) :
    (a.twistOfConj ξ g hg).N = a.N :=
  rfl

/-- Explicit dihedral isomorphism `twist ξ (linearObject a) ≅ linearObject (a.twistOfConj ξ g hg)`
induced by `linearCoordinateSchemeIso g`. -/
def twistLinearObjectIsoOfConj {n : ℕ} (ξ : muHat) (a : GoodLinearAction n)
    (g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hg : ∀ v : Fin n → ℂ, g (twistedConj ξ a v) = conjVec (g v)) :
    Iso (twist ξ (linearObject a)) (linearObject (a.twistOfConj ξ g hg)) where
  rot :=
    { iso := linearCoordinateSchemeIso g
      overC := by
        rw [linearCoordinateSchemeIso_hom]
        change Spec.map (CommRingCat.ofHom (linearPolynomialMap g.toLinearMap).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))
        rw [← Spec.map_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro c
        exact (linearPolynomialMap g.toLinearMap).commutes c
      equivariant η := by
        rw [linearCoordinateSchemeIso_hom]
        change ((finiteLinearAffineObject a.N a.ρ).action η).asIso.hom ≫
            Spec.map (CommRingCat.ofHom (linearPolynomialMap g.toLinearMap).toRingHom) =
          Spec.map (CommRingCat.ofHom (linearPolynomialMap g.toLinearMap).toRingHom) ≫
            ((finiteLinearAffineObject a.N (a.twistOfConj ξ g hg).ρ).action η).asIso.hom
        rw [DihedralLinearIdeal.finiteLinearAffineObject_action_hom,
          DihedralLinearIdeal.finiteLinearAffineObject_action_hom,
          ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro p
        exact AlgHom.congr_fun
          (twistLinear_equivariant_algHom a g (finiteRootProjection a.N η)) p }
  commutes := by
    rw [twist_real_sigma_hom, linearCoordinateSchemeIso_hom]
    change (((finiteLinearAffineObject a.N a.ρ).action ξ).asIso.hom ≫
        (RealStructure.affine n).sigma.asIso.hom) ≫
        Spec.map (CommRingCat.ofHom (linearPolynomialMap g.toLinearMap).toRingHom) =
      Spec.map (CommRingCat.ofHom (linearPolynomialMap g.toLinearMap).toRingHom) ≫
        (RealStructure.affine n).sigma.asIso.hom
    rw [DihedralLinearIdeal.finiteLinearAffineObject_action_hom, RealStructure.affine_sigma_hom,
      Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    change (linearPolynomialMap (a.ρ (finiteRootProjection a.N ξ)).toLinearMap).toRingHom.comp
        ((DihedralLinearIdeal.affineConjRingHom n).comp
          (linearPolynomialMap g.toLinearMap).toRingHom) =
      (linearPolynomialMap g.toLinearMap).toRingHom.comp
        (DihedralLinearIdeal.affineConjRingHom n)
    rw [affineConjRingHom_comp_linearPolynomialMap_eq g.toLinearMap, ← RingHom.comp_assoc]
    have hcomp :
        (linearPolynomialMap (a.ρ (finiteRootProjection a.N ξ)).toLinearMap).toRingHom.comp
            (linearPolynomialMap (conjLinearMap g.toLinearMap)).toRingHom =
          (linearPolynomialMap g.toLinearMap).toRingHom := by
      change ((linearPolynomialMap (a.ρ (finiteRootProjection a.N ξ)).toLinearMap).comp
          (linearPolynomialMap (conjLinearMap g.toLinearMap))).toRingHom = _
      rw [← linearPolynomialMap_comp, conjLinearMap_comp_rho_eq ξ a g hg]
    rw [hcomp]

namespace DihedralTwistIdeal

/-- A chosen `ℂ`-linear automorphism of `ℂ^n` conjugating `twistedConj ξ a` to coordinatewise
complex conjugation. -/
def twistedConjLinearEquiv {n : ℕ} (ξ : muHat) (a : GoodLinearAction n) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  Classical.choose
    (antilinearInvolution_linearly_conjugate_conj (twistedConj ξ a)
      (twistedConj_add ξ a) (twistedConj_smul ξ a) (twistedConj_involutive ξ a))

theorem twistedConjLinearEquiv_spec {n : ℕ} (ξ : muHat) (a : GoodLinearAction n)
    (v : Fin n → ℂ) :
    twistedConjLinearEquiv ξ a (twistedConj ξ a v) =
      conjVec (twistedConjLinearEquiv ξ a v) :=
  Classical.choose_spec
    (antilinearInvolution_linearly_conjugate_conj (twistedConj ξ a)
      (twistedConj_add ξ a) (twistedConj_smul ξ a) (twistedConj_involutive ξ a)) v

end DihedralTwistIdeal

/-- The good linear `δ̂`-action on `𝔸^n_ℂ` (of the same finite level `a.N`) obtained by twisting
`a` by `ξ` and conjugating the twisted real structure back to the standard one. -/
def GoodLinearAction.twist {n : ℕ} (ξ : muHat) (a : GoodLinearAction n) : GoodLinearAction n :=
  a.twistOfConj ξ (DihedralTwistIdeal.twistedConjLinearEquiv ξ a)
    (DihedralTwistIdeal.twistedConjLinearEquiv_spec ξ a)

@[simp]
theorem GoodLinearAction.twist_N {n : ℕ} (ξ : muHat) (a : GoodLinearAction n) :
    (a.twist ξ).N = a.N :=
  rfl

/-- **Remark 3.5** (twisting a good linear `δ̂`-action on `𝔸^n_ℂ`):
for every `ξ : μ̂` and good linear `δ̂`-action `a` on `𝔸^n_ℂ`, there is an equivariant isomorphism
`(𝔸^n_ℂ, ĥ)^φ ≅ (𝔸^n_ℂ, ĥ')` for the good linear `δ̂`-action `a.twist ξ` of the same level `a.N`. -/
def twistLinearObjectIso {n : ℕ} (ξ : muHat) (a : GoodLinearAction n) :
    Iso (twist ξ (linearObject a)) (linearObject (a.twist ξ)) :=
  twistLinearObjectIsoOfConj ξ a (DihedralTwistIdeal.twistedConjLinearEquiv ξ a)
    (DihedralTwistIdeal.twistedConjLinearEquiv_spec ξ a)

/-- Twisting any trivial-rotation dihedral variety `(X, c)` leaves both the rotation action and
the real structure unchanged, hence `(X, c)^φ ≅ (X, c)` via the identity morphism. -/
def twistTrivialActionIso (ξ : muHat) (X : RealForm.Object) :
    Iso (twist ξ (trivialAction X)) (trivialAction X) where
  rot :=
    { iso := CategoryTheory.Iso.refl X.X.scheme
      overC := Category.id_comp _
      equivariant := fun _ => by
        change 𝟙 X.X.scheme ≫ 𝟙 X.X.scheme = 𝟙 X.X.scheme ≫ 𝟙 X.X.scheme
        rfl }
  commutes := by
    rw [twist_real_sigma_hom]
    change ((1 : Aut X.X.scheme).asIso.hom ≫ X.real.sigma.asIso.hom) ≫ 𝟙 X.X.scheme =
      𝟙 X.X.scheme ≫ X.real.sigma.asIso.hom
    change (𝟙 X.X.scheme ≫ X.real.sigma.asIso.hom) ≫ 𝟙 X.X.scheme =
      𝟙 X.X.scheme ≫ X.real.sigma.asIso.hom
    rw [Category.id_comp, Category.comp_id]

/-- **Remark 3.5** (twisting `(𝔸^n_ℂ, c)`): since the `μ̂`-action on `affineTrivial n` is trivial,
its twisted real structure is unchanged and `(𝔸^n_ℂ, c)^φ ≅ (𝔸^n_ℂ, c)`. -/
def twistAffineTrivialIso (ξ : muHat) (n : ℕ) :
    Iso (twist ξ (affineTrivial n)) (affineTrivial n) :=
  twistTrivialActionIso ξ (RealForm.affine n)

/-! ### Deliverable 3: preservation of `linearIdeal` and the involution `twistK` on `K^{δ̂} Var_ℝ` -/

/-- **Remark 3.5**: `twistRaw ξ` maps each linear-action generator `[X × L_a] - [X × 𝔸^n]` in (3.2)
to the corresponding generator for `twist ξ X` and `a.twist ξ`. -/
theorem twistRaw_linearRelation (ξ : muHat) (X : Object) {n : ℕ} (a : GoodLinearAction n) :
    twistRaw ξ (cls (product X (linearObject a)) - cls (product X (affineTrivial n))) =
      cls (product (twist ξ X) (linearObject (a.twist ξ))) -
        cls (product (twist ξ X) (affineTrivial n)) := by
  rw [map_sub, twistRaw_cls, twistRaw_cls,
    cls_iso (twistProductIso ξ X (linearObject a)),
    cls_iso (twistProductIso ξ X (affineTrivial n)),
    cls_mul, cls_mul,
    cls_iso (twistLinearObjectIso ξ a),
    cls_iso (twistAffineTrivialIso ξ n),
    ← cls_mul, ← cls_mul]

/-- **Remark 3.5**: `twistRaw ξ` sends the generating set `linearRelations` of (3.2) into itself. -/
theorem twistRaw_mem_linearRelations (ξ : muHat) {z : Raw} (hz : z ∈ linearRelations) :
    twistRaw ξ z ∈ linearRelations := by
  rcases hz with ⟨X, n, a, rfl⟩
  exact ⟨twist ξ X, n, a.twist ξ, twistRaw_linearRelation ξ X a⟩

/-- `twistRaw ξ` maps `linearIdeal` into `linearIdeal`. -/
theorem twistRaw_linearIdeal_le (ξ : muHat) :
    Ideal.map (twistRaw ξ).toRingHom linearIdeal ≤ linearIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.mpr
  intro z hz
  exact Ideal.subset_span (twistRaw_mem_linearRelations ξ hz)

/-- **Remark 3.5**: `twistRaw ξ` maps `linearIdeal` onto itself. -/
theorem twistRaw_linearIdeal (ξ : muHat) :
    Ideal.map (twistRaw ξ).toRingHom linearIdeal = linearIdeal := by
  apply le_antisymm (twistRaw_linearIdeal_le ξ)
  intro z hz
  have hz' : twistRaw ξ z ∈ linearIdeal :=
    twistRaw_linearIdeal_le ξ (Ideal.mem_map_of_mem (twistRaw ξ).toRingHom hz)
  have hmem : twistRaw ξ (twistRaw ξ z) ∈ Ideal.map (twistRaw ξ).toRingHom linearIdeal :=
    Ideal.mem_map_of_mem (twistRaw ξ).toRingHom hz'
  rwa [twistRaw_involutive ξ z] at hmem

/-- `linearIdeal` is invariant under preimage by `twistRaw ξ`. -/
theorem twistRaw_comap_linearIdeal (ξ : muHat) :
    Ideal.comap (twistRaw ξ).toRingHom linearIdeal = linearIdeal := by
  apply le_antisymm
  · intro z hz
    have hmem : twistRaw ξ (twistRaw ξ z) ∈ linearIdeal :=
      twistRaw_linearIdeal_le ξ (Ideal.mem_map_of_mem (twistRaw ξ).toRingHom hz)
    rwa [twistRaw_involutive ξ z] at hmem
  · exact Ideal.map_le_iff_le_comap.mp (twistRaw_linearIdeal_le ξ)

theorem twistRaw_mem_linearIdeal_iff (ξ : muHat) (z : Raw) :
    twistRaw ξ z ∈ linearIdeal ↔ z ∈ linearIdeal := by
  change z ∈ Ideal.comap (twistRaw ξ).toRingHom linearIdeal ↔ z ∈ linearIdeal
  rw [twistRaw_comap_linearIdeal]

/-- The ring endomorphism `[𝐗] ↦ [𝐗^φ]` of `K^{δ̂} Var_ℝ` descended from `twistRaw ξ`. -/
def twistKHom (ξ : muHat) : K →+* K :=
  liftK (quotient.comp (twistRaw ξ).toRingHom) (fun n a => by
    change quotient (twistRaw ξ (cls (linearObject a))) =
      quotient (twistRaw ξ (cls (affineTrivial n)))
    rw [twistRaw_cls, twistRaw_cls, quotient_cls, quotient_cls,
      clsK_iso (twistLinearObjectIso ξ a), clsK_iso (twistAffineTrivialIso ξ n),
      clsK_linear_self (a.twist ξ)])

@[simp]
theorem twistKHom_quotient (ξ : muHat) (x : Raw) :
    twistKHom ξ (quotient x) = quotient (twistRaw ξ x) :=
  rfl

@[simp]
theorem twistKHom_clsK (ξ : muHat) (X : Object) :
    twistKHom ξ (clsK X) = clsK (twist ξ X) := by
  change quotient (twistRaw ξ (cls X)) = clsK (twist ξ X)
  rw [twistRaw_cls, quotient_cls]

theorem twistKHom_comp_self (ξ : muHat) :
    (twistKHom ξ).comp (twistKHom ξ) = RingHom.id K := by
  apply homK_ext
  intro X
  rw [RingHom.comp_apply, twistKHom_clsK, twistKHom_clsK, RingHom.id_apply]
  exact (clsK_iso (twistTwiceIso ξ X)).symm

/-- **Remark 3.5**.

The ring involution `twistK ξ : K^{δ̂} Var_ℝ ≃+* K^{δ̂} Var_ℝ` sending `[𝐗] ↦ [𝐗^φ]`, compatible
with `qDelta : K^{♭, δ̂} Var_ℝ →+* K^{δ̂} Var_ℝ` (`twistK_comp_qDelta`). As in `DihedralTwist`,
the construction works for every `ξ : muHat`, not only topological generators. -/
def twistK (ξ : muHat) : K ≃+* K :=
  RingEquiv.ofRingHom (twistKHom ξ) (twistKHom ξ) (twistKHom_comp_self ξ)
    (twistKHom_comp_self ξ)

theorem twistK_apply (ξ : muHat) (x : K) : twistK ξ x = twistKHom ξ x :=
  rfl

@[simp]
theorem twistK_clsK (ξ : muHat) (X : Object) :
    twistK ξ (clsK X) = clsK (twist ξ X) :=
  twistKHom_clsK ξ X

@[simp]
theorem twistK_quotient (ξ : muHat) (x : Raw) :
    twistK ξ (quotient x) = quotient (twistRaw ξ x) :=
  rfl

@[simp]
theorem twistK_qDelta (ξ : muHat) (x : Raw) :
    twistK ξ (qDelta x) = qDelta (twistRaw ξ x) :=
  rfl

/-- Compatibility of `twistK ξ` with `twistRaw ξ` along the quotient map `qDelta`. -/
theorem twistK_comp_qDelta (ξ : muHat) :
    (twistK ξ).toRingHom.comp qDelta = qDelta.comp (twistRaw ξ).toRingHom :=
  rfl

/-- **Remark 3.5**: `[𝐗] ↦ [𝐗^φ]` is an involution on `K^{δ̂} Var_ℝ`. -/
theorem twistK_involutive (ξ : muHat) : Function.Involutive (twistK ξ) := fun x => by
  change ((twistKHom ξ).comp (twistKHom ξ)) x = x
  rw [twistKHom_comp_self, RingHom.id_apply]

theorem twistK_symm (ξ : muHat) : (twistK ξ).symm = twistK ξ :=
  RingEquiv.ext fun x => by
    apply (twistK ξ).injective
    rw [RingEquiv.apply_symm_apply, twistK_involutive]

/-- **Remark 3.5**: the involution `[𝐗] ↦ [𝐗^φ]` on `K^{δ̂} Var_ℝ` does not depend on the
topological generator `ξ` of `μ̂`. -/
theorem twistK_eq_of_isTopologicalGenerator {ξ ξ' : muHat}
    (hξ : IsTopologicalGenerator ξ) (hξ' : IsTopologicalGenerator ξ') :
    twistK ξ = twistK ξ' := by
  have h : twistKHom ξ = twistKHom ξ' := by
    apply homK_ext
    intro X
    rw [twistKHom_clsK, twistKHom_clsK]
    obtain ⟨e⟩ := twist_iso_of_isTopologicalGenerator hξ hξ' X
    exact clsK_iso e
  exact RingEquiv.ext fun x => congrArg (fun f : K →+* K => f x) h

end DihedralVariety

/-! ### Paper-level natural ring involution of `K^{δ̂} Var_ℝ` (Remark 3.5, end) -/

/-- **Remark 3.5** (the natural ring involution of `K^{δ̂} Var_ℝ`).

Defined using the topological generator `ξ = (exp(2πi/n))_{n ≥ 1}` of the proof of Lemma 3.3
(`windingRootSystem`); by `remark_3_5_involution_eq` it coincides with `DihedralVariety.twistK ξ`
for every topological generator `ξ` of `μ̂`.

Difference from the paper's wording: as in `DihedralLinearIdeal`, `KDeltaHatVarR` is defined on the
working category with affine-orbit neighborhoods rather than quasi-projectivity. -/
def remark_3_5_involution : KDeltaHatVarR ≃+* KDeltaHatVarR :=
  DihedralVariety.twistK windingRootSystem

/-- **Remark 3.5**: `remark_3_5_involution` equals `DihedralVariety.twistK ξ` for every topological
generator `ξ` of `μ̂`. -/
theorem remark_3_5_involution_eq {ξ : muHat} (hξ : IsTopologicalGenerator ξ) :
    remark_3_5_involution = DihedralVariety.twistK ξ :=
  DihedralVariety.twistK_eq_of_isTopologicalGenerator isTopologicalGenerator_windingRootSystem hξ

/-- **Remark 3.5**: `remark_3_5_involution [𝐗] = [𝐗^φ]` for `φ` built from any topological
generator `ξ` of `μ̂`. -/
theorem remark_3_5_involution_clsK {ξ : muHat} (hξ : IsTopologicalGenerator ξ)
    (X : DihedralVariety.Object) :
    remark_3_5_involution (DihedralVariety.clsK X) =
      DihedralVariety.clsK (DihedralVariety.twist ξ X) := by
  rw [remark_3_5_involution_eq hξ, DihedralVariety.twistK_clsK]

/-- **Remark 3.5**: `remark_3_5_involution` is an involution. -/
theorem remark_3_5_involution_involutive : Function.Involutive remark_3_5_involution :=
  DihedralVariety.twistK_involutive windingRootSystem

theorem remark_3_5_involution_symm : remark_3_5_involution.symm = remark_3_5_involution :=
  DihedralVariety.twistK_symm windingRootSystem

@[simp]
theorem remark_3_5_involution_qDelta (x : KFlatDeltaHatVarR) :
    remark_3_5_involution (qDelta x) = qDelta (remark_3_5_involutionRaw x) :=
  rfl

/-- Compatibility of `remark_3_5_involution` and `remark_3_5_involutionRaw` with the quotient map
`qDelta : K^{♭, δ̂} Var_ℝ →+* K^{δ̂} Var_ℝ`. -/
theorem remark_3_5_involution_comp_qDelta :
    remark_3_5_involution.toRingHom.comp qDelta =
      qDelta.comp remark_3_5_involutionRaw.toRingHom :=
  rfl

end MotivicMilnor.Section3
