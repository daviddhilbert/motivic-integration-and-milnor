import MilnorSection3.RealGround
import MilnorSection3.Variety.RealPointComparison

/-!
# Section 3 · Smooth real germs and polynomial étale charts

Formalization of the geometric setting at the opening of §3.4 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin):

The setting of §3.4: `X` is a nonsingular connected variety of dimension `d` over `ℝ`, `f : X → 𝔸^1`
a nonconstant morphism over `ℝ`, `z` an `ℝ`-rational point with `f(z) = 0`; an étale morphism `q`
over `ℝ` from a Zariski neighborhood of `z` to `𝔸^d` with `q(z) = 0` is chosen.

This file introduces:

1. **Affine lines, points, and origins** (`affineLine`, `affinePoint`, `affineOrigin`) over any
   field `k`, built on `Variety.RealPointComparison.affineSpace`.
2. **Smooth real germs (`SmoothGerm`)**: a genuine smooth connected variety `X : Variety.Object ℝ`
   of relative dimension `d` (`SmoothOfRelativeDimension d X.toBase`), a nonconstant morphism
   `f : Variety.Morphism X (affineLine ℝ)`, and an `ℝ`-rational point `z : Variety.Point X` with
   `f(z) = 0`.
3. **Polynomial charts (`GermChart`) and Jacobian regularity (`GermChart.EtaleAtOrigin`)**:
   explicit real polynomials `F_1, ..., F_k`, `f`, `q_1, ..., q_d` in `ℝ[X_1, ..., X_N]` vanishing
   at the origin, together with the nonvanishing of the combined `(F, q)` Jacobian determinant at
   the origin when `k + d = N`.
4. **Certification (`PresentsGerm`) and existence (`SmoothGerm.exists_presentsGerm`,
   `SmoothGerm.exists_etale_neighborhood`)**: from `SmoothOfRelativeDimension`, Mathlib supplies a
   standard smooth affine open neighborhood `W` of `z` with a `SubmersivePresentation` of
   dimension `d`. Reindexing the dependent variables first, translating `z` to the origin, and
   projecting onto the remaining `d` coordinates yields an explicit `GermChart`, a certified
   `PresentsGerm g C`, and an étale morphism `q : W → 𝔸^d_ℝ` over `ℝ` with `q(z) = 0`.

## Namespace conventions

* Auxiliary algebraic and scheme-theoretic lemmas live in `MotivicMilnor.Section3.Germ`.
* Paper-level structures and theorems live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MotivicMilnor.Section3.Variety.RealPointComparison
open scoped Matrix

namespace MotivicMilnor.Section3

attribute [local instance] Variety.RealPointComparison.coordinateAlgebra
attribute [local instance] Variety.RealPointComparison.affineSpace_isAffine

/-! ### Affine line and affine points -/

/-- The affine line `𝔸¹_k = Spec k[X₀]` over a field `k`. -/
abbrev affineLine (k : Type) [Field k] : Variety.Object k :=
  Variety.RealPointComparison.affineSpace k 1

/-- The `k`-rational point of `𝔸ⁿ_k` with coordinate tuple `a : Fin n → k`. -/
def affinePoint (k : Type) [Field k] (n : ℕ) (a : Fin n → k) :
    Variety.Point (Variety.RealPointComparison.affineSpace k n) :=
  letI : IsAffine (Variety.RealPointComparison.affineSpace k n).scheme :=
    Variety.RealPointComparison.affineSpace_isAffine k n
  (Variety.RealPointComparison.affinePointEquiv (Variety.RealPointComparison.affineSpace k n)).symm
    ((MvPolynomial.aeval a).comp (Variety.RealPointComparison.affineSpaceCoordEquiv k n).symm.toAlgHom)

/-- The origin `0 ∈ 𝔸ⁿ(k)` of affine `n`-space over `k`. -/
def affineOrigin (k : Type) [Field k] (n : ℕ) :
    Variety.Point (Variety.RealPointComparison.affineSpace k n) :=
  affinePoint k n 0

theorem affinePointEquiv_affinePoint (k : Type) [Field k] (n : ℕ) (a : Fin n → k) :
    letI : IsAffine (Variety.RealPointComparison.affineSpace k n).scheme :=
      Variety.RealPointComparison.affineSpace_isAffine k n
    Variety.RealPointComparison.affinePointEquiv (Variety.RealPointComparison.affineSpace k n)
      (affinePoint k n a) =
        (MvPolynomial.aeval a).comp
          (Variety.RealPointComparison.affineSpaceCoordEquiv k n).symm.toAlgHom := by
  let _ : IsAffine (Variety.RealPointComparison.affineSpace k n).scheme :=
    Variety.RealPointComparison.affineSpace_isAffine k n
  exact (Variety.RealPointComparison.affinePointEquiv
    (Variety.RealPointComparison.affineSpace k n)).apply_symm_apply _

theorem affinePoint_eval_coord (k : Type) [Field k] (n : ℕ) (a : Fin n → k)
    (p : MvPolynomial (Fin n) k) :
    letI : IsAffine (Variety.RealPointComparison.affineSpace k n).scheme :=
      Variety.RealPointComparison.affineSpace_isAffine k n
    Variety.RealPointComparison.affinePointEquiv (Variety.RealPointComparison.affineSpace k n)
      (affinePoint k n a) (Variety.RealPointComparison.affineSpaceCoordEquiv k n p) =
        MvPolynomial.eval a p := by
  let _ : IsAffine (Variety.RealPointComparison.affineSpace k n).scheme :=
    Variety.RealPointComparison.affineSpace_isAffine k n
  rw [affinePointEquiv_affinePoint]
  simp [MvPolynomial.eval_eq']

theorem affineOrigin_eval_coord (k : Type) [Field k] (n : ℕ)
    (p : MvPolynomial (Fin n) k) :
    letI : IsAffine (Variety.RealPointComparison.affineSpace k n).scheme :=
      Variety.RealPointComparison.affineSpace_isAffine k n
    Variety.RealPointComparison.affinePointEquiv (Variety.RealPointComparison.affineSpace k n)
      (affineOrigin k n) (Variety.RealPointComparison.affineSpaceCoordEquiv k n p) =
        MvPolynomial.constantCoeff p := by
  rw [affineOrigin, affinePoint_eval_coord, MvPolynomial.eval_zero]

/-! ### Smooth real germs (§3.4 opening) -/

/-- The geometric setting at the opening of §3.4 of *Motivic integration and Milnor fiber*:
`X` nonsingular and connected of dimension `d` over `ℝ`, `f : X → 𝔸^1` a nonconstant morphism over
`ℝ`, and `z` an `ℝ`-rational point with `f(z) = 0`.

Nonsingularity of dimension `d` is encoded by Mathlib's `SmoothOfRelativeDimension d X.toBase`,
which implies `Smooth X.toBase` (`SmoothGerm.isSmooth`). Nonconstancy of `f` is stated as
non-factorization through any `ℝ`-point of `𝔸¹_ℝ`; given `f(z) = 0`, this is equivalent to
`f` not being the constant-zero morphism (`SmoothGerm.nonconstant_iff_ne_zero`). -/
structure SmoothGerm where
  /-- The ambient smooth connected variety `X` over `ℝ`. -/
  X : Variety.Object ℝ
  /-- The dimension `d` of `X`. -/
  dim : ℕ
  /-- `X` is smooth over `Spec ℝ` of relative dimension `dim`. -/
  smooth : SmoothOfRelativeDimension dim X.toBase
  /-- `X` is Zariski-connected. -/
  connected : ConnectedSpace X.scheme
  /-- The distinguished `ℝ`-rational base point `z ∈ X(ℝ)`. -/
  z : Variety.Point X
  /-- The regular function `f : X → 𝔸¹_ℝ` over `ℝ`. -/
  f : Variety.Morphism X (affineLine ℝ)
  /-- `f` is nonconstant (does not factor through any `ℝ`-point of `𝔸¹_ℝ`). -/
  nonconstant : ¬ ∃ c : Variety.Point (affineLine ℝ), f.hom = X.toBase ≫ c.val
  /-- The base point `z` lies in `f⁻¹(0)`. -/
  vanishes : Variety.pointMap f z = affineOrigin ℝ 1

namespace SmoothGerm

/-- The structure morphism `X.toBase` of a `SmoothGerm` is smooth (`AlgebraicGeometry.Smooth`). -/
theorem isSmooth (g : SmoothGerm) : Smooth g.X.toBase :=
  let _ := g.smooth
  SmoothOfRelativeDimension.smooth g.dim g.X.toBase

/-- The underlying scheme-theoretic point of `g.z` in `g.X.scheme`. -/
def pointScheme (g : SmoothGerm) : g.X.scheme :=
  g.z.val.base (default : PrimeSpectrum ℝ)

/-- Given `f(z) = 0`, `f` is nonconstant iff it is not the constant-zero morphism. -/
theorem nonconstant_iff_ne_zero (g : SmoothGerm) :
    (¬ ∃ c : Variety.Point (affineLine ℝ), g.f.hom = g.X.toBase ≫ c.val) ↔
      g.f.hom ≠ g.X.toBase ≫ (affineOrigin ℝ 1).val := by
  constructor
  · intro h h0
    exact h ⟨affineOrigin ℝ 1, h0⟩
  · rintro h ⟨c, hc⟩
    apply h
    have hcz : c = affineOrigin ℝ 1 := by
      apply Subtype.ext
      have h1 : g.z.val ≫ g.f.hom = (affineOrigin ℝ 1).val := congrArg Subtype.val g.vanishes
      rw [hc, ← Category.assoc, g.z.property, Category.id_comp] at h1
      exact h1
    rw [hc, hcz]

end SmoothGerm

/-! ### Polynomial germ charts and Jacobian regularity -/

/-- A local polynomial presentation of a smooth real germ at the origin: equations `F_1, ..., F_k ∈ ℝ[X_1, ..., X_N]`, a regular function `f ∈ ℝ[X_1, ..., X_N]`,
and coordinate polynomials `q_1, ..., q_d ∈ ℝ[X_1, ..., X_N]`, all vanishing at `0 ∈ ℝ^N`. -/
structure GermChart where
  /-- Ambient affine dimension `N`. -/
  ambient : ℕ
  /-- Target coordinate dimension `d`. -/
  dim : ℕ
  /-- Number of defining equations `k`. -/
  equations : ℕ
  /-- Defining equations `F_1, ..., F_k` of the affine chart in `𝔸^N_ℝ`. -/
  F : Fin equations → MvPolynomial (Fin ambient) ℝ
  /-- Polynomial representative of the regular function `f`. -/
  f : MvPolynomial (Fin ambient) ℝ
  /-- Polynomial coordinates `q_1, ..., q_d` of the chart map to `𝔸^d_ℝ`. -/
  q : Fin dim → MvPolynomial (Fin ambient) ℝ
  /-- The origin satisfies the equations `F(0) = 0`. -/
  origin_F : ∀ j, MvPolynomial.constantCoeff (F j) = 0
  /-- The function vanishes at the origin: `f(0) = 0`. -/
  origin_f : MvPolynomial.constantCoeff f = 0
  /-- The chart map sends the origin to `0`: `q(0) = 0`. -/
  origin_q : ∀ i, MvPolynomial.constantCoeff (q i) = 0

namespace GermChart

/-- The combined tuple `(F, q) : Fin (equations + dim) → ℝ[X_1, ..., X_N]`. -/
def combined (C : GermChart) : Fin (C.equations + C.dim) → MvPolynomial (Fin C.ambient) ℝ :=
  Fin.append C.F C.q

/-- The `(equations + dim) × ambient` Jacobian matrix of `(F, q)` at the origin `0 ∈ ℝ^N`. -/
def jacobianAtOrigin (C : GermChart) : Matrix (Fin (C.equations + C.dim)) (Fin C.ambient) ℝ :=
  fun i j => MvPolynomial.constantCoeff (MvPolynomial.pderiv j (C.combined i))

/-- When `equations + dim = ambient`, the square `ambient × ambient` Jacobian matrix of `(F, q)`
at the origin. -/
def squareJacobian (C : GermChart) (h : C.equations + C.dim = C.ambient) :
    Matrix (Fin C.ambient) (Fin C.ambient) ℝ :=
  fun i j => C.jacobianAtOrigin (Fin.cast h.symm i) j

/-- The polynomial chart `C` is étale at the origin: it is a local complete intersection
(`equations + dim = ambient`) and the combined `(F, q)` Jacobian matrix at `0` is invertible
over `ℝ`. -/
structure EtaleAtOrigin (C : GermChart) : Prop where
  /-- Complete-intersection dimension count `k + d = N`. -/
  dim_eq : C.equations + C.dim = C.ambient
  /-- Nonvanishing of the combined `(F, q)` Jacobian determinant at the origin. -/
  det_ne_zero : (C.squareJacobian dim_eq).det ≠ 0

end GermChart

/-- Certificate that a polynomial chart `C : GermChart` presents a smooth real germ `g : SmoothGerm`
on a Zariski affine open neighborhood `W` of `z` in `X`, together with the induced étale morphism
`qMorph : W → 𝔸^d_ℝ` sending `z` to `0`. -/
structure PresentsGerm (g : SmoothGerm) (C : GermChart) where
  /-- The Zariski open neighborhood `V ⊆ X`. -/
  openNeigh : g.X.scheme.Opens
  /-- `V` is affine. -/
  isAffineOpen : IsAffineOpen openNeigh
  /-- The base point `z` lies in `V`. -/
  mem_open : g.pointScheme ∈ openNeigh
  /-- The lifted `ℝ`-rational point `z` in the open subvariety `W = openObject g.X V`. -/
  pointInOpen : Variety.Point (Variety.openObject g.X openNeigh)
  /-- `pointInOpen` maps to `g.z` under the open inclusion `W ↪ X`. -/
  pointInOpen_map :
    Variety.pointMap (Variety.openInclusion g.X openNeigh) pointInOpen = g.z
  /-- Surjective `ℝ`-algebra presentation `ℝ[X_1, ..., X_N] →ₐ[ℝ] Γ(W, ⊤)`. -/
  coordMap :
    MvPolynomial (Fin C.ambient) ℝ →ₐ[ℝ] Γ((Variety.openObject g.X openNeigh).scheme, ⊤)
  /-- `coordMap` is surjective. -/
  coordMap_surjective : Function.Surjective coordMap
  /-- The kernel of `coordMap` is generated by `C.F`. -/
  coordMap_ker : RingHom.ker coordMap.toRingHom = Ideal.span (Set.range C.F)
  /-- Under `coordMap`, evaluation at `pointInOpen` is evaluation at the origin `0 ∈ ℝ^N`. -/
  point_at_origin :
    letI : IsAffine (Variety.openObject g.X openNeigh).scheme :=
      Variety.openObject_isAffine g.X openNeigh isAffineOpen
    ∀ p : MvPolynomial (Fin C.ambient) ℝ,
      Variety.RealPointComparison.affinePointEquiv (Variety.openObject g.X openNeigh) pointInOpen
        (coordMap p) = MvPolynomial.constantCoeff p
  /-- `C.f` lifts the restriction of `g.f` to `W`. -/
  f_presented :
    coordMap C.f =
      Variety.RealPointComparison.affineAlgebraMap
        (g.f.comp (Variety.openInclusion g.X openNeigh))
        (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ 1 (MvPolynomial.X 0))
  /-- The induced morphism `q : W → 𝔸^d_ℝ` over `ℝ`. -/
  qMorph : Variety.Morphism (Variety.openObject g.X openNeigh)
    (Variety.RealPointComparison.affineSpace ℝ C.dim)
  /-- `q` is étale on the entire Zariski neighborhood `W`. -/
  qMorph_etale : AlgebraicGeometry.Etale qMorph.hom
  /-- `q(z) = 0`. -/
  qMorph_origin : Variety.pointMap qMorph pointInOpen = affineOrigin ℝ C.dim
  /-- `qMorph` pulls back the coordinate functions `X_i` to `coordMap (C.q i)`. -/
  qMorph_presented :
    ∀ i : Fin C.dim,
      Variety.RealPointComparison.affineAlgebraMap qMorph
        (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ C.dim (MvPolynomial.X i)) =
          coordMap (C.q i)
  /-- The chart dimension equals the variety dimension `g.dim`. -/
  dim_eq : C.dim = g.dim
  /-- The polynomial chart `(F, q)` has invertible square Jacobian at the origin. -/
  etaleAtOrigin : C.EtaleAtOrigin

/-! ### Auxiliary lemmas for extracting a standard smooth chart (`MotivicMilnor.Section3.Germ`) -/

namespace Germ

section AlgebraHelpers

/-- Translation `ℝ`-algebra automorphism of `ℝ[X_1, ..., X_N]` sending `X l ↦ X l + c l`. -/
def translateEquiv {N : ℕ} (c : Fin N → ℝ) :
    MvPolynomial (Fin N) ℝ ≃ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun l => MvPolynomial.X l + MvPolynomial.C (c l)))
    (MvPolynomial.aeval (fun l => MvPolynomial.X l - MvPolynomial.C (c l)))
    (by
      ext l
      simp [AlgHom.comp_apply])
    (by
      ext l
      simp [AlgHom.comp_apply])

@[simp]
theorem translateEquiv_X {N : ℕ} (c : Fin N → ℝ) (l : Fin N) :
    translateEquiv c (MvPolynomial.X l) = MvPolynomial.X l + MvPolynomial.C (c l) := by
  simp [translateEquiv]

@[simp]
theorem translateEquiv_symm_X {N : ℕ} (c : Fin N → ℝ) (l : Fin N) :
    (translateEquiv c).symm (MvPolynomial.X l) = MvPolynomial.X l - MvPolynomial.C (c l) := by
  simp [translateEquiv]

/-- Evaluating a translated polynomial at `y` equals evaluating the original at `y + c`. -/
theorem aeval_translateEquiv {N : ℕ} {S : Type*} [CommRing S] [Algebra ℝ S]
    (c : Fin N → ℝ) (y : Fin N → S) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.aeval y (translateEquiv c p) =
      MvPolynomial.aeval (fun l => y l + algebraMap ℝ S (c l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [translateEquiv]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

/-- Constant coefficient of a translated polynomial is evaluation at `c`. -/
theorem constantCoeff_translateEquiv {N : ℕ} (c : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.constantCoeff (translateEquiv c p) = MvPolynomial.eval c p := by
  have h := aeval_translateEquiv (S := ℝ) c (0 : Fin N → ℝ) p
  simp only [Pi.zero_apply, zero_add, Algebra.algebraMap_self, RingHom.id_apply] at h
  have h0 : MvPolynomial.aeval (0 : Fin N → ℝ) (translateEquiv c p) =
      MvPolynomial.constantCoeff (translateEquiv c p) := by
    change MvPolynomial.eval 0 (translateEquiv c p) = _
    rw [MvPolynomial.eval_zero]
  rw [← h0, h]
  rfl

/-- Partial derivatives commute with translation `X l ↦ X l + c l`. -/
theorem pderiv_translateEquiv {N : ℕ} (c : Fin N → ℝ) (l : Fin N)
    (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.pderiv l (translateEquiv c p) = translateEquiv c (MvPolynomial.pderiv l p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [translateEquiv]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, translateEquiv_X, Derivation.leibniz, map_add, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_C, add_zero, hp, Derivation.leibniz, MvPolynomial.pderiv_X, map_add]
    simp only [smul_eq_mul, map_mul, translateEquiv_X]
    by_cases hlj : j = l
    · subst hlj
      simp
    · simp [hlj]

/-- The `ℝ`-algebra isomorphism splitting `Fin (k + d)` variables into `Fin k` over `ℝ[Fin d]`. -/
def splitPolyEquiv (k d : ℕ) :
    MvPolynomial (Fin (k + d)) ℝ ≃ₐ[ℝ] MvPolynomial (Fin k) (MvPolynomial (Fin d) ℝ) :=
  (MvPolynomial.renameEquiv ℝ finSumFinEquiv.symm).trans
    (MvPolynomial.sumAlgEquiv ℝ (Fin k) (Fin d))

theorem splitPolyEquiv_castAdd (k d : ℕ) (j : Fin k) :
    splitPolyEquiv k d (MvPolynomial.X (Fin.castAdd d j)) = MvPolynomial.X j := by
  change MvPolynomial.sumAlgEquiv ℝ (Fin k) (Fin d)
    (MvPolynomial.rename finSumFinEquiv.symm (MvPolynomial.X (Fin.castAdd d j))) = _
  rw [MvPolynomial.rename_X]
  have h : finSumFinEquiv.symm (Fin.castAdd d j) = Sum.inl j := by
    apply finSumFinEquiv.injective
    simp
  rw [h, MvPolynomial.sumAlgEquiv_X_inl]

theorem splitPolyEquiv_natAdd (k d : ℕ) (i : Fin d) :
    splitPolyEquiv k d (MvPolynomial.X (Fin.natAdd k i)) =
      MvPolynomial.C (MvPolynomial.X i) := by
  change MvPolynomial.sumAlgEquiv ℝ (Fin k) (Fin d)
    (MvPolynomial.rename finSumFinEquiv.symm (MvPolynomial.X (Fin.natAdd k i))) = _
  rw [MvPolynomial.rename_X]
  have h : finSumFinEquiv.symm (Fin.natAdd k i) = Sum.inr i := by
    apply finSumFinEquiv.injective
    simp
  rw [h, MvPolynomial.sumAlgEquiv_X_inr]

/-- Partial derivatives in the first `k` variables commute with `splitPolyEquiv`. -/
theorem pderiv_splitPolyEquiv (k d : ℕ) (j : Fin k) (p : MvPolynomial (Fin (k + d)) ℝ) :
    MvPolynomial.pderiv j (splitPolyEquiv k d p) =
      splitPolyEquiv k d (MvPolynomial.pderiv (Fin.castAdd d j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : splitPolyEquiv k d (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) :=
      (splitPolyEquiv k d).commutes a
    rw [hC, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p l hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, hp]
    simp only [smul_eq_mul, map_mul]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [splitPolyEquiv_castAdd, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      by_cases haj : a = j
      · subst haj
        simp
      · have hne : Fin.castAdd d a ≠ Fin.castAdd d j := fun h =>
          haj (Fin.castAdd_injective k d h)
        simp [haj, hne]
    · rw [splitPolyEquiv_natAdd, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X]
      have hne : Fin.natAdd k b ≠ Fin.castAdd d j := by
        intro h
        have hlt := (Fin.castAdd d j).isLt
        have hval := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      simp [hne]

/-- If `S` has a finite `SubmersivePresentation` over `ℝ` of dimension `d`, then after splitting
`Fin (k + d)` into the `k` dependent variables and `d` free variables, the `ℝ`-algebra map
`ℝ[X_0, ..., X_{d-1}] → S` sending `X_i ↦ y (Fin.natAdd k i)` is étale (`RingHom.Etale`). -/
theorem ringHom_etale_of_submersive {S : Type} [CommRing S] [Algebra ℝ S]
    {k d : ℕ} (y : Fin (k + d) → S)
    (hsurj : Function.Surjective (MvPolynomial.aeval y : MvPolynomial (Fin (k + d)) ℝ →ₐ[ℝ] S))
    (F : Fin k → MvPolynomial (Fin (k + d)) ℝ)
    (hker : RingHom.ker (MvPolynomial.aeval y : MvPolynomial (Fin (k + d)) ℝ →ₐ[ℝ] S).toRingHom =
      Ideal.span (Set.range F))
    (hjac : IsUnit (Matrix.of (fun i j : Fin k =>
      MvPolynomial.aeval y (MvPolynomial.pderiv (Fin.castAdd d i) (F j)))).det) :
    RingHom.Etale
      (MvPolynomial.aeval (fun i : Fin d => y (Fin.natAdd k i)) :
        MvPolynomial (Fin d) ℝ →ₐ[ℝ] S).toRingHom := by
  let R₀ := MvPolynomial (Fin d) ℝ
  let qHom : R₀ →ₐ[ℝ] S := MvPolynomial.aeval (fun i : Fin d => y (Fin.natAdd k i))
  let _ : Algebra R₀ S := qHom.toRingHom.toAlgebra
  have hcomp : ∀ p : MvPolynomial (Fin (k + d)) ℝ,
      MvPolynomial.aeval (R := R₀) (fun j : Fin k => y (Fin.castAdd d j)) (splitPolyEquiv k d p) =
        MvPolynomial.aeval y p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hC : splitPolyEquiv k d (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) :=
        (splitPolyEquiv k d).commutes a
      rw [hC, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change qHom (MvPolynomial.C a) = algebraMap ℝ S a
      exact MvPolynomial.aeval_C _ a
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      refine Fin.addCases (fun a => ?_) (fun b => ?_) l
      · rw [splitPolyEquiv_castAdd, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      · rw [splitPolyEquiv_natAdd, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        change qHom (MvPolynomial.X b) = y (Fin.natAdd k b)
        exact MvPolynomial.aeval_X _ b
  let valK : Fin k → S := fun j => y (Fin.castAdd d j)
  have hsurjK : Function.Surjective (MvPolynomial.aeval (R := R₀) valK) := by
    intro s
    obtain ⟨p, rfl⟩ := hsurj s
    exact ⟨splitPolyEquiv k d p, hcomp p⟩
  let genK : Algebra.Generators R₀ S (Fin k) :=
    Algebra.Generators.ofSurjective valK hsurjK
  let relK : Fin k → MvPolynomial (Fin k) R₀ := fun j => splitPolyEquiv k d (F j)
  have hkerK : Ideal.span (Set.range relK) = genK.ker := by
    let eR : MvPolynomial (Fin (k + d)) ℝ →+* MvPolynomial (Fin k) R₀ :=
      (splitPolyEquiv k d).toRingEquiv.toRingHom
    have heR_surj : Function.Surjective eR := (splitPolyEquiv k d).surjective
    have hmap : Ideal.map eR
        (RingHom.ker (MvPolynomial.aeval y : MvPolynomial (Fin (k + d)) ℝ →ₐ[ℝ] S).toRingHom) =
          RingHom.ker (MvPolynomial.aeval (R := R₀) valK).toRingHom := by
      ext q
      constructor
      · intro hq
        rw [Ideal.mem_map_iff_of_surjective eR heR_surj] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        rw [RingHom.mem_ker] at hp ⊢
        change MvPolynomial.aeval (R := R₀) valK (splitPolyEquiv k d p) = 0
        rw [hcomp p]
        exact hp
      · intro hq
        rw [Ideal.mem_map_iff_of_surjective eR heR_surj]
        refine ⟨(splitPolyEquiv k d).symm q, ?_, (splitPolyEquiv k d).apply_symm_apply q⟩
        rw [RingHom.mem_ker] at hq ⊢
        change MvPolynomial.aeval y ((splitPolyEquiv k d).symm q) = 0
        rw [← hcomp, (splitPolyEquiv k d).apply_symm_apply]
        exact hq
    have hspan : Ideal.map eR (Ideal.span (Set.range F)) = Ideal.span (Set.range relK) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← hspan, ← hker, hmap]
    rfl
  let presK : Algebra.Presentation R₀ S (Fin k) (Fin k) :=
    { toGenerators := genK
      relation := relK
      span_range_relation_eq_ker := hkerK }
  let preSub : Algebra.PreSubmersivePresentation R₀ S (Fin k) (Fin k) :=
    { toPresentation := presK
      map := id
      map_inj := Function.injective_id }
  have hjacK : IsUnit preSub.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have hmat : (algebraMap preSub.Ring S).mapMatrix preSub.jacobiMatrix =
        Matrix.of (fun i j : Fin k =>
          MvPolynomial.aeval y (MvPolynomial.pderiv (Fin.castAdd d i) (F j))) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply, Matrix.of_apply]
      change MvPolynomial.aeval (R := R₀) valK
        (MvPolynomial.pderiv i (splitPolyEquiv k d (F j))) = _
      rw [pderiv_splitPolyEquiv, hcomp]
    rw [RingHom.map_det, hmat]
    exact hjac
  let subK : Algebra.SubmersivePresentation R₀ S (Fin k) (Fin k) :=
    { toPreSubmersivePresentation := preSub
      jacobian_isUnit := hjacK }
  have hdim : subK.dimension = 0 := by
    simp [Algebra.Presentation.dimension]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 0 R₀ S :=
    subK.isStandardSmoothOfRelativeDimension hdim
  rw [RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero]
  exact hstd

/-- Reindex a finite injection `map : σ → ι` with `Nat.card ι - Nat.card σ = d` into
`Fin k ≃ σ` and `Fin (k + d) ≃ ι` placing `map` on the first `k` coordinates. -/
theorem exists_reindex_fin {ι σ : Type} [Finite ι] [Finite σ] (map : σ → ι)
    (hmap : Function.Injective map) {d : ℕ} (hdim : Nat.card ι - Nat.card σ = d) :
    ∃ (k : ℕ) (eσ : Fin k ≃ σ) (eι : Fin (k + d) ≃ ι),
      ∀ j : Fin k, eι (Fin.castAdd d j) = map (eσ j) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  let k := Fintype.card σ
  have hk_le : k ≤ Fintype.card ι := Fintype.card_le_of_injective map hmap
  have hcard_eq : Fintype.card ι = k + d := by
    have h1 : Fintype.card ι - k = d := by
      simpa [k, Nat.card_eq_fintype_card] using hdim
    omega
  let eσ : Fin k ≃ σ := (Fintype.equivFin σ).symm
  let S : Finset ι := Finset.univ.image map
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hmap, Finset.card_univ]
  have hSc_card : Sᶜ.card = d := by
    have h := Finset.card_compl S
    omega
  let eComp : Fin d ≃ {x : ι // x ∈ Sᶜ} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hSc_card])).symm
  let eSum : Fin k ⊕ Fin d ≃ ι :=
    { toFun := Sum.elim (fun j => map (eσ j)) (fun i => (eComp i).val)
      invFun := fun x =>
        if hx : x ∈ S then
          Sum.inl (eσ.symm (Finset.mem_image.mp hx).choose)
        else
          Sum.inr (eComp.symm ⟨x, Finset.mem_compl.mpr hx⟩)
      left_inv := by
        intro s
        cases s with
        | inl j =>
          have hmem : map (eσ j) ∈ S := Finset.mem_image.mpr ⟨eσ j, Finset.mem_univ _, rfl⟩
          change (if hx : map (eσ j) ∈ S then Sum.inl (eσ.symm (Finset.mem_image.mp hx).choose)
            else Sum.inr (eComp.symm ⟨map (eσ j), Finset.mem_compl.mpr hx⟩)) = Sum.inl j
          split_ifs
          congr 1
          have hspec := (Finset.mem_image.mp hmem).choose_spec.2
          have heq : (Finset.mem_image.mp hmem).choose = eσ j := hmap hspec
          rw [heq, Equiv.symm_apply_apply]
        | inr i =>
          have hnot : (eComp i).val ∉ S := Finset.mem_compl.mp (eComp i).property
          change (if hx : (eComp i).val ∈ S then Sum.inl (eσ.symm (Finset.mem_image.mp hx).choose)
            else Sum.inr (eComp.symm ⟨(eComp i).val, Finset.mem_compl.mpr hx⟩)) = Sum.inr i
          split_ifs
          congr 1
          exact eComp.symm_apply_apply i
      right_inv := by
        intro x
        change Sum.elim (fun j => map (eσ j)) (fun i => (eComp i).val)
          (if hx : x ∈ S then Sum.inl (eσ.symm (Finset.mem_image.mp hx).choose)
            else Sum.inr (eComp.symm ⟨x, Finset.mem_compl.mpr hx⟩)) = x
        split_ifs with hx
        · simp only [Sum.elim_inl, Equiv.apply_symm_apply]
          exact (Finset.mem_image.mp hx).choose_spec.2
        · simp only [Sum.elim_inr]
          exact congrArg Subtype.val (eComp.apply_symm_apply ⟨x, Finset.mem_compl.mpr hx⟩) }
  let eι : Fin (k + d) ≃ ι := finSumFinEquiv.symm.trans eSum
  refine ⟨k, eσ, eι, fun j => ?_⟩
  change eSum (finSumFinEquiv.symm (Fin.castAdd d j)) = map (eσ j)
  have h : finSumFinEquiv.symm (Fin.castAdd d j) = Sum.inl j := by
    apply finSumFinEquiv.injective
    simp
  rw [h]
  rfl

/-- Determinant of a block matrix of the form `[[A, B], [0, I]]` on `Fin (k + d)` equals `det A`. -/
theorem det_block_upper {k d : ℕ} (M : Matrix (Fin (k + d)) (Fin (k + d)) ℝ)
    (h21 : ∀ (i : Fin d) (j : Fin k), M (Fin.natAdd k i) (Fin.castAdd d j) = 0)
    (h22 : ∀ (i j : Fin d), M (Fin.natAdd k i) (Fin.natAdd k j) = if i = j then 1 else 0) :
    M.det = (Matrix.of (fun i j : Fin k => M (Fin.castAdd d i) (Fin.castAdd d j))).det := by
  let e : Fin k ⊕ Fin d ≃ Fin (k + d) := finSumFinEquiv
  have hre : M.det = (M.submatrix e e).det := (Matrix.det_reindex_self e.symm M).symm
  rw [hre]
  have hblock : M.submatrix e e =
      Matrix.fromBlocks
        (Matrix.of fun (i : Fin k) (j : Fin k) => M (Fin.castAdd d i) (Fin.castAdd d j))
        (Matrix.of fun (i : Fin k) (j : Fin d) => M (Fin.castAdd d i) (Fin.natAdd k j))
        (0 : Matrix (Fin d) (Fin k) ℝ)
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [e, Matrix.fromBlocks]
      | inr j => simp [e, Matrix.fromBlocks]
    | inr i =>
      cases b with
      | inl j => simp [e, Matrix.fromBlocks, h21 i j]
      | inr j => simp [e, Matrix.fromBlocks, Matrix.one_apply, h22 i j]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

end AlgebraHelpers

section SchemeHelpers

/-- Any nonempty open subset of `Spec ℝ` is `⊤`. -/
theorem opens_spec_field_eq_top (U : (Spec (.of ℝ)).Opens) {x : Spec (.of ℝ)} (hx : x ∈ U) :
    U = ⊤ := by
  apply le_antisymm le_top
  intro y _
  have hy : y = x := Subsingleton.elim y x
  exact hy ▸ hx

/-- Transfer `IsStandardSmoothOfRelativeDimension d` from `(X.toBase.appLE U V e).hom` to the
canonical `ℝ`-algebra structure on `Γ((openObject X V).scheme, ⊤)`. -/
theorem standardSmooth_openObject {X : Variety.Object ℝ} {d : ℕ}
    {U : (Spec (.of ℝ)).Opens} {V : X.scheme.Opens} (e : V ≤ X.toBase ⁻¹ᵁ U)
    (hUtop : U = ⊤)
    (hstd : RingHom.IsStandardSmoothOfRelativeDimension d (X.toBase.appLE U V e).hom) :
    Algebra.IsStandardSmoothOfRelativeDimension d ℝ Γ((Variety.openObject X V).scheme, ⊤) := by
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  subst hUtop
  let eDom : CommRingCat.of ℝ ≅ Γ(Spec (.of ℝ), ⊤) := (Scheme.ΓSpecIso (.of ℝ)).symm
  let eCod : Γ(X.scheme, V) ≅ Γ((Variety.openObject X V).scheme, ⊤) := V.topIso.symm
  have hsq : eDom.hom ≫ X.toBase.appLE ⊤ V e ≫ eCod.hom =
      CommRingCat.ofHom (algebraMap ℝ Γ((Variety.openObject X V).scheme, ⊤)) := by
    change (Scheme.ΓSpecIso (.of ℝ)).inv ≫ X.toBase.appLE ⊤ V e ≫ V.topIso.inv =
      (Scheme.ΓSpecIso (.of ℝ)).inv ≫ (V.ι ≫ X.toBase).appTop
    congr 1
    rw [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Opens.topIso_inv,
      Scheme.Hom.appLE_map]
  let eDomRing : ℝ ≃+* Γ(Spec (.of ℝ), ⊤) :=
    Variety.AffineRealDescent.commRingCatIsoToRingEquiv eDom
  let eCodRing : Γ(X.scheme, V) ≃+* Γ((Variety.openObject X V).scheme, ⊤) :=
    Variety.AffineRealDescent.commRingCatIsoToRingEquiv eCod
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension d
      (eCodRing.toRingHom.comp (X.toBase.appLE ⊤ V e).hom) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ eCodRing hstd
  have h2 : RingHom.IsStandardSmoothOfRelativeDimension d
      ((eCodRing.toRingHom.comp (X.toBase.appLE ⊤ V e).hom).comp eDomRing.toRingHom) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ eDomRing h1
  have hsq' : (eCodRing.toRingHom.comp (X.toBase.appLE ⊤ V e).hom).comp eDomRing.toRingHom =
      algebraMap ℝ Γ((Variety.openObject X V).scheme, ⊤) := by
    exact congrArg CommRingCat.Hom.hom hsq
  rw [hsq'] at h2
  exact h2

/-- Build a morphism `W ⟶ 𝔸^d_ℝ` from an `ℝ`-algebra homomorphism `ℝ[X_0, ..., X_{d-1}] →ₐ[ℝ] Γ(W, ⊤)`
when `W` is affine. -/
def morphismToAffineSpace {W : Variety.Object ℝ} [IsAffine W.scheme] {d : ℕ}
    (φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Γ(W.scheme, ⊤)) :
    Variety.Morphism W (Variety.RealPointComparison.affineSpace ℝ d) where
  hom := W.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  overBase := by
    change (W.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℝ (MvPolynomial (Fin d) ℝ))) = W.toBase
    rw [Category.assoc, ← Spec.map_comp]
    have hcomp :
        CommRingCat.ofHom (algebraMap ℝ (MvPolynomial (Fin d) ℝ)) ≫
          CommRingCat.ofHom φ.toRingHom =
          CommRingCat.ofHom (algebraMap ℝ Γ(W.scheme, ⊤)) := by
      ext c
      exact φ.commutes c
    rw [hcomp]
    exact Variety.RealPointComparison.coordinateIso_overBase W

theorem affineAlgebraMap_morphismToAffineSpace {W : Variety.Object ℝ} [IsAffine W.scheme] {d : ℕ}
    (φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Γ(W.scheme, ⊤))
    (p : MvPolynomial (Fin d) ℝ) :
    Variety.RealPointComparison.affineAlgebraMap (morphismToAffineSpace φ)
      (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ d p) = φ p := by
  have hspec :
      Spec.map (CommRingCat.ofHom
        ((Variety.RealPointComparison.affineAlgebraMap (morphismToAffineSpace φ)).comp
          (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ d).toAlgHom).toRingHom) =
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    have hcomp :
        CommRingCat.ofHom
            ((Variety.RealPointComparison.affineAlgebraMap (morphismToAffineSpace φ)).comp
              (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ d).toAlgHom).toRingHom =
          CommRingCat.ofHom (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ d).toRingHom ≫
            CommRingCat.ofHom (Variety.RealPointComparison.affineAlgebraMap
              (morphismToAffineSpace φ)).toRingHom := rfl
    rw [hcomp, Spec.map_comp]
    have h1 := Variety.RealPointComparison.specMap_affineAlgebraMap (morphismToAffineSpace φ)
    rw [h1]
    have hW : W.scheme.isoSpec.inv ≫ (morphismToAffineSpace φ).hom =
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
      change W.scheme.isoSpec.inv ≫ (W.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) = _
      rw [← Category.assoc, W.scheme.isoSpec.inv_hom_id, Category.id_comp]
    have h2 : (Variety.RealPointComparison.affineSpace ℝ d).scheme.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ d).toRingHom) =
        𝟙 (Variety.RealPointComparison.affineSpace ℝ d).scheme := by
      change (Spec (.of (MvPolynomial (Fin d) ℝ))).isoSpec.hom ≫
        Spec.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) ℝ))).inv = _
      rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      rfl
    rw [← Category.assoc W.scheme.isoSpec.inv, hW, Category.assoc, h2]
    exact Category.comp_id _
  have heq := Variety.RealPointComparison.specMapAlgHom_injective hspec
  exact AlgHom.congr_fun heq p

theorem etale_morphismToAffineSpace {W : Variety.Object ℝ} [IsAffine W.scheme] {d : ℕ}
    (φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Γ(W.scheme, ⊤))
    (hφ : RingHom.Etale φ.toRingHom) :
    AlgebraicGeometry.Etale (morphismToAffineSpace φ).hom := by
  change AlgebraicGeometry.Etale
    (W.scheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
  have hSpec : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
    exact hφ
  exact AlgebraicGeometry.Etale.etale_comp W.scheme.isoSpec.hom
    (Spec.map (CommRingCat.ofHom φ.toRingHom))

end SchemeHelpers

end Germ

/-! ### Existence of étale polynomial charts for smooth real germs (§3.4 opening) -/

/-- Existence of a certified polynomial étale chart for every smooth real germ.

Formalizes the geometric chart construction of §3.4 of *Motivic integration and Milnor fiber*:
an étale morphism `q` over `ℝ` from a Zariski neighborhood of `z` to `𝔸^d` with `q(z) = 0`, used to
regard `𝒳` as a definable set.

From `SmoothOfRelativeDimension g.dim g.X.toBase` we extract a standard smooth affine open
neighborhood `W` of `z`, reindex its `SubmersivePresentation` so that the dependent variables come
first, translate `z` to the origin, and take the remaining `g.dim` coordinates as the étale chart
`q : W → 𝔸^d_ℝ`. -/
theorem SmoothGerm.exists_presentsGerm (g : SmoothGerm) :
    ∃ C : GermChart, Nonempty (PresentsGerm g C) := by
  -- Step 1: Extract a standard smooth affine open neighborhood V of z from smoothness.
  obtain ⟨U, _hU, V, hV, hzV, eVU, hstd0⟩ :=
    g.smooth.exists_isStandardSmoothOfRelativeDimension g.pointScheme
  have hUtop : U = ⊤ := Germ.opens_spec_field_eq_top U (eVU hzV)
  let W : Variety.Object ℝ := Variety.openObject g.X V
  let _ : IsAffine W.scheme := Variety.openObject_isAffine g.X V hV
  have hstdW : Algebra.IsStandardSmoothOfRelativeDimension g.dim ℝ Γ(W.scheme, ⊤) :=
    Germ.standardSmooth_openObject eVU hUtop hstd0
  -- Step 2: Lift the ℝ-point z into W.
  let _ : IsOpenImmersion (Variety.openInclusion g.X V).hom :=
    Variety.openInclusion_isOpenImmersion g.X V
  let _ : IsImmersion (Variety.openInclusion g.X V).hom := inferInstance
  have hzMem : g.z.val (default : PrimeSpectrum ℝ) ∈
      Set.range (Variety.openInclusion g.X V).hom := by
    rw [Variety.openInclusion_range]
    exact hzV
  let zW : Variety.Point W :=
    (Variety.pointImmersionEquiv (Variety.openInclusion g.X V)).symm ⟨g.z, hzMem⟩
  have hzW_map : Variety.pointMap (Variety.openInclusion g.X V) zW = g.z :=
    congrArg Subtype.val
      ((Variety.pointImmersionEquiv (Variety.openInclusion g.X V)).apply_symm_apply ⟨g.z, hzMem⟩)
  -- Step 3: Extract a SubmersivePresentation of Γ(W, ⊤) and reindex to Fin (k + d), Fin k.
  obtain ⟨ι, σ, _hFinσ, _hFinι, P0, hdim0⟩ := hstdW.out
  obtain ⟨k, eσ, eι, hmap_eq⟩ := Germ.exists_reindex_fin P0.map P0.map_inj hdim0
  let P1 : Algebra.SubmersivePresentation ℝ Γ(W.scheme, ⊤) (Fin (k + g.dim)) (Fin k) :=
    P0.reindex eι eσ
  have hP1_map : ∀ j : Fin k, P1.map j = Fin.castAdd g.dim j := by
    intro j
    change eι.symm (P0.map (eσ j)) = Fin.castAdd g.dim j
    rw [← hmap_eq j, Equiv.symm_apply_apply]
  -- Step 4: Translate coordinates so that zW is at the origin 0 ∈ ℝ^{k + d}.
  let evZ : Γ(W.scheme, ⊤) →ₐ[ℝ] ℝ := Variety.RealPointComparison.affinePointEquiv W zW
  let c : Fin (k + g.dim) → ℝ := fun l => evZ (P1.val l)
  let y : Fin (k + g.dim) → Γ(W.scheme, ⊤) := fun l => P1.val l - algebraMap ℝ Γ(W.scheme, ⊤) (c l)
  let coordMap : MvPolynomial (Fin (k + g.dim)) ℝ →ₐ[ℝ] Γ(W.scheme, ⊤) := MvPolynomial.aeval y
  let F : Fin k → MvPolynomial (Fin (k + g.dim)) ℝ :=
    fun j => Germ.translateEquiv c (P1.relation j)
  have hcomp_trans : ∀ p : MvPolynomial (Fin (k + g.dim)) ℝ,
      coordMap (Germ.translateEquiv c p) = MvPolynomial.aeval P1.val p := by
    intro p
    dsimp only [coordMap]
    rw [Germ.aeval_translateEquiv]
    have hy : (fun l => y l + algebraMap ℝ Γ(W.scheme, ⊤) (c l)) = P1.val :=
      funext fun l => sub_add_cancel _ _
    rw [hy]
  have hcoord_surj : Function.Surjective coordMap := by
    intro s
    obtain ⟨p, hp⟩ := P1.algebraMap_surjective s
    refine ⟨Germ.translateEquiv c p, ?_⟩
    rw [hcomp_trans]
    exact hp
  have hcoord_ker : RingHom.ker coordMap.toRingHom = Ideal.span (Set.range F) := by
    have hP1_ker : Ideal.span (Set.range P1.relation) =
        RingHom.ker (MvPolynomial.aeval P1.val :
          MvPolynomial (Fin (k + g.dim)) ℝ →ₐ[ℝ] Γ(W.scheme, ⊤)).toRingHom :=
      P1.span_range_relation_eq_ker
    let eT : MvPolynomial (Fin (k + g.dim)) ℝ →+* MvPolynomial (Fin (k + g.dim)) ℝ :=
      (Germ.translateEquiv c).toRingEquiv.toRingHom
    have heT_surj : Function.Surjective eT := (Germ.translateEquiv c).surjective
    have hmap : Ideal.map eT
        (RingHom.ker (MvPolynomial.aeval P1.val :
          MvPolynomial (Fin (k + g.dim)) ℝ →ₐ[ℝ] Γ(W.scheme, ⊤)).toRingHom) =
          RingHom.ker coordMap.toRingHom := by
      ext q
      constructor
      · intro hq
        rw [Ideal.mem_map_iff_of_surjective eT heT_surj] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        rw [RingHom.mem_ker] at hp ⊢
        change coordMap (Germ.translateEquiv c p) = 0
        rw [hcomp_trans]
        exact hp
      · intro hq
        rw [Ideal.mem_map_iff_of_surjective eT heT_surj]
        refine ⟨(Germ.translateEquiv c).symm q, ?_, (Germ.translateEquiv c).apply_symm_apply q⟩
        rw [RingHom.mem_ker] at hq ⊢
        change MvPolynomial.aeval P1.val ((Germ.translateEquiv c).symm q) = 0
        rw [← hcomp_trans, (Germ.translateEquiv c).apply_symm_apply]
        exact hq
    have hspan : Ideal.map eT (Ideal.span (Set.range P1.relation)) =
        Ideal.span (Set.range F) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← hspan, hP1_ker, hmap]
  have hevZ_y : ∀ l, evZ (y l) = 0 := by
    intro l
    simp [y, c]
  have hevZ_coord : ∀ p : MvPolynomial (Fin (k + g.dim)) ℝ,
      evZ (coordMap p) = MvPolynomial.constantCoeff p := by
    have hcomp : evZ.comp coordMap = MvPolynomial.aeval (0 : Fin (k + g.dim) → ℝ) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, coordMap, MvPolynomial.aeval_X, Pi.zero_apply]
      exact hevZ_y l
    intro p
    calc evZ (coordMap p) = (evZ.comp coordMap) p := rfl
      _ = MvPolynomial.aeval (0 : Fin (k + g.dim) → ℝ) p := congrArg (fun φ => φ p) hcomp
      _ = MvPolynomial.constantCoeff p := by
        change MvPolynomial.eval 0 p = _
        rw [MvPolynomial.eval_zero]
  have horigin_F : ∀ j, MvPolynomial.constantCoeff (F j) = 0 := by
    intro j
    rw [← hevZ_coord (F j)]
    have h0 : coordMap (F j) = 0 := by
      have hmem : F j ∈ RingHom.ker coordMap.toRingHom := by
        rw [hcoord_ker]
        exact Ideal.subset_span ⟨j, rfl⟩
      exact hmem
    rw [h0, map_zero]
  -- Step 5: Lift f|_W to a polynomial fPoly vanishing at 0.
  let fSection : Γ(W.scheme, ⊤) :=
    Variety.RealPointComparison.affineAlgebraMap
      (g.f.comp (Variety.openInclusion g.X V))
      (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ 1 (MvPolynomial.X 0))
  obtain ⟨fPoly, hfPoly⟩ := hcoord_surj fSection
  have horigin_f : MvPolynomial.constantCoeff fPoly = 0 := by
    rw [← hevZ_coord fPoly, hfPoly]
    dsimp only [fSection, evZ]
    have hnat := Variety.RealPointComparison.affinePointEquiv_map
      (g.f.comp (Variety.openInclusion g.X V)) zW
    have hpt : Variety.pointMap (g.f.comp (Variety.openInclusion g.X V)) zW = affineOrigin ℝ 1 := by
      rw [Variety.pointMap_comp, hzW_map, g.vanishes]
    rw [hpt] at hnat
    have happ := AlgHom.congr_fun hnat.symm
      (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ 1 (MvPolynomial.X 0))
    simpa [affineOrigin_eval_coord] using happ
  -- Step 6: Build the coordinate projection q_i = X_{k + i} and verify étaleness & Jacobian.
  let qPoly : Fin g.dim → MvPolynomial (Fin (k + g.dim)) ℝ :=
    fun i => MvPolynomial.X (Fin.natAdd k i)
  have horigin_q : ∀ i, MvPolynomial.constantCoeff (qPoly i) = 0 := fun i =>
    MvPolynomial.constantCoeff_X (R := ℝ) (Fin.natAdd k i)
  let C : GermChart :=
    { ambient := k + g.dim
      dim := g.dim
      equations := k
      F := F
      f := fPoly
      q := qPoly
      origin_F := horigin_F
      origin_f := horigin_f
      origin_q := horigin_q }
  -- Invertibility of the k × k Jacobian matrix in Γ(W, ⊤).
  let jacMatW : Matrix (Fin k) (Fin k) Γ(W.scheme, ⊤) :=
    Matrix.of fun i j => coordMap (MvPolynomial.pderiv (Fin.castAdd g.dim i) (F j))
  have hjacW_eq : jacMatW.det = P1.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, RingHom.map_det]
    congr 1
    ext i j
    simp only [jacMatW, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hP1_map i, F]
    rw [Germ.pderiv_translateEquiv, hcomp_trans]
    rfl
  have hjacW_unit : IsUnit jacMatW.det := hjacW_eq ▸ P1.jacobian_isUnit
  -- Construct qMorph : W → 𝔸^d_ℝ and prove it is étale.
  let qAlgHom : MvPolynomial (Fin g.dim) ℝ →ₐ[ℝ] Γ(W.scheme, ⊤) :=
    MvPolynomial.aeval (fun i : Fin g.dim => y (Fin.natAdd k i))
  let qMorph : Variety.Morphism W (Variety.RealPointComparison.affineSpace ℝ g.dim) :=
    Germ.morphismToAffineSpace qAlgHom
  have hqMorph_etale : AlgebraicGeometry.Etale qMorph.hom :=
    Germ.etale_morphismToAffineSpace qAlgHom
      (Germ.ringHom_etale_of_submersive y hcoord_surj F hcoord_ker hjacW_unit)
  have hqMorph_pres : ∀ i : Fin g.dim,
      Variety.RealPointComparison.affineAlgebraMap qMorph
        (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ g.dim (MvPolynomial.X i)) =
          coordMap (qPoly i) := by
    intro i
    rw [Germ.affineAlgebraMap_morphismToAffineSpace]
    simp [qAlgHom, coordMap, qPoly]
  have hqMorph_origin : Variety.pointMap qMorph zW = affineOrigin ℝ g.dim := by
    apply (Variety.RealPointComparison.affinePointEquiv
      (Variety.RealPointComparison.affineSpace ℝ g.dim)).injective
    apply AlgHom.ext
    intro s
    obtain ⟨p, rfl⟩ := (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ g.dim).surjective s
    have hcomp :
        ((Variety.RealPointComparison.affinePointEquiv
          (Variety.RealPointComparison.affineSpace ℝ g.dim) (Variety.pointMap qMorph zW)).comp
          (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ g.dim).toAlgHom) =
        ((Variety.RealPointComparison.affinePointEquiv
          (Variety.RealPointComparison.affineSpace ℝ g.dim) (affineOrigin ℝ g.dim)).comp
          (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ g.dim).toAlgHom) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [Variety.RealPointComparison.affinePointEquiv_map, AlgHom.comp_apply,
        hqMorph_pres i, affineOrigin_eval_coord, MvPolynomial.constantCoeff_X]
      exact (hevZ_coord (qPoly i)).trans (horigin_q i)
    exact AlgHom.congr_fun hcomp p
  -- Invertibility of the combined (k + d) × (k + d) Jacobian matrix at 0 over ℝ.
  have hdet_ne : (C.squareJacobian rfl).det ≠ 0 := by
    have hdet_block : (C.squareJacobian rfl).det =
        (Matrix.of fun i j : Fin k =>
          C.squareJacobian rfl (Fin.castAdd g.dim i) (Fin.castAdd g.dim j)).det := by
      apply Germ.det_block_upper
      · intro i j
        change MvPolynomial.constantCoeff
          (MvPolynomial.pderiv (Fin.castAdd g.dim j) (C.combined (Fin.natAdd k i))) = 0
        have hcomb : C.combined (Fin.natAdd k i) = MvPolynomial.X (Fin.natAdd k i) := by
          simp [GermChart.combined, C, qPoly]
        rw [hcomb, MvPolynomial.pderiv_X]
        have hne : Fin.natAdd k i ≠ Fin.castAdd g.dim j := by
          intro h
          have hlt := (Fin.castAdd g.dim j).isLt
          have hval := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
        simp [hne]
      · intro i j
        change MvPolynomial.constantCoeff
          (MvPolynomial.pderiv (Fin.natAdd k j) (C.combined (Fin.natAdd k i))) =
            if i = j then 1 else 0
        have hcomb : C.combined (Fin.natAdd k i) = MvPolynomial.X (Fin.natAdd k i) := by
          simp [GermChart.combined, C, qPoly]
        rw [hcomb, MvPolynomial.pderiv_X]
        by_cases hij : i = j
        · subst hij
          simp
        · have hne : Fin.natAdd k i ≠ Fin.natAdd k j := fun h => hij (Fin.natAdd_injective g.dim k h)
          simp [hij, hne]
    rw [hdet_block]
    have hmat_eq : (Matrix.of fun i j : Fin k =>
        C.squareJacobian rfl (Fin.castAdd g.dim i) (Fin.castAdd g.dim j)) =
        Matrix.transpose (evZ.toRingHom.mapMatrix jacMatW) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, jacMatW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change MvPolynomial.constantCoeff
        (MvPolynomial.pderiv (Fin.castAdd g.dim j) (C.combined (Fin.castAdd g.dim i))) =
          evZ (coordMap (MvPolynomial.pderiv (Fin.castAdd g.dim j) (F i)))
      have hcomb : C.combined (Fin.castAdd g.dim i) = F i := by
        simp [GermChart.combined, C]
      rw [hcomb, hevZ_coord]
    rw [hmat_eq, Matrix.det_transpose, ← RingHom.map_det]
    exact (hjacW_unit.map evZ.toRingHom).ne_zero
  refine ⟨C, ⟨{
    openNeigh := V
    isAffineOpen := hV
    mem_open := hzV
    pointInOpen := zW
    pointInOpen_map := hzW_map
    coordMap := coordMap
    coordMap_surjective := hcoord_surj
    coordMap_ker := hcoord_ker
    point_at_origin := hevZ_coord
    f_presented := hfPoly
    qMorph := qMorph
    qMorph_etale := hqMorph_etale
    qMorph_origin := hqMorph_origin
    qMorph_presented := hqMorph_pres
    dim_eq := rfl
    etaleAtOrigin := ⟨rfl, hdet_ne⟩
  }⟩⟩

/-- Existence of an étale chart `q : W → 𝔸^d_ℝ` on a Zariski neighborhood of `z` with `q(z) = 0`.

an étale morphism `q` over `ℝ` from a Zariski neighborhood of `z` to `𝔸^d` with `q(z) = 0`. -/
theorem SmoothGerm.exists_etale_neighborhood (g : SmoothGerm) :
    ∃ (V : g.X.scheme.Opens) (_ : IsAffineOpen V)
      (zV : Variety.Point (Variety.openObject g.X V))
      (q : Variety.Morphism (Variety.openObject g.X V)
        (Variety.RealPointComparison.affineSpace ℝ g.dim)),
      Variety.pointMap (Variety.openInclusion g.X V) zV = g.z ∧
      AlgebraicGeometry.Etale q.hom ∧
      Variety.pointMap q zV = affineOrigin ℝ g.dim := by
  obtain ⟨C, ⟨P⟩⟩ := g.exists_presentsGerm
  rcases P with ⟨V, hV, _hzV, zV, hzV_map, _cm, _cs, _ck, _po, _fp, qM, hqEt, hq0, _qp, hdim, _he⟩
  rcases C with ⟨N, d, k, F, f, q, oF, of, oq⟩
  dsimp only at hdim
  subst hdim
  exact ⟨V, hV, zV, qM, hzV_map, hqEt, hq0⟩

end MotivicMilnor.Section3
