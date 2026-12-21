import MilnorSection3.Dihedral
import FubiniTheorems.Decomposition.FiniteCyclicDiagonalization
import FubiniTheorems.Decomposition.EquivariantAlgebraGenerators
import FubiniTheorems.Decomposition.EquivariantAffineEmbedding

/-!
# Section 3 · Real-compatible character bases and equivariant algebra generators

Real-compatible linear algebra and algebra-generation input preparing the geometric surjectivity
step in Remark 3.12 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

Instead of constructing geometric quotients `X / μ_n`, we stratify `X` into `δ̂`-invariant affine
pieces and embed each affine piece equivariantly into a diagonal affine space with its standard
real structure. The algebraic core is that a conjugation structure `s` compatible with a finite
cyclic representation `ρ` of `μ_N` via the dihedral relation `s (ρ ζ v) = ρ ζ⁻¹ (s v)` (Lemma 3.3)
preserves every character eigenspace, because complex conjugation inverts complex roots of unity.

This file provides:

* `Conjugation V`: an involutive conjugate-linear additive automorphism of a complex vector space
  `V`, together with constructors from ring involutions (`Conjugation.ofRingInvolution`,
  `Conjugation.ofRingEquiv`) and coordinatewise conjugation on `Fin n → ℂ` (`Conjugation.pi`);
* `finite_cyclic_real_character_basis`: every finite-dimensional complex representation of `μ_N`
  equipped with a compatible conjugation `s` (`s (ρ ζ v) = ρ ζ⁻¹ (s v)`) admits a `ℂ`-basis of
  `s`-fixed character eigenvectors;
* `finite_cyclic_real_eigen_generators`: every finitely generated `ℂ`-algebra equipped with a
  `μ_N`-action and a compatible conjugation admits a finite family of `s`-fixed character
  eigenvectors generating the algebra;
* `finite_cyclic_real_equivariant_affine_embedding`: the resulting surjective polynomial evaluation
  map defines a closed immersion intertwining both the `μ_N`-action with `polynomialDiagonalAction`
  and the ring involution with coefficientwise complex conjugation on `ℂ[X_0, …, X_{n-1}]`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.RealCharacterBasis`.
* `Conjugation` (with its API in `Conjugation.*`), `finite_cyclic_real_character_basis`,
  `finite_cyclic_real_eigen_generators`, and `finite_cyclic_real_equivariant_affine_embedding` live
  in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry Module
open DiamondIntegral.Section5

namespace MotivicMilnor.Section3

/-! ### Conjugation structures on complex vector spaces -/

/-- A conjugation (real structure) on a complex vector space `V`: an involutive conjugate-linear
additive equivalence `map : V ≃+ V`. -/
structure Conjugation (V : Type) [AddCommGroup V] [Module ℂ V] where
  /-- The underlying additive automorphism. -/
  map : V ≃+ V
  /-- `map` is an involution (`map (map v) = v`). -/
  involutive : Function.Involutive map
  /-- `map` is conjugate-linear over `ℂ`. -/
  semilinear : ∀ (z : ℂ) (v : V), map (z • v) = Complex.conjAe z • map v

namespace Conjugation

variable {V : Type} [AddCommGroup V] [Module ℂ V]

@[simp]
theorem map_map (s : Conjugation V) (v : V) : s.map (s.map v) = v :=
  s.involutive v

@[simp]
theorem map_smul_real (s : Conjugation V) (r : ℝ) (v : V) :
    s.map ((r : ℂ) • v) = (r : ℂ) • s.map v := by
  rw [s.semilinear]
  congr 1
  exact Complex.conj_ofReal r

/-- The real symmetrization `v + s(v)`, which is fixed by `s`. -/
def realSymm (s : Conjugation V) (v : V) : V :=
  v + s.map v

/-- The imaginary symmetrization `i (v - s(v))`, which is fixed by `s`. -/
def imagSymm (s : Conjugation V) (v : V) : V :=
  Complex.I • (v - s.map v)

/-- `v + s(v)` is fixed by `s`. -/
@[simp]
theorem map_realSymm (s : Conjugation V) (v : V) : s.map (s.realSymm v) = s.realSymm v := by
  unfold realSymm
  rw [map_add, s.map_map, add_comm]

/-- `i (v - s(v))` is fixed by `s`. -/
@[simp]
theorem map_imagSymm (s : Conjugation V) (v : V) : s.map (s.imagSymm v) = s.imagSymm v := by
  unfold imagSymm
  rw [s.semilinear, map_sub, s.map_map]
  have hI : Complex.conjAe Complex.I = -Complex.I := Complex.conj_I
  rw [hI, neg_smul, ← smul_neg, neg_sub]

/-- Every vector `v` is a `ℂ`-linear combination of its `s`-fixed symmetrizations
`v + s(v)` and `i (v - s(v))`. -/
theorem eq_smul_realSymm_add_smul_imagSymm (s : Conjugation V) (v : V) :
    v = (2 : ℂ)⁻¹ • s.realSymm v + (-((2 : ℂ)⁻¹ * Complex.I)) • s.imagSymm v := by
  unfold realSymm imagSymm
  rw [smul_smul]
  have hI : -((2 : ℂ)⁻¹ * Complex.I) * Complex.I = (2 : ℂ)⁻¹ := by
    calc
      -((2 : ℂ)⁻¹ * Complex.I) * Complex.I = -((2 : ℂ)⁻¹ * (Complex.I * Complex.I)) := by ring
      _ = -((2 : ℂ)⁻¹ * (-1)) := by rw [Complex.I_mul_I]
      _ = (2 : ℂ)⁻¹ := by ring
  rw [hI, ← smul_add]
  have hsum : (v + s.map v) + (v - s.map v) = (2 : ℂ) • v := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  have h2 : (2 : ℂ)⁻¹ * (2 : ℂ) = 1 := inv_mul_cancel₀ (by norm_num)
  rw [h2, one_smul]

/-- Coordinatewise complex conjugation on `Fin n → ℂ`. -/
def pi (n : ℕ) : Conjugation (Fin n → ℂ) where
  map :=
    { toFun := fun x i => Complex.conjAe (x i)
      invFun := fun x i => Complex.conjAe (x i)
      left_inv := fun x => funext fun i => Complex.conj_conj (x i)
      right_inv := fun x => funext fun i => Complex.conj_conj (x i)
      map_add' := fun x y => funext fun i => map_add Complex.conjAe (x i) (y i) }
  involutive x := funext fun i => Complex.conj_conj (x i)
  semilinear z x := funext fun i => map_mul Complex.conjAe z (x i)

@[simp]
theorem pi_apply (n : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    (pi n).map x i = Complex.conjAe (x i) :=
  rfl

/-- Construct a `Conjugation` on a `ℂ`-algebra `A` from an involutive ring endomorphism
`σ : A →+* A` satisfying `σ (algebraMap ℂ A z) = algebraMap ℂ A (conj z)`. -/
def ofRingInvolution {A : Type} [CommRing A] [Algebra ℂ A]
    (σ : A →+* A) (hinv : Function.Involutive σ)
    (hconj : ∀ z : ℂ, σ (algebraMap ℂ A z) = algebraMap ℂ A (Complex.conjAe z)) :
    Conjugation A where
  map :=
    { toFun := σ
      invFun := σ
      left_inv := hinv
      right_inv := hinv
      map_add' := map_add σ }
  involutive := hinv
  semilinear z a := by
    change σ (z • a) = Complex.conjAe z • σ a
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hconj z]

@[simp]
theorem ofRingInvolution_apply {A : Type} [CommRing A] [Algebra ℂ A]
    (σ : A →+* A) (hinv : Function.Involutive σ)
    (hconj : ∀ z : ℂ, σ (algebraMap ℂ A z) = algebraMap ℂ A (Complex.conjAe z)) (a : A) :
    (ofRingInvolution σ hinv hconj).map a = σ a :=
  rfl

/-- Construct a `Conjugation` on a `ℂ`-algebra `A` from an involutive conjugate-linear ring
automorphism `σ : A ≃+* A`. -/
def ofRingEquiv {A : Type} [CommRing A] [Algebra ℂ A]
    (σ : A ≃+* A) (hinv : Function.Involutive σ)
    (hsemi : ∀ (z : ℂ) (a : A), σ (z • a) = Complex.conjAe z • σ a) :
    Conjugation A where
  map := σ.toAddEquiv
  involutive := hinv
  semilinear := hsemi

@[simp]
theorem ofRingEquiv_apply {A : Type} [CommRing A] [Algebra ℂ A]
    (σ : A ≃+* A) (hinv : Function.Involutive σ)
    (hsemi : ∀ (z : ℂ) (a : A), σ (z • a) = Complex.conjAe z • σ a) (a : A) :
    (ofRingEquiv σ hinv hsemi).map a = σ a :=
  rfl

end Conjugation

/-! ### Auxiliary lemmas for real-compatible character eigenspaces -/

namespace RealCharacterBasis

/-- Complex conjugation sends `(ζ⁻¹)^k` to `ζ^k` for any `N`-th root of unity `ζ ∈ μ_N(ℂ)` and
any integer `k : ℤ`. -/
theorem conjAe_inv_zpow_rootOfUnity (N : ℕ+) (ζ : rootsOfUnity (N : ℕ) ℂ) (k : ℤ) :
    Complex.conjAe ((((ζ⁻¹).val ^ k : ℂˣ) : ℂ)) = ((ζ.val ^ k : ℂˣ) : ℂ) := by
  have h1 : Complex.conjAe (((ζ⁻¹).val : ℂ)) = (ζ.val : ℂ) := by
    change starRingEnd ℂ (((ζ⁻¹).val : ℂ)) = (ζ.val : ℂ)
    have h := Dihedral.rootsOfUnity_conj_eq_inv N.pos ζ⁻¹
    simpa only [inv_inv] using h
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, h1]

/-- Under the dihedral compatibility `s (ρ ζ v) = ρ ζ⁻¹ (s v)`, the conjugation `s` preserves every
`μ_N`-character eigenspace. -/
theorem conjugate_eigenvector {V : Type} [AddCommGroup V] [Module ℂ V]
    (N : ℕ+)
    (ρ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) V)
    (s : Conjugation V)
    (hs : ∀ ζ v, s.map (ρ ζ v) = ρ ζ⁻¹ (s.map v))
    {v : V} {k : ℤ}
    (hv : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, ρ ζ v = ((ζ.val ^ k : ℂˣ) : ℂ) • v)
    (ζ : rootsOfUnity (N : ℕ) ℂ) :
    ρ ζ (s.map v) = ((ζ.val ^ k : ℂˣ) : ℂ) • s.map v := by
  have hstep : ρ ζ (s.map v) = s.map (ρ ζ⁻¹ v) := by
    have h := hs ζ⁻¹ v
    simpa only [inv_inv] using h.symm
  rw [hstep, hv ζ⁻¹, s.semilinear, conjAe_inv_zpow_rootOfUnity N ζ k]

/-- The real symmetrization `v + s(v)` of a weight-`k` eigenvector has weight `k`. -/
theorem realSymm_eigenvector {V : Type} [AddCommGroup V] [Module ℂ V]
    (N : ℕ+)
    (ρ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) V)
    (s : Conjugation V)
    (hs : ∀ ζ v, s.map (ρ ζ v) = ρ ζ⁻¹ (s.map v))
    {v : V} {k : ℤ}
    (hv : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, ρ ζ v = ((ζ.val ^ k : ℂˣ) : ℂ) • v)
    (ζ : rootsOfUnity (N : ℕ) ℂ) :
    ρ ζ (s.realSymm v) = ((ζ.val ^ k : ℂˣ) : ℂ) • s.realSymm v := by
  unfold Conjugation.realSymm
  rw [map_add, hv ζ, conjugate_eigenvector N ρ s hs hv ζ, ← smul_add]

/-- The imaginary symmetrization `i (v - s(v))` of a weight-`k` eigenvector has weight `k`. -/
theorem imagSymm_eigenvector {V : Type} [AddCommGroup V] [Module ℂ V]
    (N : ℕ+)
    (ρ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) V)
    (s : Conjugation V)
    (hs : ∀ ζ v, s.map (ρ ζ v) = ρ ζ⁻¹ (s.map v))
    {v : V} {k : ℤ}
    (hv : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, ρ ζ v = ((ζ.val ^ k : ℂˣ) : ℂ) • v)
    (ζ : rootsOfUnity (N : ℕ) ℂ) :
    ρ ζ (s.imagSymm v) = ((ζ.val ^ k : ℂˣ) : ℂ) • s.imagSymm v := by
  unfold Conjugation.imagSymm
  rw [map_smul, map_sub, hv ζ, conjugate_eigenvector N ρ s hs hv ζ, ← smul_sub,
    smul_comm Complex.I]

/-- Algebra-action version: under `s (ρ ζ a) = ρ ζ⁻¹ (s a)`, the real symmetrization `a + s(a)` of
a weight-`k` eigenvector in a `ℂ`-algebra has weight `k`. -/
theorem alg_realSymm_eigenvector {A : Type} [CommRing A] [Algebra ℂ A]
    (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (s : Conjugation A)
    (hs : ∀ ζ a, s.map (ρ ζ a) = ρ ζ⁻¹ (s.map a))
    {a : A} {k : ℤ}
    (ha : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, ρ ζ a = ((ζ.val ^ k : ℂˣ) : ℂ) • a)
    (ζ : rootsOfUnity (N : ℕ) ℂ) :
    ρ ζ (s.realSymm a) = ((ζ.val ^ k : ℂˣ) : ℂ) • s.realSymm a := by
  let R : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) A :=
    { toFun := fun g => (ρ g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  exact realSymm_eigenvector N R s hs ha ζ

/-- Algebra-action version: under `s (ρ ζ a) = ρ ζ⁻¹ (s a)`, the imaginary symmetrization
`i (a - s(a))` of a weight-`k` eigenvector in a `ℂ`-algebra has weight `k`. -/
theorem alg_imagSymm_eigenvector {A : Type} [CommRing A] [Algebra ℂ A]
    (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (s : Conjugation A)
    (hs : ∀ ζ a, s.map (ρ ζ a) = ρ ζ⁻¹ (s.map a))
    {a : A} {k : ℤ}
    (ha : ∀ ζ : rootsOfUnity (N : ℕ) ℂ, ρ ζ a = ((ζ.val ^ k : ℂˣ) : ℂ) • a)
    (ζ : rootsOfUnity (N : ℕ) ℂ) :
    ρ ζ (s.imagSymm a) = ((ζ.val ^ k : ℂˣ) : ℂ) • s.imagSymm a := by
  let R : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) A :=
    { toFun := fun g => (ρ g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  exact imagSymm_eigenvector N R s hs ha ζ

end RealCharacterBasis

/-! ### Real-compatible character bases -/

/-- Every finite-dimensional complex representation of `μ_N` equipped with a compatible conjugation
`s` (`s (ρ ζ v) = ρ ζ⁻¹ (s v)`) admits a `ℂ`-basis consisting of `s`-fixed character eigenvectors.

This is the real-compatible linear algebra input underlying the equivariant diagonal embeddings in
the proof of surjectivity in Remark 3.12 of *Motivic integration and Milnor fiber* (replacing the
quotient variety `X / μ_n` by equivariant affine embeddings into diagonal affine spaces over `ℝ`). -/
theorem finite_cyclic_real_character_basis
    {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (N : ℕ+)
    (ρ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) V)
    (s : Conjugation V)
    (hs : ∀ ζ v, s.map (ρ ζ v) = ρ ζ⁻¹ (s.map v)) :
    ∃ n : ℕ, ∃ b : Module.Basis (Fin n) ℂ V,
    ∃ a : Fin n → ℤ,
      (∀ i, s.map (b i) = b i) ∧
      ∀ ζ i, ρ ζ (b i) = ((ζ.val ^ a i : ℂˣ) : ℂ) • b i := by
  obtain ⟨m, b₀, a₀, hb₀⟩ := finite_cyclic_character_basis N ρ
  let ι := Fin m ⊕ Fin m
  let f : ι → V := Sum.elim (fun j => s.realSymm (b₀ j)) (fun j => s.imagSymm (b₀ j))
  let w : ι → ℤ := Sum.elim a₀ a₀
  have hf_fix : ∀ k : ι, s.map (f k) = f k := by
    rintro (j | j)
    · exact s.map_realSymm (b₀ j)
    · exact s.map_imagSymm (b₀ j)
  have hf_eig : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (k : ι),
      ρ ζ (f k) = ((ζ.val ^ w k : ℂˣ) : ℂ) • f k := by
    intro ζ k
    rcases k with j | j
    · exact RealCharacterBasis.realSymm_eigenvector N ρ s hs (fun ξ => hb₀ ξ j) ζ
    · exact RealCharacterBasis.imagSymm_eigenvector N ρ s hs (fun ξ => hb₀ ξ j) ζ
  have hf_span : Submodule.span ℂ (Set.range f) = ⊤ := by
    apply le_antisymm le_top
    rw [← b₀.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [s.eq_smul_realSymm_add_smul_imagSymm (b₀ j)]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  obtain ⟨t, ht_sub, hspan_t, hlin_t⟩ := exists_linearIndependent ℂ (Set.range f)
  have ht_top : Submodule.span ℂ t = ⊤ := hspan_t.trans hf_span
  have ht_fin : t.Finite := (Set.finite_range f).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  let b_t : Module.Basis t ℂ V :=
    Module.Basis.mk hlin_t (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_top])
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  let b : Module.Basis (Fin (Fintype.card t)) ℂ V := b_t.reindex e
  have hmem : ∀ i : Fin (Fintype.card t), ∃ k : ι, f k = b i := by
    intro i
    have hbi : b i = (e.symm i).val := by
      simp only [b, b_t, Module.Basis.reindex_apply, Module.Basis.coe_mk]
    rw [hbi]
    exact ht_sub (e.symm i).property
  choose idx hidx using hmem
  refine ⟨Fintype.card t, b, fun i => w (idx i), ?_, ?_⟩
  · intro i
    rw [← hidx i]
    exact hf_fix (idx i)
  · intro ζ i
    rw [← hidx i]
    exact hf_eig ζ (idx i)

/-! ### Real-compatible character generators and equivariant affine embeddings -/

/-- Every finitely generated `ℂ`-algebra equipped with a `μ_N`-action and a compatible conjugation
`s` (`s (ρ ζ a) = ρ ζ⁻¹ (s a)`) is generated as a `ℂ`-algebra by finitely many `s`-fixed character
eigenvectors. -/
theorem finite_cyclic_real_eigen_generators
    {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (s : Conjugation A)
    (hs : ∀ ζ a, s.map (ρ ζ a) = ρ ζ⁻¹ (s.map a)) :
    ∃ n : ℕ, ∃ x : Fin n → A, ∃ w : Fin n → ℤ,
      Function.Surjective (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) ∧
      (∀ i, s.map (x i) = x i) ∧
      ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) i, ρ ζ (x i) = ((ζ.val ^ w i : ℂˣ) : ℂ) • x i := by
  obtain ⟨m, y, w₀, hsurj, hw₀⟩ := finite_cyclic_eigen_generators N ρ
  let f : Fin m ⊕ Fin m → A := Sum.elim (fun j => s.realSymm (y j)) (fun j => s.imagSymm (y j))
  let w' : Fin m ⊕ Fin m → ℤ := Sum.elim w₀ w₀
  let x : Fin (m + m) → A := f ∘ finSumFinEquiv.symm
  let w : Fin (m + m) → ℤ := w' ∘ finSumFinEquiv.symm
  have hx_surj : Function.Surjective (MvPolynomial.aeval x : MvPolynomial (Fin (m + m)) ℂ →ₐ[ℂ] A) := by
    have hrange_x : Set.range x = Set.range f := by
      ext a
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨finSumFinEquiv.symm i, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨finSumFinEquiv k, by simp [x]⟩
    have hy_mem : ∀ j : Fin m, y j ∈ Algebra.adjoin ℂ (Set.range x) := by
      intro j
      rw [hrange_x, s.eq_smul_realSymm_add_smul_imagSymm (y j)]
      refine Subalgebra.add_mem _ ?_ ?_
      · exact Subalgebra.smul_mem _
          (Algebra.subset_adjoin (show s.realSymm (y j) ∈ Set.range f from ⟨Sum.inl j, rfl⟩)) _
      · exact Subalgebra.smul_mem _
          (Algebra.subset_adjoin (show s.imagSymm (y j) ∈ Set.range f from ⟨Sum.inr j, rfl⟩)) _
    have hy_top : Algebra.adjoin ℂ (Set.range y) = ⊤ := by
      rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
      intro a _
      exact hsurj a
    have hx_top : Algebra.adjoin ℂ (Set.range x) = ⊤ := by
      apply le_antisymm le_top
      rw [← hy_top]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      exact hy_mem j
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (Set.range x) := hx_top ▸ trivial
    rwa [Algebra.adjoin_range_eq_range_aeval] at ha
  refine ⟨m + m, x, w, hx_surj, ?_, ?_⟩
  · intro i
    change s.map (f (finSumFinEquiv.symm i)) = f (finSumFinEquiv.symm i)
    rcases finSumFinEquiv.symm i with j | j
    · exact s.map_realSymm (y j)
    · exact s.map_imagSymm (y j)
  · intro ζ i
    change ρ ζ (f (finSumFinEquiv.symm i)) =
      ((ζ.val ^ w' (finSumFinEquiv.symm i) : ℂˣ) : ℂ) • f (finSumFinEquiv.symm i)
    rcases finSumFinEquiv.symm i with j | j
    · exact RealCharacterBasis.alg_realSymm_eigenvector N ρ s hs (fun ξ => hw₀ ξ j) ζ
    · exact RealCharacterBasis.alg_imagSymm_eigenvector N ρ s hs (fun ξ => hw₀ ξ j) ζ

/-- Algebra-level real-compatible equivariant closed affine embedding: for any finitely generated
`ℂ`-algebra `A` with a `μ_N`-action `ρ` and a compatible conjugate-linear ring involution `σ`,
there exists a surjective polynomial evaluation `φ = MvPolynomial.aeval x : ℂ[X_0,…,X_{n-1}] →ₐ[ℂ] A`
whose `Spec` morphism is a closed immersion intertwining both `ρ` with `polynomialDiagonalAction w`
and `σ` with coefficientwise complex conjugation `MvPolynomial.map Complex.conjAe.toRingHom`. -/
theorem finite_cyclic_real_equivariant_affine_embedding
    {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (σ : A →+* A) (hinv : Function.Involutive σ)
    (hconj : ∀ z : ℂ, σ (algebraMap ℂ A z) = algebraMap ℂ A (Complex.conjAe z))
    (hcompat : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (a : A), σ (ρ ζ a) = ρ ζ⁻¹ (σ a)) :
    ∃ n : ℕ, ∃ x : Fin n → A, ∃ w : Fin n → ℤ,
      IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A).toRingHom)) ∧
      (∀ ζ : rootsOfUnity (N : ℕ) ℂ,
        (ρ ζ).toAlgHom.comp (MvPolynomial.aeval x) =
          (MvPolynomial.aeval x).comp (polynomialDiagonalAction w ζ.val)) ∧
      σ.comp (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A).toRingHom =
        (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A).toRingHom.comp
          (MvPolynomial.map Complex.conjAe.toRingHom) := by
  let s : Conjugation A := Conjugation.ofRingInvolution σ hinv hconj
  obtain ⟨n, x, w, hsurj, hfix, hw⟩ := finite_cyclic_real_eigen_generators N ρ s hcompat
  refine ⟨n, x, w, IsClosedImmersion.spec_of_surjective _ hsurj, ?_, ?_⟩
  · intro ζ
    apply MvPolynomial.algHom_ext
    intro i
    simpa [polynomialDiagonalAction, Algebra.smul_def] using hw ζ i
  · apply MvPolynomial.ringHom_ext
    · intro z
      change σ ((MvPolynomial.aeval x) (MvPolynomial.C z)) =
        (MvPolynomial.aeval x) (MvPolynomial.map Complex.conjAe.toRingHom (MvPolynomial.C z))
      rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C, hconj z]
      rfl
    · intro i
      change σ ((MvPolynomial.aeval x) (MvPolynomial.X i)) =
        (MvPolynomial.aeval x) (MvPolynomial.map Complex.conjAe.toRingHom (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.aeval_X]
      exact hfix i

end MotivicMilnor.Section3
