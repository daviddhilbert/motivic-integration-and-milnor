import MilnorSection3.RealGround
import HilbertMathlib.Foundation.Series.FiniteRootProjection

/-!
# Section 3 · Dihedral groups `δ_n`, `δ̂`, and `Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))`

Formalization of Notation 3.2, Lemma 3.3, the group-theoretic part of Remark 3.5, and Remark 3.6
of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin):

* **Notation 3.2**.

* **Lemma 3.3**.

* **Remark 3.5** (group-theoretic part).

* **Remark 3.6**.

## Conventions and encodings

* **Namespace**: paper-level statements live in `MotivicMilnor.Section3`; auxiliary lemmas and
  constructions live in `MotivicMilnor.Section3.Dihedral`.
* **Semidirect product order**: Mathlib writes `SemidirectProduct N G φ` as `N ⋊[φ] G` with the
  normal subgroup `N` on the left and the acting group `G` on the right; the paper writes
  `G ⋉ N` (`\ltimes`) with the acting group on the left and the normal subgroup on the right. Both
  denote the same group with normal subgroup `μ_n` (resp. `μ̂`) and acting group `Gal(ℂ/ℝ)` (resp.
  `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩)`) acting by inversion.
* **Profinite topology**: `muHat = CompatibleRoots ℂ` inherits the subspace topology from
  `ℕ+ → ℂˣ`, which coincides with the profinite inverse-limit topology on `lim_n μ_n` because each
  `rootsOfUnity (n : ℕ) ℂ` is finite inside the Hausdorff space `ℂˣ`. Each finite dihedral group
  `deltaN n` carries the discrete topology, and `deltaHat = lim_n δ_n` inherits the profinite
  subspace topology from `∀ n : ℕ+, deltaN n`.
* **Ordering on `ℝ⟨⟨t⟩⟩`**: `RealPuiseux` carries its canonical field ordering inherited from
  `Lex (HahnSeries ℚ ℝ)` (`0 < f ↔ 0 < f.leadingCoeff`), which we prove is the unique field
  ordering on `ℝ⟨⟨t⟩⟩` (`0 ≤ f ↔ IsSquare f`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical Topology HahnSeries
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

/-! ### Auxiliary lemmas and constructions (`MotivicMilnor.Section3.Dihedral`) -/

namespace Dihedral

/-! #### `Gal(ℂ / ℝ)` and its inversion action on commutative groups -/

/-- Every `ℝ`-algebra automorphism of `ℂ` is either the identity or complex conjugation. -/
theorem galComplex_eq_one_or_conj (g : ℂ ≃ₐ[ℝ] ℂ) : g = 1 ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h | h
  · left
    exact AlgEquiv.coe_toAlgHom_injective h
  · right
    exact AlgEquiv.coe_toAlgHom_injective h

theorem complexConjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := by
  intro h
  have hI := congrArg (fun e : ℂ ≃ₐ[ℝ] ℂ => e Complex.I) h
  change starRingEnd ℂ Complex.I = Complex.I at hI
  rw [Complex.conj_I] at hI
  have him := congrArg Complex.im hI
  simp only [Complex.neg_im, Complex.I_im] at him
  linarith

@[simp]
theorem complexConjAe_mul_self : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = 1 := by
  ext z
  exact Complex.conj_conj z

@[simp]
theorem complexConjAe_inv : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ)⁻¹ = Complex.conjAe := by
  apply inv_eq_of_mul_eq_one_left
  exact complexConjAe_mul_self

theorem complexConjAe_orderOf : orderOf (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) = 2 := by
  rw [orderOf_eq_prime_iff (p := 2)]
  refine ⟨?_, complexConjAe_ne_one⟩
  rw [sq]
  exact complexConjAe_mul_self

/-- Bijection between `Gal(ℂ / ℝ)` and `Bool` (`false ↦ 1`, `true ↦ conjAe`). -/
def galComplexEquivBool : (ℂ ≃ₐ[ℝ] ℂ) ≃ Bool where
  toFun g := if g = 1 then false else true
  invFun b := if b then Complex.conjAe else 1
  left_inv g := by
    rcases galComplex_eq_one_or_conj g with rfl | rfl
    · simp
    · simp [complexConjAe_ne_one]
  right_inv b := by
    cases b
    · simp
    · simp [complexConjAe_ne_one]

instance galComplexFintype : Fintype (ℂ ≃ₐ[ℝ] ℂ) :=
  Fintype.ofEquiv Bool galComplexEquivBool.symm

theorem galComplex_card : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
  rw [Nat.card_congr galComplexEquivBool, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The inversion automorphism `a ↦ a⁻¹` of a commutative group. -/
def commGroupInvAut (A : Type*) [CommGroup A] : MulAut A where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' a b := by rw [mul_inv, mul_comm]

@[simp]
theorem commGroupInvAut_apply {A : Type*} [CommGroup A] (a : A) :
    commGroupInvAut A a = a⁻¹ := rfl

@[simp]
theorem commGroupInvAut_mul_self (A : Type*) [CommGroup A] :
    commGroupInvAut A * commGroupInvAut A = 1 := by
  ext a
  exact inv_inv a

/-- Complex conjugation coincides with inversion on every root of unity in `ℂ`. -/
theorem rootsOfUnity_conj_eq_inv {n : ℕ} (hn : 0 < n) (ζ : rootsOfUnity n ℂ) :
    starRingEnd ℂ (ζ.val : ℂ) = ((ζ⁻¹).val : ℂ) := by
  have hpow : (ζ.val : ℂ) ^ n = 1 := (mem_rootsOfUnity' n ζ.val).mp ζ.property
  have hnorm_pow : ‖(ζ.val : ℂ)‖ ^ n = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖(ζ.val : ℂ)‖ = 1 := by
    have h0 : 0 ≤ ‖(ζ.val : ℂ)‖ := norm_nonneg _
    exact (pow_eq_one_iff_of_nonneg h0 hn.ne').mp hnorm_pow
  have hmul : starRingEnd ℂ (ζ.val : ℂ) * (ζ.val : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hinv : (ζ.val : ℂ)⁻¹ = ((ζ⁻¹).val : ℂ) := by
    rw [InvMemClass.coe_inv, Units.val_inv_eq_inv_val]
  rw [← hinv]
  exact eq_inv_of_mul_eq_one_left hmul

/-- For any compatible system `σ ∈ μ̂` and rational `q`, the character value `χ_σ(q)` has norm `1`,
so complex conjugation sends it to its inverse. -/
theorem compatibleRootCharacter_conj (σ : muHat) (q : ℚ) :
    starRingEnd ℂ ((compatibleRootCharacter σ (Multiplicative.ofAdd q) : ℂˣ) : ℂ) =
      (((compatibleRootCharacter σ (Multiplicative.ofAdd q))⁻¹ : ℂˣ) : ℂ) := by
  let d : ℕ+ := ⟨q.den, q.den_pos⟩
  have hpow : (compatibleRootCharacter σ (Multiplicative.ofAdd q)) ^ (d : ℕ) = 1 := by
    change (σ.val d ^ q.num) ^ (d : ℕ) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, σ.property.1 d, one_zpow]
  let ζ : rootsOfUnity (d : ℕ) ℂ :=
    ⟨compatibleRootCharacter σ (Multiplicative.ofAdd q), (mem_rootsOfUnity (d : ℕ) _).mpr hpow⟩
  exact rootsOfUnity_conj_eq_inv d.pos ζ

/-! #### Real/imaginary decomposition of complex Laurent and Puiseux series -/

/-- The imaginary-part projection `HahnSeries ℚ ℂ → HahnSeries ℚ ℝ`, applied coefficientwise. -/
def hahnImPart (x : HahnSeries ℚ ℂ) : HahnSeries ℚ ℝ :=
  x.map Complex.imAddGroupHom

@[simp]
theorem hahnImPart_coeff (x : HahnSeries ℚ ℂ) (q : ℚ) :
    (hahnImPart x).coeff q = (x.coeff q).im := rfl

theorem hahnImPart_mem_puiseuxSubfield {x : HahnSeries ℚ ℂ} (hx : x ∈ puiseuxSubfield ℂ) :
    hahnImPart x ∈ puiseuxSubfield ℝ := by
  obtain ⟨n, hn, hmem⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [laurentToRational_range_iff] at hmem ⊢
  exact (HahnSeries.support_map_subset x Complex.imAddGroupHom.toZeroHom).trans hmem

/-- Every complex Puiseux series decomposes as `a + i b` with `a, b ∈ ℝ⟨⟨t⟩⟩`. -/
theorem complexPuiseux_decomp (f : ComplexPuiseux) :
    ∃ a b : RealPuiseux,
      f = realPuiseuxToComplexPuiseux a + puiseuxConstant Complex.I * realPuiseuxToComplexPuiseux b := by
  let a : RealPuiseux :=
    ⟨RealGround.hahnRePart (f : HahnSeries ℚ ℂ),
      RealGround.hahnRePart_mem_puiseuxSubfield f.property⟩
  let b : RealPuiseux :=
    ⟨hahnImPart (f : HahnSeries ℚ ℂ), hahnImPart_mem_puiseuxSubfield f.property⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  ext q
  change (f : HahnSeries ℚ ℂ).coeff q =
    (((f : HahnSeries ℚ ℂ).coeff q).re : ℂ) +
      ((puiseuxConstant Complex.I : HahnSeries ℚ ℂ) *
        (realPuiseuxToComplexPuiseux b : HahnSeries ℚ ℂ)).coeff q
  rw [puiseuxConstant_coe, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  change (f : HahnSeries ℚ ℂ).coeff q =
    (((f : HahnSeries ℚ ℂ).coeff q).re : ℂ) +
      Complex.I * (((f : HahnSeries ℚ ℂ).coeff q).im : ℂ)
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im _).symm

/-- Every complex Laurent series inside `ℂ⟨⟨t⟩⟩` decomposes as `a + i b` with `a, b ∈ ℝ((t))`. -/
theorem complexLaurentInPuiseux_decomp {f : ComplexPuiseux} (hf : f ∈ complexLaurentInPuiseux) :
    ∃ a b : RealLaurent,
      f = realLaurentToComplexPuiseux a +
        puiseuxConstant Complex.I * realLaurentToComplexPuiseux b := by
  obtain ⟨g, rfl⟩ := hf
  let a : RealLaurent := g.map Complex.reAddGroupHom
  let b : RealLaurent := g.map Complex.imAddGroupHom
  refine ⟨a, b, ?_⟩
  have hg : g = realLaurentToComplexLaurent a + HahnSeries.C Complex.I * realLaurentToComplexLaurent b := by
    ext z
    rw [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    change g.coeff z = ((g.coeff z).re : ℂ) + Complex.I * ((g.coeff z).im : ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  conv_lhs => rw [hg]
  change complexLaurentToComplexPuiseux _ = _
  rw [map_add, map_mul]
  rfl

/-! #### `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩)` and its isomorphism with `Gal(ℂ / ℝ)` -/

/-- Every `ℝ⟨⟨t⟩⟩`-algebra automorphism of `ℂ⟨⟨t⟩⟩` is either the identity or complex conjugation
`puiseuxConjOverRealPuiseux`. -/
theorem galPuiseuxOverReal_eq_one_or_conj
    (g : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) :
    g = 1 ∨ g = puiseuxConjOverRealPuiseux := by
  have hsq : (g (puiseuxConstant Complex.I)) ^ 2 = (puiseuxConstant Complex.I) ^ 2 := by
    rw [← map_pow]
    have hi2 : (puiseuxConstant Complex.I) ^ 2 = (-1 : ComplexPuiseux) := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    rw [hi2, map_neg, map_one]
  have hI : g (puiseuxConstant Complex.I) = puiseuxConstant Complex.I ∨
      g (puiseuxConstant Complex.I) = -puiseuxConstant Complex.I :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hI with hpos | hneg
  · left
    apply AlgEquiv.ext
    intro f
    obtain ⟨a, b, rfl⟩ := complexPuiseux_decomp f
    have ha : g (realPuiseuxToComplexPuiseux a) = realPuiseuxToComplexPuiseux a :=
      g.commutes ⟨realPuiseuxToComplexPuiseux a, ⟨a, rfl⟩⟩
    have hb : g (realPuiseuxToComplexPuiseux b) = realPuiseuxToComplexPuiseux b :=
      g.commutes ⟨realPuiseuxToComplexPuiseux b, ⟨b, rfl⟩⟩
    rw [map_add, map_mul, ha, hb, hpos]
    rfl
  · right
    apply AlgEquiv.ext
    intro f
    obtain ⟨a, b, rfl⟩ := complexPuiseux_decomp f
    have ha : g (realPuiseuxToComplexPuiseux a) = realPuiseuxToComplexPuiseux a :=
      g.commutes ⟨realPuiseuxToComplexPuiseux a, ⟨a, rfl⟩⟩
    have hb : g (realPuiseuxToComplexPuiseux b) = realPuiseuxToComplexPuiseux b :=
      g.commutes ⟨realPuiseuxToComplexPuiseux b, ⟨b, rfl⟩⟩
    rw [map_add, map_mul, ha, hb, hneg]
    change _ = puiseuxConj (realPuiseuxToComplexPuiseux a +
      puiseuxConstant Complex.I * realPuiseuxToComplexPuiseux b)
    rw [map_add, map_mul, puiseuxConj_apply_realPuiseux, puiseuxConj_apply_realPuiseux,
      puiseuxConj_puiseuxConstant, Complex.conj_I, map_neg]

theorem puiseuxConjOverRealPuiseux_ne_one :
    puiseuxConjOverRealPuiseux ≠ (1 : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) := by
  intro h
  apply puiseuxConj_ne_refl
  apply RingEquiv.ext
  intro f
  exact congrArg (fun e : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux => e f) h

@[simp]
theorem puiseuxConjOverRealPuiseux_mul_self :
    puiseuxConjOverRealPuiseux * puiseuxConjOverRealPuiseux = 1 := by
  apply AlgEquiv.ext
  intro f
  exact puiseuxConj_conj f

@[simp]
theorem puiseuxConjOverRealPuiseux_inv :
    puiseuxConjOverRealPuiseux⁻¹ = puiseuxConjOverRealPuiseux :=
  inv_eq_of_mul_eq_one_left puiseuxConjOverRealPuiseux_mul_self

/-! #### Profinite topology on `μ̂` and square roots in `μ̂` -/

/-- Each finite group of roots of unity `μ_n(ℂ)` is discrete in the subspace topology from `ℂˣ`. -/
theorem rootsOfUnity_discreteTopology (n : ℕ+) :
    DiscreteTopology (rootsOfUnity (n : ℕ) ℂ) := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  exact Finite.instDiscreteTopology

/-- Each projection `muHatProj n : μ̂ → μ_n(ℂ)` is continuous for the subspace topology on `μ̂`. -/
theorem continuous_muHatProj (n : ℕ+) : Continuous (muHatProj n) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_apply n).comp continuous_subtype_val

/-- Neighborhood / closure characterization for the profinite topology on `μ̂`: `σ` lies in the
closure of `S ⊆ μ̂` iff for every level `N : ℕ+`, some element of `S` agrees with `σ` at level `N`. -/
theorem mem_closure_muHat_iff (S : Set muHat) (σ : muHat) :
    σ ∈ closure S ↔ ∀ N : ℕ+, ∃ τ ∈ S, muHatProj N τ = muHatProj N σ := by
  constructor
  · intro hσ N
    let _ : DiscreteTopology (rootsOfUnity (N : ℕ) ℂ) := rootsOfUnity_discreteTopology N
    let U : Set muHat := muHatProj N ⁻¹' {muHatProj N σ}
    have hUopen : IsOpen U := (isOpen_discrete _).preimage (continuous_muHatProj N)
    have hσU : σ ∈ U := rfl
    obtain ⟨τ, hτU, hτS⟩ := mem_closure_iff.mp hσ U hUopen hσU
    exact ⟨τ, hτS, hτU⟩
  · intro h
    rw [mem_closure_iff]
    intro U hUopen hσU
    rw [isOpen_induced_iff] at hUopen
    obtain ⟨V, hVopen, rfl⟩ := hUopen
    rw [isOpen_pi_iff] at hVopen
    obtain ⟨I, W, hW, hIW⟩ := hVopen σ.val hσU
    let N : ℕ+ := I.prod id
    obtain ⟨τ, hτS, hτN⟩ := h N
    refine ⟨τ, ?_, hτS⟩
    apply hIW
    intro n hnI
    have hdvd : (n : ℕ) ∣ (N : ℕ) := by
      have hdiv : n ∣ N := Finset.dvd_prod_of_mem id hnI
      rcases hdiv with ⟨k, hk⟩
      exact ⟨k, congrArg PNat.val hk⟩
    have hproj : muHatProj n τ = muHatProj n σ := by
      rw [← muHat_compatible τ hdvd, ← muHat_compatible σ hdvd, hτN]
    have hval : τ.val n = σ.val n := congrArg Subtype.val hproj
    rw [hval]
    exact (hW n hnI).2

/-- `μ̂` is torsion-free: the `k`-th power map `σ ↦ σ^k` is injective for every `k ≠ 0`. -/
theorem muHat_pow_injective {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun σ : muHat => σ ^ k) := by
  intro σ₁ σ₂ h
  let kp : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
  apply Subtype.ext
  funext n
  have h1 := σ₁.property.2 n kp
  have h2 := σ₂.property.2 n kp
  rw [← h1, ← h2]
  exact congrArg (fun x : muHat => x.val (n * kp)) h

/-- An element `η ∈ μ̂` whose projection to `μ_2` is `1` has a unique square root in `μ̂`. -/
theorem muHat_existsUnique_sq_of_proj_two_eq_one {η : muHat}
    (h2 : muHatProj ⟨2, by omega⟩ η = 1) :
    ∃! ρ : muHat, ρ ^ 2 = η := by
  let two : ℕ+ := ⟨2, by omega⟩
  let ρ : muHat :=
    ⟨fun n => η.val (two * n),
      fun n => by
        have hcomp := η.property.2 two n
        rw [hcomp]
        exact congrArg Subtype.val h2,
      fun n d => by
        change η.val (two * (n * d)) ^ (d : ℕ) = η.val (two * n)
        rw [← mul_assoc]
        exact η.property.2 (two * n) d⟩
  refine ⟨ρ, ?_, ?_⟩
  · apply Subtype.ext
    funext n
    change (η.val (two * n)) ^ 2 = η.val n
    rw [mul_comm two n]
    exact η.property.2 n two
  · intro ρ' hρ'
    exact muHat_pow_injective (by omega : (2 : ℕ) ≠ 0) (by
      change ρ' ^ 2 = ρ ^ 2
      rw [hρ']
      apply Subtype.ext
      funext n
      change η.val n = (η.val (two * n)) ^ 2
      rw [mul_comm two n]
      exact (η.property.2 n two).symm)

/-! #### Canonical ordering and square roots on `ℝ⟨⟨t⟩⟩` -/

/-- The canonical embedding `ℝ⟨⟨t⟩⟩ ↪ Lex (HahnSeries ℚ ℝ)` sending a real Puiseux series to its
lexicographically ordered Hahn series. -/
def realPuiseuxToLex : RealPuiseux →+* Lex (HahnSeries ℚ ℝ) where
  toFun f := toLex (f : HahnSeries ℚ ℝ)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem realPuiseuxToLex_injective : Function.Injective realPuiseuxToLex :=
  fun _ _ h => Subtype.ext (toLex.injective h)

/-- Every real Puiseux series `1 + ε` with `orderTop ε > 0` at finite denominator `n` is a square
in `HahnSeries ℤ ℝ` (via henselianity of `PowerSeries ℝ`). -/
theorem laurent_unit_isSquare_of_orderTop_pos {u : HahnSeries ℤ ℝ}
    (hu : (0 : WithTop ℤ) < (u - 1).orderTop) :
    ∃ w : HahnSeries ℤ ℝ, w ^ 2 = u := by
  have hneg : ∀ z : ℤ, z < 0 → u.coeff z = 0 := by
    intro z hz
    have hlt : (z : WithTop ℤ) < (u - 1).orderTop := lt_trans (WithTop.coe_lt_coe.mpr hz) hu
    have h0 := coeff_eq_zero_of_lt_orderTop hlt
    rw [coeff_sub, HahnSeries.coeff_one, ite_eq_right hz.ne, sub_zero] at h0
    exact h0
  have h0 : u.coeff 0 = 1 := by
    have hlt : ((0 : ℤ) : WithTop ℤ) < (u - 1).orderTop := hu
    have hz := coeff_eq_zero_of_lt_orderTop hlt
    rw [coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl, sub_eq_zero] at hz
    exact hz
  let U : PowerSeries ℝ := PowerSeries.mk fun k : ℕ => u.coeff k
  have hU : HahnSeries.ofPowerSeries ℤ ℝ U = u := by
    ext z
    cases z with
    | ofNat k =>
      change (HahnSeries.ofPowerSeries ℤ ℝ U).coeff (k : ℤ) = u.coeff (k : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    | negSucc k =>
      rw [hneg (Int.negSucc k) (Int.negSucc_lt_zero k)]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨m, hm⟩
      exact (Int.negSucc_lt_zero k).not_ge (hm ▸ Int.natCast_nonneg m)
  let _ : HenselianLocalRing (PowerSeries ℝ) := powerSeries_henselianLocalRing ℝ
  let P : Polynomial (PowerSeries ℝ) := Polynomial.X ^ 2 - Polynomial.C U
  have hPmonic : P.Monic := Polynomial.monic_X_pow_sub_C U (by omega)
  have hU0 : PowerSeries.constantCoeff U = 1 := h0
  have hP1 : P.eval (1 : PowerSeries ℝ) ∈ IsLocalRing.maximalIdeal (PowerSeries ℝ) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      one_pow, map_sub, map_one, hU0, sub_self]
    exact not_isUnit_zero
  have hP'1 : IsUnit (P.derivative.eval (1 : PowerSeries ℝ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hd : P.derivative = Polynomial.C (2 : PowerSeries ℝ) * Polynomial.X := by
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero, Nat.cast_ofNat, map_ofNat]
      norm_num
    rw [hd]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_one]
    have h2 : PowerSeries.constantCoeff (Polynomial.eval 1 (Polynomial.C (2 : PowerSeries ℝ))) =
        (2 : ℝ) := by
      rw [Polynomial.eval_C]
      exact map_ofNat _ 2
    rw [h2]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  obtain ⟨W, hWroot, _⟩ := HenselianLocalRing.is_henselian P hPmonic (1 : PowerSeries ℝ) hP1 hP'1
  have hWsq : W ^ 2 = U := by
    rw [Polynomial.IsRoot.def] at hWroot
    have hev : W ^ 2 - U = 0 := by
      simpa only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] using hWroot
    exact sub_eq_zero.mp hev
  refine ⟨HahnSeries.ofPowerSeries ℤ ℝ W, ?_⟩
  rw [← map_pow, hWsq, hU]

/-! #### Auxiliary helpers for finite real levels `ℝ((t^{1/n}))` -/

/-- Sign character `k ↦ (-1)^k` on `ℤ`, used to define the involution `t^{1/n} ↦ -t^{1/n}`. -/
def signChar : Multiplicative ℤ →* ℝˣ where
  toFun k := (-1 : ℝˣ) ^ k.toAdd
  map_one' := zpow_zero _
  map_mul' a b := zpow_add (-1 : ℝˣ) a.toAdd b.toAdd

@[simp]
theorem signChar_apply (k : ℤ) : ((signChar (Multiplicative.ofAdd k) : ℝˣ) : ℝ) = (-1 : ℝ) ^ k := by
  change (((-1 : ℝˣ) ^ k : ℝˣ) : ℝ) = (-1 : ℝ) ^ k
  rw [Units.val_zpow_eq_zpow_val]
  rfl

/-- The sign-flip automorphism `∑ a_k τ^k ↦ ∑ (-1)^k a_k τ^k` of `HahnSeries ℤ ℝ`. -/
def hahnSignFlip : HahnSeries ℤ ℝ ≃+* HahnSeries ℤ ℝ :=
  hahnCharacterEquiv signChar

@[simp]
theorem hahnSignFlip_coeff (g : HahnSeries ℤ ℝ) (k : ℤ) :
    (hahnSignFlip g).coeff k = (-1 : ℝ) ^ k * g.coeff k := by
  change ((signChar (Multiplicative.ofAdd k) : ℝˣ) : ℝ) * g.coeff k = _
  rw [signChar_apply]

@[simp]
theorem hahnSignFlip_single_one :
    hahnSignFlip (single (1 : ℤ) (1 : ℝ)) = -(single (1 : ℤ) (1 : ℝ)) := by
  ext k
  rw [hahnSignFlip_coeff, coeff_neg]
  by_cases hk : k = 1
  · subst hk
    simp [coeff_single_same]
  · simp [coeff_single_of_ne hk]

theorem hahnSignFlip_involutive : Function.Involutive hahnSignFlip := by
  intro g
  ext k
  rw [hahnSignFlip_coeff, hahnSignFlip_coeff, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  have h2 : (-1 : ℝ) ^ (k + k) = 1 := by
    rw [show k + k = 2 * k by ring, zpow_mul]
    norm_num
  rw [h2, one_mul]

theorem hahnSignFlip_fixes_scale {n : ℕ} (hn : 0 < n) (heven : Even n) (f : HahnSeries ℤ ℝ) :
    hahnSignFlip (laurentScale hn f) = laurentScale hn f := by
  ext k
  rw [hahnSignFlip_coeff]
  by_cases hdvd : (n : ℤ) ∣ k
  · rcases heven with ⟨m, rfl⟩
    rcases hdvd with ⟨q, rfl⟩
    have h1 : (-1 : ℝ) ^ (((m + m : ℕ) : ℤ) * q) = 1 := by
      have hexp : (((m + m : ℕ) : ℤ) * q) = 2 * ((m : ℤ) * q) := by push_cast; ring
      rw [hexp, zpow_mul]
      norm_num
    rw [h1, one_mul]
  · rw [laurentScale_coeff_of_not_dvd hn f hdvd, mul_zero]

theorem hahnSignFlip_fixed_iff (g : HahnSeries ℤ ℝ) :
    hahnSignFlip g = g ↔ ∀ k : ℤ, g.coeff k ≠ 0 → Even k := by
  constructor
  · intro hfix k hk
    have hc := congrArg (fun s : HahnSeries ℤ ℝ => s.coeff k) hfix
    rw [hahnSignFlip_coeff] at hc
    have h1 : (-1 : ℝ) ^ k = 1 := mul_right_cancel₀ hk (hc.trans (one_mul _).symm)
    rcases Int.even_or_odd k with he | ⟨m, rfl⟩
    · exact he
    · exfalso
      have hneg : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
        norm_num
      linarith
  · intro h
    ext k
    rw [hahnSignFlip_coeff]
    by_cases hk : g.coeff k = 0
    · rw [hk, mul_zero]
    · rcases h k hk with ⟨m, rfl⟩
      have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
        rw [show m + m = 2 * m by ring, zpow_mul]
        norm_num
      rw [h1, one_mul]

end Dihedral

/-! ### Part 1: Notation 3.2 (`δ_n`, `δ̂`, `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩) ⋉ μ̂`, `Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))`) -/

section Notation32

/-- Homomorphism `(ℂ ≃ₐ[ℝ] ℂ) →* MulAut A` for a commutative group `A`: the identity acts
trivially and complex conjugation `Complex.conjAe` acts by `a ↦ a⁻¹` (Notation 3.2). -/
def galComplexInvAction (A : Type*) [CommGroup A] : (ℂ ≃ₐ[ℝ] ℂ) →* MulAut A where
  toFun g := if g = 1 then 1 else Dihedral.commGroupInvAut A
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rcases Dihedral.galComplex_eq_one_or_conj g₁ with rfl | rfl <;>
      rcases Dihedral.galComplex_eq_one_or_conj g₂ with rfl | rfl <;>
      simp [Dihedral.complexConjAe_ne_one]

@[simp]
theorem galComplexInvAction_one {A : Type*} [CommGroup A] :
    galComplexInvAction A 1 = 1 := by
  simp [galComplexInvAction]

@[simp]
theorem galComplexInvAction_conjAe {A : Type*} [CommGroup A] :
    galComplexInvAction A Complex.conjAe = Dihedral.commGroupInvAut A := by
  simp [galComplexInvAction, Dihedral.complexConjAe_ne_one]

/-- The natural Galois action of `g ∈ Gal(ℂ / ℝ)` on `ζ ∈ μ_n(ℂ)` coincides with
`galComplexInvAction` (complex conjugation acts by inversion on roots of unity). -/
theorem galComplexInvAction_rootsOfUnity_eq_apply (n : ℕ+) (g : ℂ ≃ₐ[ℝ] ℂ)
    (ζ : rootsOfUnity (n : ℕ) ℂ) :
    ((galComplexInvAction (rootsOfUnity (n : ℕ) ℂ) g ζ).val : ℂ) = g (ζ.val : ℂ) := by
  rcases Dihedral.galComplex_eq_one_or_conj g with rfl | rfl
  · simp
  · simp only [galComplexInvAction_conjAe, Dihedral.commGroupInvAut_apply]
    exact (Dihedral.rootsOfUnity_conj_eq_inv n.pos ζ).symm

/-- Canonical group isomorphism `Gal(ℂ / ℝ) ≃* Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩)` induced by acting
coefficientwise on complex Puiseux series. -/
def galComplexEquivGalPuiseuxOverReal :
    (ℂ ≃ₐ[ℝ] ℂ) ≃* (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) := by
  let toFun : (ℂ ≃ₐ[ℝ] ℂ) → (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) := fun g =>
    { __ := RealGround.puiseuxMapRingEquiv g.toRingEquiv
      commutes' := fun ⟨_, r, hr⟩ => by
        subst hr
        apply Subtype.ext
        ext q
        change g (((r : HahnSeries ℚ ℝ).coeff q : ℝ) : ℂ) = (((r : HahnSeries ℚ ℝ).coeff q : ℝ) : ℂ)
        exact g.commutes _ }
  let hom : (ℂ ≃ₐ[ℝ] ℂ) →* (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) :=
    { toFun := toFun
      map_one' := by
        apply AlgEquiv.ext
        intro f
        apply Subtype.ext
        ext q
        rfl
      map_mul' := fun g₁ g₂ => by
        apply AlgEquiv.ext
        intro f
        apply Subtype.ext
        ext q
        rfl }
  refine MulEquiv.ofBijective hom ⟨?_, ?_⟩
  · intro g₁ g₂ h
    apply AlgEquiv.ext
    intro z
    have hz := congrArg (fun e : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux =>
      ((e (puiseuxConstant z) : ComplexPuiseux) : HahnSeries ℚ ℂ).coeff 0) h
    simp only [hom, toFun, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.coe_mk,
      RealGround.puiseuxMapRingEquiv, Equiv.coe_fn_mk,
      RealGround.puiseuxMapRingHom_coeff, puiseuxConstant_coe, HahnSeries.C_apply,
      coeff_single_same] at hz
    exact hz
  · intro g
    rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj g with rfl | rfl
    · exact ⟨1, map_one hom⟩
    · refine ⟨Complex.conjAe, ?_⟩
      apply AlgEquiv.ext
      intro f
      apply Subtype.ext
      ext q
      rfl

@[simp]
theorem galComplexEquivGalPuiseuxOverReal_conjAe :
    galComplexEquivGalPuiseuxOverReal Complex.conjAe = puiseuxConjOverRealPuiseux := by
  apply AlgEquiv.ext
  intro f
  apply Subtype.ext
  ext q
  rfl

@[simp]
theorem galComplexEquivGalPuiseuxOverReal_symm_conj :
    galComplexEquivGalPuiseuxOverReal.symm puiseuxConjOverRealPuiseux = Complex.conjAe := by
  rw [← galComplexEquivGalPuiseuxOverReal_conjAe, MulEquiv.symm_apply_apply]

/-- The inversion action of `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩)` on `μ̂`, defined by composing
`galComplexInvAction muHat` with `galComplexEquivGalPuiseuxOverReal.symm` so that the identity
fixes `μ̂` and complex conjugation inverts every element (Notation 3.2). -/
def galPuiseuxOverRealInvAction :
    (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) →* MulAut muHat :=
  (galComplexInvAction muHat).comp galComplexEquivGalPuiseuxOverReal.symm.toMonoidHom

@[simp]
theorem galPuiseuxOverRealInvAction_one :
    galPuiseuxOverRealInvAction 1 = 1 :=
  map_one _

@[simp]
theorem galPuiseuxOverRealInvAction_conj (σ : muHat) :
    galPuiseuxOverRealInvAction puiseuxConjOverRealPuiseux σ = σ⁻¹ := by
  simp [galPuiseuxOverRealInvAction]

/-- **Notation 3.2** (the finite dihedral group `δ_n`).

Note on notation: Mathlib writes `SemidirectProduct N G φ` as `N ⋊[φ] G` with the normal subgroup
`N = μ_n` on the left and the acting group `G = Gal(ℂ / ℝ)` on the right, whereas the paper writes
`Gal(ℂ / ℝ) ⋉ μ_n` (`\ltimes`). Both have the same normal subgroup `μ_n` and the same action of
`Gal(ℂ / ℝ)` by inversion. -/
def deltaN (n : ℕ+) : Type :=
  rootsOfUnity (n : ℕ) ℂ ⋊[galComplexInvAction (rootsOfUnity (n : ℕ) ℂ)] (ℂ ≃ₐ[ℝ] ℂ)

instance (n : ℕ+) : Group (deltaN n) :=
  inferInstanceAs (Group (_ ⋊[_] _))

instance (n : ℕ+) : Finite (deltaN n) := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  exact Finite.of_equiv (rootsOfUnity (n : ℕ) ℂ × (ℂ ≃ₐ[ℝ] ℂ)) SemidirectProduct.equivProd.symm

instance (n : ℕ+) : Fintype (deltaN n) :=
  Fintype.ofFinite (deltaN n)

instance (n : ℕ+) : TopologicalSpace (deltaN n) := ⊥

instance (n : ℕ+) : DiscreteTopology (deltaN n) := ⟨rfl⟩

instance (n : ℕ+) : IsTopologicalGroup (deltaN n) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

instance (n : ℕ+) : T2Space (deltaN n) := inferInstance

instance (n : ℕ+) : CompactSpace (deltaN n) := Finite.compactSpace

/-- Canonical identification of `deltaN n` with the semidirect product `μ_n ⋊ Gal(ℂ / ℝ)`. -/
def deltaNEquivSemidirect (n : ℕ+) :
    deltaN n ≃*
      (rootsOfUnity (n : ℕ) ℂ ⋊[galComplexInvAction (rootsOfUnity (n : ℕ) ℂ)]
        (ℂ ≃ₐ[ℝ] ℂ)) :=
  MulEquiv.refl _

/-- Canonical inclusion `μ_n ↪ δ_n`. -/
def deltaNInl (n : ℕ+) : rootsOfUnity (n : ℕ) ℂ →* deltaN n :=
  SemidirectProduct.inl

/-- Canonical inclusion `Gal(ℂ / ℝ) ↪ δ_n`. -/
def deltaNInr (n : ℕ+) : (ℂ ≃ₐ[ℝ] ℂ) →* deltaN n :=
  SemidirectProduct.inr

/-- The conjugation reflection `c ∈ δ_n`. -/
def deltaNConj (n : ℕ+) : deltaN n :=
  deltaNInr n Complex.conjAe

@[simp]
theorem deltaNConj_mul_self (n : ℕ+) : deltaNConj n * deltaNConj n = 1 := by
  rw [deltaNConj, ← map_mul, Dihedral.complexConjAe_mul_self, map_one]

@[simp]
theorem deltaNConj_inv (n : ℕ+) : (deltaNConj n)⁻¹ = deltaNConj n :=
  inv_eq_of_mul_eq_one_left (deltaNConj_mul_self n)

/-- Conjugation relation in `δ_n`: `c ζ c = ζ⁻¹` for every `ζ ∈ μ_n`. -/
theorem deltaN_conj_mul_inl_mul_conj (n : ℕ+) (ζ : rootsOfUnity (n : ℕ) ℂ) :
    deltaNConj n * deltaNInl n ζ * deltaNConj n = (deltaNInl n ζ)⁻¹ := by
  have h := SemidirectProduct.inl_aut (φ := galComplexInvAction (rootsOfUnity (n : ℕ) ℂ))
    Complex.conjAe ζ
  rw [galComplexInvAction_conjAe, Dihedral.commGroupInvAut_apply, map_inv,
    Dihedral.complexConjAe_inv] at h
  exact h.symm

/-- Order of the finite dihedral group `δ_n`: `|δ_n| = 2 n`. -/
theorem deltaN_card (n : ℕ+) : Nat.card (deltaN n) = 2 * (n : ℕ) := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  change Nat.card (rootsOfUnity (n : ℕ) ℂ ⋊[galComplexInvAction (rootsOfUnity (n : ℕ) ℂ)]
      (ℂ ≃ₐ[ℝ] ℂ)) = 2 * (n : ℕ)
  rw [SemidirectProduct.card, Complex.card_rootsOfUnity, Dihedral.galComplex_card, mul_comm]

/-- `δ_n` is isomorphic to Mathlib's dihedral group `DihedralGroup n`. -/
def deltaNEquivDihedralGroup (n : ℕ+) : deltaN n ≃* DihedralGroup (n : ℕ) := by
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let prim : IsPrimitiveRoot ((windingRootSystem.val n : ℂˣ) : ℂ) (n : ℕ) :=
    windingRootSystem_primitive n
  let rotEquiv : ZMod (n : ℕ) ≃ rootsOfUnity (n : ℕ) ℂ :=
    { toFun := fun k => (muHatProj n windingRootSystem) ^ k.val
      invFun := fun ζ =>
        let j : ℕ := Classical.choose (prim.eq_pow_of_pow_eq_one
          ((mem_rootsOfUnity' (n : ℕ) ζ.val).mp ζ.property))
        (j : ZMod (n : ℕ))
      left_inv := fun k => by
        let ζ := (muHatProj n windingRootSystem) ^ k.val
        let j : ℕ := Classical.choose (prim.eq_pow_of_pow_eq_one
          ((mem_rootsOfUnity' (n : ℕ) ζ.val).mp ζ.property))
        have hj := Classical.choose_spec (prim.eq_pow_of_pow_eq_one
          ((mem_rootsOfUnity' (n : ℕ) ζ.val).mp ζ.property))
        have hpow : ((windingRootSystem.val n : ℂˣ) : ℂ) ^ j =
            ((windingRootSystem.val n : ℂˣ) : ℂ) ^ k.val := by
          simpa [ζ, muHatProj] using hj.2
        have hjeq : j = k.val := prim.pow_inj hj.1 (ZMod.val_lt k) hpow
        change (j : ZMod (n : ℕ)) = k
        rw [hjeq, ZMod.natCast_zmod_val]
      right_inv := fun ζ => by
        let j : ℕ := Classical.choose (prim.eq_pow_of_pow_eq_one
          ((mem_rootsOfUnity' (n : ℕ) ζ.val).mp ζ.property))
        have hj := Classical.choose_spec (prim.eq_pow_of_pow_eq_one
          ((mem_rootsOfUnity' (n : ℕ) ζ.val).mp ζ.property))
        have hjval : (j : ZMod (n : ℕ)).val = j := ZMod.val_natCast_of_lt hj.1
        apply rootsOfUnity.coe_injective
        change ((windingRootSystem.val n : ℂˣ) : ℂ) ^ (j : ZMod (n : ℕ)).val = (ζ.val : ℂ)
        rw [hjval]
        exact hj.2 }
  let fn : rootsOfUnity (n : ℕ) ℂ →* DihedralGroup (n : ℕ) :=
    { toFun := fun ζ => DihedralGroup.r (rotEquiv.symm ζ)
      map_one' := by
        have h0 : rotEquiv 0 = 1 := by simp [rotEquiv]
        rw [← h0, Equiv.symm_apply_apply]
        rfl
      map_mul' := fun ζ₁ ζ₂ => by
        obtain ⟨k₁, rfl⟩ := rotEquiv.surjective ζ₁
        obtain ⟨k₂, rfl⟩ := rotEquiv.surjective ζ₂
        have hmul : rotEquiv k₁ * rotEquiv k₂ = rotEquiv (k₁ + k₂) := by
          apply rootsOfUnity.coe_injective
          change ((windingRootSystem.val n : ℂˣ) : ℂ) ^ k₁.val *
              ((windingRootSystem.val n : ℂˣ) : ℂ) ^ k₂.val =
            ((windingRootSystem.val n : ℂˣ) : ℂ) ^ (k₁ + k₂).val
          rw [← _root_.pow_add, ZMod.val_add]
          have hdivmod : k₁.val + k₂.val =
              (n : ℕ) * ((k₁.val + k₂.val) / (n : ℕ)) + (k₁.val + k₂.val) % (n : ℕ) :=
            (Nat.div_add_mod _ _).symm
          conv_lhs => rw [hdivmod, _root_.pow_add, pow_mul, prim.pow_eq_one, one_pow, one_mul]
        rw [hmul, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          DihedralGroup.r_mul_r] }
  let fg : (ℂ ≃ₐ[ℝ] ℂ) →* DihedralGroup (n : ℕ) :=
    { toFun := fun g => if g = 1 then DihedralGroup.r 0 else DihedralGroup.sr 0
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        rcases Dihedral.galComplex_eq_one_or_conj g₁ with rfl | rfl <;>
          rcases Dihedral.galComplex_eq_one_or_conj g₂ with rfl | rfl <;>
          simp [Dihedral.complexConjAe_ne_one] }
  let hom : deltaN n →* DihedralGroup (n : ℕ) :=
    SemidirectProduct.lift fn fg (fun g => by
      apply MonoidHom.ext
      intro ζ
      rcases Dihedral.galComplex_eq_one_or_conj g with rfl | rfl
      · simp [fg]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          galComplexInvAction_conjAe, Dihedral.commGroupInvAut_apply,
          MulAut.conj_apply, map_inv, fg, MonoidHom.coe_mk, OneHom.coe_mk,
          Dihedral.complexConjAe_ne_one, ↓reduceIte]
        change (DihedralGroup.r (rotEquiv.symm ζ))⁻¹ =
          DihedralGroup.sr 0 * DihedralGroup.r (rotEquiv.symm ζ) * (DihedralGroup.sr 0)⁻¹
        simp)
  refine MulEquiv.ofBijective hom ⟨?_, ?_⟩
  · intro x y hxy
    have h_eq : ∀ u : deltaN n,
        hom u = if u.right = 1 then DihedralGroup.r (rotEquiv.symm u.left)
          else DihedralGroup.sr (-rotEquiv.symm u.left) := fun u => by
      change fn u.left * fg u.right = _
      rcases Dihedral.galComplex_eq_one_or_conj u.right with hr | hr
      · simp [hr, fn, fg]
      · simp [hr, fn, fg, Dihedral.complexConjAe_ne_one]
    rw [h_eq x, h_eq y] at hxy
    rcases Dihedral.galComplex_eq_one_or_conj x.right with hx | hx <;>
      rcases Dihedral.galComplex_eq_one_or_conj y.right with hy | hy <;>
      simp only [hx, hy, ↓reduceIte, Dihedral.complexConjAe_ne_one] at hxy
    · injection hxy with hleft
      exact SemidirectProduct.ext (rotEquiv.symm.injective hleft) (hx.trans hy.symm)
    · cases hxy
    · cases hxy
    · injection hxy with hneg
      exact SemidirectProduct.ext (rotEquiv.symm.injective (neg_inj.mp hneg)) (hx.trans hy.symm)
  · intro d
    cases d with
    | r k =>
      refine ⟨⟨rotEquiv k, 1⟩, ?_⟩
      change fn (rotEquiv k) * fg 1 = DihedralGroup.r k
      simp [fn, fg]
    | sr k =>
      refine ⟨⟨rotEquiv (-k), Complex.conjAe⟩, ?_⟩
      change fn (rotEquiv (-k)) * fg Complex.conjAe = DihedralGroup.sr k
      simp [fn, fg, Dihedral.complexConjAe_ne_one]

/-- Transition homomorphism `δ_M →* δ_N` for `N ∣ M`, acting as `muHatTransition` (`ζ ↦ ζ^{M/N}`)
on `μ_M` and as the identity on `Gal(ℂ / ℝ)`.

Formalizes the transition maps of the inverse system `δ̂ = lim_n δ_n` in Notation 3.2, compatible
with those of `μ̂ = lim_n μ_n`. -/
def deltaNTransition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) : deltaN M →* deltaN N :=
  SemidirectProduct.map (muHatTransition h) (MonoidHom.id (ℂ ≃ₐ[ℝ] ℂ)) (fun g => by
    apply MonoidHom.ext
    intro ζ
    rcases Dihedral.galComplex_eq_one_or_conj g with rfl | rfl
    · simp
    · simp)

@[simp]
theorem deltaNTransition_inl {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) (ζ : rootsOfUnity (M : ℕ) ℂ) :
    deltaNTransition h (deltaNInl M ζ) = deltaNInl N (muHatTransition h ζ) :=
  SemidirectProduct.map_inl _ _ _ ζ

@[simp]
theorem deltaNTransition_inr {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) (g : ℂ ≃ₐ[ℝ] ℂ) :
    deltaNTransition h (deltaNInr M g) = deltaNInr N g :=
  SemidirectProduct.map_inr _ _ _ g

@[simp]
theorem deltaNTransition_conj {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    deltaNTransition h (deltaNConj M) = deltaNConj N :=
  deltaNTransition_inr h Complex.conjAe

theorem deltaNTransition_refl (N : ℕ+) :
    deltaNTransition (dvd_refl (N : ℕ)) = MonoidHom.id (deltaN N) := by
  apply SemidirectProduct.hom_ext
  · apply MonoidHom.ext
    intro ζ
    change deltaNInl N (muHatTransition (dvd_refl (N : ℕ)) ζ) = deltaNInl N ζ
    congr 1
    apply Subtype.ext
    change ζ.val ^ ((N : ℕ) / (N : ℕ)) = ζ.val
    rw [Nat.div_self N.pos, pow_one]
  · apply MonoidHom.ext
    intro g
    exact deltaNTransition_inr _ g

theorem deltaNTransition_comp {L N M : ℕ+} (hLN : (L : ℕ) ∣ (N : ℕ)) (hNM : (N : ℕ) ∣ (M : ℕ)) :
    (deltaNTransition hLN).comp (deltaNTransition hNM) = deltaNTransition (hLN.trans hNM) := by
  apply SemidirectProduct.hom_ext
  · apply MonoidHom.ext
    intro ζ
    change deltaNInl L (muHatTransition hLN (muHatTransition hNM ζ)) =
      deltaNInl L (muHatTransition (hLN.trans hNM) ζ)
    congr 1
    apply Subtype.ext
    change (ζ.val ^ ((M : ℕ) / (N : ℕ))) ^ ((N : ℕ) / (L : ℕ)) = ζ.val ^ ((M : ℕ) / (L : ℕ))
    rw [← pow_mul]
    congr 1
    have hmul : ((M : ℕ) / (N : ℕ)) * ((N : ℕ) / (L : ℕ)) * (L : ℕ) = (M : ℕ) := by
      rw [mul_assoc, Nat.div_mul_cancel hLN, Nat.div_mul_cancel hNM]
    exact Nat.eq_of_mul_eq_mul_right L.pos (hmul.trans (Nat.div_mul_cancel (hLN.trans hNM)).symm)
  · apply MonoidHom.ext
    intro g
    change deltaNTransition hLN (deltaNTransition hNM (deltaNInr M g)) =
      deltaNTransition (hLN.trans hNM) (deltaNInr M g)
    rw [deltaNTransition_inr, deltaNTransition_inr, deltaNTransition_inr]

/-- The inverse limit subgroup defining `δ̂ = lim_n δ_n` inside `∀ n : ℕ+, δ_n`. -/
def deltaHatSubgroup : Subgroup (∀ n : ℕ+, deltaN n) where
  carrier := {x | ∀ (N M : ℕ+) (h : (N : ℕ) ∣ (M : ℕ)), deltaNTransition h (x M) = x N}
  one_mem' _ _ h := map_one (deltaNTransition h)
  mul_mem' {x y} hx hy N M h := by
    change deltaNTransition h (x M * y M) = x N * y N
    rw [map_mul, hx N M h, hy N M h]
  inv_mem' {x} hx N M h := by
    change deltaNTransition h (x M)⁻¹ = (x N)⁻¹
    rw [map_inv, hx N M h]

/-- **Notation 3.2** (profinite dihedral group `δ̂ = lim_n δ_n`).

Realized concretely as the inverse-limit subgroup of `∀ n : ℕ+, δ_n` of families compatible with
the transition homomorphisms `deltaNTransition`. -/
abbrev deltaHat : Type := ↥deltaHatSubgroup

instance : IsTopologicalGroup deltaHat := inferInstance

instance : T2Space deltaHat := inferInstance

theorem deltaHatSubgroup_isClosed : IsClosed (deltaHatSubgroup : Set (∀ n : ℕ+, deltaN n)) := by
  have heq : (deltaHatSubgroup : Set (∀ n : ℕ+, deltaN n)) =
      ⋂ p : {p : ℕ+ × ℕ+ // (p.1 : ℕ) ∣ (p.2 : ℕ)},
        {x : ∀ n : ℕ+, deltaN n | deltaNTransition p.property (x p.val.2) = x p.val.1} := by
    ext x
    simp [deltaHatSubgroup]
  rw [heq]
  refine isClosed_iInter fun p => isClosed_eq ?_ (continuous_apply p.val.1)
  exact continuous_of_discreteTopology.comp (continuous_apply p.val.2)

instance : CompactSpace deltaHat :=
  isCompact_iff_compactSpace.mp deltaHatSubgroup_isClosed.isCompact

/-- Projection homomorphism `δ̂ →* δ_n`. -/
def deltaHatProj (n : ℕ+) : deltaHat →* deltaN n where
  toFun x := x.val n
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_deltaHatProj (n : ℕ+) : Continuous (deltaHatProj n) :=
  (continuous_apply n).comp continuous_subtype_val

/-- Compatibility of `δ̂` with the transition homomorphisms `deltaNTransition`. -/
theorem deltaHat_compatible (x : deltaHat) {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    deltaNTransition h (deltaHatProj M x) = deltaHatProj N x :=
  x.property N M h

/-- Universal property of `δ̂ = lim_n δ_n`: any compatible family of homomorphisms `f_n : G →* δ_n`
factors uniquely through `deltaHat`. -/
theorem deltaHat_universal {G : Type*} [Group G]
    (f : ∀ n : ℕ+, G →* deltaN n)
    (hf : ∀ (N M : ℕ+) (h : (N : ℕ) ∣ (M : ℕ)) (g : G),
      deltaNTransition h (f M g) = f N g) :
    ∃! F : G →* deltaHat, ∀ (n : ℕ+) (g : G), deltaHatProj n (F g) = f n g := by
  let F : G →* deltaHat :=
    { toFun := fun g => ⟨fun n => f n g, fun N M h => hf N M h g⟩
      map_one' := by apply Subtype.ext; funext n; exact map_one (f n)
      map_mul' := fun g₁ g₂ => by apply Subtype.ext; funext n; exact map_mul (f n) g₁ g₂ }
  refine ⟨F, fun _ _ => rfl, ?_⟩
  intro F' hF'
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  funext n
  exact hF' n g

/-- Canonical inclusion `μ̂ ↪ δ̂`, compatible with `muHatProj` and `deltaHatProj`. -/
def deltaHatInl : muHat →* deltaHat where
  toFun σ := ⟨fun n => deltaNInl n (muHatProj n σ), fun N M h => by
    rw [deltaNTransition_inl, muHat_compatible σ h]⟩
  map_one' := by apply Subtype.ext; funext n; simp
  map_mul' σ₁ σ₂ := by apply Subtype.ext; funext n; simp

@[simp]
theorem deltaHatProj_inl (n : ℕ+) (σ : muHat) :
    deltaHatProj n (deltaHatInl σ) = deltaNInl n (muHatProj n σ) := rfl

theorem deltaHatInl_injective : Function.Injective deltaHatInl := by
  intro σ₁ σ₂ h
  apply Subtype.ext
  funext n
  have hn := congrArg (fun x : deltaHat => (deltaHatProj n x).left.val) h
  exact hn

/-- Canonical inclusion `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩) ↪ δ̂`. -/
def deltaHatInr : (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) →* deltaHat where
  toFun g := ⟨fun n => deltaNInr n (galComplexEquivGalPuiseuxOverReal.symm g),
    fun _ _ h => deltaNTransition_inr h _⟩
  map_one' := by apply Subtype.ext; funext n; simp
  map_mul' g₁ g₂ := by apply Subtype.ext; funext n; simp

@[simp]
theorem deltaHatProj_inr (n : ℕ+) (g : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) :
    deltaHatProj n (deltaHatInr g) =
      deltaNInr n (galComplexEquivGalPuiseuxOverReal.symm g) := rfl

theorem deltaHatInr_injective : Function.Injective deltaHatInr := by
  intro g₁ g₂ h
  have h1 := congrArg (fun x : deltaHat => (deltaHatProj 1 x).right) h
  exact galComplexEquivGalPuiseuxOverReal.symm.injective h1

/-- The distinguished conjugation element `c ∈ δ̂`, image of `puiseuxConjOverRealPuiseux` under
`deltaHatInr`.

Formalizes `c` in Notation 3.2 and Lemma 3.3. -/
def deltaHatConj : deltaHat :=
  deltaHatInr puiseuxConjOverRealPuiseux

@[simp]
theorem deltaHatProj_conj (n : ℕ+) : deltaHatProj n deltaHatConj = deltaNConj n := by
  change deltaNInr n (galComplexEquivGalPuiseuxOverReal.symm puiseuxConjOverRealPuiseux) = _
  rw [galComplexEquivGalPuiseuxOverReal_symm_conj]
  rfl

@[simp]
theorem deltaHatConj_mul_self : deltaHatConj * deltaHatConj = 1 := by
  apply Subtype.ext
  funext n
  change deltaHatProj n deltaHatConj * deltaHatProj n deltaHatConj = 1
  rw [deltaHatProj_conj, deltaNConj_mul_self]

@[simp]
theorem deltaHatConj_inv : deltaHatConj⁻¹ = deltaHatConj :=
  inv_eq_of_mul_eq_one_left deltaHatConj_mul_self

theorem deltaHatConj_ne_one : deltaHatConj ≠ 1 := by
  intro h
  have h1 := congrArg (fun x : deltaHat => (deltaHatProj 1 x).right) h
  rw [deltaHatProj_conj] at h1
  exact Dihedral.complexConjAe_ne_one h1

theorem deltaHatConj_orderOf : orderOf deltaHatConj = 2 := by
  rw [orderOf_eq_prime_iff (p := 2)]
  refine ⟨?_, deltaHatConj_ne_one⟩
  rw [sq]
  exact deltaHatConj_mul_self

/-- **Notation 3.2** (canonical semidirect product decomposition `δ̂ ≅ Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩) ⋉ μ̂`).

Note on notation: Mathlib writes `SemidirectProduct N G φ` as `N ⋊[φ] G` with the normal subgroup
`N = μ̂` on the left and the acting group `G = Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩)` on the right, whereas the paper
writes `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩) ⋉ μ̂` (`\ltimes`). -/
def deltaHatEquivSemidirect :
    deltaHat ≃*
      (muHat ⋊[galPuiseuxOverRealInvAction]
        (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux)) where
  toFun x :=
    ⟨⟨fun n => (x.val n).left.val,
        fun n => (mem_rootsOfUnity (n : ℕ) (x.val n).left.val).mp (x.val n).left.property,
        fun n d => by
          have hdvd : (n : ℕ) ∣ ((n * d : ℕ+) : ℕ) := ⟨(d : ℕ), rfl⟩
          have hcomp : (deltaNTransition hdvd (x.val (n * d))).left.val = (x.val n).left.val :=
            congrArg (fun y : deltaN n => y.left.val) (x.property n (n * d) hdvd)
          have hdiv : ((n * d : ℕ+) : ℕ) / (n : ℕ) = (d : ℕ) :=
            Nat.mul_div_right (d : ℕ) n.pos
          change (muHatTransition hdvd (x.val (n * d)).left).val = (x.val n).left.val at hcomp
          change ((x.val (n * d)).left.val) ^ (((n * d : ℕ+) : ℕ) / (n : ℕ)) =
            (x.val n).left.val at hcomp
          rwa [hdiv] at hcomp⟩,
      galComplexEquivGalPuiseuxOverReal (x.val 1).right⟩
  invFun p :=
    ⟨fun n => ⟨muHatProj n p.left, galComplexEquivGalPuiseuxOverReal.symm p.right⟩,
      fun N M h => by
        apply SemidirectProduct.ext
        · exact muHat_compatible p.left h
        · rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    apply SemidirectProduct.ext
    · rfl
    · simp only [MulEquiv.symm_apply_apply]
      have h1 : (1 : ℕ) ∣ (n : ℕ) := one_dvd (n : ℕ)
      have hcomp := congrArg (fun y : deltaN 1 => y.right) (x.property 1 n h1)
      exact hcomp.symm
  right_inv p := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      funext n
      rfl
    · exact MulEquiv.apply_symm_apply _ _
  map_mul' x y := by
    have hright : ∀ (z : deltaHat) (n : ℕ+), (z.val n).right = (z.val 1).right := fun z n => by
      have hcomp := congrArg (fun w : deltaN 1 => w.right) (z.property 1 n (one_dvd (n : ℕ)))
      exact hcomp
    apply SemidirectProduct.ext
    · apply Subtype.ext
      funext n
      change ((x.val n).left *
        galComplexInvAction (rootsOfUnity (n : ℕ) ℂ) (x.val n).right (y.val n).left).val =
        ((x.val n).left.val) *
          ((galPuiseuxOverRealInvAction
            (galComplexEquivGalPuiseuxOverReal (x.val 1).right) _).val n)
      rw [hright x n, galPuiseuxOverRealInvAction, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      rcases Dihedral.galComplex_eq_one_or_conj (x.val 1).right with h1 | h1
      · rw [h1]
        simp
      · rw [h1]
        simp
    · exact map_mul galComplexEquivGalPuiseuxOverReal (x.val 1).right (y.val 1).right

@[simp]
theorem deltaHatEquivSemidirect_inl (σ : muHat) :
    deltaHatEquivSemidirect (deltaHatInl σ) = SemidirectProduct.inl σ := by
  apply SemidirectProduct.ext
  · apply Subtype.ext; funext n; rfl
  · exact map_one _

@[simp]
theorem deltaHatEquivSemidirect_inr (g : ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) :
    deltaHatEquivSemidirect (deltaHatInr g) = SemidirectProduct.inr g := by
  apply SemidirectProduct.ext
  · apply Subtype.ext; funext n; rfl
  · exact MulEquiv.apply_symm_apply _ _

@[simp]
theorem deltaHatEquivSemidirect_conj :
    deltaHatEquivSemidirect deltaHatConj = SemidirectProduct.inr puiseuxConjOverRealPuiseux :=
  deltaHatEquivSemidirect_inr puiseuxConjOverRealPuiseux

/-- Every element of `δ̂` is either `deltaHatInl σ` or `deltaHatInl σ * deltaHatConj` for a unique
`σ ∈ μ̂`. -/
theorem deltaHat_eq_inl_or_inl_mul_conj (x : deltaHat) :
    (∃ σ : muHat, x = deltaHatInl σ) ∨ (∃ σ : muHat, x = deltaHatInl σ * deltaHatConj) := by
  set p := deltaHatEquivSemidirect x
  rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj p.right with h1 | h1
  · left
    refine ⟨p.left, deltaHatEquivSemidirect.injective ?_⟩
    rw [deltaHatEquivSemidirect_inl]
    exact SemidirectProduct.ext rfl h1
  · right
    refine ⟨p.left, deltaHatEquivSemidirect.injective ?_⟩
    rw [map_mul, deltaHatEquivSemidirect_inl, deltaHatEquivSemidirect_conj]
    exact SemidirectProduct.ext (by simp [p]) (by simp [p, h1])

namespace Dihedral

/-- Restrict a `ℂ((t))`-automorphism of `ℂ⟨⟨t⟩⟩` to an `ℝ((t))`-automorphism. -/
def complexToRealLaurentAut :
    (ComplexPuiseux ≃ₐ[complexLaurentInPuiseux] ComplexPuiseux) →*
      (ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux) where
  toFun σ :=
    { __ := σ.toRingEquiv
      commutes' := fun r => σ.commutes ⟨r.val, realLaurentInPuiseux_le_complexLaurentInPuiseux r.property⟩ }
  map_one' := by apply AlgEquiv.ext; intro f; rfl
  map_mul' _ _ := by apply AlgEquiv.ext; intro f; rfl

/-- Restrict an `ℝ⟨⟨t⟩⟩`-automorphism of `ℂ⟨⟨t⟩⟩` to an `ℝ((t))`-automorphism. -/
def realPuiseuxToRealLaurentAut :
    (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) →*
      (ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux) where
  toFun g :=
    { __ := g.toRingEquiv
      commutes' := fun r => g.commutes ⟨r.val, realLaurentInPuiseux_le_realPuiseuxInPuiseux r.property⟩ }
  map_one' := by apply AlgEquiv.ext; intro f; rfl
  map_mul' _ _ := by apply AlgEquiv.ext; intro f; rfl

/-- The homomorphism `μ̂ →* Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))` via Example 2.12. -/
def muHatToRealLaurentGalois :
    muHat →* (ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux) :=
  complexToRealLaurentAut.comp example_2_12_muHatEquivGalois.toMonoidHom

theorem muHatToRealLaurentGalois_apply (σ : muHat) (φ : ComplexPuiseux) :
    muHatToRealLaurentGalois σ φ = puiseuxRootSystemAction σ φ := rfl

theorem muHatToRealLaurentGalois_conj_relation (σ : muHat) :
    puiseuxConjOverRealLaurent * muHatToRealLaurentGalois σ * puiseuxConjOverRealLaurent⁻¹ =
      muHatToRealLaurentGalois σ⁻¹ := by
  apply AlgEquiv.ext
  intro φ
  apply Subtype.ext
  ext q
  have hinv : puiseuxConjOverRealLaurent⁻¹ = puiseuxConjOverRealLaurent := by
    apply inv_eq_of_mul_eq_one_left
    apply AlgEquiv.ext
    intro x
    exact puiseuxConj_conj x
  rw [hinv]
  change starRingEnd ℂ
      (((compatibleRootCharacter σ (Multiplicative.ofAdd q) : ℂˣ) : ℂ) *
        starRingEnd ℂ ((φ : HahnSeries ℚ ℂ).coeff q)) =
    ((compatibleRootCharacter σ⁻¹ (Multiplicative.ofAdd q) : ℂˣ) : ℂ) *
      (φ : HahnSeries ℚ ℂ).coeff q
  rw [map_mul, Complex.conj_conj, compatibleRootCharacter_conj]
  congr 1
  congr 1
  change (σ.val ⟨q.den, q.den_pos⟩ ^ q.num)⁻¹ = (σ⁻¹.val ⟨q.den, q.den_pos⟩) ^ q.num
  rw [← inv_zpow]
  rfl

/-- The homomorphism `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩) ⋉ μ̂ →* Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))`. -/
def semidirectToRealLaurentGaloisHom :
    (muHat ⋊[galPuiseuxOverRealInvAction]
        (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux)) →*
      (ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux) :=
  SemidirectProduct.lift muHatToRealLaurentGalois realPuiseuxToRealLaurentAut (fun g => by
    apply MonoidHom.ext
    intro σ
    rcases galPuiseuxOverReal_eq_one_or_conj g with rfl | rfl
    · simp
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        galPuiseuxOverRealInvAction_conj, MulAut.conj_apply]
      exact (muHatToRealLaurentGalois_conj_relation σ).symm)

/-- Direct isomorphism `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩) ⋉ μ̂ ≃* Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))`. -/
def semidirectEquivRealLaurentGalois :
    (muHat ⋊[galPuiseuxOverRealInvAction]
        (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux)) ≃*
      (ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux) := by
  let hom := semidirectToRealLaurentGaloisHom
  refine MulEquiv.ofBijective hom ⟨?_, ?_⟩
  · intro x y hxy
    have hI : ∀ p : muHat ⋊[galPuiseuxOverRealInvAction]
          (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux),
        hom p (puiseuxConstant Complex.I) =
          if p.right = 1 then puiseuxConstant Complex.I else -puiseuxConstant Complex.I := fun p => by
      change (muHatToRealLaurentGalois p.left) ((realPuiseuxToRealLaurentAut p.right) (puiseuxConstant Complex.I)) = _
      rcases galPuiseuxOverReal_eq_one_or_conj p.right with hr | hr
      · rw [hr, ite_eq_left rfl, map_one, AlgEquiv.one_apply]
        exact puiseuxAutomorphism_constant (puiseuxRootSystemAction p.left) Complex.I
      · rw [hr, ite_eq_right puiseuxConjOverRealPuiseux_ne_one]
        change puiseuxRootSystemAction p.left (puiseuxConj (puiseuxConstant Complex.I)) = _
        rw [puiseuxConj_puiseuxConstant, Complex.conj_I,
          puiseuxAutomorphism_constant (puiseuxRootSystemAction p.left), map_neg]
    have hIxy := congrArg (fun e : ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux =>
      e (puiseuxConstant Complex.I)) hxy
    rw [hI x, hI y] at hIxy
    have hneI : puiseuxConstant Complex.I ≠ -puiseuxConstant Complex.I := by
      intro h
      have h' : puiseuxConstant Complex.I = puiseuxConstant (-Complex.I) := by
        rw [map_neg]
        exact h
      have hc := (puiseuxConstant (k := ℂ)).injective h'
      have him := congrArg Complex.im hc
      simp only [Complex.neg_im, Complex.I_im] at him
      linarith
    have hright : x.right = y.right := by
      rcases galPuiseuxOverReal_eq_one_or_conj x.right with hx | hx <;>
        rcases galPuiseuxOverReal_eq_one_or_conj y.right with hy | hy
      · exact hx.trans hy.symm
      · exfalso
        simp only [hx, hy, ↓reduceIte, puiseuxConjOverRealPuiseux_ne_one] at hIxy
        exact hneI hIxy
      · exfalso
        simp only [hx, hy, ↓reduceIte, puiseuxConjOverRealPuiseux_ne_one] at hIxy
        exact hneI hIxy.symm
      · exact hx.trans hy.symm
    have hleft_hom : muHatToRealLaurentGalois x.left = muHatToRealLaurentGalois y.left := by
      have hmul : muHatToRealLaurentGalois x.left * realPuiseuxToRealLaurentAut x.right =
          muHatToRealLaurentGalois y.left * realPuiseuxToRealLaurentAut y.right := hxy
      rw [hright] at hmul
      exact mul_right_cancel hmul
    have hleft : x.left = y.left := by
      apply puiseuxRootSystemAction_injective
      apply AlgEquiv.ext
      intro f
      exact congrArg (fun e : ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux => e f) hleft_hom
    exact SemidirectProduct.ext hleft hright
  · intro τ
    have hsq : (τ (puiseuxConstant Complex.I)) ^ 2 = (puiseuxConstant Complex.I) ^ 2 := by
      rw [← map_pow]
      have hi2 : (puiseuxConstant Complex.I) ^ 2 = (-1 : ComplexPuiseux) := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      rw [hi2, map_neg, map_one]
    have hfixesC : ∀ (ψ : ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux),
        ψ (puiseuxConstant Complex.I) = puiseuxConstant Complex.I →
        ∃ σ : muHat, muHatToRealLaurentGalois σ = ψ := fun ψ hψI => by
      let ψC : ComplexPuiseux ≃ₐ[complexLaurentInPuiseux] ComplexPuiseux :=
        { __ := ψ.toRingEquiv
          commutes' := fun ⟨f, hf⟩ => by
            obtain ⟨a, b, rfl⟩ := complexLaurentInPuiseux_decomp hf
            have ha : ψ (realLaurentToComplexPuiseux a) = realLaurentToComplexPuiseux a :=
              ψ.commutes ⟨realLaurentToComplexPuiseux a, ⟨a, rfl⟩⟩
            have hb : ψ (realLaurentToComplexPuiseux b) = realLaurentToComplexPuiseux b :=
              ψ.commutes ⟨realLaurentToComplexPuiseux b, ⟨b, rfl⟩⟩
            change ψ (realLaurentToComplexPuiseux a +
              puiseuxConstant Complex.I * realLaurentToComplexPuiseux b) = _
            rw [map_add, map_mul, ha, hb, hψI]
            rfl }
      refine ⟨example_2_12_muHatEquivGalois.symm ψC, ?_⟩
      apply AlgEquiv.ext
      intro f
      have h := congrArg (fun e : ComplexPuiseux ≃ₐ[complexLaurentInPuiseux] ComplexPuiseux => e f)
        (example_2_12_muHatEquivGalois.apply_symm_apply ψC)
      exact h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · obtain ⟨σ, hσ⟩ := hfixesC τ hpos
      refine ⟨⟨σ, 1⟩, ?_⟩
      change muHatToRealLaurentGalois σ * realPuiseuxToRealLaurentAut 1 = τ
      rw [map_one, mul_one, hσ]
    · have hψI : (τ * puiseuxConjOverRealLaurent) (puiseuxConstant Complex.I) =
          puiseuxConstant Complex.I := by
        change τ (puiseuxConj (puiseuxConstant Complex.I)) = puiseuxConstant Complex.I
        rw [puiseuxConj_puiseuxConstant, Complex.conj_I, map_neg, map_neg, hneg, neg_neg]
      obtain ⟨σ, hσ⟩ := hfixesC (τ * puiseuxConjOverRealLaurent) hψI
      refine ⟨⟨σ, puiseuxConjOverRealPuiseux⟩, ?_⟩
      change muHatToRealLaurentGalois σ * puiseuxConjOverRealLaurent = τ
      rw [hσ, mul_assoc]
      have hc2 : puiseuxConjOverRealLaurent * puiseuxConjOverRealLaurent = 1 := by
        apply AlgEquiv.ext; intro f; exact puiseuxConj_conj f
      rw [hc2, mul_one]

end Dihedral

/-- **Notation 3.2** (identification `δ̂ ≅ Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))`).

Realized as a group isomorphism from `deltaHat` onto the field automorphism group
`ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux`. -/
def deltaHatEquivGalois :
    deltaHat ≃* (ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux) :=
  deltaHatEquivSemidirect.trans Dihedral.semidirectEquivRealLaurentGalois

/-- Compatibility of `deltaHatEquivGalois` with Example 2.12 (`muHat ≅ Gal(ℂ⟨⟨t⟩⟩ / ℂ((t)))`):
on `σ ∈ μ̂`, `deltaHatEquivGalois (deltaHatInl σ)` acts identically to
`example_2_12_muHatEquivGalois σ`. -/
theorem deltaHatEquivGalois_inl_apply (σ : muHat) (φ : ComplexPuiseux) :
    deltaHatEquivGalois (deltaHatInl σ) φ = example_2_12_muHatEquivGalois σ φ := by
  change (Dihedral.semidirectEquivRealLaurentGalois (deltaHatEquivSemidirect (deltaHatInl σ))) φ = _
  rw [deltaHatEquivSemidirect_inl]
  change (Dihedral.semidirectToRealLaurentGaloisHom (SemidirectProduct.inl σ)) φ = _
  rw [Dihedral.semidirectToRealLaurentGaloisHom, SemidirectProduct.lift_inl]
  rfl

/-- Under `deltaHatEquivGalois`, the element `c = deltaHatConj ∈ δ̂` corresponds to coefficientwise
complex conjugation `puiseuxConjOverRealLaurent`. -/
theorem deltaHatEquivGalois_conj :
    deltaHatEquivGalois deltaHatConj = puiseuxConjOverRealLaurent := by
  change Dihedral.semidirectEquivRealLaurentGalois (deltaHatEquivSemidirect deltaHatConj) = _
  rw [deltaHatEquivSemidirect_conj]
  change Dihedral.semidirectToRealLaurentGaloisHom
    (SemidirectProduct.inr puiseuxConjOverRealPuiseux) = _
  rw [Dihedral.semidirectToRealLaurentGaloisHom, SemidirectProduct.lift_inr]
  rfl

/-- **Notation 3.2** (explicit action of `σ ∈ μ̂` on complex Puiseux series).

Coefficientwise statement at every exponent `k / m` (`m : ℕ+`, `k : ℤ`) for any complex Puiseux
series `φ`. -/
theorem deltaHatEquivGalois_inl_coeff (σ : muHat) (φ : ComplexPuiseux) (m : ℕ+) (k : ℤ) :
    ((deltaHatEquivGalois (deltaHatInl σ) φ : ComplexPuiseux) : HahnSeries ℚ ℂ).coeff
        ((k : ℚ) / (m : ℕ)) =
      (φ : HahnSeries ℚ ℂ).coeff ((k : ℚ) / (m : ℕ)) *
        ((muHatProj m σ).val : ℂ) ^ k := by
  rw [deltaHatEquivGalois_inl_apply]
  change ((compatibleRootCharacter σ (Multiplicative.ofAdd ((k : ℚ) / (m : ℕ))) : ℂˣ) : ℂ) *
      (φ : HahnSeries ℚ ℂ).coeff ((k : ℚ) / (m : ℕ)) = _
  rw [compatibleRootCharacter_fraction σ m k, Units.val_zpow_eq_zpow_val, mul_comm]
  rfl

/-- **Notation 3.2** (explicit action of `σ ∈ μ̂` on a finite-denominator series
`φ = ∑_k a_k t^{k/m}`): for `φ = laurentToPuiseux m.pos a`, the `(k/m)`-th coefficient of `σ · φ`
is `a_k σ_m^k` (and all coefficients outside `ℤ/m` vanish). -/
theorem deltaHatEquivGalois_inl_laurentToPuiseux (σ : muHat) (m : ℕ+) (a : HahnSeries ℤ ℂ) :
    (∀ k : ℤ,
      ((deltaHatEquivGalois (deltaHatInl σ) (laurentToPuiseux m.pos a) : ComplexPuiseux) :
          HahnSeries ℚ ℂ).coeff ((k : ℚ) / (m : ℕ)) =
        a.coeff k * ((muHatProj m σ).val : ℂ) ^ k) ∧
    (∀ q : ℚ, q ∉ Set.range (rationalExponentMap (m : ℕ)) →
      ((deltaHatEquivGalois (deltaHatInl σ) (laurentToPuiseux m.pos a) : ComplexPuiseux) :
          HahnSeries ℚ ℂ).coeff q = 0) := by
  constructor
  · intro k
    rw [deltaHatEquivGalois_inl_coeff]
    have hc : ((laurentToPuiseux m.pos a : ComplexPuiseux) : HahnSeries ℚ ℂ).coeff
        ((k : ℚ) / (m : ℕ)) = a.coeff k := by
      change (embDomain _ a).coeff (rationalExponentMap (m : ℕ) k) = a.coeff k
      exact embDomain_coeff
    rw [hc]
  · intro q hq
    rw [deltaHatEquivGalois_inl_apply]
    change ((compatibleRootCharacter σ (Multiplicative.ofAdd q) : ℂˣ) : ℂ) *
      (embDomain _ a).coeff q = 0
    rw [embDomain_of_notMem_range hq, mul_zero]

/-- **Notation 3.2** (explicit action of `c` on complex Puiseux series).

Coefficientwise statement at every rational exponent `q` (and in particular at `k / m`). -/
theorem deltaHatEquivGalois_conj_coeff (φ : ComplexPuiseux) (q : ℚ) :
    ((deltaHatEquivGalois deltaHatConj φ : ComplexPuiseux) : HahnSeries ℚ ℂ).coeff q =
      starRingEnd ℂ ((φ : HahnSeries ℚ ℂ).coeff q) := by
  rw [deltaHatEquivGalois_conj]
  rfl

/-- **Notation 3.2** (explicit action of `c` on a finite-denominator series `φ = ∑_k a_k t^{k/m}`):
the `(k/m)`-th coefficient of `c · φ` is `\overline{a_k}` (and all coefficients outside `ℤ/m`
vanish). -/
theorem deltaHatEquivGalois_conj_laurentToPuiseux (m : ℕ+) (a : HahnSeries ℤ ℂ) :
    (∀ k : ℤ,
      ((deltaHatEquivGalois deltaHatConj (laurentToPuiseux m.pos a) : ComplexPuiseux) :
          HahnSeries ℚ ℂ).coeff ((k : ℚ) / (m : ℕ)) =
        starRingEnd ℂ (a.coeff k)) ∧
    (∀ q : ℚ, q ∉ Set.range (rationalExponentMap (m : ℕ)) →
      ((deltaHatEquivGalois deltaHatConj (laurentToPuiseux m.pos a) : ComplexPuiseux) :
          HahnSeries ℚ ℂ).coeff q = 0) := by
  constructor
  · intro k
    rw [deltaHatEquivGalois_conj_coeff]
    have hc : ((laurentToPuiseux m.pos a : ComplexPuiseux) : HahnSeries ℚ ℂ).coeff
        ((k : ℚ) / (m : ℕ)) = a.coeff k := by
      change (embDomain _ a).coeff (rationalExponentMap (m : ℕ) k) = a.coeff k
      exact embDomain_coeff
    rw [hc]
  · intro q hq
    rw [deltaHatEquivGalois_conj_coeff]
    change starRingEnd ℂ ((embDomain _ a).coeff q) = 0
    rw [embDomain_of_notMem_range hq, map_zero]

end Notation32

/-! ### Part 2: Lemma 3.3 (`c σ c σ = 1` in `δ̂`) -/

section Lemma33

/-- **Lemma 3.3**.

In `δ̂`, every `σ ∈ μ̂` satisfies `c * σ * c * σ = 1`, where `c = deltaHatConj` is the image of
complex conjugation and `deltaHatInl : μ̂ →* δ̂` is the canonical inclusion. -/
theorem lemma_3_3 (σ : muHat) :
    deltaHatConj * deltaHatInl σ * deltaHatConj * deltaHatInl σ = 1 := by
  apply Subtype.ext
  funext n
  change deltaHatProj n deltaHatConj * deltaHatProj n (deltaHatInl σ) *
      deltaHatProj n deltaHatConj * deltaHatProj n (deltaHatInl σ) = 1
  rw [deltaHatProj_conj, deltaHatProj_inl, deltaN_conj_mul_inl_mul_conj, inv_mul_cancel]

/-- Equivalent form of **Lemma 3.3**: `c σ c = σ⁻¹` in `δ̂` for every `σ ∈ μ̂`. -/
theorem lemma_3_3_conj (σ : muHat) :
    deltaHatConj * deltaHatInl σ * deltaHatConj = (deltaHatInl σ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (lemma_3_3 σ)

/-- Equivalent form of **Lemma 3.3** with inversion inside `μ̂`: `c σ c = deltaHatInl σ⁻¹`. -/
theorem lemma_3_3_conj_eq_inl_inv (σ : muHat) :
    deltaHatConj * deltaHatInl σ * deltaHatConj = deltaHatInl σ⁻¹ := by
  rw [lemma_3_3_conj, map_inv]

/-- Equivalent form of **Lemma 3.3** in `Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))`:
`c σ c σ = 1` for every `σ ∈ μ̂`. -/
theorem lemma_3_3_galois (σ : muHat) :
    puiseuxConjOverRealLaurent * deltaHatEquivGalois (deltaHatInl σ) *
      puiseuxConjOverRealLaurent * deltaHatEquivGalois (deltaHatInl σ) = 1 := by
  rw [← deltaHatEquivGalois_conj, ← map_mul, ← map_mul, ← map_mul, lemma_3_3, map_one]

end Lemma33

/-! ### Part 3: Group-theoretic content of Remark 3.5 -/

section Remark35

/-- A topological generator of the profinite topological group `μ̂`: an element `ξ ∈ μ̂` whose
cyclic subgroup `⟨ξ⟩` is dense in `μ̂` (Lemma 3.3, Remark 3.5). -/
def IsTopologicalGenerator (ξ : muHat) : Prop :=
  Dense (Subgroup.zpowers ξ : Set muHat)

/-- Characterization of topological generators of `μ̂` by primitive roots at every finite level:
`ξ` is a topological generator of `μ̂` iff `ξ_n` is a primitive `n`-th root of unity for every
`n ≥ 1`. -/
theorem isTopologicalGenerator_iff_isPrimitiveRoot (ξ : muHat) :
    IsTopologicalGenerator ξ ↔
      ∀ n : ℕ+, IsPrimitiveRoot ((muHatProj n ξ).val : ℂ) (n : ℕ) := by
  constructor
  · intro hξ n
    have hpow1 : ((muHatProj n ξ).val : ℂ) ^ (n : ℕ) = 1 :=
      (mem_rootsOfUnity' (n : ℕ) (muHatProj n ξ).val).mp (muHatProj n ξ).property
    have hsurj : ∀ ζ : rootsOfUnity (n : ℕ) ℂ, ∃ z : ℤ, (muHatProj n ξ) ^ z = ζ := by
      intro ζ
      obtain ⟨σ, hσ⟩ := finiteRootProjection_surjective n ζ
      have hmem : σ ∈ closure (Subgroup.zpowers ξ : Set muHat) := hξ σ
      obtain ⟨τ, ⟨z, rfl⟩, hτ⟩ := (Dihedral.mem_closure_muHat_iff _ σ).mp hmem n
      refine ⟨z, ?_⟩
      rw [← map_zpow, hτ]
      exact hσ
    let prim : IsPrimitiveRoot ((windingRootSystem.val n : ℂˣ) : ℂ) (n : ℕ) :=
      windingRootSystem_primitive n
    obtain ⟨z, hz⟩ := hsurj (muHatProj n windingRootSystem)
    rw [IsPrimitiveRoot.iff_orderOf]
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one hpow1
    · have hord_w : orderOf ((windingRootSystem.val n : ℂˣ) : ℂ) = (n : ℕ) :=
        prim.eq_orderOf.symm
      suffices h : orderOf ((windingRootSystem.val n : ℂˣ) : ℂ) ∣
          orderOf ((muHatProj n ξ).val : ℂ) by
        rwa [hord_w] at h
      have hpow_z : ((muHatProj n ξ).val : ℂ) ^ z = ((windingRootSystem.val n : ℂˣ) : ℂ) := by
        have hz' := congrArg (fun u : rootsOfUnity (n : ℕ) ℂ => (u.val : ℂ)) hz
        simp only [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val] at hz'
        exact hz'
      apply orderOf_dvd_of_pow_eq_one
      rw [← hpow_z, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
  · intro hprim σ
    rw [Dihedral.mem_closure_muHat_iff]
    intro N
    have hN : ((muHatProj N σ).val : ℂ) ^ (N : ℕ) = 1 :=
      (mem_rootsOfUnity' (N : ℕ) (muHatProj N σ).val).mp (muHatProj N σ).property
    obtain ⟨m, _, hm⟩ := (hprim N).eq_pow_of_pow_eq_one hN
    refine ⟨ξ ^ (m : ℤ), ⟨(m : ℤ), rfl⟩, ?_⟩
    apply rootsOfUnity.coe_injective
    rw [zpow_natCast, map_pow]
    exact hm

/-- In the profinite group `μ̂`, `ξ` is a topological generator iff the `ℕ`-orbit `{ξ^m | m ≥ 0}` is
dense in `μ̂` (matching the wording in the proof of Lemma 3.3). -/
theorem isTopologicalGenerator_iff_dense_natPow (ξ : muHat) :
    IsTopologicalGenerator ξ ↔ Dense (Set.range fun m : ℕ => ξ ^ m) := by
  constructor
  · intro hξ σ
    have hprim := (isTopologicalGenerator_iff_isPrimitiveRoot ξ).mp hξ
    rw [Dihedral.mem_closure_muHat_iff]
    intro N
    have hN : ((muHatProj N σ).val : ℂ) ^ (N : ℕ) = 1 :=
      (mem_rootsOfUnity' (N : ℕ) (muHatProj N σ).val).mp (muHatProj N σ).property
    obtain ⟨m, _, hm⟩ := (hprim N).eq_pow_of_pow_eq_one hN
    refine ⟨ξ ^ m, ⟨m, rfl⟩, ?_⟩
    apply rootsOfUnity.coe_injective
    rw [map_pow]
    exact hm
  · intro hdense
    refine hdense.mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨(m : ℤ), zpow_natCast ξ m⟩

/-- The canonical coherent system `windingRootSystem = (exp(2πi/n))_{n ≥ 1}` is a topological
generator of `μ̂`.

Formalizes the concrete example of a topological generator in Lemma 3.3 and Remark 3.5. -/
theorem isTopologicalGenerator_windingRootSystem :
    IsTopologicalGenerator windingRootSystem :=
  (isTopologicalGenerator_iff_isPrimitiveRoot windingRootSystem).mpr windingRootSystem_primitive

/-- Explicit formula for the `n`-th component of `windingRootSystem`: `exp(2πi/n)`. -/
theorem windingRootSystem_proj_eq_exp (n : ℕ+) :
    ((muHatProj n windingRootSystem).val : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (n : ℕ)) := by
  change Complex.exp (2 * Real.pi * Complex.I * (((1 : ℚ) / (n : ℕ)) : ℚ)) = _
  push_cast
  congr 1
  ring

namespace Dihedral

/-- Auxiliary homomorphism `φ_ξ : δ̂ →* δ̂` sending `σ ↦ σ` (`σ ∈ μ̂`) and `c ↦ c ξ`. -/
def deltaHatTwistHom (ξ : muHat) : deltaHat →* deltaHat :=
  let fg : (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux) →* deltaHat :=
    { toFun := fun g => if g = 1 then 1 else deltaHatConj * deltaHatInl ξ
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        rcases galPuiseuxOverReal_eq_one_or_conj g₁ with rfl | rfl <;>
          rcases galPuiseuxOverReal_eq_one_or_conj g₂ with rfl | rfl
        · simp
        · simp [puiseuxConjOverRealPuiseux_ne_one]
        · simp [puiseuxConjOverRealPuiseux_ne_one]
        · simp only [puiseuxConjOverRealPuiseux_mul_self, ↓reduceIte,
            puiseuxConjOverRealPuiseux_ne_one]
          rw [← mul_assoc]
          exact (lemma_3_3 ξ).symm }
  (SemidirectProduct.lift deltaHatInl fg (fun g => by
    apply MonoidHom.ext
    intro σ
    rcases galPuiseuxOverReal_eq_one_or_conj g with rfl | rfl
    · simp [fg]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        galPuiseuxOverRealInvAction_conj, MulAut.conj_apply, fg, MonoidHom.coe_mk,
        OneHom.coe_mk, puiseuxConjOverRealPuiseux_ne_one, ↓reduceIte]
      have hinv : (deltaHatConj * deltaHatInl ξ)⁻¹ = deltaHatConj * deltaHatInl ξ :=
        inv_eq_of_mul_eq_one_left (by rw [← mul_assoc]; exact lemma_3_3 ξ)
      rw [hinv]
      have hcomm : deltaHatInl ξ * deltaHatInl σ = deltaHatInl σ * deltaHatInl ξ := by
        rw [← map_mul, ← map_mul, mul_comm]
      calc
        deltaHatInl σ⁻¹ = deltaHatConj * deltaHatInl σ * deltaHatConj :=
          (lemma_3_3_conj_eq_inl_inv σ).symm
        _ = deltaHatConj * deltaHatInl σ * (deltaHatInl ξ * deltaHatInl ξ⁻¹) * deltaHatConj := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]
        _ = deltaHatConj * (deltaHatInl σ * deltaHatInl ξ) * (deltaHatInl ξ⁻¹ * deltaHatConj) := by
          group
        _ = deltaHatConj * (deltaHatInl ξ * deltaHatInl σ) * (deltaHatConj * deltaHatInl ξ) := by
          rw [hcomm]
          have hc : deltaHatInl ξ⁻¹ * deltaHatConj = deltaHatConj * deltaHatInl ξ := by
            rw [← lemma_3_3_conj_eq_inl_inv ξ, mul_assoc, deltaHatConj_mul_self, mul_one]
          rw [hc]
        _ = deltaHatConj * deltaHatInl ξ * deltaHatInl σ * (deltaHatConj * deltaHatInl ξ) := by
          group)).comp deltaHatEquivSemidirect.toMonoidHom

@[simp]
theorem deltaHatTwistHom_inl (ξ σ : muHat) :
    deltaHatTwistHom ξ (deltaHatInl σ) = deltaHatInl σ := by
  simp [deltaHatTwistHom]

@[simp]
theorem deltaHatTwistHom_conj (ξ : muHat) :
    deltaHatTwistHom ξ deltaHatConj = deltaHatConj * deltaHatInl ξ := by
  simp [deltaHatTwistHom, puiseuxConjOverRealPuiseux_ne_one]

theorem deltaHatTwistHom_comp (ξ₁ ξ₂ : muHat) :
    (deltaHatTwistHom ξ₁).comp (deltaHatTwistHom ξ₂) = deltaHatTwistHom (ξ₂ * ξ₁) := by
  apply MonoidHom.ext
  intro x
  rcases deltaHat_eq_inl_or_inl_mul_conj x with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
  · simp
  · simp only [MonoidHom.comp_apply, map_mul, deltaHatTwistHom_inl, deltaHatTwistHom_conj,
      mul_assoc]
    rw [← map_mul, ← map_mul, mul_comm ξ₁ ξ₂]

end Dihedral

/-- **Remark 3.5** (the automorphism `φ` of `δ̂` associated to `ξ ∈ μ̂`).

Note: algebraically the assignment defines an automorphism `remark_3_5_aut ξ : MulAut deltaHat`
for every `ξ ∈ μ̂` (with inverse `remark_3_5_aut ξ⁻¹`), and in particular for every topological
generator `ξ` of `μ̂`. -/
def remark_3_5_aut (ξ : muHat) : MulAut deltaHat where
  toFun := Dihedral.deltaHatTwistHom ξ
  invFun := Dihedral.deltaHatTwistHom ξ⁻¹
  left_inv x := by
    change ((Dihedral.deltaHatTwistHom ξ⁻¹).comp (Dihedral.deltaHatTwistHom ξ)) x = x
    rw [Dihedral.deltaHatTwistHom_comp, mul_inv_cancel]
    rcases deltaHat_eq_inl_or_inl_mul_conj x with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
    · simp
    · simp [map_mul]
  right_inv x := by
    change ((Dihedral.deltaHatTwistHom ξ).comp (Dihedral.deltaHatTwistHom ξ⁻¹)) x = x
    rw [Dihedral.deltaHatTwistHom_comp, inv_mul_cancel]
    rcases deltaHat_eq_inl_or_inl_mul_conj x with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
    · simp
    · simp [map_mul]
  map_mul' := map_mul (Dihedral.deltaHatTwistHom ξ)

@[simp]
theorem remark_3_5_aut_conj (ξ : muHat) :
    remark_3_5_aut ξ deltaHatConj = deltaHatConj * deltaHatInl ξ :=
  Dihedral.deltaHatTwistHom_conj ξ

@[simp]
theorem remark_3_5_aut_inl (ξ σ : muHat) :
    remark_3_5_aut ξ (deltaHatInl σ) = deltaHatInl σ :=
  Dihedral.deltaHatTwistHom_inl ξ σ

/-- Uniqueness of the automorphism `φ` of `δ̂` sending `c ↦ c ξ` and `σ ↦ σ` (`σ ∈ μ̂`). -/
theorem remark_3_5_aut_unique (ξ : muHat) (f : deltaHat →* deltaHat)
    (hc : f deltaHatConj = deltaHatConj * deltaHatInl ξ)
    (hσ : ∀ σ : muHat, f (deltaHatInl σ) = deltaHatInl σ) :
    f = (remark_3_5_aut ξ).toMonoidHom := by
  apply MonoidHom.ext
  intro x
  rcases deltaHat_eq_inl_or_inl_mul_conj x with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
  · simp [hσ]
  · simp [map_mul, hσ, hc]

/-- `remark_3_5_aut ξ` is continuous for the profinite topology on `δ̂` (hence a topological group
automorphism of `δ̂`). -/
theorem remark_3_5_aut_continuous (ξ : muHat) : Continuous (remark_3_5_aut ξ) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun n => ?_
  have hfactor : ∀ x : deltaHat, (remark_3_5_aut ξ x).val n =
      if (deltaHatProj n x).right = 1 then deltaHatProj n x
      else deltaHatProj n x * deltaNInl n (muHatProj n ξ) := fun x => by
    rcases deltaHat_eq_inl_or_inl_mul_conj x with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
    · have hr : (deltaHatProj n (deltaHatInl σ)).right = 1 := rfl
      rw [remark_3_5_aut_inl, ite_eq_left hr]
      rfl
    · have hr : (deltaHatProj n (deltaHatInl σ * deltaHatConj)).right = Complex.conjAe := by
        rw [map_mul, deltaHatProj_inl, deltaHatProj_conj]
        change (1 : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = Complex.conjAe
        exact one_mul _
      rw [hr, ite_eq_right Dihedral.complexConjAe_ne_one]
      change deltaHatProj n (remark_3_5_aut ξ (deltaHatInl σ * deltaHatConj)) = _
      rw [map_mul, remark_3_5_aut_inl, remark_3_5_aut_conj, map_mul, map_mul, map_mul,
        deltaHatProj_inl, deltaHatProj_inl, deltaHatProj_conj, mul_assoc]
  have hfun : (fun x : deltaHat => (remark_3_5_aut ξ x).val n) =
      (fun y : deltaN n => if y.right = 1 then y else y * deltaNInl n (muHatProj n ξ)) ∘
        deltaHatProj n := by
    funext x
    exact hfactor x
  change Continuous (fun x : deltaHat => (remark_3_5_aut ξ x).val n)
  rw [hfun]
  exact continuous_of_discreteTopology.comp (continuous_deltaHatProj n)

theorem remark_3_5_aut_symm_continuous (ξ : muHat) : Continuous (remark_3_5_aut ξ).symm :=
  remark_3_5_aut_continuous ξ⁻¹

/-- **Remark 3.5** (`φ²` is conjugation by `ξ⁻¹`).

Proved for every `ξ ∈ μ̂` (and in particular for any topological generator `ξ`). -/
theorem remark_3_5_aut_sq (ξ : muHat) :
    (remark_3_5_aut ξ) ^ 2 = MulAut.conj (deltaHatInl ξ⁻¹) := by
  apply MulEquiv.ext
  intro x
  rw [sq, MulAut.mul_apply, MulAut.conj_apply]
  rcases deltaHat_eq_inl_or_inl_mul_conj x with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
  · simp only [remark_3_5_aut_inl, ← map_inv]
    rw [← map_mul, ← map_mul, mul_comm ξ⁻¹ σ, mul_assoc, inv_inv, inv_mul_cancel, mul_one]
  · simp only [map_mul, remark_3_5_aut_inl, remark_3_5_aut_conj, map_inv, inv_inv]
    have hcomm : deltaHatInl ξ⁻¹ * deltaHatInl σ = deltaHatInl σ * deltaHatInl ξ⁻¹ := by
      rw [← map_mul, ← map_mul, mul_comm]
    have hconj : deltaHatInl ξ⁻¹ * deltaHatConj = deltaHatConj * deltaHatInl ξ := by
      rw [← lemma_3_3_conj_eq_inl_inv ξ, mul_assoc, deltaHatConj_mul_self, mul_one]
    calc
      deltaHatInl σ * (deltaHatConj * deltaHatInl ξ * deltaHatInl ξ)
          = deltaHatInl σ * (deltaHatConj * deltaHatInl ξ) * deltaHatInl ξ := by group
      _ = deltaHatInl σ * (deltaHatInl ξ⁻¹ * deltaHatConj) * deltaHatInl ξ := by rw [← hconj]
      _ = (deltaHatInl σ * deltaHatInl ξ⁻¹) * deltaHatConj * deltaHatInl ξ := by group
      _ = (deltaHatInl ξ⁻¹ * deltaHatInl σ) * deltaHatConj * deltaHatInl ξ := by rw [hcomm]
      _ = (deltaHatInl ξ)⁻¹ * (deltaHatInl σ * deltaHatConj) * deltaHatInl ξ := by
            rw [map_inv]; group

/-- Pointwise form of `remark_3_5_aut_sq`: `φ (φ g) = ξ⁻¹ g ξ`. -/
theorem remark_3_5_aut_sq_apply (ξ : muHat) (g : deltaHat) :
    remark_3_5_aut ξ (remark_3_5_aut ξ g) =
      deltaHatInl ξ⁻¹ * g * (deltaHatInl ξ⁻¹)⁻¹ := by
  have h := congrArg (fun e : MulAut deltaHat => e g) (remark_3_5_aut_sq ξ)
  simpa only [sq, MulAut.mul_apply, MulAut.conj_apply] using h

/-- **Remark 3.5** (relation between any two topological generators of `μ̂`).

For any two topological generators `ξ` and `ξ'` of `μ̂`, there exists a unique `ρ ∈ μ̂` such that
`ξ' = ξ * ρ ^ 2`. (Note: the paper claims only this direction; `ξ ρ²` need not itself be a
topological generator for arbitrary `ρ ∈ μ̂`.) -/
theorem remark_3_5_other_generator {ξ ξ' : muHat}
    (hξ : IsTopologicalGenerator ξ) (hξ' : IsTopologicalGenerator ξ') :
    ∃! ρ : muHat, ξ' = ξ * ρ ^ 2 := by
  let two : ℕ+ := ⟨2, by omega⟩
  have hprim : IsPrimitiveRoot ((muHatProj two ξ).val : ℂ) 2 :=
    (isTopologicalGenerator_iff_isPrimitiveRoot ξ).mp hξ two
  have hprim' : IsPrimitiveRoot ((muHatProj two ξ').val : ℂ) 2 :=
    (isTopologicalGenerator_iff_isPrimitiveRoot ξ').mp hξ' two
  have hξ2 : ((muHatProj two ξ).val : ℂ) = -1 := hprim.eq_neg_one_of_two_right
  have hξ'2 : ((muHatProj two ξ').val : ℂ) = -1 := hprim'.eq_neg_one_of_two_right
  have hproj2 : muHatProj two (ξ' * ξ⁻¹) = 1 := by
    apply rootsOfUnity.coe_injective
    rw [map_mul, map_inv]
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      OneMemClass.coe_one, Units.val_one, hξ2, hξ'2]
    norm_num
  obtain ⟨ρ, hρ, hρ_uniq⟩ := Dihedral.muHat_existsUnique_sq_of_proj_two_eq_one hproj2
  refine ⟨ρ, ?_, ?_⟩
  · dsimp only
    rw [hρ, mul_comm ξ (ξ' * ξ⁻¹), mul_assoc, inv_mul_cancel, mul_one]
  · intro ρ' hρ'
    apply hρ_uniq
    rw [hρ', mul_comm ξ (ρ' ^ 2), mul_assoc, mul_inv_cancel, mul_one]

/-- **Remark 3.5** (effect of replacing `ξ` by `ξ ρ²` on the automorphism `φ`).

At the group-automorphism level, `φ_{ξ ρ²} = conj(ρ⁻¹) ∘ φ_ξ` in `MulAut deltaHat`, so for any
action `ĥ` of `δ̂`, `ĥ(ρ⁻¹)` intertwines `ĥ ∘ φ_ξ` with `ĥ ∘ φ_{ξ ρ²}`. -/
theorem remark_3_5_aut_mul_sq (ξ ρ : muHat) :
    remark_3_5_aut (ξ * ρ ^ 2) = MulAut.conj (deltaHatInl ρ⁻¹) * remark_3_5_aut ξ := by
  apply MulEquiv.ext
  intro x
  rw [MulAut.mul_apply, MulAut.conj_apply]
  rcases deltaHat_eq_inl_or_inl_mul_conj x with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
  · simp only [remark_3_5_aut_inl, ← map_inv]
    rw [← map_mul, ← map_mul, mul_comm ρ⁻¹ σ, mul_assoc, inv_inv, inv_mul_cancel, mul_one]
  · simp only [map_mul, remark_3_5_aut_inl, remark_3_5_aut_conj, map_inv, inv_inv]
    have hcomm : deltaHatInl ρ⁻¹ * deltaHatInl σ = deltaHatInl σ * deltaHatInl ρ⁻¹ := by
      rw [← map_mul, ← map_mul, mul_comm]
    have hconj : deltaHatInl ρ⁻¹ * deltaHatConj = deltaHatConj * deltaHatInl ρ := by
      rw [← lemma_3_3_conj_eq_inl_inv ρ, mul_assoc, deltaHatConj_mul_self, mul_one]
    have hsq : deltaHatInl ξ * deltaHatInl (ρ ^ 2) = deltaHatInl ρ * deltaHatInl ξ * deltaHatInl ρ := by
      rw [sq, map_mul, ← mul_assoc,
        show deltaHatInl ξ * deltaHatInl ρ = deltaHatInl ρ * deltaHatInl ξ by
          rw [← map_mul, ← map_mul, mul_comm]]
    rw [hsq]
    calc
      deltaHatInl σ * (deltaHatConj * (deltaHatInl ρ * deltaHatInl ξ * deltaHatInl ρ))
          = deltaHatInl σ * (deltaHatConj * deltaHatInl ρ) * deltaHatInl ξ * deltaHatInl ρ := by
              group
      _ = deltaHatInl σ * (deltaHatInl ρ⁻¹ * deltaHatConj) * deltaHatInl ξ * deltaHatInl ρ := by
            rw [← hconj]
      _ = (deltaHatInl σ * deltaHatInl ρ⁻¹) * deltaHatConj * deltaHatInl ξ * deltaHatInl ρ := by
            group
      _ = (deltaHatInl ρ⁻¹ * deltaHatInl σ) * deltaHatConj * deltaHatInl ξ * deltaHatInl ρ := by
            rw [hcomm]
      _ = (deltaHatInl ρ)⁻¹ * (deltaHatInl σ * (deltaHatConj * deltaHatInl ξ)) * deltaHatInl ρ := by
            rw [map_inv]; group

/-- Combined group-theoretic statement of **Remark 3.5** for any two topological generators
`ξ, ξ'` of `μ̂`: there is a unique `ρ ∈ μ̂` with `ξ' = ξ ρ²`, and `φ_{ξ'} = conj(ρ⁻¹) ∘ φ_ξ`. -/
theorem remark_3_5_change_generator {ξ ξ' : muHat}
    (hξ : IsTopologicalGenerator ξ) (hξ' : IsTopologicalGenerator ξ') :
    ∃! ρ : muHat,
      ξ' = ξ * ρ ^ 2 ∧
      remark_3_5_aut ξ' = MulAut.conj (deltaHatInl ρ⁻¹) * remark_3_5_aut ξ := by
  obtain ⟨ρ, hρ, hρ_uniq⟩ := remark_3_5_other_generator hξ hξ'
  refine ⟨ρ, ⟨hρ, ?_⟩, fun ρ' hρ' => hρ_uniq ρ' hρ'.1⟩
  rw [hρ, remark_3_5_aut_mul_sq]

end Remark35

/-! ### Part 4: Remark 3.6 -/

section Remark36

/-! #### First paragraph of Remark 3.6: actions of `μ̂` and `δ̂` on `N`-th roots of `t` in `ℂ⟨⟨t⟩⟩` -/

/-- Subtype of elements `τ` in `ℂ⟨⟨t⟩⟩` satisfying `τ ^ N = t` (Remark 3.6). -/
def ComplexNthRootsOfT (N : ℕ+) : Type :=
  {τ : ComplexPuiseux // τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val}

/-- The canonical `N`-th root `t^{1/N}` as an element of `ComplexNthRootsOfT N`. -/
def complexCanonicalNthRoot (N : ℕ+) : ComplexNthRootsOfT N :=
  ⟨puiseuxRoot (k := ℂ) N, puiseuxRoot_pow N⟩

instance (N : ℕ+) : Nonempty (ComplexNthRootsOfT N) :=
  ⟨complexCanonicalNthRoot N⟩

/-- Multiplication action of `μ_N(ℂ)` on the `N`-th roots of `t` in `ℂ⟨⟨t⟩⟩`: `ζ • τ = ζ · τ`. -/
instance complexNthRootsOfTMulActionMuN (N : ℕ+) :
    MulAction (rootsOfUnity (N : ℕ) ℂ) (ComplexNthRootsOfT N) where
  smul ζ τ :=
    ⟨puiseuxConstant (ζ.val : ℂ) * τ.val, by
      rw [mul_pow, ← map_pow, (mem_rootsOfUnity' (N : ℕ) ζ.val).mp ζ.property, map_one, one_mul,
        τ.property]⟩
  one_smul τ := by
    apply Subtype.ext
    change puiseuxConstant (1 : ℂ) * τ.val = τ.val
    rw [map_one, one_mul]
  mul_smul ζ₁ ζ₂ τ := by
    apply Subtype.ext
    change puiseuxConstant ((ζ₁.val : ℂ) * (ζ₂.val : ℂ)) * τ.val =
      puiseuxConstant (ζ₁.val : ℂ) * (puiseuxConstant (ζ₂.val : ℂ) * τ.val)
    rw [map_mul, mul_assoc]

@[simp]
theorem complexNthRootsOfT_muN_smul_val (N : ℕ+) (ζ : rootsOfUnity (N : ℕ) ℂ)
    (τ : ComplexNthRootsOfT N) :
    (ζ • τ).val = puiseuxConstant (ζ.val : ℂ) * τ.val := rfl

/-- Galois action of `μ̂ ≅ Gal(ℂ⟨⟨t⟩⟩ / ℂ((t)))` on the `N`-th roots of `t` in `ℂ⟨⟨t⟩⟩`. -/
instance complexNthRootsOfTMulActionMuHat (N : ℕ+) :
    MulAction muHat (ComplexNthRootsOfT N) where
  smul σ τ :=
    ⟨example_2_12_muHatEquivGalois σ τ.val, by
      rw [← map_pow, τ.property]
      exact (example_2_12_muHatEquivGalois σ).commutes (puiseuxBaseUniformizer (k := ℂ))⟩
  one_smul τ := by
    apply Subtype.ext
    change example_2_12_muHatEquivGalois 1 τ.val = τ.val
    rw [map_one]
    rfl
  mul_smul σ₁ σ₂ τ := by
    apply Subtype.ext
    change example_2_12_muHatEquivGalois (σ₁ * σ₂) τ.val =
      example_2_12_muHatEquivGalois σ₁ (example_2_12_muHatEquivGalois σ₂ τ.val)
    rw [map_mul]
    rfl

@[simp]
theorem complexNthRootsOfT_muHat_smul_val (N : ℕ+) (σ : muHat) (τ : ComplexNthRootsOfT N) :
    (σ • τ).val = example_2_12_muHatEquivGalois σ τ.val := rfl

/-- Galois action of `δ̂ ≅ Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))` on the `N`-th roots of `t` in `ℂ⟨⟨t⟩⟩`,
induced via `deltaHatEquivGalois` (Remark 3.6). -/
instance complexNthRootsOfTMulActionDeltaHat (N : ℕ+) :
    MulAction deltaHat (ComplexNthRootsOfT N) where
  smul g τ :=
    ⟨deltaHatEquivGalois g τ.val, by
      rw [← map_pow, τ.property]
      have ht : (puiseuxBaseUniformizer (k := ℂ)).val ∈ realLaurentInPuiseux := by
        refine ⟨single (1 : ℤ) (1 : ℝ), ?_⟩
        apply Subtype.ext
        ext q
        change (embDomain _ (RealGround.hahnMapRingHom ℤ Complex.ofRealHom
          (single (1 : ℤ) (1 : ℝ)))).coeff q = (puiseuxRoot (k := ℂ) 1 : HahnSeries ℚ ℂ).coeff q
        have h1 : RealGround.hahnMapRingHom ℤ Complex.ofRealHom (single (1 : ℤ) (1 : ℝ)) =
            single (1 : ℤ) (1 : ℂ) := by
          ext z
          rw [RealGround.hahnMapRingHom_coeff, Complex.ofRealHom_eq_coe]
          by_cases hz : z = 1
          · subst hz; simp [coeff_single_same]
          · simp [coeff_single_of_ne hz]
        rw [h1]
        rfl
      exact (deltaHatEquivGalois g).commutes ⟨(puiseuxBaseUniformizer (k := ℂ)).val, ht⟩⟩
  one_smul τ := by
    apply Subtype.ext
    change deltaHatEquivGalois 1 τ.val = τ.val
    rw [map_one]
    rfl
  mul_smul g₁ g₂ τ := by
    apply Subtype.ext
    change deltaHatEquivGalois (g₁ * g₂) τ.val =
      deltaHatEquivGalois g₁ (deltaHatEquivGalois g₂ τ.val)
    rw [map_mul]
    rfl

@[simp]
theorem complexNthRootsOfT_deltaHat_smul_val (N : ℕ+) (g : deltaHat) (τ : ComplexNthRootsOfT N) :
    (g • τ).val = deltaHatEquivGalois g τ.val := rfl

/-- The `μ̂`-action on the `N`-th roots of `t` in `ℂ⟨⟨t⟩⟩` factors through the projection
`muHatProj N : μ̂ →* μ_N`. -/
theorem remark_3_6_muHat_smul_eq_proj (N : ℕ+) (σ : muHat) (τ : ComplexNthRootsOfT N) :
    σ • τ = (muHatProj N σ) • τ := by
  apply Subtype.ext
  have h := example_2_12_galois_ratio_eq (example_2_12_muHatEquivGalois σ) N τ.val τ.property
  rw [MulEquiv.symm_apply_apply] at h
  have hτ0 : τ.val ≠ 0 := Kummer.puiseux_root_ne_zero τ.property
  change example_2_12_muHatEquivGalois σ τ.val =
    puiseuxConstant ((muHatProj N σ).val : ℂ) * τ.val
  exact (div_eq_iff hτ0).mp h

/-- `μ_N(ℂ)` acts simply transitively on the `N`-th roots of `t` in `ℂ⟨⟨t⟩⟩`. -/
theorem remark_3_6_muN_simply_transitive (N : ℕ+) :
    Nonempty (ComplexNthRootsOfT N) ∧
      ∀ τ₁ τ₂ : ComplexNthRootsOfT N,
        ∃! ζ : rootsOfUnity (N : ℕ) ℂ, ζ • τ₁ = τ₂ := by
  refine ⟨⟨complexCanonicalNthRoot N⟩, fun τ₁ τ₂ => ?_⟩
  obtain ⟨ξ₁, hξ₁⟩ := Kummer.puiseux_root_eq_const_mul_canonical τ₁.property
  obtain ⟨ξ₂, hξ₂⟩ := Kummer.puiseux_root_eq_const_mul_canonical τ₂.property
  refine ⟨ξ₂ * ξ₁⁻¹, ?_, ?_⟩
  · apply Subtype.ext
    rw [complexNthRootsOfT_muN_smul_val, hξ₁, hξ₂, ← mul_assoc, ← map_mul]
    congr 2
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    exact inv_mul_cancel_right₀ ξ₁.val.ne_zero (ξ₂.val : ℂ)
  · intro ζ hζ
    have hval := congrArg Subtype.val hζ
    rw [complexNthRootsOfT_muN_smul_val] at hval
    have hr0 : puiseuxRoot (k := ℂ) N ≠ 0 := puiseuxRoot_ne_zero N
    rw [hξ₁, hξ₂, ← mul_assoc, ← map_mul] at hval
    have hconst := (puiseuxConstant (k := ℂ)).injective (mul_right_cancel₀ hr0 hval)
    apply rootsOfUnity.coe_injective
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [← hconst, mul_inv_cancel_right₀ ξ₁.val.ne_zero]

/-- **Remark 3.6** (first paragraph, first clause).

Formalized as: `muHatProj N : μ̂ →* μ_N` is surjective, the `μ̂`-action on `ComplexNthRootsOfT N`
factors through `muHatProj N`, and the factored `μ_N`-action is simply transitive. -/
theorem remark_3_6_muHat_acts_through_muN (N : ℕ+) :
    Function.Surjective (muHatProj N) ∧
    (∀ (σ : muHat) (τ : ComplexNthRootsOfT N), σ • τ = (muHatProj N σ) • τ) ∧
    Nonempty (ComplexNthRootsOfT N) ∧
    (∀ τ₁ τ₂ : ComplexNthRootsOfT N, ∃! ζ : rootsOfUnity (N : ℕ) ℂ, ζ • τ₁ = τ₂) :=
  ⟨finiteRootProjection_surjective N, remark_3_6_muHat_smul_eq_proj N,
    (remark_3_6_muN_simply_transitive N).1, (remark_3_6_muN_simply_transitive N).2⟩

/-- The `δ̂`-action on `ComplexNthRootsOfT N` extends the `μ̂`-action. -/
theorem remark_3_6_deltaHat_inl_smul (N : ℕ+) (σ : muHat) (τ : ComplexNthRootsOfT N) :
    (deltaHatInl σ) • τ = σ • τ :=
  Subtype.ext (deltaHatEquivGalois_inl_apply σ τ.val)

/-- **Remark 3.6** (first paragraph, second clause).

An `N`-th root `τ` of `t` in `ℂ⟨⟨t⟩⟩` is fixed by `c = deltaHatConj` if and only if `τ` is real
(i.e. lies in `ℝ⟨⟨t⟩⟩ = realPuiseuxInPuiseux`). -/
theorem remark_3_6_conj_fixes_real_iff (N : ℕ+) (τ : ComplexNthRootsOfT N) :
    deltaHatConj • τ = τ ↔ τ.val ∈ realPuiseuxInPuiseux := by
  rw [Subtype.ext_iff, complexNthRootsOfT_deltaHat_smul_val, deltaHatEquivGalois_conj]
  exact puiseuxConj_fixed_iff τ.val

/-! #### Second paragraph of Remark 3.6: ordering on `ℝ⟨⟨t⟩⟩`, roots of `t`, and `Gal(ℝ⟨⟨t⟩⟩ / ℝ((t)))` -/

/-- Canonical linear order on `RealPuiseux = ℝ⟨⟨t⟩⟩`, inherited from the lexicographical order on
`Lex (HahnSeries ℚ ℝ)` (`0 < f ↔ 0 < f.leadingCoeff`). -/
instance realPuiseuxLinearOrder : LinearOrder RealPuiseux :=
  LinearOrder.lift' Dihedral.realPuiseuxToLex Dihedral.realPuiseuxToLex_injective

/-- `RealPuiseux = ℝ⟨⟨t⟩⟩` is a strictly ordered ring (hence ordered field) under its canonical
order. -/
instance realPuiseuxIsStrictOrderedRing : IsStrictOrderedRing RealPuiseux :=
  Function.Injective.isStrictOrderedRing Dihedral.realPuiseuxToLex
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

/-- A real Puiseux series is positive iff its leading coefficient is positive. -/
theorem realPuiseux_pos_iff (f : RealPuiseux) :
    0 < f ↔ 0 < (f : HahnSeries ℚ ℝ).leadingCoeff :=
  (HahnSeries.leadingCoeff_pos_iff (x := Dihedral.realPuiseuxToLex f)).symm

/-- A real Puiseux series is nonnegative iff its leading coefficient is nonnegative. -/
theorem realPuiseux_nonneg_iff (f : RealPuiseux) :
    0 ≤ f ↔ 0 ≤ (f : HahnSeries ℚ ℝ).leadingCoeff :=
  (HahnSeries.leadingCoeff_nonneg_iff (x := Dihedral.realPuiseuxToLex f)).symm

/-- The canonical ordering on `ℝ⟨⟨t⟩⟩` is the unique field ordering on `ℝ⟨⟨t⟩⟩`: an element is
nonnegative if and only if it is a square in `ℝ⟨⟨t⟩⟩`. -/
theorem realPuiseux_nonneg_iff_isSquare (f : RealPuiseux) : 0 ≤ f ↔ IsSquare f := by
  constructor
  · intro hf
    rcases eq_or_lt_of_le hf with rfl | hpos
    · exact ⟨0, (mul_zero 0).symm⟩
    · have hlead_pos : 0 < (f : HahnSeries ℚ ℝ).leadingCoeff := (realPuiseux_pos_iff f).mp hpos
      have hf0 : f ≠ 0 := hpos.ne'
      obtain ⟨n, hn, g, hg⟩ := puiseuxSeries_finite_level f
      have hg0 : g ≠ 0 := by
        intro h0
        apply hf0
        apply Subtype.ext
        rw [← hg, h0, map_zero]
        rfl
      have hlead_g : g.leadingCoeff = (f : HahnSeries ℚ ℝ).leadingCoeff := by
        rw [← hg]
        change g.leadingCoeff = (embDomain _ g).leadingCoeff
        rw [leadingCoeff_eq, leadingCoeff_eq, hahnEmbDomain_order _ g hg0]
        exact embDomain_coeff.symm
      set z : ℤ := g.order
      set a : ℝ := g.leadingCoeff
      have ha_pos : 0 < a := hlead_g.symm ▸ hlead_pos
      have ha0 : a ≠ 0 := ha_pos.ne'
      let u : HahnSeries ℤ ℝ := single (-z) a⁻¹ * g
      have hu : (0 : WithTop ℤ) < (u - 1).orderTop := by
        have hle : ((1 : ℤ) : WithTop ℤ) ≤ (u - 1).orderTop := by
          rw [le_orderTop_iff_forall]
          intro k hk
          rw [coeff_sub, coeff_single_mul]
          have hk0 : k ≤ 0 := Int.lt_add_one_iff.mp (WithTop.coe_lt_coe.mp hk)
          rcases lt_or_eq_of_le hk0 with hlt | rfl
          · have hkz : k - (-z) < z := by linarith
            have hord : ((k - (-z) : ℤ) : WithTop ℤ) < g.orderTop := by
              rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg0]
              exact WithTop.coe_lt_coe.mpr hkz
            rw [coeff_eq_zero_of_lt_orderTop hord, mul_zero,
              HahnSeries.coeff_one, ite_eq_right hlt.ne, sub_zero]
          · rw [zero_sub, neg_neg, ← leadingCoeff_eq, inv_mul_cancel₀ ha0,
              HahnSeries.coeff_one, ite_eq_left rfl, sub_self]
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)) hle
      obtain ⟨w, hw⟩ := Dihedral.laurent_unit_isSquare_of_orderTop_pos hu
      have hg_eq : g = single z a * w ^ 2 := by
        rw [hw]
        change g = single z a * (single (-z) a⁻¹ * g)
        rw [← mul_assoc, single_mul_single, add_neg_cancel, mul_inv_cancel₀ ha0]
        change g = 1 * g
        rw [one_mul]
      let q : ℚ := (z : ℚ) / (2 * (n : ℕ))
      let s : RealPuiseux := puiseuxMonomial q (Real.sqrt a) * laurentToPuiseux hn w
      refine ⟨s, ?_⟩
      have hs : s * s = puiseuxMonomial (q + q) (Real.sqrt a * Real.sqrt a) *
          laurentToPuiseux hn (w ^ 2) := by
        dsimp [s]
        have hm : puiseuxMonomial q (Real.sqrt a) * puiseuxMonomial q (Real.sqrt a) =
            puiseuxMonomial (q + q) (Real.sqrt a * Real.sqrt a) := by
          apply Subtype.ext
          change single q (Real.sqrt a) * single q (Real.sqrt a) = _
          rw [single_mul_single]
          rfl
        rw [sq, map_mul]
        calc
          puiseuxMonomial q (Real.sqrt a) * laurentToPuiseux hn w *
              (puiseuxMonomial q (Real.sqrt a) * laurentToPuiseux hn w)
              = (puiseuxMonomial q (Real.sqrt a) * puiseuxMonomial q (Real.sqrt a)) *
                  (laurentToPuiseux hn w * laurentToPuiseux hn w) := by ring
          _ = puiseuxMonomial (q + q) (Real.sqrt a * Real.sqrt a) *
                (laurentToPuiseux hn w * laurentToPuiseux hn w) := by rw [hm]
      rw [hs, Real.mul_self_sqrt ha_pos.le]
      have hq2 : q + q = (z : ℚ) / (n : ℕ) := by
        dsimp [q]
        have hn0 : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp
        ring
      rw [hq2]
      have hsingle : laurentToPuiseux hn (single z a) = puiseuxMonomial ((z : ℚ) / (n : ℕ)) a := by
        apply Subtype.ext
        change embDomain _ (single z a) = single ((z : ℚ) / (n : ℕ)) a
        rw [embDomain_single]
        rfl
      rw [← hsingle, ← map_mul, ← hg_eq]
      exact (Subtype.ext hg).symm
  · rintro ⟨s, rfl⟩
    exact mul_self_nonneg s

/-- Every element `z` of `ℝ⟨⟨t⟩⟩` is either a square or the negative of a square. -/
theorem realPuiseux_isSquare_or_neg (z : RealPuiseux) : IsSquare z ∨ IsSquare (-z) := by
  rcases le_total 0 z with hz | hz
  · exact Or.inl ((realPuiseux_nonneg_iff_isSquare z).mp hz)
  · exact Or.inr ((realPuiseux_nonneg_iff_isSquare (-z)).mp (neg_nonneg.mpr hz))

/-- In `ℝ⟨⟨t⟩⟩`, `x ≤ y` iff `y - x` is a square. -/
theorem realPuiseux_le_iff_isSquare_sub (x y : RealPuiseux) : x ≤ y ↔ IsSquare (y - x) := by
  rw [← sub_nonneg, realPuiseux_nonneg_iff_isSquare]

namespace Dihedral

theorem le_iff_isSquare_sub_of_total_squares {R : Type*} [CommRing R] (lo : LinearOrder R)
    (hord : @IsStrictOrderedRing R _ lo.toPartialOrder)
    (hsq : ∀ z : R, IsSquare z ∨ IsSquare (-z)) (x y : R) :
    @LE.le R lo.toLE x y ↔ IsSquare (y - x) := by
  let _ : LinearOrder R := lo
  let _ : IsStrictOrderedRing R := hord
  rw [← sub_nonneg]
  constructor
  · intro hz
    rcases hsq (y - x) with h | ⟨s, hs⟩
    · exact h
    · have hle : y - x ≤ 0 := neg_nonneg.mp (hs ▸ mul_self_nonneg s)
      have h0 : y - x = 0 := le_antisymm hle hz
      rw [h0]
      exact ⟨0, (mul_zero 0).symm⟩
  · rintro ⟨s, hs⟩
    rw [hs]
    exact mul_self_nonneg s

end Dihedral

/-- Uniqueness of the field ordering on `ℝ⟨⟨t⟩⟩`: any `LinearOrder` making `RealPuiseux` a
strictly ordered ring coincides with `realPuiseuxLinearOrder`. -/
theorem realPuiseux_order_unique (lo : LinearOrder RealPuiseux)
    (hord : @IsStrictOrderedRing RealPuiseux _ lo.toPartialOrder) (x y : RealPuiseux) :
    @LE.le RealPuiseux lo.toLE x y ↔ @LE.le RealPuiseux realPuiseuxLinearOrder.toLE x y :=
  (Dihedral.le_iff_isSquare_sub_of_total_squares lo hord realPuiseux_isSquare_or_neg x y).trans
    (realPuiseux_le_iff_isSquare_sub x y).symm

/-- Every canonical root `t^{1/N}` in `ℝ⟨⟨t⟩⟩` is strictly positive. -/
theorem puiseuxRoot_real_pos (N : ℕ+) : (0 : RealPuiseux) < puiseuxRoot (k := ℝ) N := by
  rw [realPuiseux_pos_iff, puiseuxRoot_coe, leadingCoeff_of_single]
  exact zero_lt_one

/-- **Remark 3.6** (second paragraph, unique positive `N`-th root of `t` in `ℝ⟨⟨t⟩⟩`).

The unique positive `N`-th root of `t` in `ℝ⟨⟨t⟩⟩` is `puiseuxRoot (k := ℝ) N`. -/
theorem remark_3_6_realPuiseux_unique_pos_root (N : ℕ+) :
    ∃! τ : RealPuiseux,
      0 < τ ∧ τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val := by
  refine ⟨puiseuxRoot (k := ℝ) N, ⟨puiseuxRoot_real_pos N, puiseuxRoot_pow N⟩, ?_⟩
  rintro τ ⟨hτpos, hτpow⟩
  have heq : τ ^ (N : ℕ) = (puiseuxRoot (k := ℝ) N) ^ (N : ℕ) :=
    hτpow.trans (puiseuxRoot_pow N).symm
  rcases lt_trichotomy τ (puiseuxRoot (k := ℝ) N) with hlt | rfl | hgt
  · exact absurd heq (pow_lt_pow_left₀ hlt hτpos.le N.ne_zero).ne
  · rfl
  · exact absurd heq (pow_lt_pow_left₀ hgt (puiseuxRoot_real_pos N).le N.ne_zero).ne'

/-- **Remark 3.6** (second paragraph, unique `N`-th root of `t` in `ℝ⟨⟨t⟩⟩` for odd `N`). -/
theorem remark_3_6_realPuiseux_unique_root_of_odd {N : ℕ+} (hN : Odd (N : ℕ)) :
    ∃! τ : RealPuiseux, τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val := by
  refine ⟨puiseuxRoot (k := ℝ) N, puiseuxRoot_pow N, ?_⟩
  intro τ hτpow
  have htpos : (0 : RealPuiseux) < (puiseuxBaseUniformizer (k := ℝ)).val :=
    puiseuxRoot_real_pos 1
  have hτpos : 0 < τ := by
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · exfalso
      have hpow_neg : τ ^ (N : ℕ) < 0 := hN.pow_neg hneg
      rw [hτpow] at hpow_neg
      exact not_lt_of_gt htpos hpow_neg
    · exfalso
      rw [zero_pow N.ne_zero] at hτpow
      exact htpos.ne hτpow
    · exact hpos
  exact (remark_3_6_realPuiseux_unique_pos_root N).unique ⟨hτpos, hτpow⟩
    ⟨puiseuxRoot_real_pos N, puiseuxRoot_pow N⟩

/-- For even `N`, the `N`-th roots of `t` in `ℝ⟨⟨t⟩⟩` are precisely `± t^{1/N}`. -/
theorem remark_3_6_realPuiseux_roots_of_even {N : ℕ+} (hN : Even (N : ℕ)) (τ : RealPuiseux) :
    τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val ↔
      τ = puiseuxRoot (k := ℝ) N ∨ τ = -puiseuxRoot (k := ℝ) N := by
  constructor
  · intro hτpow
    have hτ0 : τ ≠ 0 := by
      intro h0
      rw [h0, zero_pow N.ne_zero] at hτpow
      exact (puiseuxRoot_real_pos 1).ne hτpow
    have habs_pow : |τ| ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val := by
      rw [hN.pow_abs, hτpow]
    have habs_eq : |τ| = puiseuxRoot (k := ℝ) N :=
      (remark_3_6_realPuiseux_unique_pos_root N).unique ⟨abs_pos.mpr hτ0, habs_pow⟩
        ⟨puiseuxRoot_real_pos N, puiseuxRoot_pow N⟩
    exact eq_or_eq_neg_of_abs_eq habs_eq
  · rintro (rfl | rfl)
    · exact puiseuxRoot_pow N
    · rw [hN.neg_pow]
      exact puiseuxRoot_pow N

/-- **Remark 3.6** (second paragraph, triviality of `Gal(ℝ⟨⟨t⟩⟩ / ℝ((t)))`).

Every `ℝ((t))`-algebra automorphism of `ℝ⟨⟨t⟩⟩` is the identity. -/
theorem remark_3_6_gal_realPuiseux_eq_one
    (σ : RealPuiseux ≃ₐ[puiseuxBaseSubfield ℝ] RealPuiseux) : σ = 1 := by
  apply puiseuxAutomorphism_ext σ 1
  intro N
  let two : ℕ+ := ⟨2, by omega⟩
  have hsq : σ (puiseuxRoot (k := ℝ) N) = (σ (puiseuxRoot (k := ℝ) (N * two))) ^ 2 := by
    change σ (puiseuxRoot (k := ℝ) N) = (σ (puiseuxRoot (k := ℝ) (N * two))) ^ (two : ℕ)
    rw [← map_pow, puiseuxRoot_transition N two]
  have hne : σ (puiseuxRoot (k := ℝ) (N * two)) ≠ 0 :=
    (map_ne_zero σ).mpr (puiseuxRoot_ne_zero (N * two))
  have hpos : 0 < σ (puiseuxRoot (k := ℝ) N) := by
    rw [hsq]
    exact sq_pos_of_ne_zero hne
  have hpow : (σ (puiseuxRoot (k := ℝ) N)) ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val := by
    rw [← map_pow, puiseuxRoot_pow N]
    exact σ.commutes (puiseuxBaseUniformizer (k := ℝ))
  exact (remark_3_6_realPuiseux_unique_pos_root N).unique ⟨hpos, hpow⟩
    ⟨puiseuxRoot_real_pos N, puiseuxRoot_pow N⟩

/-- **Remark 3.6** (`Subsingleton` form): `Gal(ℝ⟨⟨t⟩⟩ / ℝ((t)))` is a trivial (subsingleton)
group. -/
theorem remark_3_6_gal_realPuiseux_trivial :
    Subsingleton (RealPuiseux ≃ₐ[puiseuxBaseSubfield ℝ] RealPuiseux) :=
  ⟨fun σ₁ σ₂ => (remark_3_6_gal_realPuiseux_eq_one σ₁).trans
    (remark_3_6_gal_realPuiseux_eq_one σ₂).symm⟩

/-- **Remark 3.6** (cardinality form): `|Gal(ℝ⟨⟨t⟩⟩ / ℝ((t)))| = 1`. -/
theorem remark_3_6_gal_realPuiseux_card :
    Nat.card (RealPuiseux ≃ₐ[puiseuxBaseSubfield ℝ] RealPuiseux) = 1 := by
  let _ := remark_3_6_gal_realPuiseux_trivial
  exact Nat.card_unique

/-! #### Second paragraph of Remark 3.6: finite real levels `ℝ((t^{1/n}))` for `n` even -/

/-- The finite-denominator real Laurent subfield `ℝ((t^{1/n})) ⊆ ℝ⟨⟨t⟩⟩`, realized as an
`IntermediateField` over `ℝ((t)) = puiseuxBaseSubfield ℝ`.

Formalizes `ℝ((t^{1/n}))` in Remark 3.6. -/
def realPuiseuxLevel (n : ℕ+) : IntermediateField (puiseuxBaseSubfield ℝ) RealPuiseux where
  __ := (laurentToPuiseux (k := ℝ) n.pos).fieldRange
  algebraMap_mem' x := by
    obtain ⟨f, hf⟩ := x.property
    refine ⟨laurentScale n.pos f, ?_⟩
    rw [laurentToPuiseux_scale n.pos f]
    exact hf

/-- The canonical root `t^{1/n}` viewed as an element of `ℝ((t^{1/n})) = realPuiseuxLevel n`. -/
def realPuiseuxLevelRoot (n : ℕ+) : realPuiseuxLevel n :=
  ⟨puiseuxRoot (k := ℝ) n, ⟨single 1 1, rfl⟩⟩

/-- Half of an even positive integer `n`, so that `ℝ((t^{2/n})) = realPuiseuxLevel (halfPNat n hn)`. -/
def halfPNat (n : ℕ+) (hn : Even (n : ℕ)) : ℕ+ :=
  ⟨(n : ℕ) / 2, by
    rcases hn with ⟨m, hm⟩
    have hmpos : 0 < m := by
      have hn0 := n.pos
      omega
    omega⟩

theorem halfPNat_mul_two (n : ℕ+) (hn : Even (n : ℕ)) : halfPNat n hn * ⟨2, by omega⟩ = n := by
  apply Subtype.ext
  change ((n : ℕ) / 2) * 2 = (n : ℕ)
  rcases hn with ⟨m, hm⟩
  omega

/-- The root `t^{2/n} = (t^{1/n})^2` equals `puiseuxRoot (halfPNat n hn)`, confirming that
`realPuiseuxLevel (halfPNat n hn)` is literally `ℝ((t^{2/n}))`. -/
theorem puiseuxRoot_sq_eq_halfPNat {n : ℕ+} (hn : Even (n : ℕ)) :
    puiseuxRoot (k := ℝ) n ^ 2 = puiseuxRoot (k := ℝ) (halfPNat n hn) := by
  have h := puiseuxRoot_transition (k := ℝ) (halfPNat n hn) ⟨2, by omega⟩
  rw [halfPNat_mul_two n hn] at h
  exact h

/-- `ℝ((t^{2/n})) ⊆ ℝ((t^{1/n}))` for `n` even. -/
theorem realPuiseuxLevel_half_le {n : ℕ+} (hn : Even (n : ℕ)) :
    realPuiseuxLevel (halfPNat n hn) ≤ realPuiseuxLevel n := by
  intro x hx
  have hdvd : ((halfPNat n hn : ℕ+) : ℕ) ∣ (n : ℕ) := by
    refine ⟨2, ?_⟩
    exact (congrArg PNat.val (halfPNat_mul_two n hn)).symm
  have hx' : (x : HahnSeries ℚ ℝ) ∈ (laurentToRational (k := ℝ) (halfPNat n hn).pos).fieldRange := by
    rcases hx with ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  have hmem := laurentToRational_level_mono (k := ℝ) (halfPNat n hn).pos n.pos hdvd hx'
  rcases hmem with ⟨g, hg⟩
  exact ⟨g, Subtype.ext hg⟩

namespace Dihedral

/-- Ring isomorphism `HahnSeries ℤ ℝ ≃+* realPuiseuxLevel n` sending `single 1 1 ↦ t^{1/n}`. -/
def laurentEquivRealPuiseuxLevel (n : ℕ+) : HahnSeries ℤ ℝ ≃+* realPuiseuxLevel n :=
  RealGround.ringEquivFieldRange (laurentToPuiseux (k := ℝ) n.pos)

@[simp]
theorem laurentEquivRealPuiseuxLevel_val (n : ℕ+) (g : HahnSeries ℤ ℝ) :
    (laurentEquivRealPuiseuxLevel n g : RealPuiseux) = laurentToPuiseux n.pos g := rfl

@[simp]
theorem laurentEquivRealPuiseuxLevel_single_one (n : ℕ+) :
    laurentEquivRealPuiseuxLevel n (single 1 1) = realPuiseuxLevelRoot n :=
  Subtype.ext rfl

/-- Every element of `ℝ((t^{1/n}))` is a polynomial in `t^{1/n}` with coefficients in `ℝ((t))`. -/
theorem realPuiseuxLevel_eq_sum (n : ℕ+) (x : realPuiseuxLevel n) :
    ∃ b : Fin (n : ℕ) → puiseuxBaseSubfield ℝ,
      x = ∑ j : Fin (n : ℕ),
        (realPuiseuxLevelRoot n) ^ j.val *
          algebraMap (puiseuxBaseSubfield ℝ) (realPuiseuxLevel n) (b j) := by
  obtain ⟨g, hg⟩ := x.property
  refine ⟨fun j =>
    ⟨laurentToPuiseux (k := ℝ) (n := 1) (by omega) (laurentResiduePart n.pos j g),
      ⟨laurentResiduePart n.pos j g, rfl⟩⟩, ?_⟩
  have hdecomp := laurentGrouped_residueParts n.pos g
  apply Subtype.ext
  conv_lhs => rw [← hg, ← hdecomp, laurentGrouped, map_sum]
  rw [AddSubmonoidClass.coe_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, laurentToPuiseux_single n j.val, laurentToPuiseux_scale]
  rfl

/-- Equality on `t^{1/n}` determines any `ℝ((t))`-automorphism of `ℝ((t^{1/n}))`. -/
theorem realPuiseuxLevel_aut_ext {n : ℕ+}
    (σ₁ σ₂ : realPuiseuxLevel n ≃ₐ[puiseuxBaseSubfield ℝ] realPuiseuxLevel n)
    (h : σ₁ (realPuiseuxLevelRoot n) = σ₂ (realPuiseuxLevelRoot n)) : σ₁ = σ₂ := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨b, rfl⟩ := realPuiseuxLevel_eq_sum n x
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_mul, map_pow, map_pow, h, σ₁.commutes, σ₂.commutes]

end Dihedral

/-- **Remark 3.6** (second paragraph, `ℝ((t^{1/n}))` contains `± t^{1/n}` for `n` even).

We prove that both `t^{1/n}` and `-t^{1/n}` belong to `ℝ((t^{1/n}))`, are distinct `n`-th roots of
`t`, and are the only `n`-th roots of `t` in `ℝ((t^{1/n}))`. -/
theorem remark_3_6_even_level_contains_pm_roots {n : ℕ+} (hn : Even (n : ℕ)) :
    puiseuxRoot (k := ℝ) n ∈ realPuiseuxLevel n ∧
    -puiseuxRoot (k := ℝ) n ∈ realPuiseuxLevel n ∧
    puiseuxRoot (k := ℝ) n ≠ -puiseuxRoot (k := ℝ) n ∧
    (puiseuxRoot (k := ℝ) n) ^ (n : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val ∧
    (-puiseuxRoot (k := ℝ) n) ^ (n : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val ∧
    (∀ τ : realPuiseuxLevel n,
      τ.val ^ (n : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val ↔
        τ = realPuiseuxLevelRoot n ∨ τ = -realPuiseuxLevelRoot n) := by
  have hmem : puiseuxRoot (k := ℝ) n ∈ realPuiseuxLevel n := ⟨single 1 1, rfl⟩
  have hne : puiseuxRoot (k := ℝ) n ≠ -puiseuxRoot (k := ℝ) n := by
    intro h
    have hpos := puiseuxRoot_real_pos n
    linarith
  refine ⟨hmem, neg_mem hmem, hne, puiseuxRoot_pow n,
    by rw [hn.neg_pow]; exact puiseuxRoot_pow n, ?_⟩
  intro τ
  rw [remark_3_6_realPuiseux_roots_of_even hn τ.val]
  constructor <;> rintro (h | h)
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h
  · left; exact congrArg Subtype.val h
  · right; exact congrArg Subtype.val h

/-- The sign-flip automorphism `t^{1/n} ↦ -t^{1/n}` of `ℝ((t^{1/n}))` over `ℝ((t))` when `n` is
even.

Formalizes the generator `t^{1/n} ↦ -t^{1/n}` of `Aut(ℝ((t^{1/n})) / ℝ((t)))` in Remark 3.6. -/
def realPuiseuxLevelSignFlip {n : ℕ+} (hn : Even (n : ℕ)) :
    realPuiseuxLevel n ≃ₐ[puiseuxBaseSubfield ℝ] realPuiseuxLevel n where
  __ := ((Dihedral.laurentEquivRealPuiseuxLevel n).symm.trans Dihedral.hahnSignFlip).trans
    (Dihedral.laurentEquivRealPuiseuxLevel n)
  commutes' b := by
    obtain ⟨f, hf⟩ := b.property
    have hb : algebraMap (puiseuxBaseSubfield ℝ) (realPuiseuxLevel n) b =
        Dihedral.laurentEquivRealPuiseuxLevel n (laurentScale n.pos f) := by
      apply Subtype.ext
      change b.val = laurentToPuiseux n.pos (laurentScale n.pos f)
      rw [laurentToPuiseux_scale n.pos f, hf]
    rw [hb]
    change Dihedral.laurentEquivRealPuiseuxLevel n
      (Dihedral.hahnSignFlip
        ((Dihedral.laurentEquivRealPuiseuxLevel n).symm
          (Dihedral.laurentEquivRealPuiseuxLevel n (laurentScale n.pos f)))) = _
    rw [RingEquiv.symm_apply_apply, Dihedral.hahnSignFlip_fixes_scale n.pos hn f]

/-- `realPuiseuxLevelSignFlip` sends `t^{1/n}` to `-t^{1/n}`. -/
@[simp]
theorem realPuiseuxLevelSignFlip_root {n : ℕ+} (hn : Even (n : ℕ)) :
    realPuiseuxLevelSignFlip hn (realPuiseuxLevelRoot n) = -realPuiseuxLevelRoot n := by
  rw [← Dihedral.laurentEquivRealPuiseuxLevel_single_one n]
  change Dihedral.laurentEquivRealPuiseuxLevel n
    (Dihedral.hahnSignFlip
      ((Dihedral.laurentEquivRealPuiseuxLevel n).symm
        (Dihedral.laurentEquivRealPuiseuxLevel n (single 1 1)))) = _
  rw [RingEquiv.symm_apply_apply, Dihedral.hahnSignFlip_single_one, map_neg]

@[simp]
theorem realPuiseuxLevelSignFlip_mul_self {n : ℕ+} (hn : Even (n : ℕ)) :
    realPuiseuxLevelSignFlip hn * realPuiseuxLevelSignFlip hn = 1 := by
  apply Dihedral.realPuiseuxLevel_aut_ext
  change realPuiseuxLevelSignFlip hn (realPuiseuxLevelSignFlip hn (realPuiseuxLevelRoot n)) =
    realPuiseuxLevelRoot n
  rw [realPuiseuxLevelSignFlip_root, map_neg, realPuiseuxLevelSignFlip_root, neg_neg]

theorem realPuiseuxLevelSignFlip_ne_one {n : ℕ+} (hn : Even (n : ℕ)) :
    realPuiseuxLevelSignFlip hn ≠ 1 := by
  intro h
  have hr := congrArg (fun e : realPuiseuxLevel n ≃ₐ[puiseuxBaseSubfield ℝ] realPuiseuxLevel n =>
    (e (realPuiseuxLevelRoot n) : RealPuiseux)) h
  rw [realPuiseuxLevelSignFlip_root] at hr
  exact (remark_3_6_even_level_contains_pm_roots hn).2.2.1 hr.symm

/-- Every `ℝ((t))`-automorphism of `ℝ((t^{1/n}))` (for `n` even) is either `1` or
`realPuiseuxLevelSignFlip hn`. -/
theorem remark_3_6_even_level_aut_eq_one_or_signFlip {n : ℕ+} (hn : Even (n : ℕ))
    (σ : realPuiseuxLevel n ≃ₐ[puiseuxBaseSubfield ℝ] realPuiseuxLevel n) :
    σ = 1 ∨ σ = realPuiseuxLevelSignFlip hn := by
  have hpow : (σ (realPuiseuxLevelRoot n)).val ^ (n : ℕ) =
      (puiseuxBaseUniformizer (k := ℝ)).val := by
    have h1 : (σ (realPuiseuxLevelRoot n)) ^ (n : ℕ) =
        algebraMap (puiseuxBaseSubfield ℝ) (realPuiseuxLevel n) (puiseuxBaseUniformizer (k := ℝ)) := by
      rw [← map_pow]
      have hr : (realPuiseuxLevelRoot n) ^ (n : ℕ) =
          algebraMap (puiseuxBaseSubfield ℝ) (realPuiseuxLevel n) (puiseuxBaseUniformizer (k := ℝ)) :=
        Subtype.ext (puiseuxRoot_pow n)
      rw [hr, σ.commutes]
    exact congrArg Subtype.val h1
  rcases ((remark_3_6_even_level_contains_pm_roots hn).2.2.2.2.2 (σ (realPuiseuxLevelRoot n))).mp
      hpow with hpos | hneg
  · left
    exact Dihedral.realPuiseuxLevel_aut_ext σ 1 hpos
  · right
    exact Dihedral.realPuiseuxLevel_aut_ext σ (realPuiseuxLevelSignFlip hn)
      (hneg.trans (realPuiseuxLevelSignFlip_root hn).symm)

/-- **Remark 3.6** (second paragraph, automorphisms of `ℝ((t^{1/n}))` over `ℝ((t))` for `n` even).

For even `n`:
- `Aut(ℝ((t^{1/n})) / ℝ((t)))` has cardinality `2`,
- `realPuiseuxLevelSignFlip hn` has order `2`, and
- `realPuiseuxLevelSignFlip hn` generates the whole automorphism group. -/
theorem remark_3_6_even_level_aut_order_two {n : ℕ+} (hn : Even (n : ℕ)) :
    Nat.card (realPuiseuxLevel n ≃ₐ[puiseuxBaseSubfield ℝ] realPuiseuxLevel n) = 2 ∧
    orderOf (realPuiseuxLevelSignFlip hn) = 2 ∧
    Subgroup.zpowers (realPuiseuxLevelSignFlip hn) = ⊤ := by
  let equivBool : (realPuiseuxLevel n ≃ₐ[puiseuxBaseSubfield ℝ] realPuiseuxLevel n) ≃ Bool :=
    { toFun := fun σ => if σ = 1 then false else true
      invFun := fun b => if b then realPuiseuxLevelSignFlip hn else 1
      left_inv := fun σ => by
        rcases remark_3_6_even_level_aut_eq_one_or_signFlip hn σ with rfl | rfl
        · simp
        · simp [realPuiseuxLevelSignFlip_ne_one hn]
      right_inv := fun b => by
        cases b
        · simp
        · simp [realPuiseuxLevelSignFlip_ne_one hn] }
  have hcard : Nat.card (realPuiseuxLevel n ≃ₐ[puiseuxBaseSubfield ℝ] realPuiseuxLevel n) = 2 := by
    rw [Nat.card_congr equivBool, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hord : orderOf (realPuiseuxLevelSignFlip hn) = 2 := by
    rw [orderOf_eq_prime_iff (p := 2)]
    refine ⟨?_, realPuiseuxLevelSignFlip_ne_one hn⟩
    rw [sq]
    exact realPuiseuxLevelSignFlip_mul_self hn
  have hgen : Subgroup.zpowers (realPuiseuxLevelSignFlip hn) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    rcases remark_3_6_even_level_aut_eq_one_or_signFlip hn σ with rfl | rfl
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
  exact ⟨hcard, hord, hgen⟩

/-- **Remark 3.6** (second paragraph, fixed field of `t^{1/n} ↦ -t^{1/n}` is `ℝ((t^{2/n}))`).

An element `x ∈ ℝ((t^{1/n}))` is fixed by the sign-flip automorphism `t^{1/n} ↦ -t^{1/n}` if and
only if `x ∈ ℝ((t^{2/n})) = realPuiseuxLevel (halfPNat n hn)`. -/
theorem remark_3_6_even_level_signFlip_fixed_iff {n : ℕ+} (hn : Even (n : ℕ))
    (x : realPuiseuxLevel n) :
    realPuiseuxLevelSignFlip hn x = x ↔ x.val ∈ realPuiseuxLevel (halfPNat n hn) := by
  obtain ⟨g, rfl⟩ := (Dihedral.laurentEquivRealPuiseuxLevel n).surjective x
  have hfix : realPuiseuxLevelSignFlip hn (Dihedral.laurentEquivRealPuiseuxLevel n g) =
      Dihedral.laurentEquivRealPuiseuxLevel n g ↔ Dihedral.hahnSignFlip g = g := by
    change Dihedral.laurentEquivRealPuiseuxLevel n
        (Dihedral.hahnSignFlip
          ((Dihedral.laurentEquivRealPuiseuxLevel n).symm
            (Dihedral.laurentEquivRealPuiseuxLevel n g))) =
        Dihedral.laurentEquivRealPuiseuxLevel n g ↔ _
    rw [RingEquiv.symm_apply_apply]
    exact (Dihedral.laurentEquivRealPuiseuxLevel n).injective.eq_iff
  rw [hfix, Dihedral.hahnSignFlip_fixed_iff]
  change (∀ k : ℤ, g.coeff k ≠ 0 → Even k) ↔
    laurentToPuiseux (k := ℝ) n.pos g ∈ (laurentToPuiseux (k := ℝ) (halfPNat n hn).pos).fieldRange
  have hmem : laurentToPuiseux (k := ℝ) n.pos g ∈
      (laurentToPuiseux (k := ℝ) (halfPNat n hn).pos).fieldRange ↔
      (laurentToRational (k := ℝ) n.pos g).support ⊆
        Set.range (rationalExponentMap (halfPNat n hn : ℕ)) := by
    rw [← laurentToRational_range_iff (k := ℝ) (halfPNat n hn).pos]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, congrArg Subtype.val hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, Subtype.ext hf⟩
  rw [hmem]
  have hn_eq : (n : ℕ) = (halfPNat n hn : ℕ) * 2 :=
    (congrArg PNat.val (halfPNat_mul_two n hn)).symm
  have hm0 : ((halfPNat n hn : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (halfPNat n hn).ne_zero
  have hn0 : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  constructor
  · intro heven q hq
    have hq_range : q ∈ Set.range (rationalExponentMap (n : ℕ)) :=
      (laurentToRational_range_iff (k := ℝ) n.pos _).mp ⟨g, rfl⟩ hq
    obtain ⟨k, rfl⟩ := hq_range
    have hgk : g.coeff k ≠ 0 := by
      have hc : (laurentToRational (k := ℝ) n.pos g).coeff (rationalExponentMap (n : ℕ) k) =
          g.coeff k := embDomain_coeff
      exact hc ▸ hq
    obtain ⟨j, rfl⟩ := heven k hgk
    refine ⟨j, ?_⟩
    change (j : ℚ) / (halfPNat n hn : ℕ) = ((j + j : ℤ) : ℚ) / (n : ℕ)
    rw [hn_eq]
    push_cast
    field_simp
    ring
  · intro hsub k hgk
    have hq : rationalExponentMap (n : ℕ) k ∈ (laurentToRational (k := ℝ) n.pos g).support := by
      have hc : (laurentToRational (k := ℝ) n.pos g).coeff (rationalExponentMap (n : ℕ) k) =
          g.coeff k := embDomain_coeff
      change (laurentToRational (k := ℝ) n.pos g).coeff (rationalExponentMap (n : ℕ) k) ≠ 0
      rwa [hc]
    obtain ⟨j, hj⟩ := hsub hq
    change (j : ℚ) / (halfPNat n hn : ℕ) = (k : ℚ) / (n : ℕ) at hj
    have hcross : (j : ℚ) * (n : ℕ) = (k : ℚ) * (halfPNat n hn : ℕ) :=
      (div_eq_div_iff hm0 hn0).mp hj
    rw [hn_eq] at hcross
    push_cast at hcross
    have hkj : (2 * j : ℚ) = (k : ℚ) := by
      apply mul_right_cancel₀ hm0
      linarith
    have hkjZ : (2 * j : ℤ) = k := by exact_mod_cast hkj
    exact ⟨j, by omega⟩

end Remark36

end MotivicMilnor.Section3
