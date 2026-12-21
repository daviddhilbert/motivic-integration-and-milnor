import MilnorSection3.Milnor.EtaleChart
import MilnorSection3.Theta.RawRealGeometricComparison

/-!
# Section 3 · Truncated arcs, jet varieties `𝒳_m` and `𝒳_m^1`, and scheme-theoretic arcs (§3.4)

Formalization of the truncated-arc varieties `𝒳_m` and `𝒳_m^1` introduced in §3.4 of *Motivic
integration and Milnor fiber* (G. Fichou and Y. Yin):

For each integer `m ≥ 1`, the truncated-arc set `𝒳_m` at `z` consists of morphisms
`φ ∈ X(ℂ[t]/t^{m+1})` with `f(φ) ≡ t^m mod t^{m+1}` and `φ(0) = z`. Endowed with the reduced
structure, it forms the complexification over `ℝ` of the real variety cut out by the same truncated
arc equations, equipped with the `δ_m`-action where `σ ∈ μ_m` acts by `t ↦ σ t` and `c` acts by
complex conjugation. Taking real points yields `𝒳_m^1 = 𝒳_m(ℝ)` in `X(ℝ[t]/t^{m+1})`, giving
`Ξ([𝒳_m]) = [𝒳_m^1]`.

This file constructs, uniformly in a sign parameter `ε ∈ ℝ` (with `ε = 1` for `𝒳_m`, `𝒳_m^1` and
`ε = -1` for the negative truncated arcs):

1. **Uniform jet equations (`JetTuple`, `evalJetPoly`, `IsJetAt`)**: for a polynomial chart
   `C : GermChart`, level `m : ℕ+`, sign `ε : ℝ`, and any commutative `ℝ`-algebra `K`, the jet
   conditions `a_{i,0} = 0`, `F_j(a(s)) ≡ 0 mod s^{m+1}`, and `f(a(s)) ≡ ε s^m mod s^{m+1}` on
   coefficient tuples `a : Fin C.ambient → Fin (m + 1) → K`. Functoriality under `ℝ`-algebra
   homomorphisms (`evalJetPoly_map`) and the scaling law `s ↦ λ s` (`evalJetPoly_scale`) are proved
   uniformly, together with exact agreement with `DiamondIntegral.Section8.Truncation.IsJetX` for
   `K = ℂ` and `ε = 1`.
2. **Real jet variety (`jetVarietyReal`)**: the reduced affine variety over `ℝ` cut out by the
   radical of the real jet ideal `jetIdealReal C m ε` (the unreduced ideal is retained separately),
   together with the identification `jetVarietyRealPointEquiv` of its `ℝ`-points with real jets.
3. **Dihedral jet variety `𝒳_m` (`jetDihedralVariety`, `positiveJetVariety`, `negativeJetVariety`)**:
   constructed as a `δ̂`-invariant reduced closed subvariety of the diagonal dihedral affine space
   `DihedralVariety.diagonalObject (jetWeights C m)` with coordinate weight `k / m` on `a_{i,k}`.
   We prove that its `δ̂`-action factors through `δ_m` (`jetDihedralVariety_action_level_m`), give
   the explicit `μ̂`- and `c`-actions on complex jets (`jetDihedralComplexPointEquiv`), prove that
   its underlying real form is canonically isomorphic to `complexify (jetVarietyReal C m ε)`
   (`jetVarietyRealComplexifyIso`), identify its real points with the real jets
   (`jetDihedralRealPointEquiv`), and establish `Φ([𝒳_m]) = [jetVarietyReal]` and
   `Ξ([𝒳_m]) = Ξ_ℝ([jetVarietyReal])` (`jetDihedralVariety_Xi_clsK`, the paper's
   `Ξ([𝒳_m]) = [𝒳_m^1]`). We also package the corresponding dihedral constructible object
   `jetConstructible` via `DihedralConstructible.immersedObject`.
4. **Scheme-theoretic truncated arcs (`TruncArcRing`, `SchemeTruncatedArcs`)**: for any field `K`
   over `ℝ` (in particular `K = ℝ` or `K = ℂ`), `TruncArcRing K m = K[t]/(t^{m+1})` is shown to be
   a local ring (`TruncArcRing.isLocalRing`). Hence every scheme morphism
   `Spec (K[t]/t^{m+1}) ⟶ X` over `ℝ` whose closed point maps to `z` factors uniquely through the
   affine neighborhood `W` of a certified chart `PresentsGerm g C`, yielding a canonical bijection
   `PresentsGerm.schemeTruncatedArcsEquiv` with the chart jet tuples, equivariant with respect to
   `t ↦ σ_m t` and complex conjugation.

## Namespace conventions

* Auxiliary algebraic, ideal, and scheme-point lemmas live in `MotivicMilnor.Section3.Jets`.
* Paper-level definitions and theorems live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TensorProduct
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2 MotivicMilnor.Section3.EtaleChart
open MotivicMilnor.Section3.Variety.RealPointComparison
open MotivicMilnor.Section3.Variety.AffineRealDescent

namespace MotivicMilnor.Section3

attribute [local instance] Variety.RealPointComparison.coordinateAlgebra
attribute [local instance] Variety.RealPointComparison.affineSpace_isAffine

/-! ### 1. Jet tuples and uniform jet equations -/

/-- A tuple of polynomial arc coefficients `a_{i,k} ∈ K` (`0 ≤ i < n`, `0 ≤ k ≤ m`) representing
the truncated polynomial arc `s ↦ (∑_{k=0}^m a_{i,k} s^k)_i`. -/
abbrev JetTuple (K : Type*) (n : ℕ) (m : ℕ+) : Type _ :=
  Fin n → Fin ((m : ℕ) + 1) → K

/-- The polynomial arc `∑_{k=0}^m a_{i,k} s^k ∈ K[s]` in the `i`-th ambient coordinate. -/
def jetArcPoly {K : Type*} [CommRing K] {n : ℕ} {m : ℕ+}
    (a : JetTuple K n m) (i : Fin n) : Polynomial K :=
  ∑ k : Fin ((m : ℕ) + 1), Polynomial.C (a i k) * Polynomial.X ^ (k : ℕ)

/-- Evaluate a real ambient polynomial `p ∈ ℝ[X_1, …, X_n]` along the polynomial arc
`s ↦ (∑_{k=0}^m a_{i,k} s^k)_i`, yielding a polynomial in `K[s]`. -/
def evalJetPoly {K : Type*} [CommRing K] [Algebra ℝ K] {n : ℕ} {m : ℕ+}
    (p : MvPolynomial (Fin n) ℝ) (a : JetTuple K n m) : Polynomial K :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ K)) (jetArcPoly a) p

/-- Rescaling a jet tuple by `s ↦ λ s`: `a_{i,k} ↦ λ^k a_{i,k}`. -/
def scaleJet {K : Type*} [CommRing K] {n : ℕ} {m : ℕ+}
    (lam : K) (a : JetTuple K n m) : JetTuple K n m :=
  fun i k => lam ^ (k : ℕ) * a i k

/-- The uniform jet equations of §3.4 for a chart `C`, level `m : ℕ+`, sign parameter `ε : ℝ`, and
coefficient `ℝ`-algebra `K`:
`a_{i,0} = 0`, all coefficients of `F_j(a(s))` up to `s^m` vanish, and
`f(a(s)) ≡ ε s^m mod s^{m+1}`. -/
def IsJetAt (C : GermChart) (m : ℕ+) (ε : ℝ) {K : Type*} [CommRing K] [Algebra ℝ K]
    (a : JetTuple K C.ambient m) : Prop :=
  (∀ i : Fin C.ambient, a i 0 = 0) ∧
  (∀ j : Fin C.equations, ∀ l : Fin ((m : ℕ) + 1), (evalJetPoly (C.F j) a).coeff (l : ℕ) = 0) ∧
  (∀ l : Fin (m : ℕ), (evalJetPoly C.f a).coeff (l : ℕ) = 0) ∧
  (evalJetPoly C.f a).coeff (m : ℕ) = algebraMap ℝ K ε

/-- Real jet tuples satisfying the chart jet equations with sign `ε`. -/
abbrev IsRealJet (C : GermChart) (m : ℕ+) (ε : ℝ) (a : JetTuple ℝ C.ambient m) : Prop :=
  IsJetAt C m ε a

/-- Complex jet tuples satisfying the chart jet equations with sign `ε`. -/
abbrev IsComplexJet (C : GermChart) (m : ℕ+) (ε : ℝ) (a : JetTuple ℂ C.ambient m) : Prop :=
  IsJetAt C m ε a

namespace Jets

/-! #### Basic identities for `jetArcPoly`, `evalJetPoly`, and `scaleJet` -/

theorem jetArcPoly_coeff {K : Type*} [CommRing K] {n : ℕ} {m : ℕ+}
    (a : JetTuple K n m) (i : Fin n) (l : ℕ) :
    (jetArcPoly a i).coeff l = if h : l < (m : ℕ) + 1 then a i ⟨l, h⟩ else 0 := by
  unfold jetArcPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hl
  · rw [Finset.sum_eq_single ⟨l, hl⟩]
    · simp
    · intro k _ hne
      have hk : l ≠ (k : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro k _
    have hk : l ≠ (k : ℕ) := fun h => hl (h ▸ k.isLt)
    simp [hk]

@[simp]
theorem jetArcPoly_coeff_fin {K : Type*} [CommRing K] {n : ℕ} {m : ℕ+}
    (a : JetTuple K n m) (i : Fin n) (k : Fin ((m : ℕ) + 1)) :
    (jetArcPoly a i).coeff (k : ℕ) = a i k := by
  rw [jetArcPoly_coeff]
  split_ifs with h
  · rfl
  · exact absurd k.isLt h

theorem jetArcPoly_map {K L : Type*} [CommRing K] [CommRing L] {n : ℕ} {m : ℕ+}
    (φ : K →+* L) (a : JetTuple K n m) (i : Fin n) :
    Polynomial.map φ (jetArcPoly a i) = jetArcPoly (fun j k => φ (a j k)) i := by
  unfold jetArcPoly
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X]

/-- Functoriality of `evalJetPoly` under any `ℝ`-algebra homomorphism `φ : K →ₐ[ℝ] L`. -/
theorem evalJetPoly_map {K L : Type*} [CommRing K] [CommRing L] [Algebra ℝ K] [Algebra ℝ L]
    {n : ℕ} {m : ℕ+} (φ : K →ₐ[ℝ] L) (p : MvPolynomial (Fin n) ℝ) (a : JetTuple K n m) :
    Polynomial.map φ.toRingHom (evalJetPoly p a) = evalJetPoly p (fun i k => φ (a i k)) := by
  unfold evalJetPoly
  change (Polynomial.mapRingHom φ.toRingHom)
      (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ K)) (jetArcPoly a) p) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · apply RingHom.ext
    intro r
    change Polynomial.map φ.toRingHom (Polynomial.C (algebraMap ℝ K r)) =
      Polynomial.C (algebraMap ℝ L r)
    rw [Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  · funext i
    exact jetArcPoly_map φ.toRingHom a i

theorem evalJetPoly_coeff_map {K L : Type*} [CommRing K] [CommRing L] [Algebra ℝ K] [Algebra ℝ L]
    {n : ℕ} {m : ℕ+} (φ : K →ₐ[ℝ] L) (p : MvPolynomial (Fin n) ℝ) (a : JetTuple K n m) (l : ℕ) :
    φ ((evalJetPoly p a).coeff l) = (evalJetPoly p (fun i k => φ (a i k))).coeff l := by
  rw [← evalJetPoly_map φ p a, Polynomial.coeff_map]
  rfl

/-- Functoriality of `evalJetPoly` under any ring homomorphism fixing `ℝ` (such as complex
conjugation `ℂ →+* ℂ`). -/
theorem evalJetPoly_map_ringHom {K L : Type*} [CommRing K] [CommRing L]
    [Algebra ℝ K] [Algebra ℝ L] {n : ℕ} {m : ℕ+}
    (φ : K →+* L) (hφ : φ.comp (algebraMap ℝ K) = algebraMap ℝ L)
    (p : MvPolynomial (Fin n) ℝ) (a : JetTuple K n m) :
    Polynomial.map φ (evalJetPoly p a) = evalJetPoly p (fun i k => φ (a i k)) := by
  let φA : K →ₐ[ℝ] L :=
    { toRingHom := φ
      commutes' := fun r => RingHom.congr_fun hφ r }
  exact evalJetPoly_map φA p a

theorem evalJetPoly_coeff_map_ringHom {K L : Type*} [CommRing K] [CommRing L]
    [Algebra ℝ K] [Algebra ℝ L] {n : ℕ} {m : ℕ+}
    (φ : K →+* L) (hφ : φ.comp (algebraMap ℝ K) = algebraMap ℝ L)
    (p : MvPolynomial (Fin n) ℝ) (a : JetTuple K n m) (l : ℕ) :
    φ ((evalJetPoly p a).coeff l) = (evalJetPoly p (fun i k => φ (a i k))).coeff l := by
  rw [← evalJetPoly_map_ringHom φ hφ p a, Polynomial.coeff_map]

/-- Scaling the variable `s ↦ λ s` multiplies the `l`-th coefficient of a polynomial by `λ^l`. -/
theorem coeff_comp_C_mul_X {K : Type*} [CommRing K] (g : Polynomial K) (lam : K) (l : ℕ) :
    (g.comp (Polynomial.C lam * Polynomial.X)).coeff l = lam ^ l * g.coeff l := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k c =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkl : k = l
    · subst hkl
      simp [mul_comm]
    · have hlk : l ≠ k := fun h => hkl h.symm
      simp [hkl, hlk]

theorem jetArcPoly_scale {K : Type*} [CommRing K] {n : ℕ} {m : ℕ+}
    (lam : K) (a : JetTuple K n m) (i : Fin n) :
    jetArcPoly (scaleJet lam a) i = (jetArcPoly a i).comp (Polynomial.C lam * Polynomial.X) := by
  unfold jetArcPoly scaleJet
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
    ← Polynomial.C_pow, Polynomial.C_mul]
  ring

/-- **Scaling law for `evalJetPoly`**: rescaling `a_{i,k} ↦ λ^k a_{i,k}` substitutes `s ↦ λ s`
into `evalJetPoly p a`. -/
theorem evalJetPoly_scale {K : Type*} [CommRing K] [Algebra ℝ K] {n : ℕ} {m : ℕ+}
    (lam : K) (p : MvPolynomial (Fin n) ℝ) (a : JetTuple K n m) :
    evalJetPoly p (scaleJet lam a) =
      (evalJetPoly p a).comp (Polynomial.C lam * Polynomial.X) := by
  unfold evalJetPoly
  let compHom : Polynomial K →+* Polynomial K :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C lam * Polynomial.X)
  change MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ K)) (jetArcPoly (scaleJet lam a)) p =
    compHom (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ K)) (jetArcPoly a) p)
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r
    simp [compHom]
  · funext i
    exact jetArcPoly_scale lam a i

theorem evalJetPoly_coeff_scale {K : Type*} [CommRing K] [Algebra ℝ K] {n : ℕ} {m : ℕ+}
    (lam : K) (p : MvPolynomial (Fin n) ℝ) (a : JetTuple K n m) (l : ℕ) :
    (evalJetPoly p (scaleJet lam a)).coeff l = lam ^ l * (evalJetPoly p a).coeff l := by
  rw [evalJetPoly_scale, coeff_comp_C_mul_X]

@[simp]
theorem scaleJet_one {K : Type*} [CommRing K] {n : ℕ} {m : ℕ+} (a : JetTuple K n m) :
    scaleJet (1 : K) a = a := by
  funext i k
  simp [scaleJet]

theorem scaleJet_mul {K : Type*} [CommRing K] {n : ℕ} {m : ℕ+}
    (lam₁ lam₂ : K) (a : JetTuple K n m) :
    scaleJet (lam₁ * lam₂) a = scaleJet lam₁ (scaleJet lam₂ a) := by
  funext i k
  simp [scaleJet, mul_pow, mul_assoc]

/-- Rescaling a jet tuple by `λ` with `λ^m = 1` preserves `IsJetAt C m ε`. -/
theorem isJetAt_scale_of_pow_eq_one {K : Type*} [CommRing K] [Algebra ℝ K]
    {C : GermChart} {m : ℕ+} {ε : ℝ} {lam : K} (hlam : lam ^ (m : ℕ) = 1)
    {a : JetTuple K C.ambient m} (ha : IsJetAt C m ε a) :
    IsJetAt C m ε (scaleJet lam a) := by
  rcases ha with ⟨h0, hF, hf_low, hf_top⟩
  refine ⟨fun i => ?_, fun j l => ?_, fun l => ?_, ?_⟩
  · simp [scaleJet, h0 i]
  · rw [evalJetPoly_coeff_scale, hF j l, mul_zero]
  · rw [evalJetPoly_coeff_scale, hf_low l, mul_zero]
  · rw [evalJetPoly_coeff_scale, hlam, one_mul, hf_top]

/-- Rescaling a jet tuple by `λ` with `λ^m = -1` carries `IsJetAt C m ε` to
`IsJetAt C m (-ε)`. -/
theorem isJetAt_scale_of_pow_eq_neg_one {K : Type*} [CommRing K] [Algebra ℝ K]
    {C : GermChart} {m : ℕ+} {ε : ℝ} {lam : K} (hlam : lam ^ (m : ℕ) = -1)
    {a : JetTuple K C.ambient m} (ha : IsJetAt C m ε a) :
    IsJetAt C m (-ε) (scaleJet lam a) := by
  rcases ha with ⟨h0, hF, hf_low, hf_top⟩
  refine ⟨fun i => ?_, fun j l => ?_, fun l => ?_, ?_⟩
  · simp [scaleJet, h0 i]
  · rw [evalJetPoly_coeff_scale, hF j l, mul_zero]
  · rw [evalJetPoly_coeff_scale, hf_low l, mul_zero]
  · rw [evalJetPoly_coeff_scale, hlam, hf_top, map_neg]
    ring

/-- Pushing forward a jet tuple along an `ℝ`-algebra homomorphism preserves `IsJetAt`. -/
theorem isJetAt_map {K L : Type*} [CommRing K] [CommRing L] [Algebra ℝ K] [Algebra ℝ L]
    {C : GermChart} {m : ℕ+} {ε : ℝ} (φ : K →ₐ[ℝ] L)
    {a : JetTuple K C.ambient m} (ha : IsJetAt C m ε a) :
    IsJetAt C m ε (fun i k => φ (a i k)) := by
  rcases ha with ⟨h0, hF, hf_low, hf_top⟩
  refine ⟨fun i => ?_, fun j l => ?_, fun l => ?_, ?_⟩
  · change φ (a i 0) = 0
    rw [h0 i, map_zero]
  · rw [← evalJetPoly_coeff_map, hF j l, map_zero]
  · rw [← evalJetPoly_coeff_map, hf_low l, map_zero]
  · rw [← evalJetPoly_coeff_map, hf_top, φ.commutes]

/-- For an injective `ℝ`-algebra homomorphism `φ : K →ₐ[ℝ] L`, `IsJetAt` reflects along `φ`. -/
theorem isJetAt_map_iff {K L : Type*} [CommRing K] [CommRing L] [Algebra ℝ K] [Algebra ℝ L]
    {C : GermChart} {m : ℕ+} {ε : ℝ} (φ : K →ₐ[ℝ] L) (hinj : Function.Injective φ)
    (a : JetTuple K C.ambient m) :
    IsJetAt C m ε (fun i k => φ (a i k)) ↔ IsJetAt C m ε a := by
  refine ⟨fun h => ?_, isJetAt_map φ⟩
  rcases h with ⟨h0, hF, hf_low, hf_top⟩
  refine ⟨fun i => hinj ?_, fun j l => hinj ?_, fun l => hinj ?_, hinj ?_⟩
  · rw [map_zero]
    exact h0 i
  · rw [evalJetPoly_coeff_map, map_zero]
    exact hF j l
  · rw [evalJetPoly_coeff_map, map_zero]
    exact hf_low l
  · rw [evalJetPoly_coeff_map, φ.commutes]
    exact hf_top

/-- Coefficientwise complex conjugation preserves `IsComplexJet`. -/
theorem isComplexJet_conj_iff (C : GermChart) (m : ℕ+) (ε : ℝ)
    (a : JetTuple ℂ C.ambient m) :
    IsComplexJet C m ε (fun i k => Complex.conjAe (a i k)) ↔ IsComplexJet C m ε a :=
  isJetAt_map_iff Complex.conjAe.toAlgHom Complex.conjAe.injective a

/-- Over `ℂ`, `evalJetPoly` agrees with `DiamondIntegral.Section8.Truncation.jetPoly` on the
complexified polynomial. -/
theorem evalJetPoly_eq_jetPoly {n : ℕ} {m : ℕ+}
    (p : MvPolynomial (Fin n) ℝ) (a : JetTuple ℂ n m) :
    evalJetPoly p a = jetPoly (complexifyPoly p) m a := by
  unfold evalJetPoly jetPoly complexifyPoly jetArcPoly
  rw [MvPolynomial.eval₂_map]

end Jets

/-- For `K = ℂ` and `ε = 1`, `IsComplexJet C m 1` is equivalent to
`DiamondIntegral.Section8.Truncation.IsJetX` on the complexified chart polynomials. -/
theorem isComplexJet_iff_isJetX (C : GermChart) (m : ℕ+) (a : JetTuple ℂ C.ambient m) :
    IsComplexJet C m 1 a ↔
      IsJetX (fun j => complexifyPoly (C.F j)) (complexifyPoly C.f) m a := by
  unfold IsComplexJet IsJetAt IsJetX DiamondIntegral.Section8.Truncation.IsJet
  simp only [Jets.evalJetPoly_eq_jetPoly, map_one]
  constructor
  · rintro ⟨h0, hF, hf_low, hf_top⟩
    refine ⟨⟨h0, fun j hj => hf_low ⟨j, hj⟩, hf_top⟩, fun j l hl =>
      hF j ⟨l, Nat.lt_succ_of_le hl⟩⟩
  · rintro ⟨⟨h0, hf_low, hf_top⟩, hF⟩
    refine ⟨h0, fun j l => hF j l.val (Nat.lt_succ_iff.mp l.isLt),
      fun l => hf_low l.val l.isLt, hf_top⟩

/-! ### 2. Ambient jet coordinates, universal jet polynomials, and defining ideals -/

/-- Total number of jet coordinates `C.ambient * (m + 1)`. -/
abbrev jetCoordDim (C : GermChart) (m : ℕ+) : ℕ :=
  C.ambient * ((m : ℕ) + 1)

/-- Indexing bijection between `(i, k) : Fin C.ambient × Fin (m + 1)` and flat ambient indices
`Fin (jetCoordDim C m)`. -/
abbrev jetCoordEquiv (C : GermChart) (m : ℕ+) :
    Fin C.ambient × Fin ((m : ℕ) + 1) ≃ Fin (jetCoordDim C m) :=
  finProdFinEquiv

/-- Equivalence between `JetTuple K C.ambient m` and flat coordinate tuples
`Fin (jetCoordDim C m) → K`. -/
def jetTupleEquivFun (K : Type*) (C : GermChart) (m : ℕ+) :
    JetTuple K C.ambient m ≃ (Fin (jetCoordDim C m) → K) where
  toFun a u := a ((jetCoordEquiv C m).symm u).1 ((jetCoordEquiv C m).symm u).2
  invFun x i k := x (jetCoordEquiv C m (i, k))
  left_inv a := by
    funext i k
    simp only [Equiv.symm_apply_apply]
  right_inv x := by
    funext u
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- Rational weights of the `μ_m`-action on ambient jet coordinates: coordinate `a_{i,k}` has
weight `k / m` (so `σ ∈ μ̂` acts by `a_{i,k} ↦ σ_m^k a_{i,k}`). -/
def jetWeights (C : GermChart) (m : ℕ+) : Fin (jetCoordDim C m) → ℚ :=
  fun u => (((jetCoordEquiv C m).symm u).2 : ℚ) / (m : ℕ)

@[simp]
theorem jetWeights_apply (C : GermChart) (m : ℕ+) (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) :
    jetWeights C m (jetCoordEquiv C m (i, k)) = (k : ℚ) / (m : ℕ) := by
  simp [jetWeights]

/-- The universal jet tuple of coordinate indeterminates `X_{i,k}` in
`ℝ[X_0, …, X_{jetCoordDim C m - 1}]`. -/
def universalJetTuple (C : GermChart) (m : ℕ+) :
    JetTuple (MvPolynomial (Fin (jetCoordDim C m)) ℝ) C.ambient m :=
  fun i k => MvPolynomial.X (jetCoordEquiv C m (i, k))

/-- Universal real polynomial giving the `l`-th coefficient of `p(∑_{k=0}^m X_{i,k} s^k)`. -/
def jetCoeffPoly (C : GermChart) (m : ℕ+) (p : MvPolynomial (Fin C.ambient) ℝ) (l : ℕ) :
    MvPolynomial (Fin (jetCoordDim C m)) ℝ :=
  (evalJetPoly p (universalJetTuple C m)).coeff l

/-- The generating set of real polynomials cutting out the jet scheme of `(C, m, ε)` in
`𝔸^{jetCoordDim C m}_ℝ` (before taking the radical). -/
def jetEquationSetReal (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Set (MvPolynomial (Fin (jetCoordDim C m)) ℝ) :=
  (Set.range fun i : Fin C.ambient => MvPolynomial.X (jetCoordEquiv C m (i, 0))) ∪
  (Set.range fun jl : Fin C.equations × Fin ((m : ℕ) + 1) =>
      jetCoeffPoly C m (C.F jl.1) (jl.2 : ℕ)) ∪
  (Set.range fun l : Fin (m : ℕ) => jetCoeffPoly C m C.f (l : ℕ)) ∪
  {jetCoeffPoly C m C.f (m : ℕ) - MvPolynomial.C ε}

/-- The (generally nonreduced) real jet ideal `I_{C,m,ε} ⊆ ℝ[X_{i,k}]` generated by the jet
equations `a_{i,0} = 0`, `(F_j(a(s)))_l = 0` (`l ≤ m`), `(f(a(s)))_l = 0` (`l < m`), and
`(f(a(s)))_m = ε`. -/
def jetIdealReal (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Ideal (MvPolynomial (Fin (jetCoordDim C m)) ℝ) :=
  Ideal.span (jetEquationSetReal C m ε)

/-- The (generally nonreduced) complex jet ideal `I_{C,m,ε} · ℂ[X_{i,k}]`. -/
def jetIdealComplex (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Ideal (MvPolynomial (Fin (jetCoordDim C m)) ℂ) :=
  Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) (jetIdealReal C m ε)

/-- Reduced real coordinate algebra `ℝ[X_{i,k}] ⧸ √I_{C,m,ε}` of the real jet variety. -/
abbrev jetCoordRingReal (C : GermChart) (m : ℕ+) (ε : ℝ) : Type :=
  MvPolynomial (Fin (jetCoordDim C m)) ℝ ⧸ (jetIdealReal C m ε).radical

/-- Reduced complex coordinate algebra `ℂ[X_{i,k}] ⧸ √(I_{C,m,ε} · ℂ[X_{i,k}])` of `𝒳_m`. -/
abbrev jetCoordRingComplex (C : GermChart) (m : ℕ+) (ε : ℝ) : Type :=
  MvPolynomial (Fin (jetCoordDim C m)) ℂ ⧸ (jetIdealComplex C m ε).radical

namespace Jets

/-! #### Evaluation of `jetCoeffPoly` and vanishing of `jetIdealReal` / `jetIdealComplex` -/

theorem aeval_jetCoeffPoly {K : Type*} [CommRing K] [Algebra ℝ K]
    (C : GermChart) (m : ℕ+) (p : MvPolynomial (Fin C.ambient) ℝ) (l : ℕ)
    (a : JetTuple K C.ambient m) :
    MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a) (jetCoeffPoly C m p l) =
      (evalJetPoly p a).coeff l := by
  unfold jetCoeffPoly
  rw [evalJetPoly_coeff_map (MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a))]
  have hfun : (fun i k => MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a)
      (universalJetTuple C m i k)) = a := by
    funext i k
    change MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a)
        (MvPolynomial.X (jetCoordEquiv C m (i, k))) = a i k
    rw [MvPolynomial.aeval_X]
    exact congrFun (congrFun ((jetTupleEquivFun K C m).left_inv a) i) k
  rw [hfun]

theorem aeval_jetIdealReal_eq_zero_iff {K : Type*} [CommRing K] [Algebra ℝ K]
    (C : GermChart) (m : ℕ+) (ε : ℝ) (a : JetTuple K C.ambient m) :
    (∀ g ∈ jetIdealReal C m ε, MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a) g = 0) ↔
      IsJetAt C m ε a := by
  let ev : MvPolynomial (Fin (jetCoordDim C m)) ℝ →ₐ[ℝ] K :=
    MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a)
  have hle : (∀ g ∈ jetIdealReal C m ε, ev g = 0) ↔
      jetIdealReal C m ε ≤ RingHom.ker ev.toRingHom := Iff.rfl
  rw [hle, jetIdealReal, Ideal.span_le]
  unfold jetEquationSetReal IsJetAt
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hX : ∀ i : Fin C.ambient, ev (MvPolynomial.X (jetCoordEquiv C m (i, 0))) = a i 0 := by
    intro i
    change MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a)
      (MvPolynomial.X (jetCoordEquiv C m (i, 0))) = a i 0
    rw [MvPolynomial.aeval_X]
    exact congrFun (congrFun ((jetTupleEquivFun K C m).left_inv a) i) 0
  have hC : ∀ (p : MvPolynomial (Fin C.ambient) ℝ) (l : ℕ),
      ev (jetCoeffPoly C m p l) = (evalJetPoly p a).coeff l :=
    fun p l => aeval_jetCoeffPoly C m p l a
  have htop : ev (jetCoeffPoly C m C.f (m : ℕ) - MvPolynomial.C ε) = 0 ↔
      (evalJetPoly C.f a).coeff (m : ℕ) = algebraMap ℝ K ε := by
    rw [map_sub, hC, sub_eq_zero]
    have hε : ev (MvPolynomial.C ε) = algebraMap ℝ K ε := MvPolynomial.aeval_C _ ε
    rw [hε]
  constructor
  · rintro ⟨⟨⟨h0, hF⟩, hf_low⟩, hf_top⟩
    refine ⟨fun i => (hX i).symm.trans (h0 i),
      fun j l => (hC (C.F j) l).symm.trans (hF (j, l)),
      fun l => (hC C.f l).symm.trans (hf_low l),
      htop.mp hf_top⟩
  · rintro ⟨h0, hF, hf_low, hf_top⟩
    refine ⟨⟨⟨fun i => (hX i).trans (h0 i),
      fun ⟨j, l⟩ => (hC (C.F j) l).trans (hF j l)⟩,
      fun l => (hC C.f l).trans (hf_low l)⟩,
      htop.mpr hf_top⟩

theorem aeval_jetIdealReal_radical_eq_zero_iff {K : Type*} [CommRing K] [Algebra ℝ K]
    [IsReduced K] (C : GermChart) (m : ℕ+) (ε : ℝ) (a : JetTuple K C.ambient m) :
    (∀ g ∈ (jetIdealReal C m ε).radical,
      MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a) g = 0) ↔
      IsJetAt C m ε a := by
  rw [← aeval_jetIdealReal_eq_zero_iff C m ε a]
  constructor
  · intro h g hg
    exact h g (Ideal.le_radical hg)
  · intro h g ⟨k, hk⟩
    apply IsReduced.eq_zero (MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun K C m a) g)
    exact ⟨k, by rw [← map_pow, h _ hk]⟩

theorem aeval_complex_jetIdealComplex_eq_zero_iff (C : GermChart) (m : ℕ+) (ε : ℝ)
    (a : JetTuple ℂ C.ambient m) :
    (∀ g ∈ jetIdealComplex C m ε,
      MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a) g = 0) ↔ IsComplexJet C m ε a := by
  have hle :
      (∀ g ∈ jetIdealComplex C m ε,
        MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a) g = 0) ↔
        jetIdealComplex C m ε ≤
          RingHom.ker (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a)).toRingHom :=
    Iff.rfl
  rw [hle, jetIdealComplex, Ideal.map_le_iff_le_comap]
  have hcomp :
      RingHom.ker (MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun ℂ C m a)).toRingHom =
        Ideal.comap (MvPolynomial.map (algebraMap ℝ ℂ))
          (RingHom.ker (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a)).toRingHom) := by
    ext p
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  rw [← hcomp]
  exact aeval_jetIdealReal_eq_zero_iff C m ε a

theorem aeval_complex_jetIdealComplex_radical_eq_zero_iff (C : GermChart) (m : ℕ+) (ε : ℝ)
    (a : JetTuple ℂ C.ambient m) :
    (∀ g ∈ (jetIdealComplex C m ε).radical,
      MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a) g = 0) ↔ IsComplexJet C m ε a := by
  rw [← aeval_complex_jetIdealComplex_eq_zero_iff C m ε a]
  constructor
  · intro h g hg
    exact h g (Ideal.le_radical hg)
  · intro h g ⟨k, hk⟩
    apply IsReduced.eq_zero (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a) g)
    exact ⟨k, by rw [← map_pow, h _ hk]⟩

/-! #### Scaling automorphisms of `ℂ[X_{i,k}]` and invariance of `jetIdealComplex` -/

/-- The `ℂ`-algebra automorphism of `ℂ[X_{i,k}]` sending `X_{i,k} ↦ λ^k X_{i,k}` for `λ : ℂˣ`. -/
def jetPolyScaleHom (C : GermChart) (m : ℕ+) (lam : ℂ) :
    MvPolynomial (Fin (jetCoordDim C m)) ℂ →ₐ[ℂ] MvPolynomial (Fin (jetCoordDim C m)) ℂ :=
  MvPolynomial.aeval (R := ℂ)
    (fun u => MvPolynomial.C (lam ^ (((jetCoordEquiv C m).symm u).2 : ℕ)) * MvPolynomial.X u)

@[simp]
theorem jetPolyScaleHom_X (C : GermChart) (m : ℕ+) (lam : ℂ) (u : Fin (jetCoordDim C m)) :
    jetPolyScaleHom C m lam (MvPolynomial.X u) =
      MvPolynomial.C (lam ^ (((jetCoordEquiv C m).symm u).2 : ℕ)) * MvPolynomial.X u :=
  MvPolynomial.aeval_X _ u

theorem jetPolyScaleHom_X_pair (C : GermChart) (m : ℕ+) (lam : ℂ)
    (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) :
    jetPolyScaleHom C m lam (MvPolynomial.X (jetCoordEquiv C m (i, k))) =
      MvPolynomial.C (lam ^ (k : ℕ)) * MvPolynomial.X (jetCoordEquiv C m (i, k)) := by
  rw [jetPolyScaleHom_X, Equiv.symm_apply_apply]

theorem jetPolyScaleHom_one (C : GermChart) (m : ℕ+) :
    jetPolyScaleHom C m 1 = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro u
  simp [jetPolyScaleHom_X]

theorem jetPolyScaleHom_mul (C : GermChart) (m : ℕ+) (lam₁ lam₂ : ℂ) :
    jetPolyScaleHom C m (lam₁ * lam₂) =
      (jetPolyScaleHom C m lam₁).comp (jetPolyScaleHom C m lam₂) := by
  apply MvPolynomial.algHom_ext
  intro u
  rw [AlgHom.comp_apply, jetPolyScaleHom_X, jetPolyScaleHom_X, map_mul, jetPolyScaleHom_X]
  change MvPolynomial.C ((lam₁ * lam₂) ^ _) * MvPolynomial.X u =
    (jetPolyScaleHom C m lam₁) (algebraMap ℂ _ _) * (MvPolynomial.C (lam₁ ^ _) * MvPolynomial.X u)
  rw [(jetPolyScaleHom C m lam₁).commutes, MvPolynomial.algebraMap_eq, mul_pow,
    ← mul_assoc, ← MvPolynomial.C_mul, mul_comm (lam₂ ^ _)]

/-- The `ℂ`-algebra automorphism `X_{i,k} ↦ λ^k X_{i,k}` for a unit `λ : ℂˣ`. -/
def jetPolyScaleEquiv (C : GermChart) (m : ℕ+) (lam : ℂˣ) :
    MvPolynomial (Fin (jetCoordDim C m)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (jetCoordDim C m)) ℂ :=
  AlgEquiv.ofAlgHom (jetPolyScaleHom C m lam.val) (jetPolyScaleHom C m lam⁻¹.val)
    (by rw [← jetPolyScaleHom_mul, Units.mul_inv, jetPolyScaleHom_one])
    (by rw [← jetPolyScaleHom_mul, Units.inv_mul, jetPolyScaleHom_one])

/-- `jetPolyScaleHom` scales the complexification of `jetCoeffPoly C m p l` by `λ^l`. -/
theorem jetPolyScaleHom_jetCoeffPoly (C : GermChart) (m : ℕ+) (lam : ℂ)
    (p : MvPolynomial (Fin C.ambient) ℝ) (l : ℕ) :
    jetPolyScaleHom C m lam (MvPolynomial.map (algebraMap ℝ ℂ) (jetCoeffPoly C m p l)) =
      MvPolynomial.C (lam ^ l) * MvPolynomial.map (algebraMap ℝ ℂ) (jetCoeffPoly C m p l) := by
  let ιR : MvPolynomial (Fin (jetCoordDim C m)) ℝ →ₐ[ℝ]
      MvPolynomial (Fin (jetCoordDim C m)) ℂ :=
    MvPolynomial.mapAlgHom (Algebra.ofId ℝ ℂ)
  let σR : MvPolynomial (Fin (jetCoordDim C m)) ℂ →ₐ[ℝ]
      MvPolynomial (Fin (jetCoordDim C m)) ℂ :=
    (jetPolyScaleHom C m lam).restrictScalars ℝ
  let X_C : JetTuple (MvPolynomial (Fin (jetCoordDim C m)) ℂ) C.ambient m :=
    fun i k => MvPolynomial.X (jetCoordEquiv C m (i, k))
  have hι : ∀ q, MvPolynomial.map (algebraMap ℝ ℂ) q = ιR q := fun _ => rfl
  rw [hι]
  unfold jetCoeffPoly
  have h1 : ιR ((evalJetPoly p (universalJetTuple C m)).coeff l) =
      (evalJetPoly p X_C).coeff l := by
    rw [evalJetPoly_coeff_map ιR]
    have hfun : (fun i k => ιR (universalJetTuple C m i k)) = X_C := by
      funext i k
      exact MvPolynomial.map_X (algebraMap ℝ ℂ) (jetCoordEquiv C m (i, k))
    rw [hfun]
  rw [h1]
  change σR ((evalJetPoly p X_C).coeff l) = MvPolynomial.C (lam ^ l) * (evalJetPoly p X_C).coeff l
  rw [evalJetPoly_coeff_map σR]
  have hsc : (fun i k => σR (X_C i k)) = scaleJet (MvPolynomial.C lam) X_C := by
    funext i k
    change jetPolyScaleHom C m lam (MvPolynomial.X (jetCoordEquiv C m (i, k))) =
      MvPolynomial.C lam ^ (k : ℕ) * MvPolynomial.X (jetCoordEquiv C m (i, k))
    rw [jetPolyScaleHom_X_pair, MvPolynomial.C_pow]
  rw [hsc, evalJetPoly_coeff_scale, MvPolynomial.C_pow]

/-- When `λ^m = 1`, `jetPolyScaleHom C m λ` maps `jetIdealComplex C m ε` into itself. -/
theorem jetPolyScaleHom_maps_jetIdealComplex_of_pow_one (C : GermChart) (m : ℕ+) (ε : ℝ)
    {lam : ℂ} (hlam : lam ^ (m : ℕ) = 1) :
    Ideal.map (jetPolyScaleHom C m lam).toRingHom (jetIdealComplex C m ε) ≤
      jetIdealComplex C m ε := by
  rw [jetIdealComplex, Ideal.map_map, jetIdealReal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, hg, rfl⟩
  simp only [SetLike.mem_coe, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rcases hg with ((⟨i, rfl⟩ | ⟨⟨j, l⟩, rfl⟩) | ⟨l, rfl⟩) | rfl
  · rw [MvPolynomial.map_X, jetPolyScaleHom_X_pair, Fin.val_zero, pow_zero, map_one, one_mul]
    rw [← MvPolynomial.map_X (algebraMap ℝ ℂ)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
  · rw [jetPolyScaleHom_jetCoeffPoly]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨(j, l), rfl⟩)))))
  · rw [jetPolyScaleHom_jetCoeffPoly]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inr ⟨l, rfl⟩))))
  · rw [RingHom.map_sub (MvPolynomial.map (algebraMap ℝ ℂ)), MvPolynomial.map_C,
      map_sub, jetPolyScaleHom_jetCoeffPoly, hlam, map_one, one_mul]
    have hC : jetPolyScaleHom C m lam (MvPolynomial.C (algebraMap ℝ ℂ ε)) =
        MvPolynomial.C (algebraMap ℝ ℂ ε) :=
      (jetPolyScaleHom C m lam).commutes (algebraMap ℝ ℂ ε)
    rw [hC]
    have hmem : jetCoeffPoly C m C.f (m : ℕ) - MvPolynomial.C ε ∈ jetIdealReal C m ε :=
      Ideal.subset_span (Or.inr rfl)
    have hmap := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℝ ℂ)) hmem
    rw [RingHom.map_sub (MvPolynomial.map (algebraMap ℝ ℂ)), MvPolynomial.map_C] at hmap
    exact hmap

/-- When `λ^m = -1`, `jetPolyScaleHom C m λ` maps `jetIdealComplex C m ε` into
`jetIdealComplex C m (-ε)`. -/
theorem jetPolyScaleHom_maps_jetIdealComplex_of_pow_neg_one (C : GermChart) (m : ℕ+) (ε : ℝ)
    {lam : ℂ} (hlam : lam ^ (m : ℕ) = -1) :
    Ideal.map (jetPolyScaleHom C m lam).toRingHom (jetIdealComplex C m ε) ≤
      jetIdealComplex C m (-ε) := by
  rw [jetIdealComplex, Ideal.map_map, jetIdealReal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, hg, rfl⟩
  simp only [SetLike.mem_coe, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rcases hg with ((⟨i, rfl⟩ | ⟨⟨j, l⟩, rfl⟩) | ⟨l, rfl⟩) | rfl
  · rw [MvPolynomial.map_X, jetPolyScaleHom_X_pair, Fin.val_zero, pow_zero, map_one, one_mul]
    rw [← MvPolynomial.map_X (algebraMap ℝ ℂ)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
  · rw [jetPolyScaleHom_jetCoeffPoly]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨(j, l), rfl⟩)))))
  · rw [jetPolyScaleHom_jetCoeffPoly]
    exact Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inr ⟨l, rfl⟩))))
  · rw [RingHom.map_sub (MvPolynomial.map (algebraMap ℝ ℂ)), MvPolynomial.map_C,
      map_sub, jetPolyScaleHom_jetCoeffPoly, hlam, map_neg, map_one]
    have hC : jetPolyScaleHom C m lam (MvPolynomial.C (algebraMap ℝ ℂ ε)) =
        MvPolynomial.C (algebraMap ℝ ℂ ε) :=
      (jetPolyScaleHom C m lam).commutes (algebraMap ℝ ℂ ε)
    rw [hC]
    have hmem : jetCoeffPoly C m C.f (m : ℕ) - MvPolynomial.C (-ε) ∈ jetIdealReal C m (-ε) :=
      Ideal.subset_span (Or.inr rfl)
    have hmap := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℝ ℂ)) hmem
    have hneg : -(MvPolynomial.map (algebraMap ℝ ℂ) (jetCoeffPoly C m C.f (m : ℕ) - MvPolynomial.C (-ε))) =
        -1 * MvPolynomial.map (algebraMap ℝ ℂ) (jetCoeffPoly C m C.f (m : ℕ)) -
          MvPolynomial.C ((algebraMap ℝ ℂ) ε) := by
      rw [RingHom.map_sub (MvPolynomial.map (algebraMap ℝ ℂ)), MvPolynomial.map_C, map_neg,
        MvPolynomial.C_neg]
      ring
    rw [← hneg]
    exact neg_mem hmap

/-- On `jetWeights C m`, the rational polynomial action `rationalPolynomialAction (-jetWeights C m) η⁻¹`
coincides with `jetPolyScaleHom C m ((muHatProj m η).val : ℂ)`. -/
theorem rationalPolynomialAction_neg_jetWeights_eq (C : GermChart) (m : ℕ+) (η : muHat) :
    (rationalPolynomialAction (fun u => -jetWeights C m u) η⁻¹).toAlgHom =
      jetPolyScaleHom C m ((muHatProj m η).val : ℂ) := by
  apply MvPolynomial.algHom_ext
  intro u
  change rationalPolynomialHom (fun u => -jetWeights C m u) η⁻¹ (MvPolynomial.X u) =
    jetPolyScaleHom C m ((muHatProj m η).val : ℂ) (MvPolynomial.X u)
  rw [rationalPolynomialHom, MvPolynomial.aeval_X, jetPolyScaleHom_X]
  congr 2
  have hneg : -jetWeights C m u =
      ((-(((jetCoordEquiv C m).symm u).2 : ℤ) : ℤ) : ℚ) / (m : ℕ) := by
    unfold jetWeights
    rw [← neg_div, Int.cast_neg, Int.cast_natCast]
  rw [hneg, compatibleRootCharacter_fraction]
  change ((((η⁻¹).val m) ^ (-(((jetCoordEquiv C m).symm u).2 : ℤ) : ℤ) : ℂˣ) : ℂ) =
    ((muHatProj m η).val : ℂ) ^ (((jetCoordEquiv C m).symm u).2 : ℕ)
  have hinv : (η⁻¹).val m = (η.val m)⁻¹ := rfl
  rw [hinv, zpow_neg, inv_zpow, inv_inv, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- Complex conjugation `affineConjRingHom` fixes every real polynomial mapped into `ℂ[X]`. -/
theorem affineConjRingHom_map_real {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    DihedralVariety.DihedralLinearIdeal.affineConjRingHom n (MvPolynomial.map (algebraMap ℝ ℂ) p) =
      MvPolynomial.map (algebraMap ℝ ℂ) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.map_C, DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
    congr 1
    exact Complex.conj_ofReal r
  | add p q hp hq =>
    rw [RingHom.map_add (MvPolynomial.map (algebraMap ℝ ℂ)), map_add, hp, hq]
  | mul_X p i hp =>
    rw [RingHom.map_mul (MvPolynomial.map (algebraMap ℝ ℂ)), MvPolynomial.map_X, map_mul, hp,
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X]

/-- `affineConjRingHom` maps `Ideal.map (map (ℝ → ℂ)) I` into itself for every real ideal `I`. -/
theorem affineConjRingHom_maps_realIdeal {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    Ideal.map (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)
        (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I) ≤
      Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I := by
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro p hp
  change DihedralVariety.DihedralLinearIdeal.affineConjRingHom n
      (MvPolynomial.map (algebraMap ℝ ℂ) p) ∈ Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I
  rw [affineConjRingHom_map_real]
  exact Ideal.mem_map_of_mem _ hp

/-! #### General complexification isomorphism for reduced affine quotients over `ℝ` -/

/-- The `ℂ`-algebra isomorphism `ℂ ⊗[ℝ] ℝ[X_1, …, X_n] ≃ₐ[ℂ] ℂ[X_1, …, X_n]`. -/
def tensorMvPolyEquiv (n : ℕ) :
    (ℂ ⊗[ℝ] MvPolynomial (Fin n) ℝ) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  let inclC : ℂ →ₐ[ℝ] MvPolynomial (Fin n) ℂ :=
    { toRingHom := MvPolynomial.C
      commutes' := fun _ => rfl }
  let inclR : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.mapAlgHom (Algebra.ofId ℝ ℂ)
  let toR : (ℂ ⊗[ℝ] MvPolynomial (Fin n) ℝ) →ₐ[ℝ] MvPolynomial (Fin n) ℂ :=
    Algebra.TensorProduct.lift inclC inclR (fun _ _ => Commute.all _ _)
  let toC : (ℂ ⊗[ℝ] MvPolynomial (Fin n) ℝ) →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    { toRingHom := toR.toRingHom
      commutes' := fun z => by
        change toR (z ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ)) = MvPolynomial.C z
        change inclC z * inclR 1 = MvPolynomial.C z
        rw [map_one, mul_one]
        rfl }
  let invC : MvPolynomial (Fin n) ℂ →ₐ[ℂ] (ℂ ⊗[ℝ] MvPolynomial (Fin n) ℝ) :=
    MvPolynomial.aeval (R := ℂ)
      (fun i => (1 : ℂ) ⊗ₜ[ℝ] (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))
  AlgEquiv.ofAlgHom toC invC
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      have hinv : invC (MvPolynomial.X i) =
          (1 : ℂ) ⊗ₜ[ℝ] (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) :=
        MvPolynomial.aeval_X _ i
      rw [hinv]
      change inclC 1 * inclR (MvPolynomial.X i) = MvPolynomial.X i
      rw [map_one, one_mul]
      exact MvPolynomial.map_X _ i)
    (by
      apply AlgHom.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul z p =>
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        have htmul : toC (z ⊗ₜ[ℝ] p) = MvPolynomial.C z * MvPolynomial.map (algebraMap ℝ ℂ) p := rfl
        rw [htmul, map_mul]
        have hC : invC (MvPolynomial.C z) = z ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ) :=
          invC.commutes z
        have hP : ∀ q : MvPolynomial (Fin n) ℝ,
            invC (MvPolynomial.map (algebraMap ℝ ℂ) q) = (1 : ℂ) ⊗ₜ[ℝ] q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C r =>
            rw [MvPolynomial.map_C]
            have hc := invC.commutes (algebraMap ℝ ℂ r)
            change invC (MvPolynomial.C (algebraMap ℝ ℂ r)) =
              (algebraMap ℝ ℂ r) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ) at hc
            rw [hc]
            change (algebraMap ℝ ℂ r) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ) =
              (1 : ℂ) ⊗ₜ[ℝ] (algebraMap ℝ (MvPolynomial (Fin n) ℝ) r)
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.smul_tmul]
          | add p₁ p₂ hp₁ hp₂ =>
            rw [RingHom.map_add (MvPolynomial.map (algebraMap ℝ ℂ)), map_add, hp₁, hp₂,
              TensorProduct.tmul_add]
          | mul_X p₁ i hp₁ =>
            rw [RingHom.map_mul (MvPolynomial.map (algebraMap ℝ ℂ)), MvPolynomial.map_X, map_mul,
              hp₁]
            have hX : invC (MvPolynomial.X i) =
                (1 : ℂ) ⊗ₜ[ℝ] (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) :=
              MvPolynomial.aeval_X _ i
            rw [hX, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hC, hP p, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add a b ha hb =>
        rw [AlgHom.comp_apply, AlgHom.id_apply] at ha hb ⊢
        rw [map_add, map_add, ha, hb])

theorem tensorMvPolyEquiv_tmul (n : ℕ) (z : ℂ) (p : MvPolynomial (Fin n) ℝ) :
    tensorMvPolyEquiv n (z ⊗ₜ[ℝ] p) =
      MvPolynomial.C z * MvPolynomial.map (algebraMap ℝ ℂ) p :=
  rfl

/-- Real-part projection on `ℂ[X_1, …, X_n]` via `tensorMvPolyEquiv`. -/
def polyRe (n : ℕ) (g : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  tensorReProj (MvPolynomial (Fin n) ℝ) ((tensorMvPolyEquiv n).symm g)

/-- Imaginary-part projection on `ℂ[X_1, …, X_n]` via `tensorMvPolyEquiv`. -/
def polyIm (n : ℕ) (g : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  tensorImProj (MvPolynomial (Fin n) ℝ) ((tensorMvPolyEquiv n).symm g)

theorem complexPoly_eq_re_add_I_im (n : ℕ) (g : MvPolynomial (Fin n) ℂ) :
    g = MvPolynomial.map (algebraMap ℝ ℂ) (polyRe n g) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (polyIm n g) := by
  have h := tensor_eq_re_add_I_im (MvPolynomial (Fin n) ℝ) ((tensorMvPolyEquiv n).symm g)
  have h' := congrArg (tensorMvPolyEquiv n) h
  rw [(tensorMvPolyEquiv n).apply_symm_apply, map_add, tensorMvPolyEquiv_tmul,
    tensorMvPolyEquiv_tmul, map_one, one_mul] at h'
  exact h'

/-- Surjective `ℂ`-algebra homomorphism `ℂ[X] →ₐ[ℂ] ℂ ⊗[ℝ] (ℝ[X] ⧸ I.radical)`. -/
def complexPolyToTensorQuotient {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] (ℂ ⊗[ℝ] (MvPolynomial (Fin n) ℝ ⧸ I.radical)) :=
  MvPolynomial.aeval (R := ℂ)
    (fun i => (1 : ℂ) ⊗ₜ[ℝ] Ideal.Quotient.mk I.radical (MvPolynomial.X i))

theorem complexPolyToTensorQuotient_map_real {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ))
    (p : MvPolynomial (Fin n) ℝ) :
    complexPolyToTensorQuotient I (MvPolynomial.map (algebraMap ℝ ℂ) p) =
      (1 : ℂ) ⊗ₜ[ℝ] Ideal.Quotient.mk I.radical p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.map_C]
    change (complexPolyToTensorQuotient I) (algebraMap ℂ _ (algebraMap ℝ ℂ r)) = _
    rw [(complexPolyToTensorQuotient I).commutes]
    change (algebraMap ℝ ℂ r) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ ⧸ I.radical) =
      (1 : ℂ) ⊗ₜ[ℝ] (algebraMap ℝ (MvPolynomial (Fin n) ℝ ⧸ I.radical) r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add p q hp hq =>
    rw [RingHom.map_add (MvPolynomial.map (algebraMap ℝ ℂ)), map_add, hp, hq,
      RingHom.map_add (Ideal.Quotient.mk I.radical), TensorProduct.tmul_add]
  | mul_X p i hp =>
    rw [RingHom.map_mul (MvPolynomial.map (algebraMap ℝ ℂ)), MvPolynomial.map_X, map_mul, hp,
      RingHom.map_mul (Ideal.Quotient.mk I.radical)]
    have hX : complexPolyToTensorQuotient I (MvPolynomial.X i) =
        (1 : ℂ) ⊗ₜ[ℝ] Ideal.Quotient.mk I.radical (MvPolynomial.X i) :=
      MvPolynomial.aeval_X _ i
    rw [hX, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem complexPolyToTensorQuotient_surjective {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    Function.Surjective (complexPolyToTensorQuotient I) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨ga, rfl⟩ := ha
    obtain ⟨gb, rfl⟩ := hb
    exact ⟨ga + gb, map_add _ _ _⟩
  | tmul z q =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨MvPolynomial.C z * MvPolynomial.map (algebraMap ℝ ℂ) p, ?_⟩
    rw [map_mul, complexPolyToTensorQuotient_map_real]
    have hC : complexPolyToTensorQuotient I (MvPolynomial.C z) =
        z ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ ⧸ I.radical) :=
      (complexPolyToTensorQuotient I).commutes z
    rw [hC, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The kernel of `complexPolyToTensorQuotient I` is precisely `(I · ℂ[X]).radical`. -/
theorem complexPolyToTensorQuotient_ker {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    RingHom.ker (complexPolyToTensorQuotient I).toRingHom =
      (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I).radical := by
  have : IsReduced (MvPolynomial (Fin n) ℝ ⧸ I.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical I)
  have : IsReduced (ℂ ⊗[ℝ] (MvPolynomial (Fin n) ℝ ⧸ I.radical)) :=
    complexTensor_isReduced (MvPolynomial (Fin n) ℝ ⧸ I.radical)
  apply le_antisymm
  · intro g hg
    have hg0 : complexPolyToTensorQuotient I g = 0 := hg
    rw [complexPoly_eq_re_add_I_im n g] at hg0 ⊢
    rw [map_add, map_mul, complexPolyToTensorQuotient_map_real,
      complexPolyToTensorQuotient_map_real] at hg0
    have hI : complexPolyToTensorQuotient I (MvPolynomial.C Complex.I) =
        Complex.I ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ ⧸ I.radical) :=
      (complexPolyToTensorQuotient I).commutes Complex.I
    rw [hI, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at hg0
    have hre : Ideal.Quotient.mk I.radical (polyRe n g) = 0 := by
      have h := congrArg (tensorReProj (MvPolynomial (Fin n) ℝ ⧸ I.radical)) hg0
      rw [map_add, map_zero, tensorReProj_tmul, tensorReProj_tmul] at h
      simpa using h
    have him : Ideal.Quotient.mk I.radical (polyIm n g) = 0 := by
      have h := congrArg (tensorImProj (MvPolynomial (Fin n) ℝ ⧸ I.radical)) hg0
      rw [map_add, map_zero, tensorImProj_tmul, tensorImProj_tmul] at h
      simpa using h
    have hre_mem : polyRe n g ∈ I.radical := Ideal.Quotient.eq_zero_iff_mem.mp hre
    have him_mem : polyIm n g ∈ I.radical := Ideal.Quotient.eq_zero_iff_mem.mp him
    obtain ⟨k₁, hk₁⟩ := hre_mem
    obtain ⟨k₂, hk₂⟩ := him_mem
    refine Ideal.add_mem _ ⟨k₁, ?_⟩ (Ideal.mul_mem_left _ _ ⟨k₂, ?_⟩)
    · rw [← map_pow]
      exact Ideal.mem_map_of_mem _ hk₁
    · rw [← map_pow]
      exact Ideal.mem_map_of_mem _ hk₂
  · intro g ⟨k, hk⟩
    have hle : Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I ≤
        RingHom.ker (complexPolyToTensorQuotient I).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change complexPolyToTensorQuotient I (MvPolynomial.map (algebraMap ℝ ℂ) p) = 0
      rw [complexPolyToTensorQuotient_map_real,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hp), TensorProduct.tmul_zero]
    have hpow : complexPolyToTensorQuotient I (g ^ k) = 0 := hle hk
    rw [map_pow] at hpow
    exact IsReduced.eq_zero (complexPolyToTensorQuotient I g) ⟨k, hpow⟩

theorem complexPolyToTensorQuotient_conj {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ))
    (g : MvPolynomial (Fin n) ℂ) :
    complexPolyToTensorQuotient I (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n g) =
      complexTensorConj (MvPolynomial (Fin n) ℝ ⧸ I.radical)
        (complexPolyToTensorQuotient I g) := by
  rw [complexPoly_eq_re_add_I_im n g]
  rw [map_add, map_mul, affineConjRingHom_map_real, affineConjRingHom_map_real,
    DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
  rw [map_add, map_mul, complexPolyToTensorQuotient_map_real,
    complexPolyToTensorQuotient_map_real]
  rw [map_add, map_mul, complexPolyToTensorQuotient_map_real,
    complexPolyToTensorQuotient_map_real, map_add]
  have hC : ∀ z : ℂ, complexPolyToTensorQuotient I (MvPolynomial.C z) =
      z ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ ⧸ I.radical) := fun z =>
    (complexPolyToTensorQuotient I).commutes z
  rw [hC, hC, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, mul_one, one_mul, complexTensorConj_tmul, complexTensorConj_tmul,
    map_one]

/-- Canonical `ℂ`-algebra isomorphism
`ℂ[X_1, …, X_n] ⧸ (I · ℂ[X]).radical ≃ₐ[ℂ] ℂ ⊗[ℝ] (ℝ[X_1, …, X_n] ⧸ I.radical)`
for any real ideal `I`, intertwining coordinatewise conjugation with `complexTensorConj`. -/
def complexifyQuotientRadicalEquiv {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    (MvPolynomial (Fin n) ℂ ⧸ (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I).radical) ≃ₐ[ℂ]
      (ℂ ⊗[ℝ] (MvPolynomial (Fin n) ℝ ⧸ I.radical)) :=
  (Ideal.quotientEquivAlgOfEq ℂ (complexPolyToTensorQuotient_ker I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (complexPolyToTensorQuotient_surjective I))

theorem complexifyQuotientRadicalEquiv_mk {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ))
    (g : MvPolynomial (Fin n) ℂ) :
    complexifyQuotientRadicalEquiv I
        (Ideal.Quotient.mk (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I).radical g) =
      complexPolyToTensorQuotient I g :=
  rfl

/-- `affineConjRingHom` preserves `(I · ℂ[X]).radical`. -/
theorem affineConjRingHom_maps_radical {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    Ideal.map (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)
        (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I).radical ≤
      (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I).radical := by
  rw [Ideal.map_le_iff_le_comap]
  rintro g ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← map_pow]
  exact affineConjRingHom_maps_realIdeal I (Ideal.mem_map_of_mem _ hk)

/-- The conjugate-linear ring involution on `ℂ[X] ⧸ (I · ℂ[X]).radical` induced by
`affineConjRingHom`. -/
def quotientConjRingHom {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    (MvPolynomial (Fin n) ℂ ⧸ (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I).radical) →+*
      (MvPolynomial (Fin n) ℂ ⧸ (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I).radical) :=
  Ideal.quotientMap _ (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n)
    (Ideal.map_le_iff_le_comap.mp (affineConjRingHom_maps_radical I))

theorem quotientConjRingHom_mk {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ))
    (g : MvPolynomial (Fin n) ℂ) :
    quotientConjRingHom I (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (DihedralVariety.DihedralLinearIdeal.affineConjRingHom n g) :=
  rfl

theorem complexifyQuotientRadicalEquiv_conj {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ))
    (x : MvPolynomial (Fin n) ℂ ⧸ (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) I).radical) :
    complexifyQuotientRadicalEquiv I (quotientConjRingHom I x) =
      complexTensorConj (MvPolynomial (Fin n) ℝ ⧸ I.radical)
        (complexifyQuotientRadicalEquiv I x) := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientConjRingHom_mk, complexifyQuotientRadicalEquiv_mk,
    complexifyQuotientRadicalEquiv_mk]
  exact complexPolyToTensorQuotient_conj I g

/-- Any real algebra `ℝ[X_1, …, X_n] ⧸ I.radical` is reduced and of finite type over `ℝ`. -/
instance jetCoordRingReal_isReduced (C : GermChart) (m : ℕ+) (ε : ℝ) :
    IsReduced (jetCoordRingReal C m ε) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical (jetIdealReal C m ε))

instance jetCoordRingReal_finiteType (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Algebra.FiniteType ℝ (jetCoordRingReal C m ε) :=
  Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ ℝ (jetIdealReal C m ε).radical)
    Ideal.Quotient.mk_surjective

instance jetCoordRingComplex_isReduced (C : GermChart) (m : ℕ+) (ε : ℝ) :
    IsReduced (jetCoordRingComplex C m ε) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical (jetIdealComplex C m ε))

end Jets

/-! ### 3. The real jet variety `jetVarietyReal` -/

attribute [local instance] Jets.jetCoordRingReal_isReduced Jets.jetCoordRingReal_finiteType
  Jets.jetCoordRingComplex_isReduced

/-- The reduced variety over `ℝ` of truncated arcs of `(C, m, ε)` in §3.4:
`Spec (ℝ[X_{i,k}] ⧸ √I_{C,m,ε})`, where `I_{C,m,ε}` is `jetIdealReal C m ε`. -/
def jetVarietyReal (C : GermChart) (m : ℕ+) (ε : ℝ) : Variety.Object ℝ :=
  specVarietyOfRealAlgebra (jetCoordRingReal C m ε)

/-- The positive real jet variety (`ε = 1`) over `ℝ` whose real points are `𝒳_m^1`. -/
abbrev positiveJetVarietyReal (C : GermChart) (m : ℕ+) : Variety.Object ℝ :=
  jetVarietyReal C m 1

/-- The negative real jet variety (`ε = -1`) over `ℝ`. -/
abbrev negativeJetVarietyReal (C : GermChart) (m : ℕ+) : Variety.Object ℝ :=
  jetVarietyReal C m (-1)

theorem jetVarietyReal_isAffine (C : GermChart) (m : ℕ+) (ε : ℝ) :
    IsAffine (jetVarietyReal C m ε).scheme :=
  specVarietyOfRealAlgebra_isAffine (jetCoordRingReal C m ε)

attribute [local instance] jetVarietyReal_isAffine

/-- Canonical bijection between the `ℝ`-rational points of `jetVarietyReal C m ε` and the real
jet tuples `{a : JetTuple ℝ C.ambient m // IsRealJet C m ε a}`. -/
def jetVarietyRealPointEquiv (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Variety.Point (jetVarietyReal C m ε) ≃ {a : JetTuple ℝ C.ambient m // IsRealJet C m ε a} :=
  let toAlg (p : Variety.Point (jetVarietyReal C m ε)) : jetCoordRingReal C m ε →ₐ[ℝ] ℝ :=
    { toRingHom := (Spec.preimage p.val).hom
      commutes' := fun r => by
        have hcat :
            CommRingCat.ofHom (algebraMap ℝ (jetCoordRingReal C m ε)) ≫ Spec.preimage p.val =
              CommRingCat.ofHom (algebraMap ℝ ℝ) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]
          change p.val ≫ (jetVarietyReal C m ε).toBase =
            Spec.map (CommRingCat.ofHom (algebraMap ℝ ℝ))
          rw [p.property]
          exact (Variety.Basic.specMap_algebraMap_self ℝ).symm
        exact congrArg (fun m : CommRingCat.of ℝ ⟶ CommRingCat.of ℝ => m r) hcat }
  let fromAlg (α : jetCoordRingReal C m ε →ₐ[ℝ] ℝ) : Variety.Point (jetVarietyReal C m ε) :=
    ⟨Spec.map (CommRingCat.ofHom α.toRingHom), by
      change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℝ (jetCoordRingReal C m ε))) = 𝟙 (Spec (.of ℝ))
      rw [← Spec.map_comp, ← Variety.Basic.specMap_algebraMap_self ℝ]
      congr 1
      ext r
      exact α.commutes r⟩
  let eAlg : Variety.Point (jetVarietyReal C m ε) ≃ (jetCoordRingReal C m ε →ₐ[ℝ] ℝ) :=
    { toFun := toAlg
      invFun := fromAlg
      left_inv := fun p => Subtype.ext (Spec.map_preimage p.val)
      right_inv := fun α => by
        apply AlgHom.ext
        intro x
        have h : Spec.preimage (Spec.map (CommRingCat.ofHom α.toRingHom)) =
            CommRingCat.ofHom α.toRingHom := Spec.preimage_map _
        exact congrArg (fun m : CommRingCat.of (jetCoordRingReal C m ε) ⟶ CommRingCat.of ℝ => m x) h }
  eAlg.trans
    { toFun := fun α =>
        let a : JetTuple ℝ C.ambient m :=
          fun i k => α (Ideal.Quotient.mk _ (MvPolynomial.X (jetCoordEquiv C m (i, k))))
        ⟨a, (Jets.aeval_jetIdealReal_radical_eq_zero_iff C m ε a).mp fun g hg => by
          have hcomp : α.comp (Ideal.Quotient.mkₐ ℝ (jetIdealReal C m ε).radical) =
              MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun ℝ C m a) := by
            apply MvPolynomial.algHom_ext
            intro u
            simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
            change α (Ideal.Quotient.mk _ (MvPolynomial.X u)) =
              α (Ideal.Quotient.mk _ (MvPolynomial.X
                (jetCoordEquiv C m ((jetCoordEquiv C m).symm u))))
            rw [Equiv.apply_symm_apply]
          rw [← AlgHom.congr_fun hcomp g, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]⟩
      invFun := fun ⟨a, ha⟩ =>
        Ideal.Quotient.liftₐ (jetIdealReal C m ε).radical
          (MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun ℝ C m a))
          (fun g hg => (Jets.aeval_jetIdealReal_radical_eq_zero_iff C m ε a).mpr ha g hg)
      left_inv := fun α => by
        apply AlgHom.ext
        intro x
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
        change MvPolynomial.aeval (R := ℝ) _ g = α (Ideal.Quotient.mk _ g)
        have hcomp : α.comp (Ideal.Quotient.mkₐ ℝ (jetIdealReal C m ε).radical) =
            MvPolynomial.aeval (R := ℝ)
              (jetTupleEquivFun ℝ C m fun i k =>
                α (Ideal.Quotient.mk _ (MvPolynomial.X (jetCoordEquiv C m (i, k))))) := by
          apply MvPolynomial.algHom_ext
          intro u
          simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
          change α (Ideal.Quotient.mk _ (MvPolynomial.X u)) =
            α (Ideal.Quotient.mk _ (MvPolynomial.X
              (jetCoordEquiv C m ((jetCoordEquiv C m).symm u))))
          rw [Equiv.apply_symm_apply]
        exact (AlgHom.congr_fun hcomp g).symm
      right_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        funext i k
        change MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun ℝ C m a)
            (MvPolynomial.X (jetCoordEquiv C m (i, k))) = a i k
        rw [MvPolynomial.aeval_X]
        exact congrFun (congrFun ((jetTupleEquivFun ℝ C m).left_inv a) i) k }

/-! ### 4. The dihedral jet variety `𝒳_m` and its real points `𝒳_m^1` -/

namespace Jets

/-- The closed immersion `Spec (jetCoordRingComplex C m ε) ⟶ (diagonalObject (jetWeights C m)).rot.scheme`. -/
def jetQuotientSpecMap (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Spec (.of (jetCoordRingComplex C m ε)) ⟶
      (DihedralVariety.diagonalObject (jetWeights C m)).rot.scheme :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical))

theorem jetQuotientSpecMap_isClosedImmersion (C : GermChart) (m : ℕ+) (ε : ℝ) :
    IsClosedImmersion (jetQuotientSpecMap C m ε) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The range of `jetQuotientSpecMap C m ε` is `PrimeSpectrum.zeroLocus (jetIdealComplex C m ε)`. -/
theorem jetQuotientSpecMap_range (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Set.range (jetQuotientSpecMap C m ε) =
      PrimeSpectrum.zeroLocus (jetIdealComplex C m ε : Set (MvPolynomial (Fin (jetCoordDim C m)) ℂ)) := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, PrimeSpectrum.zeroLocus_radical]

/-- `PrimeSpectrum.zeroLocus (jetIdealComplex C m ε)` is `δ̂`-invariant inside
`diagonalObject (jetWeights C m)`. -/
theorem jetZeroLocus_invariant (C : GermChart) (m : ℕ+) (ε : ℝ) :
    (DihedralVariety.diagonalObject (jetWeights C m)).Invariant
      (Set.range (jetQuotientSpecMap C m ε)) := by
  rw [jetQuotientSpecMap_range]
  rw [DihedralVariety.Object.invariant_iff]
  constructor
  · intro η p
    change PrimeSpectrum.comap
        (rationalPolynomialAction (fun u => -jetWeights C m u) η⁻¹).toRingEquiv.toRingHom p ∈
        PrimeSpectrum.zeroLocus (jetIdealComplex C m ε : Set _) ↔
      p ∈ PrimeSpectrum.zeroLocus (jetIdealComplex C m ε : Set _)
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    have hpow (θ : muHat) : ((muHatProj m θ).val : ℂ) ^ (m : ℕ) = 1 := by
      have h := (muHatProj m θ).property
      rw [mem_rootsOfUnity] at h
      rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
    have hdir (θ : muHat) (q : PrimeSpectrum (MvPolynomial (Fin (jetCoordDim C m)) ℂ))
        (hq : jetIdealComplex C m ε ≤ q.asIdeal) :
        jetIdealComplex C m ε ≤
          Ideal.comap (rationalPolynomialAction (fun u => -jetWeights C m u) θ⁻¹).toRingEquiv.toRingHom q.asIdeal := by
      rw [← Ideal.map_le_iff_le_comap]
      have heq : (rationalPolynomialAction (fun u => -jetWeights C m u) θ⁻¹).toRingEquiv.toRingHom =
          (jetPolyScaleHom C m ((muHatProj m θ).val : ℂ)).toRingHom :=
        congrArg AlgHom.toRingHom (rationalPolynomialAction_neg_jetWeights_eq C m θ)
      rw [heq]
      exact (jetPolyScaleHom_maps_jetIdealComplex_of_pow_one C m ε (hpow θ)).trans hq
    constructor
    · intro hp
      have hback := hdir η⁻¹
        (PrimeSpectrum.comap
          (rationalPolynomialAction (fun u => -jetWeights C m u) η⁻¹).toRingEquiv.toRingHom p) hp
      change jetIdealComplex C m ε ≤
          Ideal.comap (rationalPolynomialAction (fun u => -jetWeights C m u) η⁻¹⁻¹).toRingEquiv.toRingHom
            (Ideal.comap (rationalPolynomialAction (fun u => -jetWeights C m u) η⁻¹).toRingEquiv.toRingHom
              p.asIdeal) at hback
      rw [Ideal.comap_comap] at hback
      have hid : (rationalPolynomialAction (fun u => -jetWeights C m u) η⁻¹).toRingEquiv.toRingHom.comp
          (rationalPolynomialAction (fun u => -jetWeights C m u) η⁻¹⁻¹).toRingEquiv.toRingHom =
          RingHom.id _ := by
        have := map_mul (rationalPolynomialAction (fun u => -jetWeights C m u)) η⁻¹ η⁻¹⁻¹
        rw [mul_inv_cancel, map_one] at this
        exact congrArg (fun e : _ ≃ₐ[ℂ] _ => e.toRingEquiv.toRingHom) this.symm
      rw [hid, Ideal.comap_id] at hback
      exact hback
    · exact hdir η p
  · intro p
    change PrimeSpectrum.comap (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _) p ∈
        PrimeSpectrum.zeroLocus (jetIdealComplex C m ε : Set _) ↔
      p ∈ PrimeSpectrum.zeroLocus (jetIdealComplex C m ε : Set _)
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    have hdir (q : PrimeSpectrum (MvPolynomial (Fin (jetCoordDim C m)) ℂ))
        (hq : jetIdealComplex C m ε ≤ q.asIdeal) :
        jetIdealComplex C m ε ≤
          Ideal.comap (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _) q.asIdeal := by
      rw [← Ideal.map_le_iff_le_comap]
      exact (affineConjRingHom_maps_realIdeal (jetIdealReal C m ε)).trans hq
    constructor
    · intro hp
      have hback := hdir
        (PrimeSpectrum.comap (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _) p) hp
      change jetIdealComplex C m ε ≤
          Ideal.comap (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _)
            (Ideal.comap (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _) p.asIdeal) at hback
      have hcomp :
          (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m)).comp
            (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m)) =
            RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro z
          simp [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
        · intro u
          simp [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X]
      rw [Ideal.comap_comap, hcomp, Ideal.comap_id] at hback
      exact hback
    · exact hdir p

end Jets

attribute [local instance] Jets.jetQuotientSpecMap_isClosedImmersion

/-- **The truncated-arc dihedral variety `𝒳_m` (for `ε = 1`) and its signed variant (§3.4)**:
constructed as the `δ̂`-invariant reduced closed subvariety
`Spec (ℂ[X_{i,k}] ⧸ √(I_{C,m,ε} · ℂ[X_{i,k}]))` of `DihedralVariety.diagonalObject (jetWeights C m)`.

On complex jets `a_{i,k}`, `σ ∈ μ̂` acts by `a_{i,k} ↦ σ_m^k a_{i,k}` (factoring through `δ_m`)
and `c` acts by coefficientwise complex conjugation. -/
def jetDihedralVariety (C : GermChart) (m : ℕ+) (ε : ℝ) : DihedralVariety.Object :=
  DihedralVariety.invariantImmersedObject
    (DihedralVariety.diagonalObject (jetWeights C m))
    (Jets.jetQuotientSpecMap C m ε)
    (Jets.jetZeroLocus_invariant C m ε)

/-- The positive truncated-arc dihedral variety `𝒳_m` (`ε = 1`) of §3.4. -/
abbrev positiveJetVariety (C : GermChart) (m : ℕ+) : DihedralVariety.Object :=
  jetDihedralVariety C m 1

/-- The negative truncated-arc dihedral variety (`ε = -1`) of §3.4. -/
abbrev negativeJetVariety (C : GermChart) (m : ℕ+) : DihedralVariety.Object :=
  jetDihedralVariety C m (-1)

/-- The `δ̂`-equivariant closed immersion `jetDihedralVariety C m ε ⟶ diagonalObject (jetWeights C m)`. -/
def jetDihedralInclusion (C : GermChart) (m : ℕ+) (ε : ℝ) :
    DihedralVariety.Morphism (jetDihedralVariety C m ε)
      (DihedralVariety.diagonalObject (jetWeights C m)) :=
  DihedralVariety.invariantImmersedInclusion
    (DihedralVariety.diagonalObject (jetWeights C m))
    (Jets.jetQuotientSpecMap C m ε)
    (Jets.jetZeroLocus_invariant C m ε)

theorem jetDihedralInclusion_isClosedImmersion (C : GermChart) (m : ℕ+) (ε : ℝ) :
    IsClosedImmersion (jetDihedralInclusion C m ε).rot.hom :=
  Jets.jetQuotientSpecMap_isClosedImmersion C m ε

instance jetDihedralVariety_isAffine (C : GermChart) (m : ℕ+) (ε : ℝ) :
    IsAffine (jetDihedralVariety C m ε).rot.scheme :=
  inferInstanceAs (IsAffine (Spec (.of (jetCoordRingComplex C m ε))))

/-- The closed subset `V(I_{C,m,ε} · ℂ[X])` inside `diagonalObject (jetWeights C m)`. -/
def jetClosedSet (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Closeds (DihedralVariety.diagonalObject (jetWeights C m)).rot.scheme :=
  ⟨PrimeSpectrum.zeroLocus (jetIdealComplex C m ε : Set _),
    PrimeSpectrum.isClosed_zeroLocus _⟩

theorem jetClosedSet_invariant (C : GermChart) (m : ℕ+) (ε : ℝ) :
    (DihedralVariety.diagonalObject (jetWeights C m)).Invariant (jetClosedSet C m ε : Set _) := by
  change (DihedralVariety.diagonalObject (jetWeights C m)).Invariant
      (PrimeSpectrum.zeroLocus (jetIdealComplex C m ε : Set _))
  rw [← Jets.jetQuotientSpecMap_range C m ε]
  exact Jets.jetZeroLocus_invariant C m ε

/-- `jetDihedralVariety C m ε` is canonically isomorphic (as a dihedral variety) to
`DihedralVariety.closedObject (diagonalObject (jetWeights C m)) (jetClosedSet C m ε) _`. -/
def jetDihedralVarietyIsoClosedObject (C : GermChart) (m : ℕ+) (ε : ℝ) :
    DihedralVariety.Iso (jetDihedralVariety C m ε)
      (DihedralVariety.closedObject (DihedralVariety.diagonalObject (jetWeights C m))
        (jetClosedSet C m ε) (jetClosedSet_invariant C m ε)) :=
  letI : IsClosedImmersion (jetDihedralInclusion C m ε).rot.hom :=
    jetDihedralInclusion_isClosedImmersion C m ε
  letI : IsClosedImmersion (DihedralVariety.closedInclusion
      (DihedralVariety.diagonalObject (jetWeights C m))
      (jetClosedSet C m ε) (jetClosedSet_invariant C m ε)).rot.hom :=
    DihedralVariety.closedInclusion_isClosedImmersion _ _ _
  DihedralVariety.immersionIso (jetDihedralInclusion C m ε)
    (DihedralVariety.closedInclusion _ (jetClosedSet C m ε) (jetClosedSet_invariant C m ε))
    (by
      change Set.range (Jets.jetQuotientSpecMap C m ε) = Set.range (reducedClosedInclusion _)
      rw [Jets.jetQuotientSpecMap_range, reducedClosedInclusion_range]
      rfl)

/-- **Good `δ̂`-action at level `m` (§3.4)**: the `δ̂`-action on `jetDihedralVariety C m ε` factors
through the finite dihedral group `δ_m` (`deltaHatProj m`). -/
theorem jetDihedralVariety_action_level_m (C : GermChart) (m : ℕ+) (ε : ℝ) :
    ∃ ρ : deltaN m →* Aut (jetDihedralVariety C m ε).rot.scheme,
      (jetDihedralVariety C m ε).action = ρ.comp (deltaHatProj m) := by
  let q := jetWeights C m
  let w : Fin (jetCoordDim C m) → ℤ := fun u => (((jetCoordEquiv C m).symm u).2 : ℤ)
  have hq : q = fun u => (w u : ℚ) / (m : ℕ) := by
    funext u
    simp only [q, w, jetWeights, Int.cast_natCast]
  let S := (DihedralVariety.diagonalObject q).rot.scheme
  let σ : Aut S := (DihedralVariety.diagonalObject q).sigma
  have hσ_sq : σ * σ = 1 := (DihedralVariety.diagonalObject q).real.sq
  let ρ_rot : rootsOfUnity (m : ℕ) ℂ →* Aut S :=
    algebraSpecAction (finiteDiagonalAlgebraAction m (fun u => -w u))
  have hrot : (DihedralVariety.diagonalObject q).rot.action =
      ρ_rot.comp (finiteRootProjection m) := by
    change (rationalAffineObject q).action = _
    rw [hq]
    exact rationalAffineObject_common_level m w
  let ρ_gal : (ℂ ≃ₐ[ℝ] ℂ) →* Aut S :=
    DihedralVariety.DihedralObject.galComplexInvolutionAction σ hσ_sq
  have hcompat : ∀ g : ℂ ≃ₐ[ℝ] ℂ,
      (MonoidHom.comp ρ_rot (galComplexInvAction (rootsOfUnity (m : ℕ) ℂ) g).toMonoidHom) =
        (MulAut.conj (ρ_gal g)).toMonoidHom.comp ρ_rot := by
    intro g
    apply MonoidHom.ext
    intro ζ
    rcases Dihedral.galComplex_eq_one_or_conj g with rfl | rfl
    · simp [ρ_gal]
    · obtain ⟨η, rfl⟩ := finiteRootProjection_surjective m ζ
      have hinv : σ * (DihedralVariety.diagonalObject q).rot.action η * σ =
          (DihedralVariety.diagonalObject q).rot.action η⁻¹ :=
        (DihedralVariety.diagonalObject q).sigma_inversion η
      have hη : (DihedralVariety.diagonalObject q).rot.action η =
          ρ_rot (finiteRootProjection m η) :=
        congrArg (fun f : muHat →* Aut S => f η) hrot
      have hηinv : (DihedralVariety.diagonalObject q).rot.action η⁻¹ =
          ρ_rot (finiteRootProjection m η)⁻¹ := by
        have h := congrArg (fun f : muHat →* Aut S => f η⁻¹) hrot
        simpa only [MonoidHom.comp_apply, map_inv] using h
      have hgal : ρ_gal Complex.conjAe = σ :=
        DihedralVariety.DihedralObject.galComplexInvolutionAction_conjAe σ hσ_sq
      have hinv_s : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ_sq
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have hgc : galComplexInvAction (rootsOfUnity (m : ℕ) ℂ) Complex.conjAe
          (finiteRootProjection m η) = (finiteRootProjection m η)⁻¹ := by
        simp [galComplexInvAction, Dihedral.complexConjAe_ne_one]
      rw [hgc, hgal, hinv_s, ← hη, ← hηinv]
      exact hinv.symm
  let ρ_amb : deltaN m →* Aut S :=
    SemidirectProduct.lift ρ_rot ρ_gal hcompat
  have h_amb : (DihedralVariety.diagonalObject q).action = ρ_amb.comp (deltaHatProj m) := by
    apply MonoidHom.ext
    intro g
    rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
    · rw [DihedralVariety.Object.action_inl, MonoidHom.comp_apply, deltaHatProj_inl]
      have hlift : ρ_amb (deltaNInl m (muHatProj m η)) = ρ_rot (muHatProj m η) :=
        SemidirectProduct.lift_inl ρ_rot ρ_gal hcompat (muHatProj m η)
      rw [hlift, DihedralVariety.DihedralObject.muHatProj_eq_finiteRootProjection]
      exact congrArg (fun f : muHat →* Aut S => f η) hrot
    · rw [map_mul, DihedralVariety.Object.action_inl, DihedralVariety.Object.action_conj,
        MonoidHom.comp_apply, map_mul, deltaHatProj_inl, deltaHatProj_conj, map_mul ρ_amb]
      have hlift1 : ρ_amb (deltaNInl m (muHatProj m η)) = ρ_rot (muHatProj m η) :=
        SemidirectProduct.lift_inl ρ_rot ρ_gal hcompat (muHatProj m η)
      have hlift2 : ρ_amb (deltaNConj m) = ρ_gal Complex.conjAe :=
        SemidirectProduct.lift_inr ρ_rot ρ_gal hcompat Complex.conjAe
      have hgal : ρ_gal Complex.conjAe = σ :=
        DihedralVariety.DihedralObject.galComplexInvolutionAction_conjAe σ hσ_sq
      have hη : (DihedralVariety.diagonalObject q).rot.action η =
          ρ_rot (finiteRootProjection m η) :=
        congrArg (fun f : muHat →* Aut S => f η) hrot
      rw [hlift1, hlift2, DihedralVariety.DihedralObject.muHatProj_eq_finiteRootProjection, hgal]
      exact congrArg (· * σ) hη
  have hInvN : ∀ (g : deltaN m) (z : (DihedralVariety.diagonalObject q).rot.scheme),
      schemePointAction ρ_amb g z ∈ Set.range (Jets.jetQuotientSpecMap C m ε) ↔
        z ∈ Set.range (Jets.jetQuotientSpecMap C m ε) := by
    intro g z
    obtain ⟨gHat, rfl⟩ := DihedralVariety.DihedralObject.deltaHatProj_surjective m g
    have hh := Jets.jetZeroLocus_invariant C m ε gHat z
    rw [h_amb] at hh
    exact hh
  have : AlgebraicGeometry.IsReduced (jetDihedralVariety C m ε).rot.scheme :=
    (jetDihedralVariety C m ε).rot.reduced
  refine ⟨reducedImmersionSchemeAction (Jets.jetQuotientSpecMap C m ε) ρ_amb hInvN, ?_⟩
  apply MonoidHom.ext
  intro g
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply (cancel_mono (Jets.jetQuotientSpecMap C m ε)).mp
  change ((DihedralVariety.invariantImmersedObject (DihedralVariety.diagonalObject q)
      (Jets.jetQuotientSpecMap C m ε) (Jets.jetZeroLocus_invariant C m ε)).action g).asIso.hom ≫
      Jets.jetQuotientSpecMap C m ε = _
  rw [DihedralVariety.invariantImmersedObject_action,
    DihedralVariety.DihedralImmersions.restrictedDeltaHatAction_fac,
    MonoidHom.comp_apply, reducedImmersionSchemeAction_fac, h_amb]
  rfl

/-! #### Complex points of `jetDihedralVariety` and explicit `δ̂`-action -/

/-- Canonical bijection between the complex points `(jetDihedralVariety C m ε)(ℂ)` and the complex
jet tuples `{a : JetTuple ℂ C.ambient m // IsComplexJet C m ε a}`. -/
def jetDihedralComplexPointEquiv (C : GermChart) (m : ℕ+) (ε : ℝ) :
    (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ) ≃
      {a : JetTuple ℂ C.ambient m // IsComplexJet C m ε a} :=
  let toAlg (p : (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ)) :
      jetCoordRingComplex C m ε →ₐ[ℂ] ℂ :=
    { toRingHom := (Spec.preimage p.val).hom
      commutes' := fun z => by
        have hcat :
            CommRingCat.ofHom (algebraMap ℂ (jetCoordRingComplex C m ε)) ≫ Spec.preimage p.val =
              CommRingCat.ofHom (algebraMap ℂ ℂ) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]
          have hp : p.val ≫ (jetDihedralVariety C m ε).rot.toC =
              Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := p.property
          have htoC : (jetDihedralVariety C m ε).rot.toC =
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (jetCoordRingComplex C m ε))) := by
            change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (jetCoordDim C m)) ℂ))) = _
            rw [← Spec.map_comp]
            rfl
          rw [← htoC]
          exact hp
        exact congrArg (fun m : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => m z) hcat }
  let fromAlg (α : jetCoordRingComplex C m ε →ₐ[ℂ] ℂ) :
      (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ) :=
    ⟨Spec.map (CommRingCat.ofHom α.toRingHom), by
      change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (jetCoordDim C m)) ℂ)))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext z
      exact α.commutes z⟩
  let eAlg : (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ) ≃
      (jetCoordRingComplex C m ε →ₐ[ℂ] ℂ) :=
    { toFun := toAlg
      invFun := fromAlg
      left_inv := fun p => Subtype.ext (Spec.map_preimage p.val)
      right_inv := fun α => by
        apply AlgHom.ext
        intro x
        have h := Spec.preimage_map (CommRingCat.ofHom α.toRingHom)
        exact congrArg
          (fun m : CommRingCat.of (jetCoordRingComplex C m ε) ⟶ CommRingCat.of ℂ => m x) h }
  eAlg.trans
    { toFun := fun α =>
        let a : JetTuple ℂ C.ambient m :=
          fun i k => α (Ideal.Quotient.mk _ (MvPolynomial.X (jetCoordEquiv C m (i, k))))
        ⟨a, (Jets.aeval_complex_jetIdealComplex_radical_eq_zero_iff C m ε a).mp fun g hg => by
          have hcomp : α.comp (Ideal.Quotient.mkₐ ℂ (jetIdealComplex C m ε).radical) =
              MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a) := by
            apply MvPolynomial.algHom_ext
            intro u
            simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
            change α (Ideal.Quotient.mk _ (MvPolynomial.X u)) =
              α (Ideal.Quotient.mk _ (MvPolynomial.X
                (jetCoordEquiv C m ((jetCoordEquiv C m).symm u))))
            rw [Equiv.apply_symm_apply]
          rw [← AlgHom.congr_fun hcomp g, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]⟩
      invFun := fun ⟨a, ha⟩ =>
        Ideal.Quotient.liftₐ (jetIdealComplex C m ε).radical
          (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a))
          (fun g hg => (Jets.aeval_complex_jetIdealComplex_radical_eq_zero_iff C m ε a).mpr ha g hg)
      left_inv := fun α => by
        apply AlgHom.ext
        intro x
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hcomp : α.comp (Ideal.Quotient.mkₐ ℂ (jetIdealComplex C m ε).radical) =
            MvPolynomial.aeval (R := ℂ)
              (jetTupleEquivFun ℂ C m fun i k =>
                α (Ideal.Quotient.mk _ (MvPolynomial.X (jetCoordEquiv C m (i, k))))) := by
          apply MvPolynomial.algHom_ext
          intro u
          simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
          change α (Ideal.Quotient.mk _ (MvPolynomial.X u)) =
            α (Ideal.Quotient.mk _ (MvPolynomial.X
              (jetCoordEquiv C m ((jetCoordEquiv C m).symm u))))
          rw [Equiv.apply_symm_apply]
        exact (AlgHom.congr_fun hcomp g).symm
      right_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        funext i k
        change MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a)
            (MvPolynomial.X (jetCoordEquiv C m (i, k))) = a i k
        rw [MvPolynomial.aeval_X]
        exact congrFun (congrFun ((jetTupleEquivFun ℂ C m).left_inv a) i) k }

/-- Compatibility of `jetDihedralComplexPointEquiv` with the closed immersion into
`diagonalObject (jetWeights C m)`: composing with `jetDihedralInclusion` flattens the jet tuple. -/
theorem jetDihedralComplexPointEquiv_inclusion (C : GermChart) (m : ℕ+) (ε : ℝ)
    (p : (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ)) :
    DihedralVariety.diagonalComplexPointEquiv (jetWeights C m)
        ⟨p.val ≫ (jetDihedralInclusion C m ε).rot.hom, by
          change (p.val ≫ (jetDihedralInclusion C m ε).rot.hom) ≫
              (DihedralVariety.diagonalObject (jetWeights C m)).rot.toC = _
          rw [Category.assoc, (jetDihedralInclusion C m ε).rot.overC]
          exact p.property⟩ =
      jetTupleEquivFun ℂ C m (jetDihedralComplexPointEquiv C m ε p).val := by
  let a := (jetDihedralComplexPointEquiv C m ε p).val
  let liftA : jetCoordRingComplex C m ε →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ (jetIdealComplex C m ε).radical
      (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a))
      (fun g hg => (Jets.aeval_complex_jetIdealComplex_radical_eq_zero_iff C m ε a).mpr
        (jetDihedralComplexPointEquiv C m ε p).property g hg)
  have hp : p.val = Spec.map (CommRingCat.ofHom liftA.toRingHom) := by
    have h := (jetDihedralComplexPointEquiv C m ε).symm_apply_apply p
    exact (congrArg Subtype.val h).symm
  have hcomp : p.val ≫ (jetDihedralInclusion C m ε).rot.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun ℂ C m a)).toRingHom) := by
    rw [hp]
    have hinc : (jetDihedralInclusion C m ε).rot.hom =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) := rfl
    rw [hinc, ← Spec.map_comp]
    congr 1
  have hpt : (⟨p.val ≫ (jetDihedralInclusion C m ε).rot.hom, by
        change (p.val ≫ (jetDihedralInclusion C m ε).rot.hom) ≫
            (DihedralVariety.diagonalObject (jetWeights C m)).rot.toC = _
        rw [Category.assoc, (jetDihedralInclusion C m ε).rot.overC]
        exact p.property⟩ :
        (DihedralVariety.diagonalObject (jetWeights C m)).toRealForm.X.Point (K := ℂ)) =
      (DihedralVariety.diagonalComplexPointEquiv (jetWeights C m)).symm
        (jetTupleEquivFun ℂ C m a) :=
    Subtype.ext hcomp
  rw [hpt, (DihedralVariety.diagonalComplexPointEquiv (jetWeights C m)).apply_symm_apply]

/-- **Explicit `μ̂`-action on `𝒳_m`**: an element `σ ∈ μ̂` acts on a complex jet `a` by
`a_{i,k} ↦ σ_m^k a_{i,k}`. -/
theorem jetDihedralComplexPointEquiv_actionPoint_inl (C : GermChart) (m : ℕ+) (ε : ℝ)
    (σ : muHat) (p : (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ)) :
    (jetDihedralComplexPointEquiv C m ε
        ((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p)).val =
      scaleJet ((muHatProj m σ).val : ℂ) (jetDihedralComplexPointEquiv C m ε p).val := by
  let q := jetWeights C m
  let inc := jetDihedralInclusion C m ε
  let pAmb : (DihedralVariety.diagonalObject q).toRealForm.X.Point (K := ℂ) :=
    ⟨p.val ≫ inc.rot.hom, by
      change (p.val ≫ inc.rot.hom) ≫ (DihedralVariety.diagonalObject q).rot.toC = _
      rw [Category.assoc, inc.rot.overC]
      exact p.property⟩
  have h1 := jetDihedralComplexPointEquiv_inclusion C m ε
    ((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p)
  have h2 : (⟨((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p).val ≫ inc.rot.hom, by
        change (((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p).val ≫ inc.rot.hom) ≫
            (DihedralVariety.diagonalObject q).rot.toC = _
        rw [Category.assoc, inc.rot.overC]
        exact ((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p).property⟩ :
        (DihedralVariety.diagonalObject q).toRealForm.X.Point (K := ℂ)) =
      (DihedralVariety.diagonalObject q).actionPoint (deltaHatInl σ) pAmb := by
    apply Subtype.ext
    change ((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p).val ≫ inc.rot.hom =
      ((DihedralVariety.diagonalObject q).actionPoint (deltaHatInl σ) pAmb).val
    rw [DihedralVariety.Object.actionPoint_inl_val, DihedralVariety.Object.actionPoint_inl_val,
      Category.assoc, inc.rot.equivariant σ, ← Category.assoc]
  rw [h2] at h1
  funext i k
  have hval := congrFun h1 (jetCoordEquiv C m (i, k))
  have hflat : jetTupleEquivFun ℂ C m
      (jetDihedralComplexPointEquiv C m ε
        ((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p)).val
      (jetCoordEquiv C m (i, k)) =
      (jetDihedralComplexPointEquiv C m ε
        ((jetDihedralVariety C m ε).actionPoint (deltaHatInl σ) p)).val i k :=
    congrFun (congrFun ((jetTupleEquivFun ℂ C m).left_inv _) i) k
  rw [hflat] at hval
  rw [← hval]
  have hact := DihedralVariety.diagonalComplexPointEquiv_actionPoint_inl q σ pAmb
  rw [hact]
  change ((compatibleRootCharacter σ (Multiplicative.ofAdd (q (jetCoordEquiv C m (i, k)))) : ℂˣ) : ℂ) *
      DihedralVariety.diagonalComplexPointEquiv q pAmb (jetCoordEquiv C m (i, k)) =
    ((muHatProj m σ).val : ℂ) ^ (k : ℕ) * (jetDihedralComplexPointEquiv C m ε p).val i k
  rw [jetDihedralComplexPointEquiv_inclusion C m ε p]
  have hflat' : jetTupleEquivFun ℂ C m (jetDihedralComplexPointEquiv C m ε p).val
      (jetCoordEquiv C m (i, k)) = (jetDihedralComplexPointEquiv C m ε p).val i k :=
    congrFun (congrFun ((jetTupleEquivFun ℂ C m).left_inv _) i) k
  rw [hflat']
  congr 1
  have hqk : q (jetCoordEquiv C m (i, k)) = (((k : ℕ) : ℤ) : ℚ) / (m : ℕ) := by
    simp [q]
  rw [hqk, compatibleRootCharacter_fraction, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- **Explicit conjugation action on `𝒳_m`**: the element `c ∈ δ̂` acts on a complex jet `a` by
coefficientwise complex conjugation `a_{i,k} ↦ conj(a_{i,k})`. -/
theorem jetDihedralComplexPointEquiv_actionPoint_conj (C : GermChart) (m : ℕ+) (ε : ℝ)
    (p : (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ)) :
    (jetDihedralComplexPointEquiv C m ε
        ((jetDihedralVariety C m ε).actionPoint deltaHatConj p)).val =
      fun i k => Complex.conjAe ((jetDihedralComplexPointEquiv C m ε p).val i k) := by
  let q := jetWeights C m
  let inc := jetDihedralInclusion C m ε
  let pAmb : (DihedralVariety.diagonalObject q).toRealForm.X.Point (K := ℂ) :=
    ⟨p.val ≫ inc.rot.hom, by
      change (p.val ≫ inc.rot.hom) ≫ (DihedralVariety.diagonalObject q).rot.toC = _
      rw [Category.assoc, inc.rot.overC]
      exact p.property⟩
  have h1 := jetDihedralComplexPointEquiv_inclusion C m ε
    ((jetDihedralVariety C m ε).actionPoint deltaHatConj p)
  have h2 : (⟨((jetDihedralVariety C m ε).actionPoint deltaHatConj p).val ≫ inc.rot.hom, by
        change (((jetDihedralVariety C m ε).actionPoint deltaHatConj p).val ≫ inc.rot.hom) ≫
            (DihedralVariety.diagonalObject q).rot.toC = _
        rw [Category.assoc, inc.rot.overC]
        exact ((jetDihedralVariety C m ε).actionPoint deltaHatConj p).property⟩ :
        (DihedralVariety.diagonalObject q).toRealForm.X.Point (K := ℂ)) =
      (DihedralVariety.diagonalObject q).actionPoint deltaHatConj pAmb := by
    apply Subtype.ext
    change ((jetDihedralVariety C m ε).actionPoint deltaHatConj p).val ≫ inc.rot.hom =
      ((DihedralVariety.diagonalObject q).actionPoint deltaHatConj pAmb).val
    rw [DihedralVariety.Object.actionPoint_conj, DihedralVariety.Object.actionPoint_conj,
      RealForm.conjPoint_val, RealForm.conjPoint_val, Category.assoc, Category.assoc]
    change specConj ≫ p.val ≫ ((jetDihedralVariety C m ε).real.sigma.asIso.hom ≫ inc.rot.hom) =
      specConj ≫ (p.val ≫ inc.rot.hom) ≫ (DihedralVariety.diagonalObject q).real.sigma.asIso.hom
    rw [inc.commutes, Category.assoc]
  rw [h2, DihedralVariety.diagonalComplexPointEquiv_actionPoint_conj,
    jetDihedralComplexPointEquiv_inclusion C m ε p] at h1
  funext i k
  have hval := congrFun h1 (jetCoordEquiv C m (i, k))
  have hflat₁ : jetTupleEquivFun ℂ C m
      (jetDihedralComplexPointEquiv C m ε
        ((jetDihedralVariety C m ε).actionPoint deltaHatConj p)).val
      (jetCoordEquiv C m (i, k)) =
      (jetDihedralComplexPointEquiv C m ε
        ((jetDihedralVariety C m ε).actionPoint deltaHatConj p)).val i k :=
    congrFun (congrFun ((jetTupleEquivFun ℂ C m).left_inv _) i) k
  have hflat₂ : jetTupleEquivFun ℂ C m (jetDihedralComplexPointEquiv C m ε p).val
      (jetCoordEquiv C m (i, k)) = (jetDihedralComplexPointEquiv C m ε p).val i k :=
    congrFun (congrFun ((jetTupleEquivFun ℂ C m).left_inv _) i) k
  rw [hflat₁, hflat₂] at hval
  exact hval.symm

/-! #### Complexification isomorphism, real points `𝒳_m^1`, and `Ξ([𝒳_m]) = [𝒳_m^1]` -/

namespace Jets

/-- Generic scheme isomorphism `(complexify (specVarietyOfRealAlgebra B)).X.scheme ≅ Spec (.of A)`
induced by a `ℂ`-algebra isomorphism `eAlg : A ≃ₐ[ℂ] ℂ ⊗[ℝ] B`. Kept polymorphic in `A` and `B`
to avoid unfolding quotient algebras during tensor-product instance synthesis. -/
def specComplexifyIsoOfAlgEquiv
    {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℝ B] [Algebra.FiniteType ℝ B] [IsReduced B]
    (eAlg : A ≃ₐ[ℂ] (ℂ ⊗[ℝ] B)) :
    (complexify (specVarietyOfRealAlgebra B)).X.scheme ≅ Spec (.of A) :=
  (complexificationSpecIso B) ≪≫
    Scheme.Spec.mapIso (ringEquivToCommRingCatIso eAlg.toRingEquiv).op

theorem specComplexifyIsoOfAlgEquiv_hom_overC
    {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℝ B] [Algebra.FiniteType ℝ B] [IsReduced B]
    (eAlg : A ≃ₐ[ℂ] (ℂ ⊗[ℝ] B)) :
    (specComplexifyIsoOfAlgEquiv eAlg).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      complexificationSnd (specVarietyOfRealAlgebra B) := by
  change ((complexificationSpecIso B).hom ≫
      Spec.map (CommRingCat.ofHom eAlg.toRingEquiv.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
    complexificationSnd (specVarietyOfRealAlgebra B)
  apply (cancel_epi (complexificationSpecIso B).inv).mp
  rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    complexificationSpecIso_inv_snd, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact eAlg.commutes z

theorem specComplexifyIsoOfAlgEquiv_hom_conj
    {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℝ B] [Algebra.FiniteType ℝ B] [IsReduced B]
    (eAlg : A ≃ₐ[ℂ] (ℂ ⊗[ℝ] B)) (σA : A →+* A)
    (he : ∀ x : A, eAlg (σA x) = complexTensorConj B (eAlg x)) :
    (complexificationRealStructure (specVarietyOfRealAlgebra B)).sigma.asIso.hom ≫
        (specComplexifyIsoOfAlgEquiv eAlg).hom =
      (specComplexifyIsoOfAlgEquiv eAlg).hom ≫ Spec.map (CommRingCat.ofHom σA) := by
  change (complexificationRealStructure (specVarietyOfRealAlgebra B)).sigma.asIso.hom ≫
      ((complexificationSpecIso B).hom ≫
        Spec.map (CommRingCat.ofHom eAlg.toRingEquiv.toRingHom)) =
    ((complexificationSpecIso B).hom ≫
        Spec.map (CommRingCat.ofHom eAlg.toRingEquiv.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom σA)
  apply (cancel_epi (complexificationSpecIso B).inv).mp
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← complexificationSpecIso_inv_conj B, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (he x).symm

end Jets

/-- **Complexification identification (§3.4)**: the underlying real form of `jetDihedralVariety C m ε`
is canonically isomorphic to `complexify (jetVarietyReal C m ε)` (the complexification, with its
reduced structure, of the real jet variety). -/
def jetVarietyRealComplexifyIso (C : GermChart) (m : ℕ+) (ε : ℝ) :
    RealForm.Iso (complexify (jetVarietyReal C m ε))
      (jetDihedralVariety C m ε).toRealForm :=
  let eAlg := Jets.complexifyQuotientRadicalEquiv (jetIdealReal C m ε)
  have htoC :
      (jetDihedralVariety C m ε).rot.toC =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (jetCoordRingComplex C m ε))) := by
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (jetCoordDim C m)) ℂ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (jetCoordRingComplex C m ε)))
    rw [← Spec.map_comp]
    congr 1
  have hconj_sub :
      Spec.map (CommRingCat.ofHom (Jets.quotientConjRingHom (jetIdealReal C m ε))) =
        (jetDihedralVariety C m ε).real.sigma.asIso.hom := by
    apply (cancel_mono (Jets.jetQuotientSpecMap C m ε)).mp
    have hfac := DihedralVariety.DihedralImmersions.restrictedDeltaHatAction_fac
      (DihedralVariety.diagonalObject (jetWeights C m))
      (Jets.jetQuotientSpecMap C m ε)
      (Jets.jetZeroLocus_invariant C m ε) deltaHatConj
    rw [DihedralVariety.Object.action_conj] at hfac
    have hfac' : (jetDihedralVariety C m ε).real.sigma.asIso.hom ≫
        Jets.jetQuotientSpecMap C m ε =
        Jets.jetQuotientSpecMap C m ε ≫
          (RealStructure.affine (jetCoordDim C m)).sigma.asIso.hom := hfac
    rw [hfac', RealStructure.affine_sigma_hom]
    change Spec.map (CommRingCat.ofHom (Jets.quotientConjRingHom (jetIdealReal C m ε))) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C m ε).radical)) ≫
        Spec.map (CommRingCat.ofHom
          (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m)))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  { iso := Jets.specComplexifyIsoOfAlgEquiv eAlg
    overC := by
      change (Jets.specComplexifyIsoOfAlgEquiv eAlg).hom ≫ (jetDihedralVariety C m ε).rot.toC =
        complexificationSnd (specVarietyOfRealAlgebra (jetCoordRingReal C m ε))
      rw [htoC]
      exact Jets.specComplexifyIsoOfAlgEquiv_hom_overC eAlg
    commutes := by
      change (complexificationRealStructure (specVarietyOfRealAlgebra (jetCoordRingReal C m ε))).sigma.asIso.hom ≫
          (Jets.specComplexifyIsoOfAlgEquiv eAlg).hom =
        (Jets.specComplexifyIsoOfAlgEquiv eAlg).hom ≫ (jetDihedralVariety C m ε).real.sigma.asIso.hom
      rw [← hconj_sub]
      exact Jets.specComplexifyIsoOfAlgEquiv_hom_conj eAlg
        (Jets.quotientConjRingHom (jetIdealReal C m ε))
        (Jets.complexifyQuotientRadicalEquiv_conj (jetIdealReal C m ε)) }

/-- **Real points `𝒳_m^1` of the dihedral jet variety (§3.4)**: canonical bijection between
`RealForm.Point (jetDihedralVariety C m ε).toRealForm` and the real jet tuples
`{a : JetTuple ℝ C.ambient m // IsRealJet C m ε a}`. -/
def jetDihedralRealPointEquiv (C : GermChart) (m : ℕ+) (ε : ℝ) :
    RealForm.Point (jetDihedralVariety C m ε).toRealForm ≃
      {a : JetTuple ℝ C.ambient m // IsRealJet C m ε a} where
  toFun p :=
    let aC := (jetDihedralComplexPointEquiv C m ε p.val).val
    let aR : JetTuple ℝ C.ambient m := fun i k => (aC i k).re
    have hfix : ∀ i k, ((aR i k : ℝ) : ℂ) = aC i k := by
      intro i k
      have hact := jetDihedralComplexPointEquiv_actionPoint_conj C m ε p.val
      rw [DihedralVariety.Object.actionPoint_conj, p.property] at hact
      have hk := congrFun (congrFun hact i) k
      exact Complex.conj_eq_iff_re.mp hk.symm
    ⟨aR, (Jets.isJetAt_map_iff (Algebra.ofId ℝ ℂ) Complex.ofReal_injective aR).mp (by
      have heq : (fun i k => (Algebra.ofId ℝ ℂ) (aR i k)) = aC := funext fun i => funext fun k => hfix i k
      rw [heq]
      exact (jetDihedralComplexPointEquiv C m ε p.val).property)⟩
  invFun a :=
    let aC : JetTuple ℂ C.ambient m := fun i k => ((a.val i k : ℝ) : ℂ)
    let pC := (jetDihedralComplexPointEquiv C m ε).symm
      ⟨aC, Jets.isJetAt_map (Algebra.ofId ℝ ℂ) a.property⟩
    ⟨pC, by
      apply (jetDihedralComplexPointEquiv C m ε).injective
      apply Subtype.ext
      have h := jetDihedralComplexPointEquiv_actionPoint_conj C m ε pC
      rw [DihedralVariety.Object.actionPoint_conj] at h
      rw [h, (jetDihedralComplexPointEquiv C m ε).apply_symm_apply]
      funext i k
      exact Complex.conj_ofReal (a.val i k)⟩
  left_inv p := by
    apply Subtype.ext
    apply (jetDihedralComplexPointEquiv C m ε).injective
    apply Subtype.ext
    rw [(jetDihedralComplexPointEquiv C m ε).apply_symm_apply]
    funext i k
    have hact := jetDihedralComplexPointEquiv_actionPoint_conj C m ε p.val
    rw [DihedralVariety.Object.actionPoint_conj, p.property] at hact
    have hk := congrFun (congrFun hact i) k
    exact Complex.conj_eq_iff_re.mp hk.symm
  right_inv a := by
    apply Subtype.ext
    funext i k
    simp only [(jetDihedralComplexPointEquiv C m ε).apply_symm_apply, Complex.ofReal_re]

@[simp]
theorem jetDihedralComplexPointEquiv_of_realPoint (C : GermChart) (m : ℕ+) (ε : ℝ)
    (p : RealForm.Point (jetDihedralVariety C m ε).toRealForm)
    (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) :
    (jetDihedralComplexPointEquiv C m ε p.val).val i k =
      ((jetDihedralRealPointEquiv C m ε p).val i k : ℂ) := by
  have hact := jetDihedralComplexPointEquiv_actionPoint_conj C m ε p.val
  rw [DihedralVariety.Object.actionPoint_conj, p.property] at hact
  have hk := congrFun (congrFun hact i) k
  exact (Complex.conj_eq_iff_re.mp hk.symm).symm

/-- Forgetting the `μ̂`-action via `Φ : K^{δ̂} Var_ℝ →+* K Var_ℝ` sends `[𝒳_m]` to the class of
the real jet variety `jetVarietyReal C m ε`. -/
theorem jetDihedralVariety_Phi_clsK (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Phi (DihedralVariety.clsK (jetDihedralVariety C m ε)) =
      Variety.cls (jetVarietyReal C m ε) := by
  rw [Phi_clsK, ← RealForm.cls_iso (jetVarietyRealComplexifyIso C m ε),
    realFormEquiv_symm_class_complexify]

/-- **Equation `Ξ([𝒳_m]) = [𝒳_m^1]` (§3.4)**:
applying `Ξ : K^{δ̂} Var_ℝ →+* K RVar` to `[𝒳_m]` yields `Ξ_ℝ([jetVarietyReal C m ε])`.

Since `K RVar` is formalized as the quotient of `K Var_ℝ` by varieties without real points, the
paper's `[𝒳_m^1]` is `XiR (Variety.cls (jetVarietyReal C m ε))`, whose real points are identified
with the real truncated arcs by `jetVarietyRealPointEquiv` and `jetDihedralRealPointEquiv`. -/
theorem jetDihedralVariety_Xi_clsK (C : GermChart) (m : ℕ+) (ε : ℝ) :
    Xi (DihedralVariety.clsK (jetDihedralVariety C m ε)) =
      XiR (Variety.cls (jetVarietyReal C m ε)) := by
  change XiR (Phi (DihedralVariety.clsK (jetDihedralVariety C m ε))) = _
  rw [jetDihedralVariety_Phi_clsK]

/-! #### Dihedral constructible object of jets -/

/-- The dihedral constructible object associated to `jetDihedralVariety C m ε` inside
`diagonalObject (jetWeights C m)`. -/
def jetConstructible (C : GermChart) (m : ℕ+) (ε : ℝ) : DihedralConstructible.Object :=
  letI : IsClosedImmersion (jetDihedralInclusion C m ε).rot.hom :=
    jetDihedralInclusion_isClosedImmersion C m ε
  DihedralConstructible.immersedObject (jetWeights C m) (jetDihedralInclusion C m ε)

/-- The domain of `jetConstructible C m ε` consists precisely of the flattened complex jets. -/
theorem jetConstructible_domain (C : GermChart) (m : ℕ+) (ε : ℝ) :
    (jetConstructible C m ε).rot.domain =
      {x : Fin (jetCoordDim C m) → ℂ | IsComplexJet C m ε ((jetTupleEquivFun ℂ C m).symm x)} := by
  ext x
  let x' : Fin (jetCoordDim C m) → ℂ := x
  change complexTupleSpectrumPoint x' ∈ Set.range (Jets.jetQuotientSpecMap C m ε) ↔
    IsComplexJet C m ε ((jetTupleEquivFun ℂ C m).symm x')
  rw [Jets.jetQuotientSpecMap_range, PrimeSpectrum.mem_zeroLocus]
  have hsub : (jetIdealComplex C m ε : Set (MvPolynomial (Fin (jetCoordDim C m)) ℂ)) ⊆
      ((complexTupleSpectrumPoint x').asIdeal : Set (MvPolynomial (Fin (jetCoordDim C m)) ℂ)) ↔
      ∀ g ∈ jetIdealComplex C m ε, MvPolynomial.aeval (R := ℂ) x' g = 0 :=
    Iff.rfl
  rw [hsub]
  have hiff := Jets.aeval_complex_jetIdealComplex_eq_zero_iff C m ε ((jetTupleEquivFun ℂ C m).symm x')
  rw [(jetTupleEquivFun ℂ C m).apply_symm_apply] at hiff
  exact hiff

/-- The coordinate weights of `jetConstructible C m ε` assign weight `k / m` to `a_{i,k}`. -/
@[simp]
theorem jetConstructible_weights (C : GermChart) (m : ℕ+) (ε : ℝ)
    (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) :
    (jetConstructible C m ε).rot.weights (jetCoordEquiv C m (i, k)) = (k : ℚ) / (m : ℕ) :=
  jetWeights_apply C m i k

/-- The geometric value of `jetConstructible C m ε` in `K^{♭, δ̂} Var_ℝ` equals
`DihedralVariety.cls (jetDihedralVariety C m ε)`. -/
theorem jetConstructible_geometricValue (C : GermChart) (m : ℕ+) (ε : ℝ) :
    DihedralConstructible.geometricValue (jetConstructible C m ε) =
      DihedralVariety.cls (jetDihedralVariety C m ε) :=
  letI : IsClosedImmersion (jetDihedralInclusion C m ε).rot.hom :=
    jetDihedralInclusion_isClosedImmersion C m ε
  DihedralConstructible.immersedObject_geometricValue (jetWeights C m)
    (jetDihedralInclusion C m ε)

/-! ### 5. Scheme-theoretic truncated arcs `Spec (K[t]/t^{m+1}) ⟶ X` and `PresentsGerm` -/

/-- The truncated polynomial ring `K[t] / (t^{m+1})` over a commutative ring `K`. -/
abbrev TruncArcRing (K : Type) [CommRing K] (m : ℕ+) : Type :=
  Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ ((m : ℕ) + 1)}

/-- The residue class of the indeterminate `t` in `K[t] / (t^{m+1})`. -/
def truncArcVar (K : Type) [CommRing K] (m : ℕ+) : TruncArcRing K m :=
  Ideal.Quotient.mk _ Polynomial.X

/-- Evaluation at `t = 0`: the canonical `K`-algebra homomorphism `K[t]/(t^{m+1}) →ₐ[K] K`. -/
def truncArcEvalZero (K : Type) [CommRing K] (m : ℕ+) : TruncArcRing K m →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval (R := K) (0 : K)) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp [zero_pow (Nat.succ_ne_zero (m : ℕ))])

namespace Jets

theorem truncArcVar_pow_succ (K : Type) [CommRing K] (m : ℕ+) :
    (truncArcVar K m) ^ ((m : ℕ) + 1) = 0 := by
  unfold truncArcVar
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

@[simp]
theorem truncArcEvalZero_mk (K : Type) [CommRing K] (m : ℕ+) (p : Polynomial K) :
    truncArcEvalZero K m (Ideal.Quotient.mk _ p) = p.coeff 0 := by
  change Polynomial.aeval (0 : K) p = p.coeff 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  simp

@[simp]
theorem truncArcEvalZero_var (K : Type) [CommRing K] (m : ℕ+) :
    truncArcEvalZero K m (truncArcVar K m) = 0 := by
  rw [truncArcVar, truncArcEvalZero_mk, Polynomial.coeff_X_zero]

theorem truncArcEvalZero_surjective (K : Type) [CommRing K] (m : ℕ+) :
    Function.Surjective (truncArcEvalZero K m) := fun c =>
  ⟨algebraMap K (TruncArcRing K m) c, (truncArcEvalZero K m).commutes c⟩

/-- Extracting the `k`-th coefficient (`0 ≤ k ≤ m`) of an element of `K[t]/(t^{m+1})`. -/
def truncArcCoeff (K : Type) [CommRing K] (m : ℕ+) (k : Fin ((m : ℕ) + 1)) :
    TruncArcRing K m → K :=
  Quotient.lift (fun p : Polynomial K => p.coeff (k : ℕ)) (by
    intro p q h
    have hmem : p - q ∈ Ideal.span {(Polynomial.X : Polynomial K) ^ ((m : ℕ) + 1)} :=
      (Submodule.quotientRel_def _).mp h
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hdiff : (p - q).coeff (k : ℕ) = 0 := by
      rw [hr, Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le.mpr k.isLt]
    rw [Polynomial.coeff_sub, sub_eq_zero] at hdiff
    exact hdiff)

@[simp]
theorem truncArcCoeff_mk (K : Type) [CommRing K] (m : ℕ+) (k : Fin ((m : ℕ) + 1))
    (p : Polynomial K) :
    truncArcCoeff K m k (Ideal.Quotient.mk _ p) = p.coeff (k : ℕ) :=
  rfl

theorem truncArcCoeff_zero (K : Type) [CommRing K] (m : ℕ+) (r : TruncArcRing K m) :
    truncArcCoeff K m 0 r = truncArcEvalZero K m r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [truncArcCoeff_mk, truncArcEvalZero_mk, Fin.val_zero]

/-- Two elements of `K[t]/(t^{m+1})` are equal iff all their coefficients of degree `≤ m` agree. -/
theorem truncArcRing_ext {K : Type} [CommRing K] {m : ℕ+} {r s : TruncArcRing K m}
    (h : ∀ k : Fin ((m : ℕ) + 1), truncArcCoeff K m k r = truncArcCoeff K m k s) :
    r = s := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, sub_eq_zero]
  exact h ⟨d, hd⟩

/-- Every element of `K[t]/(t^{m+1})` equals the class of its degree-`≤ m` polynomial truncation. -/
theorem truncArcRing_eq_mk_sum (K : Type) [CommRing K] (m : ℕ+) (r : TruncArcRing K m) :
    r = Ideal.Quotient.mk _
      (∑ k : Fin ((m : ℕ) + 1), Polynomial.C (truncArcCoeff K m k r) * Polynomial.X ^ (k : ℕ)) := by
  apply truncArcRing_ext
  intro k
  rw [truncArcCoeff_mk, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    have hjk : (k : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
    simp [hjk]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Over a field `K`, an element `r ∈ K[t]/(t^{m+1})` is a unit iff its constant term is nonzero. -/
theorem truncArcRing_isUnit_iff {K : Type} [Field K] {m : ℕ+} (r : TruncArcRing K m) :
    IsUnit r ↔ truncArcEvalZero K m r ≠ 0 := by
  constructor
  · intro hr h0
    have h1 : IsUnit (truncArcEvalZero K m r) := hr.map (truncArcEvalZero K m).toRingHom
    rw [h0] at h1
    exact not_isUnit_zero h1
  · intro hr
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hp0 : p.coeff 0 ≠ 0 := by simpa using hr
    have hp : p = Polynomial.C (p.coeff 0) + Polynomial.X * Polynomial.divX p := by
      have := Polynomial.X_mul_divX_add p
      rw [add_comm] at this
      exact this.symm
    have hq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ ((m : ℕ) + 1)}) p =
        algebraMap K (TruncArcRing K m) (p.coeff 0) +
          truncArcVar K m * Ideal.Quotient.mk _ (Polynomial.divX p) := by
      conv_lhs => rw [hp]
      rw [map_add, map_mul]
      rfl
    rw [hq]
    have hu : IsUnit (algebraMap K (TruncArcRing K m) (p.coeff 0)) :=
      (isUnit_iff_ne_zero.mpr hp0).map _
    have hnil : IsNilpotent (truncArcVar K m * Ideal.Quotient.mk _ (Polynomial.divX p)) :=
      ⟨(m : ℕ) + 1, by rw [mul_pow, truncArcVar_pow_succ, zero_mul]⟩
    exact hnil.isUnit_add_left_of_commute hu (Commute.all _ _)

instance truncArcRing_nontrivial (K : Type) [Field K] (m : ℕ+) :
    Nontrivial (TruncArcRing K m) :=
  (truncArcEvalZero K m).toRingHom.domain_nontrivial

/-- Over a field `K`, `TruncArcRing K m = K[t]/(t^{m+1})` is a local ring. -/
instance truncArcRing_isLocalRing (K : Type) [Field K] (m : ℕ+) :
    IsLocalRing (TruncArcRing K m) :=
  IsLocalRing.of_nonunits_add (by
    intro a b ha hb
    rw [mem_nonunits_iff, truncArcRing_isUnit_iff, not_not] at ha hb
    rw [mem_nonunits_iff, truncArcRing_isUnit_iff, not_not, map_add, ha, hb, add_zero])

theorem truncArcRing_maximalIdeal_eq_ker (K : Type) [Field K] (m : ℕ+) :
    IsLocalRing.maximalIdeal (TruncArcRing K m) =
      RingHom.ker (truncArcEvalZero K m).toRingHom := by
  ext r
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, truncArcRing_isUnit_iff, not_not]
  rfl

/-- Evaluating a real polynomial `p` at the truncated arc tuple of `a` yields the class of
`evalJetPoly p a` in `K[t]/(t^{m+1})`. -/
theorem aeval_truncArc_eq {K : Type} [CommRing K] [Algebra ℝ K] {n : ℕ} {m : ℕ+}
    (p : MvPolynomial (Fin n) ℝ) (a : JetTuple K n m) :
    MvPolynomial.aeval (R := ℝ) (fun i => Ideal.Quotient.mk
        (Ideal.span {(Polynomial.X : Polynomial K) ^ ((m : ℕ) + 1)}) (jetArcPoly a i)) p =
      Ideal.Quotient.mk _ (evalJetPoly p a) := by
  unfold evalJetPoly
  rw [MvPolynomial.aeval_def]
  change MvPolynomial.eval₂ (algebraMap ℝ (TruncArcRing K m))
      ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ ((m : ℕ) + 1)})) ∘ jetArcPoly a) p =
    Ideal.Quotient.mk _ (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ K)) (jetArcPoly a) p)
  rw [MvPolynomial.eval₂_comp_left]
  rfl

end Jets

attribute [local instance] Jets.truncArcRing_isLocalRing

/-- The set `X(K[t]/t^{m+1})` of `K[t]/t^{m+1}`-valued points of a variety `X` over `ℝ`:
scheme morphisms `Spec (K[t]/t^{m+1}) ⟶ X` over `Spec ℝ`. -/
abbrev TruncatedArc (X : Variety.Object ℝ) (K : Type) [Field K] [Algebra ℝ K] (m : ℕ+) : Type :=
  {φ : Spec (.of (TruncArcRing K m)) ⟶ X.scheme //
    φ ≫ X.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℝ (TruncArcRing K m)))}

/-- Pushforward of truncated arcs along a morphism of varieties over `ℝ`. -/
def truncatedArcMap {X Y : Variety.Object ℝ} {K : Type} [Field K] [Algebra ℝ K] {m : ℕ+}
    (f : Variety.Morphism X Y) (φ : TruncatedArc X K m) : TruncatedArc Y K m :=
  ⟨φ.val ≫ f.hom, by rw [Category.assoc, f.overBase, φ.property]⟩

/-- The origin `φ(0) ∈ X(K)` of a truncated arc `φ ∈ X(K[t]/t^{m+1})`: precomposition with
`Spec K ⟶ Spec (K[t]/t^{m+1})` induced by `t ↦ 0`. -/
def truncatedArcOrigin {X : Variety.Object ℝ} {K : Type} [Field K] [Algebra ℝ K] {m : ℕ+}
    (φ : TruncatedArc X K m) : Variety.FieldPoint X K :=
  ⟨Spec.map (CommRingCat.ofHom (truncArcEvalZero K m).toRingHom) ≫ φ.val, by
    rw [Category.assoc, φ.property, ← Spec.map_comp]
    congr 1
    ext r
    change (truncArcEvalZero K m) (algebraMap K (TruncArcRing K m) (algebraMap ℝ K r)) =
      algebraMap ℝ K r
    exact (truncArcEvalZero K m).commutes (algebraMap ℝ K r)⟩

/-- Base change of an `ℝ`-rational point `z ∈ X(ℝ)` to a `K`-rational point `z_K ∈ X(K)`. -/
def realPointToFieldPoint {X : Variety.Object ℝ} (K : Type) [Field K] [Algebra ℝ K]
    (z : Variety.Point X) : Variety.FieldPoint X K :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap ℝ K)) ≫ z.val, by
    rw [Category.assoc, z.property, Category.comp_id]⟩

/-- Evaluate `g.f : X → 𝔸¹_ℝ` at a truncated arc `φ ∈ X(K[t]/t^{m+1})`, yielding an element of
`K[t]/t^{m+1}`. -/
def evalTruncatedArc (g : SmoothGerm) {K : Type} [Field K] [Algebra ℝ K] {m : ℕ+}
    (φ : TruncatedArc g.X K m) : TruncArcRing K m :=
  affineRingPointEquiv (affineLine ℝ) (TruncArcRing K m) (truncatedArcMap g.f φ)
    (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ 1 (MvPolynomial.X 0))

/-- **Scheme-theoretic truncated arcs at `z` (§3.4)**:
for a smooth real germ `g = (X, f, z)`, field `K` over `ℝ` (`K = ℂ` or `K = ℝ`), `m : ℕ+`, and
sign `ε : ℝ`, the set `{φ ∈ X(K[t]/t^{m+1}) | f(φ) ≡ ε t^m mod t^{m+1}, φ(0) = z}`.

For `K = ℂ, ε = 1` this is the paper's `𝒳_m`; for `K = ℝ, ε = 1` this is `𝒳_m^1`; for `ε = -1`
this gives the negative truncated arcs. -/
def SchemeTruncatedArcs (g : SmoothGerm) (K : Type) [Field K] [Algebra ℝ K]
    (m : ℕ+) (ε : ℝ) : Type :=
  {φ : TruncatedArc g.X K m //
    evalTruncatedArc g φ =
        algebraMap ℝ (TruncArcRing K m) ε * (truncArcVar K m) ^ (m : ℕ) ∧
      truncatedArcOrigin φ = realPointToFieldPoint K g.z}

/-! #### Ring automorphisms of `K[t]/t^{m+1}` (`t ↦ λ t` and conjugation) and actions on arcs -/

/-- The `K`-algebra automorphism `t ↦ λ t` of `K[t]/(t^{m+1})` for a unit `λ : Kˣ`. -/
def truncArcScaleEquiv (K : Type) [Field K] (m : ℕ+) (lam : Kˣ) :
    TruncArcRing K m ≃ₐ[K] TruncArcRing K m :=
  let fwd (c : K) : TruncArcRing K m →ₐ[K] TruncArcRing K m :=
    Ideal.Quotient.liftₐ _
      ((Ideal.Quotient.mkₐ K _).comp
        (Polynomial.aeval (R := K) (Polynomial.C c * Polynomial.X)))
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_mul, map_pow,
          Polynomial.aeval_X, mul_pow]
        change _ * (truncArcVar K m) ^ ((m : ℕ) + 1) * _ = 0
        rw [Jets.truncArcVar_pow_succ, mul_zero, zero_mul])
  have hcomp_poly : ∀ (u v : K) (huv : u * v = 1) (p : Polynomial K),
      Polynomial.aeval (R := K) (Polynomial.C u * Polynomial.X)
        (Polynomial.aeval (R := K) (Polynomial.C v * Polynomial.X) p) = p := by
    intro u v huv p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_mul,
        Polynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_X,
        mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, mul_assoc (Polynomial.C c),
        ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_mul, ← mul_pow,
        mul_comm v u, huv, one_pow, map_one, mul_one, Polynomial.C_mul_X_pow_eq_monomial]
  AlgEquiv.ofAlgHom (fwd lam.val) (fwd lam⁻¹.val)
    (by
      apply AlgHom.ext
      intro r
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change Ideal.Quotient.mk _
          (Polynomial.aeval (R := K) (Polynomial.C lam.val * Polynomial.X)
            (Polynomial.aeval (R := K) (Polynomial.C lam⁻¹.val * Polynomial.X) p)) =
        Ideal.Quotient.mk _ p
      rw [hcomp_poly lam.val lam⁻¹.val (Units.mul_inv lam) p])
    (by
      apply AlgHom.ext
      intro r
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change Ideal.Quotient.mk _
          (Polynomial.aeval (R := K) (Polynomial.C lam⁻¹.val * Polynomial.X)
            (Polynomial.aeval (R := K) (Polynomial.C lam.val * Polynomial.X) p)) =
        Ideal.Quotient.mk _ p
      rw [hcomp_poly lam⁻¹.val lam.val (Units.inv_mul lam) p])

/-- Coefficientwise complex conjugation on `ℂ[t]/(t^{m+1})` as an `ℝ`-algebra automorphism. -/
def truncArcConjEquiv (m : ℕ+) : TruncArcRing ℂ m ≃ₐ[ℝ] TruncArcRing ℂ m :=
  let mapC : Polynomial ℂ →+* Polynomial ℂ := Polynomial.mapRingHom Complex.conjAe.toRingHom
  let hker : Ideal.span {(Polynomial.X : Polynomial ℂ) ^ ((m : ℕ) + 1)} ≤
      Ideal.comap mapC (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ ((m : ℕ) + 1)}) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change Polynomial.map Complex.conjAe.toRingHom (Polynomial.X ^ ((m : ℕ) + 1)) ∈ _
    rw [Polynomial.map_pow, Polynomial.map_X]
    exact Ideal.subset_span rfl
  let fwd : TruncArcRing ℂ m →ₐ[ℝ] TruncArcRing ℂ m :=
    { toRingHom := Ideal.quotientMap _ mapC hker
      commutes' := fun r => by
        change Ideal.Quotient.mk _ (Polynomial.map Complex.conjAe.toRingHom
            (Polynomial.C (algebraMap ℝ ℂ r))) =
          Ideal.Quotient.mk _ (Polynomial.C (algebraMap ℝ ℂ r))
        rw [Polynomial.map_C]
        congr 1
        exact congrArg Polynomial.C (Complex.conj_ofReal r) }
  AlgEquiv.ofAlgHom fwd fwd
    (by
      apply AlgHom.ext
      intro r
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change Ideal.Quotient.mk _
          (Polynomial.map Complex.conjAe.toRingHom (Polynomial.map Complex.conjAe.toRingHom p)) =
        Ideal.Quotient.mk _ p
      rw [Polynomial.map_map]
      have h : Complex.conjAe.toRingHom.comp Complex.conjAe.toRingHom = RingHom.id ℂ := by
        ext z
        exact Complex.conj_conj z
      rw [h, Polynomial.map_id])
    (by
      apply AlgHom.ext
      intro r
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change Ideal.Quotient.mk _
          (Polynomial.map Complex.conjAe.toRingHom (Polynomial.map Complex.conjAe.toRingHom p)) =
        Ideal.Quotient.mk _ p
      rw [Polynomial.map_map]
      have h : Complex.conjAe.toRingHom.comp Complex.conjAe.toRingHom = RingHom.id ℂ := by
        ext z
        exact Complex.conj_conj z
      rw [h, Polynomial.map_id])

namespace Jets

theorem truncArcScaleEquiv_var (K : Type) [Field K] (m : ℕ+) (lam : Kˣ) :
    truncArcScaleEquiv K m lam (truncArcVar K m) =
      algebraMap K (TruncArcRing K m) lam.val * truncArcVar K m := by
  change Ideal.Quotient.mk _ (Polynomial.aeval (Polynomial.C lam.val * Polynomial.X) Polynomial.X) = _
  rw [Polynomial.aeval_X, map_mul]
  rfl

theorem truncArcCoeff_scale (K : Type) [Field K] (m : ℕ+) (lam : Kˣ)
    (r : TruncArcRing K m) (k : Fin ((m : ℕ) + 1)) :
    truncArcCoeff K m k (truncArcScaleEquiv K m lam r) =
      lam.val ^ (k : ℕ) * truncArcCoeff K m k r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  change (Polynomial.aeval (Polynomial.C lam.val * Polynomial.X) p).coeff (k : ℕ) =
    lam.val ^ (k : ℕ) * p.coeff (k : ℕ)
  have hcomp : Polynomial.aeval (Polynomial.C lam.val * Polynomial.X) p =
      p.comp (Polynomial.C lam.val * Polynomial.X) := rfl
  rw [hcomp, coeff_comp_C_mul_X]

theorem truncArcEvalZero_scale (K : Type) [Field K] (m : ℕ+) (lam : Kˣ)
    (r : TruncArcRing K m) :
    truncArcEvalZero K m (truncArcScaleEquiv K m lam r) = truncArcEvalZero K m r := by
  rw [← truncArcCoeff_zero, ← truncArcCoeff_zero, truncArcCoeff_scale, Fin.val_zero, pow_zero,
    one_mul]

theorem truncArcCoeff_conj (m : ℕ+) (r : TruncArcRing ℂ m) (k : Fin ((m : ℕ) + 1)) :
    truncArcCoeff ℂ m k (truncArcConjEquiv m r) =
      Complex.conjAe (truncArcCoeff ℂ m k r) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  change (Polynomial.map Complex.conjAe.toRingHom p).coeff (k : ℕ) = _
  rw [Polynomial.coeff_map]
  rfl

theorem truncArcEvalZero_conj (m : ℕ+) (r : TruncArcRing ℂ m) :
    truncArcEvalZero ℂ m (truncArcConjEquiv m r) =
      Complex.conjAe (truncArcEvalZero ℂ m r) := by
  rw [← truncArcCoeff_zero, ← truncArcCoeff_zero, truncArcCoeff_conj]

theorem truncArcConjEquiv_var (m : ℕ+) :
    truncArcConjEquiv m (truncArcVar ℂ m) = truncArcVar ℂ m := by
  change Ideal.Quotient.mk _ (Polynomial.map Complex.conjAe.toRingHom Polynomial.X) = _
  rw [Polynomial.map_X]
  rfl

/-- Every truncated arc `φ ∈ X(K[t]/t^{m+1})` with `φ(0) = z` has its entire topological range
inside any open neighborhood `V` of `z` (because `K[t]/t^{m+1}` is a local ring). -/
theorem truncatedArc_range_subset_open {X : Variety.Object ℝ} {z : Variety.Point X}
    {V : X.scheme.Opens} (hzV : z.val.base (default : PrimeSpectrum ℝ) ∈ V)
    {K : Type} [Field K] [Algebra ℝ K] {m : ℕ+}
    (φ : TruncatedArc X K m) (h0 : truncatedArcOrigin φ = realPointToFieldPoint K z) :
    Set.range φ.val.base ⊆ (V : Set X.scheme) := by
  rintro _ ⟨𝔭, rfl⟩
  let 𝔪 : PrimeSpectrum (TruncArcRing K m) := IsLocalRing.closedPoint (TruncArcRing K m)
  have hclosed_img :
      (Spec.map (CommRingCat.ofHom (truncArcEvalZero K m).toRingHom)).base
        (default : PrimeSpectrum K) = 𝔪 := by
    apply PrimeSpectrum.ext
    have hbot : (default : PrimeSpectrum K).asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top (default : PrimeSpectrum K).asIdeal with h | h
      · exact h
      · exact absurd h (default : PrimeSpectrum K).isPrime.ne_top
    change Ideal.comap (truncArcEvalZero K m).toRingHom (default : PrimeSpectrum K).asIdeal =
      IsLocalRing.maximalIdeal (TruncArcRing K m)
    rw [hbot, ← RingHom.ker_eq_comap_bot, truncArcRing_maximalIdeal_eq_ker]
  have hclosed_mem : φ.val.base 𝔪 ∈ V := by
    rw [← hclosed_img]
    have hcomp : φ.val.base
        ((Spec.map (CommRingCat.ofHom (truncArcEvalZero K m).toRingHom)).base
          (default : PrimeSpectrum K)) =
        (truncatedArcOrigin φ).val.base (default : PrimeSpectrum K) := rfl
    rw [hcomp, h0]
    change z.val.base
      ((Spec.map (CommRingCat.ofHom (algebraMap ℝ K))).base (default : PrimeSpectrum K)) ∈ V
    have huniq :
        (Spec.map (CommRingCat.ofHom (algebraMap ℝ K))).base (default : PrimeSpectrum K) =
          (default : PrimeSpectrum ℝ) := Subsingleton.elim _ _
    rw [huniq]
    exact hzV
  exact (IsLocalRing.specializes_closedPoint 𝔭).mem_open
    (V.isOpen.preimage φ.val.base.hom.continuous) hclosed_mem

/-- Lift a scheme-theoretic truncated arc centered at `z` into the affine neighborhood `W` of a
certified chart `PresentsGerm g C`. -/
def liftTruncatedArcToOpen {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {K : Type} [Field K] [Algebra ℝ K] {m : ℕ+} {ε : ℝ}
    (φ : SchemeTruncatedArcs g K m ε) :
    TruncatedArc (Variety.openObject g.X hP.openNeigh) K m :=
  letI : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let hsub : Set.range φ.val.val.base ⊆
      Set.range (Variety.openInclusion g.X hP.openNeigh).hom := by
    rw [Variety.openInclusion_range]
    exact truncatedArc_range_subset_open hP.mem_open φ.val φ.property.2
  ⟨IsOpenImmersion.lift (Variety.openInclusion g.X hP.openNeigh).hom φ.val.val hsub, by
    change IsOpenImmersion.lift (Variety.openInclusion g.X hP.openNeigh).hom φ.val.val hsub ≫
        (Variety.openInclusion g.X hP.openNeigh).hom ≫ g.X.toBase = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact φ.val.property⟩

theorem liftTruncatedArcToOpen_fac {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {K : Type} [Field K] [Algebra ℝ K] {m : ℕ+} {ε : ℝ}
    (φ : SchemeTruncatedArcs g K m ε) :
    (liftTruncatedArcToOpen hP φ).val ≫ (Variety.openInclusion g.X hP.openNeigh).hom =
      φ.val.val := by
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  exact IsOpenImmersion.lift_fac _ _ _

/-- Construct the `ℝ`-algebra homomorphism `Γ(W, ⊤) →ₐ[ℝ] K[t]/(t^{m+1})` associated to a jet
tuple `a` of the chart. -/
def jetToAlgHom {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {K : Type} [Field K] [Algebra ℝ K] {m : ℕ+} {ε : ℝ}
    (a : {a : JetTuple K C.ambient m // IsJetAt C m ε a}) :
    Γ((Variety.openObject g.X hP.openNeigh).scheme, ⊤) →ₐ[ℝ] TruncArcRing K m :=
  let yT : Fin C.ambient → TruncArcRing K m :=
    fun i => Ideal.Quotient.mk _ (jetArcPoly a.val i)
  have hF_T : ∀ j, MvPolynomial.aeval (R := ℝ) yT (C.F j) = 0 := by
    intro j
    rw [aeval_truncArc_eq]
    apply truncArcRing_ext
    intro l
    rw [truncArcCoeff_mk, show (0 : TruncArcRing K m) = Ideal.Quotient.mk _ 0 from rfl,
      truncArcCoeff_mk, Polynomial.coeff_zero]
    exact a.property.2.1 j l
  have hker_le : RingHom.ker hP.coordMap.toRingHom ≤
      RingHom.ker (MvPolynomial.aeval (R := ℝ) yT).toRingHom := by
    rw [hP.coordMap_ker, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hF_T j
  { toRingHom :=
      hP.coordMap.toRingHom.liftOfSurjective hP.coordMap_surjective
        ⟨(MvPolynomial.aeval (R := ℝ) yT).toRingHom, hker_le⟩
    commutes' := fun r => by
      have h1 : hP.coordMap.toRingHom (MvPolynomial.C r) =
          algebraMap ℝ Γ((Variety.openObject g.X hP.openNeigh).scheme, ⊤) r :=
        hP.coordMap.commutes r
      rw [← h1]
      change (hP.coordMap.toRingHom.liftOfSurjective hP.coordMap_surjective
          ⟨(MvPolynomial.aeval (R := ℝ) yT).toRingHom, hker_le⟩)
        (hP.coordMap.toRingHom (MvPolynomial.C r)) = algebraMap ℝ (TruncArcRing K m) r
      rw [RingHom.liftOfSurjective_comp_apply]
      exact MvPolynomial.aeval_C yT r }

theorem jetToAlgHom_coord {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {K : Type} [Field K] [Algebra ℝ K] {m : ℕ+} {ε : ℝ}
    (a : {a : JetTuple K C.ambient m // IsJetAt C m ε a})
    (p : MvPolynomial (Fin C.ambient) ℝ) :
    jetToAlgHom hP a (hP.coordMap p) = Ideal.Quotient.mk _ (evalJetPoly p a.val) := by
  change (hP.coordMap.toRingHom.liftOfSurjective hP.coordMap_surjective _)
      (hP.coordMap.toRingHom p) = _
  rw [RingHom.liftOfSurjective_comp_apply]
  exact aeval_truncArc_eq p a.val

end Jets

/-- Action of a unit `λ : Kˣ` with `λ^m = 1` on `SchemeTruncatedArcs g K m ε` by `t ↦ λ t`
(precomposition with `Spec.map (truncArcScaleEquiv K m λ)`). -/
def schemeTruncatedArcScale (g : SmoothGerm) (K : Type) [Field K] [Algebra ℝ K]
    (m : ℕ+) (ε : ℝ) (lam : Kˣ) (hlam : lam.val ^ (m : ℕ) = 1)
    (φ : SchemeTruncatedArcs g K m ε) : SchemeTruncatedArcs g K m ε :=
  let sAlg : TruncArcRing K m →ₐ[ℝ] TruncArcRing K m :=
    (truncArcScaleEquiv K m lam).toAlgHom.restrictScalars ℝ
  let ψ : TruncatedArc g.X K m :=
    ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val, by
      rw [Category.assoc, φ.val.property, ← Spec.map_comp]
      congr 1
      ext r
      exact sAlg.commutes r⟩
  ⟨ψ, by
    constructor
    · rw [evalTruncatedArc]
      have hmap : truncatedArcMap g.f ψ =
          ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ (truncatedArcMap g.f φ.val).val, by
            rw [Category.assoc, (truncatedArcMap g.f φ.val).property, ← Spec.map_comp]
            congr 1
            ext r
            exact sAlg.commutes r⟩ := by
        apply Subtype.ext
        change (Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val) ≫ g.f.hom =
          Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val ≫ g.f.hom
        rw [Category.assoc]
      rw [hmap, affineRingPointEquiv_baseChange (affineLine ℝ) sAlg (truncatedArcMap g.f φ.val),
        AlgHom.comp_apply]
      change truncArcScaleEquiv K m lam (evalTruncatedArc g φ.val) = _
      rw [φ.property.1, map_mul, map_pow, Jets.truncArcScaleEquiv_var, mul_pow,
        ← map_pow, hlam, map_one, one_mul]
      congr 1
      exact sAlg.commutes ε
    · apply Subtype.ext
      change Spec.map (CommRingCat.ofHom (truncArcEvalZero K m).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val) =
        (realPointToFieldPoint K g.z).val
      rw [← Category.assoc, ← Spec.map_comp]
      have hev : CommRingCat.ofHom sAlg.toRingHom ≫
          CommRingCat.ofHom (truncArcEvalZero K m).toRingHom =
          CommRingCat.ofHom (truncArcEvalZero K m).toRingHom := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        exact Jets.truncArcEvalZero_scale K m lam r
      rw [hev]
      exact congrArg Subtype.val φ.property.2⟩

/-- Complex conjugation action on `SchemeTruncatedArcs g ℂ m ε` induced by coefficientwise
conjugation `truncArcConjEquiv m` on `ℂ[t]/(t^{m+1})`. -/
def schemeTruncatedArcConj (g : SmoothGerm) (m : ℕ+) (ε : ℝ)
    (φ : SchemeTruncatedArcs g ℂ m ε) : SchemeTruncatedArcs g ℂ m ε :=
  let cAlg : TruncArcRing ℂ m →ₐ[ℝ] TruncArcRing ℂ m := (truncArcConjEquiv m).toAlgHom
  let ψ : TruncatedArc g.X ℂ m :=
    ⟨Spec.map (CommRingCat.ofHom cAlg.toRingHom) ≫ φ.val.val, by
      rw [Category.assoc, φ.val.property, ← Spec.map_comp]
      congr 1
      ext r
      exact cAlg.commutes r⟩
  ⟨ψ, by
    constructor
    · rw [evalTruncatedArc]
      have hmap : truncatedArcMap g.f ψ =
          ⟨Spec.map (CommRingCat.ofHom cAlg.toRingHom) ≫ (truncatedArcMap g.f φ.val).val, by
            rw [Category.assoc, (truncatedArcMap g.f φ.val).property, ← Spec.map_comp]
            congr 1
            ext r
            exact cAlg.commutes r⟩ := by
        apply Subtype.ext
        change (Spec.map (CommRingCat.ofHom cAlg.toRingHom) ≫ φ.val.val) ≫ g.f.hom =
          Spec.map (CommRingCat.ofHom cAlg.toRingHom) ≫ φ.val.val ≫ g.f.hom
        rw [Category.assoc]
      rw [hmap, affineRingPointEquiv_baseChange (affineLine ℝ) cAlg (truncatedArcMap g.f φ.val),
        AlgHom.comp_apply]
      change truncArcConjEquiv m (evalTruncatedArc g φ.val) = _
      rw [φ.property.1, map_mul, map_pow, Jets.truncArcConjEquiv_var]
      congr 1
      exact cAlg.commutes ε
    · apply Subtype.ext
      change Spec.map (CommRingCat.ofHom (truncArcEvalZero ℂ m).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom cAlg.toRingHom) ≫ φ.val.val) =
        (realPointToFieldPoint ℂ g.z).val
      rw [← Category.assoc, ← Spec.map_comp]
      have hev : CommRingCat.ofHom cAlg.toRingHom ≫
          CommRingCat.ofHom (truncArcEvalZero ℂ m).toRingHom =
          CommRingCat.ofHom (truncArcEvalZero ℂ m).toRingHom ≫
            CommRingCat.ofHom Complex.conjAe.toRingHom := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        exact Jets.truncArcEvalZero_conj m r
      rw [hev, Spec.map_comp, Category.assoc]
      have h0 : Spec.map (CommRingCat.ofHom (truncArcEvalZero ℂ m).toRingHom) ≫ φ.val.val =
          Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫ g.z.val :=
        congrArg Subtype.val φ.property.2
      rw [h0, ← Category.assoc]
      change (specConj ≫ specRealToComplexBase) ≫ g.z.val = specRealToComplexBase ≫ g.z.val
      rw [specConj_comp_specRealToComplexBase]⟩

/-- **Scheme-theoretic truncated arcs match chart jet tuples (§3.4)**:
for any smooth real germ `g` with certified chart `hP : PresentsGerm g C`, any field `K` over `ℝ`
(in particular `K = ℂ` or `K = ℝ`), `m : ℕ+`, and sign `ε : ℝ`, the morphisms
`Spec (K[t]/t^{m+1}) ⟶ X` over `ℝ` with `f(φ) ≡ ε t^m mod t^{m+1}` and `φ(0) = z` are in
canonical bijection with the chart jet tuples `{a : JetTuple K C.ambient m // IsJetAt C m ε a}`. -/
def PresentsGerm.schemeTruncatedArcsEquiv {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (K : Type) [Field K] [Algebra ℝ K] (m : ℕ+) (ε : ℝ) :
    SchemeTruncatedArcs g K m ε ≃ {a : JetTuple K C.ambient m // IsJetAt C m ε a} :=
  let W := Variety.openObject g.X hP.openNeigh
  letI : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  letI : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let ev0Alg : TruncArcRing K m →ₐ[ℝ] K := (truncArcEvalZero K m).restrictScalars ℝ
  let zWF := Variety.pointEquivFieldPoint W hP.pointInOpen
  let toJet (φ : SchemeTruncatedArcs g K m ε) :
      {a : JetTuple K C.ambient m // IsJetAt C m ε a} :=
    let α : Γ(W.scheme, ⊤) →ₐ[ℝ] TruncArcRing K m :=
      affineRingPointEquiv W (TruncArcRing K m) (Jets.liftTruncatedArcToOpen hP φ)
    let a : JetTuple K C.ambient m :=
      fun i k => Jets.truncArcCoeff K m k (α (hP.coordMap (MvPolynomial.X i)))
    have hcomp_eval : ∀ p : MvPolynomial (Fin C.ambient) ℝ,
        α (hP.coordMap p) = Ideal.Quotient.mk _ (evalJetPoly p a) := by
      intro p
      have hα_eq : α.comp hP.coordMap =
          MvPolynomial.aeval (R := ℝ) (fun i => Ideal.Quotient.mk _ (jetArcPoly a i)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        exact Jets.truncArcRing_eq_mk_sum K m (α (hP.coordMap (MvPolynomial.X i)))
      rw [← AlgHom.comp_apply, hα_eq, Jets.aeval_truncArc_eq]
    have ha0 : ∀ i : Fin C.ambient, a i 0 = 0 := by
      intro i
      dsimp only [a]
      rw [Jets.truncArcCoeff_zero]
      have hredW : truncatedArcOrigin (Jets.liftTruncatedArcToOpen hP φ) =
          realPointToFieldPoint K hP.pointInOpen := by
        apply Subtype.ext
        apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
        change (Spec.map (CommRingCat.ofHom (truncArcEvalZero K m).toRingHom) ≫
            (Jets.liftTruncatedArcToOpen hP φ).val) ≫ (Variety.openInclusion g.X hP.openNeigh).hom =
          (Spec.map (CommRingCat.ofHom (algebraMap ℝ K)) ≫ hP.pointInOpen.val) ≫
            (Variety.openInclusion g.X hP.openNeigh).hom
        have hpt : hP.pointInOpen.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom = g.z.val :=
          congrArg Subtype.val hP.pointInOpen_map
        rw [Category.assoc, Jets.liftTruncatedArcToOpen_fac, Category.assoc, hpt]
        exact congrArg Subtype.val φ.property.2
      have hbc := affineRingPointEquiv_baseChange W ev0Alg (Jets.liftTruncatedArcToOpen hP φ)
      have hbc_z := affineRingPointEquiv_baseChange W (Algebra.ofId ℝ K) zWF
      have heq_alg : ev0Alg.comp α =
          (Algebra.ofId ℝ K).comp (Variety.RealPointComparison.affinePointEquiv W hP.pointInOpen) := by
        rw [← hbc]
        have hl :
            (⟨Spec.map (CommRingCat.ofHom ev0Alg.toRingHom) ≫
                (Jets.liftTruncatedArcToOpen hP φ).val, _⟩ : Variety.FieldPoint W K) =
            (⟨Spec.map (CommRingCat.ofHom (Algebra.ofId ℝ K).toRingHom) ≫ zWF.val, _⟩ :
              Variety.FieldPoint W K) := hredW
        rw [hl, hbc_z]
        rfl
      have hval := AlgHom.congr_fun heq_alg (hP.coordMap (MvPolynomial.X i))
      simp only [AlgHom.comp_apply, Algebra.ofId_apply] at hval
      rw [hP.point_at_origin, MvPolynomial.constantCoeff_X, map_zero] at hval
      exact hval
    have haF : ∀ j (l : Fin ((m : ℕ) + 1)), (evalJetPoly (C.F j) a).coeff (l : ℕ) = 0 := by
      intro j l
      have h0 : hP.coordMap (C.F j) = 0 := by
        have hmem : C.F j ∈ RingHom.ker hP.coordMap.toRingHom := by
          rw [hP.coordMap_ker]
          exact Ideal.subset_span ⟨j, rfl⟩
        exact hmem
      have hmk : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ ((m : ℕ) + 1)})
          (evalJetPoly (C.F j) a) = 0 := by
        rw [← hcomp_eval (C.F j), h0, map_zero]
      have hc := congrArg (Jets.truncArcCoeff K m l) hmk
      rw [Jets.truncArcCoeff_mk, show (0 : TruncArcRing K m) = Ideal.Quotient.mk _ 0 from rfl,
        Jets.truncArcCoeff_mk, Polynomial.coeff_zero] at hc
      exact hc
    have haf : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ ((m : ℕ) + 1)})
        (evalJetPoly C.f a) =
        algebraMap ℝ (TruncArcRing K m) ε * (truncArcVar K m) ^ (m : ℕ) := by
      rw [← hcomp_eval C.f, hP.f_presented]
      have hfac : truncatedArcMap g.f φ.val =
          truncatedArcMap (g.f.comp (Variety.openInclusion g.X hP.openNeigh))
            (Jets.liftTruncatedArcToOpen hP φ) := by
        apply Subtype.ext
        change φ.val.val ≫ g.f.hom =
          (Jets.liftTruncatedArcToOpen hP φ).val ≫
            (Variety.openInclusion g.X hP.openNeigh).hom ≫ g.f.hom
        rw [← Category.assoc, Jets.liftTruncatedArcToOpen_fac]
      have heval := φ.property.1
      rw [evalTruncatedArc, hfac] at heval
      rw [show truncatedArcMap (g.f.comp (Variety.openInclusion g.X hP.openNeigh))
            (Jets.liftTruncatedArcToOpen hP φ) =
          ⟨(Jets.liftTruncatedArcToOpen hP φ).val ≫
            (g.f.comp (Variety.openInclusion g.X hP.openNeigh)).hom, _⟩ from rfl,
        affineRingPointEquiv_map (TruncArcRing K m)
          (g.f.comp (Variety.openInclusion g.X hP.openNeigh))
          (Jets.liftTruncatedArcToOpen hP φ)] at heval
      exact heval
    have haf_rhs : algebraMap ℝ (TruncArcRing K m) ε * (truncArcVar K m) ^ (m : ℕ) =
        Ideal.Quotient.mk _ (Polynomial.C (algebraMap ℝ K ε) * Polynomial.X ^ (m : ℕ)) := by
      rw [map_mul, map_pow]
      rfl
    have haf_low : ∀ l : Fin (m : ℕ), (evalJetPoly C.f a).coeff (l : ℕ) = 0 := by
      intro l
      let l' : Fin ((m : ℕ) + 1) := ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩
      have hc := congrArg (Jets.truncArcCoeff K m l') (haf.trans haf_rhs)
      simp only [Jets.truncArcCoeff_mk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      have hne : (l' : ℕ) ≠ (m : ℕ) := Nat.ne_of_lt l.isLt
      simpa [hne] using hc
    have haf_top : (evalJetPoly C.f a).coeff (m : ℕ) = algebraMap ℝ K ε := by
      let m' : Fin ((m : ℕ) + 1) := ⟨m.val, Nat.lt_succ_self (m : ℕ)⟩
      have hc := congrArg (Jets.truncArcCoeff K m m') (haf.trans haf_rhs)
      simp only [Jets.truncArcCoeff_mk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        m', ↓reduceIte, mul_one] at hc
      exact hc
    ⟨a, ha0, haF, haf_low, haf_top⟩
  let fromJet (a : {a : JetTuple K C.ambient m // IsJetAt C m ε a}) :
      SchemeTruncatedArcs g K m ε :=
    let α : Γ(W.scheme, ⊤) →ₐ[ℝ] TruncArcRing K m := Jets.jetToAlgHom hP a
    let φW : TruncatedArc W K m := (affineRingPointEquiv W (TruncArcRing K m)).symm α
    let φX : TruncatedArc g.X K m :=
      truncatedArcMap (Variety.openInclusion g.X hP.openNeigh) φW
    have hφX_f : evalTruncatedArc g φX =
        algebraMap ℝ (TruncArcRing K m) ε * (truncArcVar K m) ^ (m : ℕ) := by
      have hfac : truncatedArcMap g.f φX =
          truncatedArcMap (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) φW := by
        apply Subtype.ext
        change (φW.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom) ≫ g.f.hom =
          φW.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom ≫ g.f.hom
        rw [Category.assoc]
      rw [evalTruncatedArc, hfac]
      rw [show truncatedArcMap (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) φW =
          ⟨φW.val ≫ (g.f.comp (Variety.openInclusion g.X hP.openNeigh)).hom, _⟩ from rfl,
        affineRingPointEquiv_map (TruncArcRing K m)
          (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) φW,
        AlgHom.comp_apply, ← hP.f_presented,
        (affineRingPointEquiv W (TruncArcRing K m)).apply_symm_apply,
        Jets.jetToAlgHom_coord hP a C.f]
      apply Jets.truncArcRing_ext
      intro l
      have hrhs : algebraMap ℝ (TruncArcRing K m) ε * (truncArcVar K m) ^ (m : ℕ) =
          Ideal.Quotient.mk _ (Polynomial.C (algebraMap ℝ K ε) * Polynomial.X ^ (m : ℕ)) := by
        rw [map_mul, map_pow]
        rfl
      rw [hrhs, Jets.truncArcCoeff_mk, Jets.truncArcCoeff_mk, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hlm : (l : ℕ) = (m : ℕ)
      · simp only [hlm, ↓reduceIte, mul_one]
        exact a.property.2.2.2
      · simp only [hlm, ↓reduceIte, mul_zero]
        have hlt : (l : ℕ) < (m : ℕ) := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp l.isLt) hlm
        exact a.property.2.2.1 ⟨l.val, hlt⟩
    have hφX_0 : truncatedArcOrigin φX = realPointToFieldPoint K g.z := by
      have hredW : truncatedArcOrigin φW = realPointToFieldPoint K hP.pointInOpen := by
        apply (affineRingPointEquiv W K).injective
        have hbc := affineRingPointEquiv_baseChange W ev0Alg φW
        have hbc_z := affineRingPointEquiv_baseChange W (Algebra.ofId ℝ K) zWF
        have hφW_eq : affineRingPointEquiv W (TruncArcRing K m) φW = α :=
          (affineRingPointEquiv W (TruncArcRing K m)).apply_symm_apply α
        apply AlgHom.ext
        intro s
        obtain ⟨p, rfl⟩ := hP.coordMap_surjective s
        have hL := AlgHom.congr_fun hbc (hP.coordMap p)
        have hR := AlgHom.congr_fun hbc_z (hP.coordMap p)
        change (affineRingPointEquiv W K (truncatedArcOrigin φW)) (hP.coordMap p) =
          (affineRingPointEquiv W K (realPointToFieldPoint K hP.pointInOpen)) (hP.coordMap p)
        rw [show truncatedArcOrigin φW = ⟨Spec.map (CommRingCat.ofHom ev0Alg.toRingHom) ≫ φW.val, _⟩
            from rfl,
          show realPointToFieldPoint K hP.pointInOpen =
            ⟨Spec.map (CommRingCat.ofHom (Algebra.ofId ℝ K).toRingHom) ≫ zWF.val, _⟩ from rfl,
          hL, hR, AlgHom.comp_apply, AlgHom.comp_apply, hφW_eq, Jets.jetToAlgHom_coord hP a p,
          show affineRingPointEquiv W ℝ zWF (hP.coordMap p) = MvPolynomial.constantCoeff p from
            hP.point_at_origin p]
        have hcomp0 : ev0Alg.comp (MvPolynomial.aeval (R := ℝ)
            (fun i => Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ ((m : ℕ) + 1)})
              (jetArcPoly a.val i))) =
            (Algebra.ofId ℝ K).comp (MvPolynomial.aeval (R := ℝ) (0 : Fin C.ambient → ℝ)) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Pi.zero_apply, map_zero]
          change truncArcEvalZero K m (Ideal.Quotient.mk _ (jetArcPoly a.val i)) = 0
          rw [Jets.truncArcEvalZero_mk, show (0 : ℕ) = ((0 : Fin ((m : ℕ) + 1)) : ℕ) from rfl,
            Jets.jetArcPoly_coeff_fin a.val i 0]
          exact a.property.1 i
        have hp0 := AlgHom.congr_fun hcomp0 p
        simp only [AlgHom.comp_apply, Algebra.ofId_apply] at hp0
        rw [Jets.aeval_truncArc_eq] at hp0
        rw [hp0]
        change (Algebra.ofId ℝ K) ((MvPolynomial.aeval (R := ℝ) (0 : Fin C.ambient → ℝ)) p) =
          (Algebra.ofId ℝ K) (MvPolynomial.constantCoeff p)
        congr 1
        change MvPolynomial.eval₂Hom (RingHom.id ℝ) 0 p = MvPolynomial.constantCoeff p
        rw [MvPolynomial.eval₂Hom_zero_apply]
        rfl
      apply Subtype.ext
      change Spec.map (CommRingCat.ofHom (truncArcEvalZero K m).toRingHom) ≫
          φW.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℝ K)) ≫ g.z.val
      have hredW_val :
          Spec.map (CommRingCat.ofHom (truncArcEvalZero K m).toRingHom) ≫ φW.val =
            Spec.map (CommRingCat.ofHom (algebraMap ℝ K)) ≫ hP.pointInOpen.val :=
        congrArg Subtype.val hredW
      have hpt : hP.pointInOpen.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom = g.z.val :=
        congrArg Subtype.val hP.pointInOpen_map
      rw [← Category.assoc, hredW_val, Category.assoc, hpt]
    ⟨φX, hφX_f, hφX_0⟩
  { toFun := toJet
    invFun := fromJet
    left_inv := fun φ => by
      apply Subtype.ext
      apply Subtype.ext
      dsimp only [fromJet, truncatedArcMap]
      let α := affineRingPointEquiv W (TruncArcRing K m) (Jets.liftTruncatedArcToOpen hP φ)
      have hα : Jets.jetToAlgHom hP (toJet φ) = α := by
        apply AlgHom.ext
        intro s
        obtain ⟨p, rfl⟩ := hP.coordMap_surjective s
        rw [Jets.jetToAlgHom_coord hP (toJet φ) p]
        have hα_eq : α.comp hP.coordMap =
            MvPolynomial.aeval (R := ℝ) (fun i => Ideal.Quotient.mk _ (jetArcPoly (toJet φ).val i)) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
          exact Jets.truncArcRing_eq_mk_sum K m (α (hP.coordMap (MvPolynomial.X i)))
        rw [← Jets.aeval_truncArc_eq, ← hα_eq, AlgHom.comp_apply]
      rw [hα, (affineRingPointEquiv W (TruncArcRing K m)).symm_apply_apply]
      exact Jets.liftTruncatedArcToOpen_fac hP φ
    right_inv := fun a => by
      apply Subtype.ext
      funext i k
      dsimp only [toJet, fromJet]
      have hlift : Jets.liftTruncatedArcToOpen hP (fromJet a) =
          (affineRingPointEquiv W (TruncArcRing K m)).symm (Jets.jetToAlgHom hP a) := by
        apply Subtype.ext
        apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
        exact Jets.liftTruncatedArcToOpen_fac hP (fromJet a)
      rw [hlift, (affineRingPointEquiv W (TruncArcRing K m)).apply_symm_apply,
        Jets.jetToAlgHom_coord hP a (MvPolynomial.X i)]
      have hX : evalJetPoly (MvPolynomial.X i) a.val = jetArcPoly a.val i := by
        unfold evalJetPoly
        exact MvPolynomial.eval₂_X _ _ i
      rw [hX, Jets.truncArcCoeff_mk, Jets.jetArcPoly_coeff_fin] }

/-- Under `PresentsGerm.schemeTruncatedArcsEquiv`, scaling `t ↦ λ t` (with `λ^m = 1`) corresponds
to `scaleJet λ` on jet tuples (`a_{i,k} ↦ λ^k a_{i,k}`). -/
theorem PresentsGerm.schemeTruncatedArcsEquiv_scale {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (K : Type) [Field K] [Algebra ℝ K] (m : ℕ+) (ε : ℝ)
    (lam : Kˣ) (hlam : lam.val ^ (m : ℕ) = 1) (φ : SchemeTruncatedArcs g K m ε) :
    (hP.schemeTruncatedArcsEquiv K m ε (schemeTruncatedArcScale g K m ε lam hlam φ)).val =
      scaleJet lam.val (hP.schemeTruncatedArcsEquiv K m ε φ).val := by
  let W := Variety.openObject g.X hP.openNeigh
  let _ : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let sAlg : TruncArcRing K m →ₐ[ℝ] TruncArcRing K m :=
    (truncArcScaleEquiv K m lam).toAlgHom.restrictScalars ℝ
  have hlift : Jets.liftTruncatedArcToOpen hP (schemeTruncatedArcScale g K m ε lam hlam φ) =
      ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ (Jets.liftTruncatedArcToOpen hP φ).val, by
        rw [Category.assoc, (Jets.liftTruncatedArcToOpen hP φ).property, ← Spec.map_comp]
        congr 1
        ext r
        exact sAlg.commutes r⟩ := by
    apply Subtype.ext
    apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
    rw [Jets.liftTruncatedArcToOpen_fac, Category.assoc, Jets.liftTruncatedArcToOpen_fac]
    rfl
  funext i k
  change Jets.truncArcCoeff K m k
      (affineRingPointEquiv W (TruncArcRing K m)
        (Jets.liftTruncatedArcToOpen hP (schemeTruncatedArcScale g K m ε lam hlam φ))
        (hP.coordMap (MvPolynomial.X i))) =
    lam.val ^ (k : ℕ) * Jets.truncArcCoeff K m k
      (affineRingPointEquiv W (TruncArcRing K m)
        (Jets.liftTruncatedArcToOpen hP φ)
        (hP.coordMap (MvPolynomial.X i)))
  rw [hlift, affineRingPointEquiv_baseChange W sAlg (Jets.liftTruncatedArcToOpen hP φ),
    AlgHom.comp_apply]
  exact Jets.truncArcCoeff_scale K m lam _ k

/-- Under `PresentsGerm.schemeTruncatedArcsEquiv`, complex conjugation on `ℂ[t]/t^{m+1}` corresponds
to coefficientwise complex conjugation on jet tuples. -/
theorem PresentsGerm.schemeTruncatedArcsEquiv_conj {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) (ε : ℝ) (φ : SchemeTruncatedArcs g ℂ m ε) :
    (hP.schemeTruncatedArcsEquiv ℂ m ε (schemeTruncatedArcConj g m ε φ)).val =
      fun i k => Complex.conjAe ((hP.schemeTruncatedArcsEquiv ℂ m ε φ).val i k) := by
  let W := Variety.openObject g.X hP.openNeigh
  let _ : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let cAlg : TruncArcRing ℂ m →ₐ[ℝ] TruncArcRing ℂ m := (truncArcConjEquiv m).toAlgHom
  have hlift : Jets.liftTruncatedArcToOpen hP (schemeTruncatedArcConj g m ε φ) =
      ⟨Spec.map (CommRingCat.ofHom cAlg.toRingHom) ≫ (Jets.liftTruncatedArcToOpen hP φ).val, by
        rw [Category.assoc, (Jets.liftTruncatedArcToOpen hP φ).property, ← Spec.map_comp]
        congr 1
        ext r
        exact cAlg.commutes r⟩ := by
    apply Subtype.ext
    apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
    rw [Jets.liftTruncatedArcToOpen_fac, Category.assoc, Jets.liftTruncatedArcToOpen_fac]
    rfl
  funext i k
  change Jets.truncArcCoeff ℂ m k
      (affineRingPointEquiv W (TruncArcRing ℂ m)
        (Jets.liftTruncatedArcToOpen hP (schemeTruncatedArcConj g m ε φ))
        (hP.coordMap (MvPolynomial.X i))) =
    Complex.conjAe (Jets.truncArcCoeff ℂ m k
      (affineRingPointEquiv W (TruncArcRing ℂ m)
        (Jets.liftTruncatedArcToOpen hP φ)
        (hP.coordMap (MvPolynomial.X i))))
  rw [hlift, affineRingPointEquiv_baseChange W cAlg (Jets.liftTruncatedArcToOpen hP φ),
    AlgHom.comp_apply]
  exact Jets.truncArcCoeff_conj m _ k

/-- Identification of the real scheme-theoretic truncated arcs `SchemeTruncatedArcs g ℝ m ε` with
the real points of `jetDihedralVariety C m ε` (and of `jetVarietyReal C m ε`). -/
def PresentsGerm.schemeTruncatedArcsRealEquiv {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) (ε : ℝ) :
    SchemeTruncatedArcs g ℝ m ε ≃ RealForm.Point (jetDihedralVariety C m ε).toRealForm :=
  (hP.schemeTruncatedArcsEquiv ℝ m ε).trans (jetDihedralRealPointEquiv C m ε).symm

/-- Identification of the complex scheme-theoretic truncated arcs `SchemeTruncatedArcs g ℂ m ε` with
the complex points of `jetDihedralVariety C m ε`. -/
def PresentsGerm.schemeTruncatedArcsComplexEquiv {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) (ε : ℝ) :
    SchemeTruncatedArcs g ℂ m ε ≃ (jetDihedralVariety C m ε).toRealForm.X.Point (K := ℂ) :=
  (hP.schemeTruncatedArcsEquiv ℂ m ε).trans (jetDihedralComplexPointEquiv C m ε).symm

/-- `PresentsGerm.schemeTruncatedArcsComplexEquiv` intertwines `t ↦ σ_m t` with the `μ̂`-action on
`jetDihedralVariety C m ε`. -/
theorem PresentsGerm.schemeTruncatedArcsComplexEquiv_muHat {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) (ε : ℝ) (σ : muHat) (φ : SchemeTruncatedArcs g ℂ m ε) :
    hP.schemeTruncatedArcsComplexEquiv m ε
        (schemeTruncatedArcScale g ℂ m ε (muHatProj m σ).val
          (by
            have h := (muHatProj m σ).property
            rw [mem_rootsOfUnity] at h
            rw [← Units.val_pow_eq_pow_val, h, Units.val_one]) φ) =
      (jetDihedralVariety C m ε).actionPoint (deltaHatInl σ)
        (hP.schemeTruncatedArcsComplexEquiv m ε φ) := by
  apply (jetDihedralComplexPointEquiv C m ε).injective
  apply Subtype.ext
  rw [jetDihedralComplexPointEquiv_actionPoint_inl]
  simp only [PresentsGerm.schemeTruncatedArcsComplexEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  exact hP.schemeTruncatedArcsEquiv_scale ℂ m ε (muHatProj m σ).val _ φ

/-- `PresentsGerm.schemeTruncatedArcsComplexEquiv` intertwines coefficientwise conjugation on
`ℂ[t]/t^{m+1}` with the real-structure conjugation on `jetDihedralVariety C m ε`. -/
theorem PresentsGerm.schemeTruncatedArcsComplexEquiv_conj {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) (ε : ℝ) (φ : SchemeTruncatedArcs g ℂ m ε) :
    hP.schemeTruncatedArcsComplexEquiv m ε (schemeTruncatedArcConj g m ε φ) =
      (jetDihedralVariety C m ε).actionPoint deltaHatConj
        (hP.schemeTruncatedArcsComplexEquiv m ε φ) := by
  apply (jetDihedralComplexPointEquiv C m ε).injective
  apply Subtype.ext
  rw [jetDihedralComplexPointEquiv_actionPoint_conj]
  simp only [PresentsGerm.schemeTruncatedArcsComplexEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  exact hP.schemeTruncatedArcsEquiv_conj m ε φ

end MotivicMilnor.Section3
