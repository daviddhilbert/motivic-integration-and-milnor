import MilnorSection3
import HilbertMathlib.Foundation.Series.PuiseuxAlgebraicClosedness
import Section2.HahnExample
import Section2.HahnCanonicalExample
import Section2.OMinimalFieldTheoryExample
import Section2.PaperTCVFAxioms
import Section2.PaperTCVFConverse
import Section2.SignedValue
import Section2.CanonicalRecovery

/-!
# Section 4 · The ordered field `ℝ⟨⟨t⟩⟩`, its convex valuation, signed value group, and Example 4.2

Formalization of the opening of Section 4.1 (the `T`-convex setting with `T = RCF`),
Notation 4.1, and Example 4.2 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin),
against the `TCVFAxioms` / `ProperTConvexPair` / `TConvexResidueModel` interfaces of
`generalized-Euler` (`GeneralizedEuler.Section2`).

## Contents

1. **Real closed ordered field `puR = ℝ⟨⟨t⟩⟩` and `T = RCF`**:
   * `RealPuiseux` is a real closed field (`IsRealClosed RealPuiseux`) under its canonical
     order (`0 < x ↔ 0 < x.leadingCoeff`), and `ℝ` is real closed (`real_isRealClosed`).
   * The explicit first-order theory `rcfTheory` of real closed ordered fields in
     `orderedFieldLanguage` (`0, 1, inv, sub, mul, ≤`, with `0⁻¹ = 0`), satisfied by every
     real closed ordered field (in particular `ℝ` and `RealPuiseux`), and conversely every
     ordered field interpreting `terms` and modeling `rcfTheory` is `IsRealClosed`.
   * The ordered-field embedding `realToRealPuiseuxEmb : ℝ ↪[orderedFieldLanguage] RealPuiseux`;
     assuming Tarski–Seidenberg quantifier elimination (`hQE : EliminatesQuantifiers rcfTheory`,
     which is not yet in Mathlib), this is an elementary embedding
     `realToRealPuiseuxElemEmb hQE : ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux` and
     `RealPuiseux ⊨ realTheory`.
2. **Convex hull `O` of `ℝ` in `puR`, `t`-adic valuation ring, proper `T`-convexity, residue field**:
   * `realPuiseuxValuationRing` is the valuation ring of the `t`-adic valuation (series of
     nonnegative order `0 ≤ x.orderTop`) and coincides with the convex hull of `ℝ` in `puR`.
   * Its residue field is isomorphic as an ordered field and `orderedFieldLanguage`-structure
     to `ℝ` via the residue map (`realPuiseuxResidueEquiv`, `realPuiseuxResidueOrderIso`,
     `realPuiseuxResidueLEquiv`).
   * Given `hElem : ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux` extending `realToRealPuiseux`
     (in particular given `hQE : EliminatesQuantifiers rcfTheory`), `O` satisfies both
     `MatchesContinuousFunctions` (Ax. 8) and `IsTConvex` (Ax. 7), proved directly from
     compactness and uniform continuity on `[-N, N]^n ⊆ ℝ^n` transferred along `hElem`,
     yielding `ProperTConvexPair` and (given `MaximalResidueSectionsAgree`) `TConvexResidueModel`.
3. **`RV = puR^× / (1 + 𝓜)`, `K^+`, and Notation 4.1 (`Γ := RV / K^+`, `v = vrv ∘ rv`)**:
   * `1 + 𝓜` is convex, inducing a total order on `RV` (making `RV^+` a linearly ordered
     group and the residue field an ordered field) in which `K^+` is a convex subgroup.
   * Notation 4.1: `RealPuiseuxGamma := RealPuiseuxRV ⧸ realPuiseuxPositiveResidueSubgroup`,
     `realPuiseuxVrv : RV →* Γ`, `realPuiseuxSignedVal := vrv ∘ rv : puR^× →* Γ`, and the
     2-to-1 double cover onto the traditional value group.
4. **Example 4.2**:
   * Leading-term isomorphism `RealPuiseuxRV ≃* Multiplicative ℚ × ℝˣ` (`x ↦ (q, a_q)`).
   * Lexicographic description of the order on each sign branch (`ℚ ⊕ ℝ^+` with dual `ℚ` /
     `e^{-q}` order, `ℚ ⊕ ℝ^-` with direct `ℚ` order, and globally lexicographic in
     `(sgn(a_q) e^{-q}, a_q)`), together with a counterexample showing the two sign branches
     cannot share a single `ℚ × ℝˣ` lexicographic order.
   * Signed value group isomorphism `RealPuiseuxGamma ≃* signedExpRatSubgroup` onto
     `±e^ℚ = e^ℚ ∪ -e^ℚ ⊆ ℝˣ` sending `x ↦ sgn(a_q) e^{-q}` (also an order isomorphism).
5. **Model of `TCVFAxioms` (Example 4.2)**:
   * Rational powers `rationalPowerGraph`, `realPuiseuxNamedFieldPowers`, `realPuiseuxRVPow`,
     `realPuiseuxNamedRVPowers`, and the canonical `L_RCF^RV`-structure `realPuiseuxTCVFStructure`.
   * `realPuiseux_tcvfAxioms` (and `realPuiseux_tcvfAxioms_realTheory` and
     `realPuiseux_canonicalTCVFModel`), verifying all axioms (Ax. 1)–(Ax. 10) of
     `GeneralizedEuler.Section2.TCVFAxioms` on `(RealPuiseux, realPuiseuxValuationRing)`
     under `hQE : EliminatesQuantifiers rcfTheory` (or directly under an elementary embedding
     `hElem : ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux`).

## Namespace conventions

* Paper-level declarations live in `MotivicMilnor.Section4`.
* Auxiliary lemmas and constructions live in `MotivicMilnor.Section4.OrderedPuiseux`.
* Following `MilnorSection2`, `MilnorSection3`, and `GeneralizedEuler.Section2`, the paper's
  additive group `Γ` and additive notation `ℚ ⊕ ℝ^×` are written multiplicatively
  (`Multiplicative ℚ × ℝˣ`, `RV / K^+`, `WithZero` in place of adjoining `∞`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Polynomial
open DiamondIntegral.Section5
open GeneralizedEuler.Section2
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-! ### Auxiliary lemmas (`MotivicMilnor.Section4.OrderedPuiseux`) -/

namespace OrderedPuiseux

/-! #### General odd-degree root criterion from an algebraically closed quadratic conjugate extension -/

/-- If `ι : K →+* L` embeds a field `K` into an algebraically closed field `L` as the fixed field
of a ring involution `c : L ≃+* L`, then every polynomial of odd degree over `K` has a root in
`K`. -/
theorem exists_isRoot_of_odd_natDegree_of_conj_fixed {K L : Type*} [Field K] [Field L]
    [IsAlgClosed L] (ι : K →+* L) (c : L ≃+* L)
    (hc_fix : ∀ x : K, c (ι x) = ι x)
    (hc_inv : ∀ z : L, c (c z) = z)
    (hc_range : ∀ z : L, c z = z → ∃ x : K, ι x = z) :
    ∀ {f : K[X]}, Odd f.natDegree → ∃ x : K, f.IsRoot x := by
  suffices h : ∀ n : ℕ, ∀ f : K[X], f.natDegree = n → Odd n → ∃ x : K, f.IsRoot x from
    fun {f} hf => h f.natDegree f rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hfn hn
    have hfn0 : f.natDegree ≠ 0 := by
      rw [hfn]
      intro h0
      rw [h0] at hn
      exact Nat.not_odd_zero hn
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hfn0
      exact hfn0 rfl
    let g : L[X] := f.map ι
    have hg_natDeg : g.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective ι.injective f
    have hg_deg_ne : g.degree ≠ 0 := by
      intro hdeg
      have : g.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.le
      rw [hg_natDeg] at this
      exact hfn0 this
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hg_deg_ne
    by_cases hcz : c z = z
    · obtain ⟨r, hr⟩ := hc_range z hcz
      refine ⟨r, ?_⟩
      apply ι.injective
      rw [map_zero]
      have heval : ι (f.eval r) = g.eval (ι r) := by
        simp [g]
      rw [heval, hr]
      exact hz
    · have hg_conj : g.map c.toRingHom = g := by
        dsimp only [g]
        rw [Polynomial.map_map]
        congr 1
        ext x
        exact hc_fix x
      have hcz_root : g.IsRoot (c z) := by
        change g.eval (c.toRingHom z) = 0
        rw [← hg_conj, Polynomial.eval_map_apply]
        change c (g.eval z) = 0
        rw [hz, map_zero]
      have hsum_fix : c (z + c z) = z + c z := by
        rw [map_add, hc_inv, add_comm]
      have hprod_fix : c (z * c z) = z * c z := by
        rw [map_mul, hc_inv, mul_comm]
      obtain ⟨s, hs⟩ := hc_range (z + c z) hsum_fix
      obtain ⟨p, hp⟩ := hc_range (z * c z) hprod_fix
      let q : K[X] := X ^ 2 - Polynomial.C s * X + Polynomial.C p
      have hq_map : q.map ι = (X - Polynomial.C z) * (X - Polynomial.C (c z)) := by
        dsimp only [q]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hs, hp,
          map_add, map_mul]
        ring
      have hq_monic : q.Monic := by
        dsimp only [q]
        have h1 : (Polynomial.C s * X - Polynomial.C p).degree < (X ^ 2 : K[X]).degree := by
          rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
          · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
            calc (Polynomial.C s).degree + X.degree ≤ 0 + 1 :=
                  add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
              _ < 2 := by norm_num
          · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
        have hq_eq : X ^ 2 - Polynomial.C s * X + Polynomial.C p =
            X ^ 2 - (Polynomial.C s * X - Polynomial.C p) := by ring
        rw [hq_eq]
        exact (Polynomial.monic_X_pow 2).sub_of_left h1
      have hq_natDeg : q.natDegree = 2 := by
        have h1 := Polynomial.natDegree_map_eq_of_injective ι.injective q
        rw [hq_map, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z)
          (Polynomial.X_sub_C_ne_zero (c z)), Polynomial.natDegree_X_sub_C,
          Polynomial.natDegree_X_sub_C] at h1
        exact h1.symm
      have hq_dvd_g : q.map ι ∣ g := by
        rw [hq_map]
        obtain ⟨g₁, hg₁⟩ := Polynomial.dvd_iff_isRoot.mpr hz
        have hcz_g₁ : g₁.IsRoot (c z) := by
          have h0 : g.eval (c z) = 0 := hcz_root
          rw [hg₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at h0
          rcases mul_eq_zero.mp h0 with hsub | hg₁0
          · exact absurd (sub_eq_zero.mp hsub) hcz
          · exact hg₁0
        obtain ⟨g₂, hg₂⟩ := Polynomial.dvd_iff_isRoot.mpr hcz_g₁
        exact ⟨g₂, by rw [hg₁, hg₂, mul_assoc]⟩
      let h : K[X] := f /ₘ q
      let r : K[X] := f %ₘ q
      have hdiv : r + q * h = f := Polynomial.modByMonic_add_div f q
      have hr_deg : r.degree < q.degree := Polynomial.degree_modByMonic_lt f hq_monic
      have hr_map_dvd : q.map ι ∣ r.map ι := by
        have hg_eq : r.map ι + q.map ι * h.map ι = g := by
          have := congrArg (Polynomial.map ι) hdiv
          simpa only [Polynomial.map_add, Polynomial.map_mul, g] using this
        have hsub : r.map ι = g - q.map ι * h.map ι := eq_sub_of_add_eq hg_eq
        rw [hsub]
        exact dvd_sub hq_dvd_g (dvd_mul_right _ _)
      have hr_map_deg : (r.map ι).degree < (q.map ι).degree := by
        rw [Polynomial.degree_map_eq_of_injective ι.injective,
          Polynomial.degree_map_eq_of_injective ι.injective]
        exact hr_deg
      have hr_map_zero : r.map ι = 0 :=
        Polynomial.eq_zero_of_dvd_of_degree_lt hr_map_dvd hr_map_deg
      have hr_zero : r = 0 :=
        Polynomial.map_injective ι ι.injective (by rwa [Polynomial.map_zero])
      have hf_eq : f = q * h := by
        rw [← hdiv, hr_zero, zero_add]
      have hh0 : h ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hf_eq
        exact hf0 hf_eq
      have hq0 : q ≠ 0 := hq_monic.ne_zero
      have hdeg_sum : f.natDegree = 2 + h.natDegree := by
        rw [hf_eq, Polynomial.natDegree_mul hq0 hh0, hq_natDeg]
      have hh_lt : h.natDegree < n := by omega
      have hh_odd : Odd h.natDegree := by
        rcases hn with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        omega
      obtain ⟨x, hx⟩ := ih h.natDegree hh_lt h rfl hh_odd
      refine ⟨x, ?_⟩
      rw [Polynomial.IsRoot, hf_eq, Polynomial.eval_mul, hx, mul_zero]

/-! #### Term and formula builders in `orderedFieldLanguage` -/

def zeroTerm {α : Type*} : orderedFieldLanguage.Term α := .func .zero Fin.elim0
def oneTerm {α : Type*} : orderedFieldLanguage.Term α := .func .one Fin.elim0
def subTerm {α : Type*} (u v : orderedFieldLanguage.Term α) : orderedFieldLanguage.Term α :=
  .func .sub ![u, v]
def mulTerm {α : Type*} (u v : orderedFieldLanguage.Term α) : orderedFieldLanguage.Term α :=
  .func .mul ![u, v]
def invTerm {α : Type*} (u : orderedFieldLanguage.Term α) : orderedFieldLanguage.Term α :=
  .func .inv ![u]
def negTerm {α : Type*} (u : orderedFieldLanguage.Term α) : orderedFieldLanguage.Term α :=
  subTerm zeroTerm u
def addTerm {α : Type*} (u v : orderedFieldLanguage.Term α) : orderedFieldLanguage.Term α :=
  subTerm u (negTerm v)

/-- `u ^ n` as a term in `orderedFieldLanguage`. -/
def powTerm {α : Type*} (u : orderedFieldLanguage.Term α) : ℕ → orderedFieldLanguage.Term α
  | 0 => oneTerm
  | n + 1 => mulTerm (powTerm u n) u

/-- `u ^ k` for `k : ℤ` as a term in `orderedFieldLanguage` (using `inv` for negative exponents). -/
def zpowTerm {α : Type*} (u : orderedFieldLanguage.Term α) : ℤ → orderedFieldLanguage.Term α
  | Int.ofNat n => powTerm u n
  | Int.negSucc n => invTerm (powTerm u (n + 1))

/-- Natural number numeral `n` as a closed term in `orderedFieldLanguage`. -/
def natTerm {α : Type*} : ℕ → orderedFieldLanguage.Term α
  | 0 => zeroTerm
  | n + 1 => addTerm (natTerm n) oneTerm

/-- Positive rational `1 / (m + 1)` as a closed term in `orderedFieldLanguage`. -/
def invNatTerm {α : Type*} (m : ℕ) : orderedFieldLanguage.Term α :=
  invTerm (natTerm (m + 1))

/-- `u ≤ v` as a formula in `orderedFieldLanguage`. -/
def leForm {α : Type*} (u v : orderedFieldLanguage.Term α) : orderedFieldLanguage.Formula α :=
  Relations.formula Rel.le ![u, v]

/-- `u < v` as a formula in `orderedFieldLanguage`. -/
def ltForm {α : Type*} (u v : orderedFieldLanguage.Term α) : orderedFieldLanguage.Formula α :=
  leForm u v ⊓ (u.equal v).not

/-- Finite conjunction of a `Fin n`-indexed family of formulas. -/
def allFinFormula {α : Type*} : ∀ {n : ℕ}, (Fin n → orderedFieldLanguage.Formula α) →
    orderedFieldLanguage.Formula α
  | 0, _ => ⊤
  | _ + 1, φ => φ 0 ⊓ allFinFormula (fun i => φ i.succ)

/-- Horner representation of the monic polynomial `x^n + ∑_{i < n} a_i x^i`. -/
def monicPolyTerm {α : Type*} : ∀ {n : ℕ}, (Fin n → orderedFieldLanguage.Term α) →
    orderedFieldLanguage.Term α → orderedFieldLanguage.Term α
  | 0, _, _ => oneTerm
  | _ + 1, a, x => addTerm (mulTerm (monicPolyTerm (fun i => a i.succ) x) x) (a 0)

section TermRealize

variable {K : Type*} [Field K] [LinearOrder K] [orderedFieldLanguage.Structure K]

@[simp] theorem realize_zeroTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (v : α → K) :
    (zeroTerm (α := α)).realize v = 0 := by
  have h := hF.zero
  simp only [zeroTerm, terms, Term.realize] at h ⊢
  convert h using 1
  congr 1
  funext i
  exact i.elim0

@[simp] theorem realize_oneTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (v : α → K) :
    (oneTerm (α := α)).realize v = 1 := by
  have h := hF.one
  simp only [oneTerm, terms, Term.realize] at h ⊢
  convert h using 1
  congr 1
  funext i
  exact i.elim0

@[simp] theorem realize_subTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u w : orderedFieldLanguage.Term α) (v : α → K) :
    (subTerm u w).realize v = u.realize v - w.realize v := by
  have h := hF.sub ![u.realize v, w.realize v]
  simp only [subTerm, terms, Term.realize] at h ⊢
  have harg : (fun i => Term.realize v (![u, w] i)) = ![u.realize v, w.realize v] := by
    funext i; fin_cases i <;> rfl
  rw [harg]
  exact h

@[simp] theorem realize_mulTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u w : orderedFieldLanguage.Term α) (v : α → K) :
    (mulTerm u w).realize v = u.realize v * w.realize v := by
  have h := hF.mul ![u.realize v, w.realize v]
  simp only [mulTerm, terms, Term.realize] at h ⊢
  have harg : (fun i => Term.realize v (![u, w] i)) = ![u.realize v, w.realize v] := by
    funext i; fin_cases i <;> rfl
  rw [harg]
  exact h

@[simp] theorem realize_invTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u : orderedFieldLanguage.Term α) (v : α → K) :
    (invTerm u).realize v = (u.realize v)⁻¹ := by
  have h := hF.inv ![u.realize v]
  simp only [invTerm, terms, Term.realize] at h ⊢
  have harg : (fun i => Term.realize v (![u] i)) = ![u.realize v] := by
    funext i; fin_cases i; rfl
  rw [harg]
  exact h

@[simp] theorem realize_negTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u : orderedFieldLanguage.Term α) (v : α → K) :
    (negTerm u).realize v = -(u.realize v) := by
  simp [negTerm, realize_subTerm hF, realize_zeroTerm hF]

@[simp] theorem realize_addTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u w : orderedFieldLanguage.Term α) (v : α → K) :
    (addTerm u w).realize v = u.realize v + w.realize v := by
  rw [addTerm, realize_subTerm hF, realize_negTerm hF, sub_neg_eq_add]

@[simp] theorem realize_powTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u : orderedFieldLanguage.Term α) (n : ℕ) (v : α → K) :
    (powTerm u n).realize v = (u.realize v) ^ n := by
  induction n with
  | zero => simp [powTerm, realize_oneTerm hF]
  | succ n ih => simp [powTerm, realize_mulTerm hF, ih, pow_succ]

@[simp] theorem realize_zpowTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u : orderedFieldLanguage.Term α) (k : ℤ) (v : α → K) :
    (zpowTerm u k).realize v = (u.realize v) ^ k := by
  cases k with
  | ofNat n =>
    simp [zpowTerm, realize_powTerm hF]
  | negSucc n =>
    simp [zpowTerm, realize_invTerm hF, realize_powTerm hF, zpow_negSucc]

@[simp] theorem realize_natTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (n : ℕ) (v : α → K) :
    (natTerm (α := α) n).realize v = (n : K) := by
  induction n with
  | zero => simp [natTerm, realize_zeroTerm hF]
  | succ n ih => simp [natTerm, realize_addTerm hF, realize_oneTerm hF, ih]

@[simp] theorem realize_invNatTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (m : ℕ) (v : α → K) :
    (invNatTerm (α := α) m).realize v = ((m + 1 : ℕ) : K)⁻¹ := by
  simp [invNatTerm, realize_invTerm hF, realize_natTerm hF]

@[simp] theorem realize_leForm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u w : orderedFieldLanguage.Term α) (v : α → K) :
    (leForm u w).Realize v ↔ u.realize v ≤ w.realize v := by
  have h := hF.le ![u.realize v, w.realize v]
  simp only [leForm, terms, Formula.realize_rel] at h ⊢
  have harg : (fun i => Term.realize v (![u, w] i)) = ![u.realize v, w.realize v] := by
    funext i
    fin_cases i <;> rfl
  rw [harg]
  exact h

@[simp] theorem realize_ltForm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} (u w : orderedFieldLanguage.Term α) (v : α → K) :
    (ltForm u w).Realize v ↔ u.realize v < w.realize v := by
  simp only [ltForm, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    realize_leForm hF]
  exact lt_iff_le_and_ne.symm

omit [Field K] [LinearOrder K] in
theorem realize_allFinFormula {α : Type*} {n : ℕ}
    (φ : Fin n → orderedFieldLanguage.Formula α) (v : α → K) :
    (allFinFormula φ).Realize v ↔ ∀ i : Fin n, (φ i).Realize v := by
  induction n with
  | zero =>
    simp [allFinFormula]
  | succ n ih =>
    simp only [allFinFormula, Formula.realize_inf, ih]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

theorem realize_monicPolyTerm (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {α : Type*} : ∀ {n : ℕ} (a : Fin n → orderedFieldLanguage.Term α)
      (x : orderedFieldLanguage.Term α) (v : α → K),
      (monicPolyTerm a x).realize v =
        (x.realize v) ^ n + ∑ i : Fin n, (a i).realize v * (x.realize v) ^ (i : ℕ)
  | 0, _, _, _ => by
    simp [monicPolyTerm, realize_oneTerm hF]
  | n + 1, a, x, v => by
    simp only [monicPolyTerm, realize_addTerm hF, realize_mulTerm hF,
      realize_monicPolyTerm hF]
    rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul, Fin.val_zero, pow_zero, mul_one, pow_succ]
    have hsum : ∑ i : Fin n, (a i.succ).realize v * (x.realize v) ^ (i : ℕ) * x.realize v =
        ∑ i : Fin n, (a i.succ).realize v * (x.realize v) ^ (i.succ : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ, mul_assoc]
    rw [hsum]
    ring

end TermRealize

/-! #### Axioms of `rcfTheory` in `orderedFieldLanguage` -/

/-- Sentence stating `∀ x, 0 ≤ x → ∃ y, y * y = x`. -/
def posSquareSentence : orderedFieldLanguage.Sentence :=
  Formula.iAlls (Fin 1)
    ((leForm zeroTerm (.var (.inr 0))).imp
      (Formula.iExs (Fin 1)
        ((mulTerm (.var (.inr 0)) (.var (.inr 0))).equal (.var (.inl (.inr 0))))))

/-- Sentence stating that every monic polynomial of odd degree `2k + 1` has a root. -/
def oddPolyRootSentence (k : ℕ) : orderedFieldLanguage.Sentence :=
  Formula.iAlls (Fin (2 * k + 1))
    (Formula.iExs (Fin 1)
      ((monicPolyTerm (fun i : Fin (2 * k + 1) => Term.var (.inl (.inr i)))
        (.var (.inr 0))).equal zeroTerm))

/-- First-order axioms of linearly ordered fields with `0⁻¹ = 0` in `orderedFieldLanguage`. -/
def orderedFieldAxioms : orderedFieldLanguage.Theory :=
  let v3 (i : Fin 3) : orderedFieldLanguage.Term (Empty ⊕ Fin 3) := .var (.inr i)
  let v2 (i : Fin 2) : orderedFieldLanguage.Term (Empty ⊕ Fin 2) := .var (.inr i)
  let v1 : orderedFieldLanguage.Term (Empty ⊕ Fin 1) := .var (.inr 0)
  { Formula.iAlls (Fin 3)
      ((addTerm (addTerm (v3 0) (v3 1)) (v3 2)).equal (addTerm (v3 0) (addTerm (v3 1) (v3 2)))),
    Formula.iAlls (Fin 1) ((addTerm v1 zeroTerm).equal v1),
    Formula.iAlls (Fin 1) ((addTerm v1 (negTerm v1)).equal zeroTerm),
    Formula.iAlls (Fin 2) ((addTerm (v2 0) (v2 1)).equal (addTerm (v2 1) (v2 0))),
    Formula.iAlls (Fin 2) ((subTerm (v2 0) (v2 1)).equal (addTerm (v2 0) (negTerm (v2 1)))),
    Formula.iAlls (Fin 3)
      ((mulTerm (mulTerm (v3 0) (v3 1)) (v3 2)).equal (mulTerm (v3 0) (mulTerm (v3 1) (v3 2)))),
    Formula.iAlls (Fin 1) ((mulTerm v1 oneTerm).equal v1),
    Formula.iAlls (Fin 2) ((mulTerm (v2 0) (v2 1)).equal (mulTerm (v2 1) (v2 0))),
    Formula.iAlls (Fin 3)
      ((mulTerm (v3 0) (addTerm (v3 1) (v3 2))).equal
        (addTerm (mulTerm (v3 0) (v3 1)) (mulTerm (v3 0) (v3 2)))),
    (zeroTerm (α := Empty)).equal oneTerm |>.not,
    Formula.iAlls (Fin 1) (((v1.equal zeroTerm).not).imp ((mulTerm v1 (invTerm v1)).equal oneTerm)),
    (invTerm (zeroTerm (α := Empty))).equal zeroTerm,
    Formula.iAlls (Fin 1) (leForm v1 v1),
    Formula.iAlls (Fin 2) ((leForm (v2 0) (v2 1)).imp ((leForm (v2 1) (v2 0)).imp ((v2 0).equal (v2 1)))),
    Formula.iAlls (Fin 3) ((leForm (v3 0) (v3 1)).imp ((leForm (v3 1) (v3 2)).imp (leForm (v3 0) (v3 2)))),
    Formula.iAlls (Fin 2) ((leForm (v2 0) (v2 1)) ⊔ (leForm (v2 1) (v2 0))),
    Formula.iAlls (Fin 3) ((leForm (v3 0) (v3 1)).imp (leForm (addTerm (v3 0) (v3 2)) (addTerm (v3 1) (v3 2)))),
    Formula.iAlls (Fin 2)
      ((leForm zeroTerm (v2 0)).imp ((leForm zeroTerm (v2 1)).imp (leForm zeroTerm (mulTerm (v2 0) (v2 1))))) }

theorem models_orderedFieldAxioms {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [orderedFieldLanguage.Structure K] (hF : InterpretsOrderedFieldTerms (A := K) terms) :
    K ⊨ orderedFieldAxioms := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_addTerm hF, add_assoc]
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_addTerm hF, realize_zeroTerm hF]
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_addTerm hF, realize_negTerm hF,
      realize_zeroTerm hF]
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_addTerm hF, add_comm]
  · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_equal,
      realize_subTerm hF, realize_addTerm hF, realize_negTerm hF, Term.realize_var, Sum.elim_inr]
    exact fun w => sub_eq_add_neg (w 0) (w 1)
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_mulTerm hF, mul_assoc]
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_mulTerm hF, realize_oneTerm hF]
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_mulTerm hF, mul_comm]
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_mulTerm hF, realize_addTerm hF, mul_add]
  · simp [Sentence.Realize, Formula.realize_not, Formula.realize_equal, realize_zeroTerm hF,
      realize_oneTerm hF]
  · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
      Formula.realize_equal, realize_mulTerm hF, realize_invTerm hF, realize_zeroTerm hF,
      realize_oneTerm hF, Term.realize_var, Sum.elim_inr]
    exact fun w hw => mul_inv_cancel₀ hw
  · simp [Sentence.Realize, Formula.realize_equal, realize_invTerm hF, realize_zeroTerm hF]
  · simp [Sentence.Realize, Formula.realize_iAlls, realize_leForm hF]
  · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_equal,
      realize_leForm hF, Term.realize_var, Sum.elim_inr]
    exact fun w h1 h2 => le_antisymm h1 h2
  · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, realize_leForm hF,
      Term.realize_var, Sum.elim_inr]
    exact fun w h1 h2 => le_trans h1 h2
  · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_sup, realize_leForm hF,
      Term.realize_var, Sum.elim_inr]
    exact fun w => le_total (w 0) (w 1)
  · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, realize_leForm hF,
      realize_addTerm hF, Term.realize_var, Sum.elim_inr]
    exact fun w h => add_le_add_left h (w 2)
  · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, realize_leForm hF,
      realize_zeroTerm hF, realize_mulTerm hF, Term.realize_var, Sum.elim_inr]
    exact fun w h1 h2 => mul_nonneg h1 h2

/-! #### Unique positive rational powers in any real closed ordered field -/

/-- In any real closed ordered field, every positive element has a unique positive `n`-th root
for every `n ≠ 0`. -/
theorem existsUnique_pos_root {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {a : K} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) :
    ∃! y : K, 0 < y ∧ y ^ n = a := by
  obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_nonneg ha.le hn
  have hr_ne : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hr
    exact ha.ne' hr
  have habs_pow : |r| ^ n = a := by
    rcases Nat.even_or_odd n with he | ho
    · rw [he.pow_abs, ← hr]
    · have hr_pos : 0 < r := by
        by_contra hle
        push Not at hle
        rcases hle.eq_or_lt with rfl | hneg
        · exact hr_ne rfl
        · exact (ho.pow_neg hneg).not_gt (hr ▸ ha)
      rw [abs_of_pos hr_pos, ← hr]
  refine ⟨|r|, ⟨abs_pos.mpr hr_ne, habs_pow⟩, ?_⟩
  rintro y ⟨hy_pos, hy_pow⟩
  exact (pow_left_inj₀ hy_pos.le (abs_nonneg r) hn).mp (hy_pow.trans habs_pow.symm)

private def rcfRatPowFun (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (q : ℚ) (x : PositiveField K) : PositiveField K :=
  ⟨Classical.choose (existsUnique_pos_root (zpow_pos x.property q.num) q.den_nz),
    (Classical.choose_spec (existsUnique_pos_root (zpow_pos x.property q.num) q.den_nz)).1.1⟩

private theorem rcfRatPowFun_pow_den {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (q : ℚ) (x : PositiveField K) :
    (rcfRatPowFun K q x : K) ^ q.den = (x : K) ^ q.num :=
  (Classical.choose_spec (existsUnique_pos_root (zpow_pos x.property q.num) q.den_nz)).1.2

private theorem rcfRatPowFun_eq_of_pow_den {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (q : ℚ) (x y : PositiveField K)
    (h : (y : K) ^ q.den = (x : K) ^ q.num) :
    rcfRatPowFun K q x = y := by
  apply Subtype.ext
  exact (Classical.choose_spec (existsUnique_pos_root (zpow_pos x.property q.num) q.den_nz)).2
    y ⟨y.property, h⟩ |>.symm

/-- The unique positive rational power `x ↦ x ^ q` on `PositiveField K` for any real closed
ordered field `K`. -/
def rcfRatPow (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (q : ℚ) : PositiveField K →* PositiveField K where
  toFun := rcfRatPowFun K q
  map_one' := rcfRatPowFun_eq_of_pow_den q 1 1 (by simp)
  map_mul' x y := by
    apply rcfRatPowFun_eq_of_pow_den
    change ((rcfRatPowFun K q x : K) * (rcfRatPowFun K q y : K)) ^ q.den =
      ((x : K) * (y : K)) ^ q.num
    rw [mul_pow, rcfRatPowFun_pow_den, rcfRatPowFun_pow_den, mul_zpow]

theorem rcfRatPow_pow_den {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (q : ℚ) (x : PositiveField K) :
    ((rcfRatPow K q x : PositiveField K) : K) ^ q.den = (x : K) ^ q.num :=
  rcfRatPowFun_pow_den q x

theorem rcfRatPow_eq_of_pow_den {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (q : ℚ) (x y : PositiveField K)
    (h : (y : K) ^ q.den = (x : K) ^ q.num) :
    rcfRatPow K q x = y :=
  rcfRatPowFun_eq_of_pow_den q x y h

theorem rcfRatPow_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (x : PositiveField K) : rcfRatPow K 0 x = 1 :=
  rcfRatPow_eq_of_pow_den 0 x 1 (by simp)

theorem rcfRatPow_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (x : PositiveField K) : rcfRatPow K 1 x = x :=
  rcfRatPow_eq_of_pow_den 1 x x (by simp)

theorem rcfRatPow_add {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (q₁ q₂ : ℚ) (x : PositiveField K) :
    rcfRatPow K (q₁ + q₂) x = rcfRatPow K q₁ x * rcfRatPow K q₂ x := by
  apply Subtype.ext
  let b : ℕ := q₁.den * q₂.den * (q₁ + q₂).den
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero q₁.den_nz q₂.den_nz) (q₁ + q₂).den_nz
  apply (pow_left_inj₀ (rcfRatPow K (q₁ + q₂) x).property.le
    (rcfRatPow K q₁ x * rcfRatPow K q₂ x).property.le hb).mp
  have hexp : (q₁ + q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ) =
      q₁.num * ((q₂.den * (q₁ + q₂).den : ℕ) : ℤ) +
        q₂.num * ((q₁.den * (q₁ + q₂).den : ℕ) : ℤ) := by
    have h1 : (q₁.num : ℚ) / q₁.den = q₁ := Rat.num_div_den q₁
    have h2 : (q₂.num : ℚ) / q₂.den = q₂ := Rat.num_div_den q₂
    have h3 : ((q₁ + q₂).num : ℚ) / (q₁ + q₂).den = q₁ + q₂ := Rat.num_div_den (q₁ + q₂)
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hd3 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz
    have hQ : ((q₁ + q₂).num : ℚ) * (q₁.den * q₂.den) =
        (q₁.num : ℚ) * (q₂.den * (q₁ + q₂).den) + (q₂.num : ℚ) * (q₁.den * (q₁ + q₂).den) := by
      have hsum : ((q₁ + q₂).num : ℚ) / (q₁ + q₂).den =
          (q₁.num : ℚ) / q₁.den + (q₂.num : ℚ) / q₂.den := by rw [h3, h1, h2]
      field_simp at hsum
      linarith
    exact_mod_cast hQ
  have hlhs : ((rcfRatPow K (q₁ + q₂) x : PositiveField K) : K) ^ b =
      (x : K) ^ ((q₁ + q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ)) := by
    dsimp only [b]
    rw [mul_comm (q₁.den * q₂.den), pow_mul, rcfRatPow_pow_den, ← zpow_natCast, ← zpow_mul]
  have hrhs : ((rcfRatPow K q₁ x * rcfRatPow K q₂ x : PositiveField K) : K) ^ b =
      (x : K) ^ (q₁.num * ((q₂.den * (q₁ + q₂).den : ℕ) : ℤ) +
        q₂.num * ((q₁.den * (q₁ + q₂).den : ℕ) : ℤ)) := by
    change ((rcfRatPow K q₁ x : K) * (rcfRatPow K q₂ x : K)) ^ b = _
    rw [mul_pow, zpow_add₀ x.property.ne']
    congr 1
    · have hb1 : b = q₁.den * (q₂.den * (q₁ + q₂).den) := by dsimp [b]; ring
      rw [hb1, pow_mul, rcfRatPow_pow_den, ← zpow_natCast, ← zpow_mul]
    · have hb2 : b = q₂.den * (q₁.den * (q₁ + q₂).den) := by dsimp [b]; ring
      rw [hb2, pow_mul, rcfRatPow_pow_den, ← zpow_natCast, ← zpow_mul]
  rw [hlhs, hrhs, hexp]

theorem rcfRatPow_mul {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (q₁ q₂ : ℚ) (x : PositiveField K) :
    rcfRatPow K (q₁ * q₂) x = rcfRatPow K q₁ (rcfRatPow K q₂ x) := by
  apply Subtype.ext
  let b : ℕ := q₁.den * q₂.den * (q₁ * q₂).den
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero q₁.den_nz q₂.den_nz) (q₁ * q₂).den_nz
  apply (pow_left_inj₀ (rcfRatPow K (q₁ * q₂) x).property.le
    (rcfRatPow K q₁ (rcfRatPow K q₂ x)).property.le hb).mp
  have hexp : (q₁ * q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ) =
      q₂.num * (q₁.num * ((q₁ * q₂).den : ℤ)) := by
    have h1 : (q₁.num : ℚ) / q₁.den = q₁ := Rat.num_div_den q₁
    have h2 : (q₂.num : ℚ) / q₂.den = q₂ := Rat.num_div_den q₂
    have h3 : ((q₁ * q₂).num : ℚ) / (q₁ * q₂).den = q₁ * q₂ := Rat.num_div_den (q₁ * q₂)
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hd3 : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).den_nz
    have hQ : ((q₁ * q₂).num : ℚ) * (q₁.den * q₂.den) =
        (q₂.num : ℚ) * ((q₁.num : ℚ) * (q₁ * q₂).den) := by
      have hprod : ((q₁ * q₂).num : ℚ) / (q₁ * q₂).den =
          ((q₁.num : ℚ) / q₁.den) * ((q₂.num : ℚ) / q₂.den) := by rw [h3, h1, h2]
      field_simp at hprod
      linarith
    exact_mod_cast hQ
  have hlhs : ((rcfRatPow K (q₁ * q₂) x : PositiveField K) : K) ^ b =
      (x : K) ^ ((q₁ * q₂).num * ((q₁.den * q₂.den : ℕ) : ℤ)) := by
    dsimp only [b]
    rw [mul_comm (q₁.den * q₂.den), pow_mul, rcfRatPow_pow_den, ← zpow_natCast, ← zpow_mul]
  have hrhs : ((rcfRatPow K q₁ (rcfRatPow K q₂ x) : PositiveField K) : K) ^ b =
      (x : K) ^ (q₂.num * (q₁.num * ((q₁ * q₂).den : ℤ))) := by
    have hb1 : b = q₁.den * (q₂.den * (q₁ * q₂).den) := by dsimp [b]; ring
    rw [hb1, pow_mul, rcfRatPow_pow_den, ← zpow_natCast, ← zpow_mul]
    have hcomm : q₁.num * ((q₂.den * (q₁ * q₂).den : ℕ) : ℤ) =
        (q₂.den : ℤ) * (q₁.num * ((q₁ * q₂).den : ℤ)) := by push_cast; ring
    rw [hcomm, zpow_mul, zpow_natCast, rcfRatPow_pow_den, ← zpow_mul]
  rw [hlhs, hrhs, hexp]

theorem rcfRatPow_strictMono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {q : ℚ} (hq : 0 < q) : StrictMono (rcfRatPow K q) := by
  intro x y hxy
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hlt : (x : K) ^ q.num < (y : K) ^ q.num := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, q.num = (m + 1 : ℕ) :=
      ⟨(q.num - 1).toNat, by omega⟩
    rw [hm, zpow_natCast, zpow_natCast]
    exact pow_lt_pow_left₀ (show (x : K) < (y : K) from hxy) x.property.le (Nat.succ_ne_zero m)
  rw [← rcfRatPow_pow_den q x, ← rcfRatPow_pow_den q y] at hlt
  by_contra hge
  push Not at hge
  exact hlt.not_ge (pow_le_pow_left₀ (rcfRatPow K q y).property.le
    (show (rcfRatPow K q y : K) ≤ (rcfRatPow K q x : K) from hge) q.den)

end OrderedPuiseux

/-! ### Part 1: `puR` is a real closed ordered field, `T = RCF`, and `ℝ ⊆ puR` -/

/-- The canonical order on `ℝ⟨⟨t⟩⟩` has as positive elements precisely the series with positive
leading coefficient (re-exported from `MotivicMilnor.Section3.realPuiseux_pos_iff` for Part 1). -/
theorem realPuiseux_pos_iff_leadingCoeff_pos (x : RealPuiseux) :
    (0 : RealPuiseux) < x ↔ 0 < (x : HahnSeries ℚ ℝ).leadingCoeff :=
  realPuiseux_pos_iff x

/-- Every positive element of `ℝ⟨⟨t⟩⟩` is a square in `ℝ⟨⟨t⟩⟩`.

Formalizes the positive-square property of real closedness for `puR` in §4.1 and Example 4.2. -/
theorem realPuiseux_isSquare_of_pos {x : RealPuiseux} (hx : 0 < x) : IsSquare x :=
  (realPuiseux_nonneg_iff_isSquare x).mp hx.le

/-- Every odd-degree polynomial over `ℝ⟨⟨t⟩⟩` has a root in `ℝ⟨⟨t⟩⟩`.

Formalizes the odd-degree root property of real closedness for `puR` in Example 4.2. -/
theorem realPuiseux_exists_isRoot_of_odd_natDegree {f : RealPuiseux[X]} (hf : Odd f.natDegree) :
    ∃ x : RealPuiseux, f.IsRoot x := by
  let _ : IsAlgClosed ComplexPuiseux := puiseuxAlgebraicallyClosed ℂ
  exact OrderedPuiseux.exists_isRoot_of_odd_natDegree_of_conj_fixed
    realPuiseuxToComplexPuiseux puiseuxConj
    puiseuxConj_apply_realPuiseux
    puiseuxConj_conj
    (fun z hz => (puiseuxConj_fixed_iff z).mp hz)
    hf

/-- `ℝ⟨⟨t⟩⟩` is a real closed field (an ordered field in which every nonnegative element is a
square and every odd-degree polynomial has a root), with the canonical order whose positive
elements are the series with positive leading coefficient (`realPuiseux_pos_iff`).

Formalizes that `puR` is a model of `RCF` in §4.1 and Example 4.2. -/
instance realPuiseuxIsRealClosed : IsRealClosed RealPuiseux :=
  IsRealClosed.of_linearOrderedField
    (fun hx => (realPuiseux_nonneg_iff_isSquare _).mp hx)
    realPuiseux_exists_isRoot_of_odd_natDegree

/-- `ℝ` is a real closed field.

Formalizes the assumption in §4.1 that `ℝ` is a model of `T = RCF`. -/
theorem real_isRealClosed : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField
    (fun {x} hx => ⟨Real.sqrt x, (Real.mul_self_sqrt hx).symm⟩)
    (OrderedPuiseux.exists_isRoot_of_odd_natDegree_of_conj_fixed
      Complex.ofRealHom Complex.conjAe.toRingEquiv
      Complex.conj_ofReal
      (fun z => star_star z)
      (fun z hz => ⟨z.re, by
        apply Complex.ext
        · exact Complex.ofReal_re z.re
        · have him := congrArg Complex.im hz
          change -z.im = z.im at him
          change (z.re : ℂ).im = z.im
          rw [Complex.ofReal_im]
          linarith⟩))

namespace OrderedPuiseux

theorem rcfRatPow_real (q : ℚ) (x : PositiveField ℝ) :
    letI := real_isRealClosed
    ((rcfRatPow ℝ q x : PositiveField ℝ) : ℝ) = (x : ℝ) ^ (q : ℝ) := by
  let _ := real_isRealClosed
  have h : (rcfRatPow ℝ q x) = ⟨(x : ℝ) ^ (q : ℝ), Real.rpow_pos_of_pos x.property _⟩ := by
    apply rcfRatPow_eq_of_pow_den
    change ((x : ℝ) ^ (q : ℝ)) ^ q.den = (x : ℝ) ^ q.num
    rw [← Real.rpow_natCast, ← Real.rpow_mul x.property.le]
    have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
      have h1 : (q.num : ℝ) / q.den = (q : ℝ) := by exact_mod_cast Rat.num_div_den q
      have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [← h1, div_mul_cancel₀ _ hd]
    rw [hq, Real.rpow_intCast]
  exact congrArg Subtype.val h

end OrderedPuiseux

/-- The canonical constant-series field embedding `ℝ ↪ ℝ⟨⟨t⟩⟩`.

Formalizes the inclusion `ℝ ⊆ ℝ⟨⟨t⟩⟩` in §4.1. -/
def realToRealPuiseux : ℝ →+* RealPuiseux :=
  puiseuxConstant (k := ℝ)

@[simp]
theorem realToRealPuiseux_coe (r : ℝ) :
    (realToRealPuiseux r : HahnSeries ℚ ℝ) = HahnSeries.C r :=
  puiseuxConstant_coe r

@[simp]
theorem realToRealPuiseux_coeff_zero (r : ℝ) :
    (realToRealPuiseux r : HahnSeries ℚ ℝ).coeff 0 = r := by
  rw [realToRealPuiseux_coe, HahnSeries.C_apply, HahnSeries.coeff_single_same]

theorem realToRealPuiseux_le_iff (a b : ℝ) :
    realToRealPuiseux a ≤ realToRealPuiseux b ↔ a ≤ b := by
  rw [← sub_nonneg, ← map_sub, realPuiseux_nonneg_iff, realToRealPuiseux_coe,
    HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single, sub_nonneg]

theorem realToRealPuiseux_lt_iff (a b : ℝ) :
    realToRealPuiseux a < realToRealPuiseux b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, realToRealPuiseux_le_iff, realToRealPuiseux_le_iff]

theorem realToRealPuiseux_strictMono : StrictMono realToRealPuiseux :=
  fun _ _ h => (realToRealPuiseux_lt_iff _ _).mpr h

/-- **§4.1**: `ℝ⟨⟨t⟩⟩` is a nonarchimedean ordered field containing `ℝ`: `puiseuxRoot (k := ℝ) 1`
is a positive element strictly smaller than `realToRealPuiseux r` for all `r > 0`, and its
inverse exceeds `realToRealPuiseux r` for all `r : ℝ`. -/
theorem realPuiseux_nonarchimedean :
    (∃ ε : RealPuiseux, 0 < ε ∧ ∀ r : ℝ, 0 < r → ε < realToRealPuiseux r) ∧
      (∃ M : RealPuiseux, ∀ r : ℝ, realToRealPuiseux r < M) := by
  have ht_pos : (0 : RealPuiseux) < puiseuxRoot (k := ℝ) 1 := puiseuxRoot_real_pos 1
  have ht_coe : (puiseuxRoot (k := ℝ) 1 : HahnSeries ℚ ℝ) = HahnSeries.single (1 : ℚ) (1 : ℝ) := by
    rw [puiseuxRoot_coe]
    norm_num
  have ht_lt : ∀ r : ℝ, 0 < r → puiseuxRoot (k := ℝ) 1 < realToRealPuiseux r := by
    intro r hr
    rw [← sub_pos, realPuiseux_pos_iff, Subfield.coe_sub, realToRealPuiseux_coe,
      HahnSeries.C_apply, ht_coe]
    have hord : (HahnSeries.single (0 : ℚ) r).orderTop <
        (HahnSeries.single (1 : ℚ) (1 : ℝ)).orderTop := by
      rw [HahnSeries.orderTop_single hr.ne', HahnSeries.orderTop_single one_ne_zero]
      exact WithTop.coe_lt_coe.mpr zero_lt_one
    rw [HahnSeries.leadingCoeff_sub hord, HahnSeries.leadingCoeff_of_single]
    exact hr
  refine ⟨⟨puiseuxRoot (k := ℝ) 1, ht_pos, ht_lt⟩, ⟨(puiseuxRoot (k := ℝ) 1)⁻¹, fun r => ?_⟩⟩
  rcases le_or_gt r 0 with hr | hr
  · exact ((realToRealPuiseux_le_iff r 0).mpr hr).trans_lt
      (by rw [map_zero]; exact inv_pos.mpr ht_pos)
  · have hlt := ht_lt r⁻¹ (inv_pos.mpr hr)
    have hinv : realToRealPuiseux r = (realToRealPuiseux r⁻¹)⁻¹ := by
      rw [map_inv₀, inv_inv]
    rw [hinv]
    exact (inv_lt_inv₀ (by rw [← map_zero realToRealPuiseux]; exact (realToRealPuiseux_lt_iff 0 r⁻¹).mpr (inv_pos.mpr hr)) ht_pos).mpr hlt

/-- The first-order theory `RCF` of real closed ordered fields in `orderedFieldLanguage`
(`0, 1, inv, sub, mul, ≤`, with `0⁻¹ = 0`).

Formalizes `RCF` in §4.1 and Example 4.2.

Note on Lean form: `orderedFieldLanguage` is
`GeneralizedEuler.Section2.OMinimalFieldTheoryExample.orderedFieldLanguage`,
whose primitives are `0, 1, inv, sub, mul, ≤` (with `add` and `neg` derived from `0` and `sub`,
and `0⁻¹ = 0` included so that `inv` is total and `rcfTheory` agrees with `realTheory`). -/
def rcfTheory : orderedFieldLanguage.Theory :=
  OrderedPuiseux.orderedFieldAxioms ∪
    {OrderedPuiseux.posSquareSentence} ∪
    Set.range OrderedPuiseux.oddPolyRootSentence

/-- Every real closed linearly ordered field (with its standard `orderedFieldLanguage`-structure)
is a model of `rcfTheory`.

Formalizes that a real closed ordered field is a model of `RCF`. -/
theorem models_rcfTheory_of_isRealClosed (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] :
    letI := standardStructure K
    K ⊨ rcfTheory := by
  let _ := standardStructure K
  have hF : InterpretsOrderedFieldTerms (A := K) terms := interprets_standardStructure K
  have hOrd : K ⊨ OrderedPuiseux.orderedFieldAxioms :=
    OrderedPuiseux.models_orderedFieldAxioms hF
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with (hφ | rfl) | ⟨k, rfl⟩
  · exact hOrd.realize_of_mem φ hφ
  · simp only [OrderedPuiseux.posSquareSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_imp, Formula.realize_iExs, Formula.realize_equal,
      OrderedPuiseux.realize_leForm hF, OrderedPuiseux.realize_zeroTerm hF,
      OrderedPuiseux.realize_mulTerm hF, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
    intro w hw
    obtain ⟨y, hy⟩ := (IsRealClosed.nonneg_iff_isSquare (x := w 0)).mp hw
    exact ⟨fun _ => y, hy.symm⟩
  · simp only [OrderedPuiseux.oddPolyRootSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_iExs, Formula.realize_equal, OrderedPuiseux.realize_monicPolyTerm hF,
      OrderedPuiseux.realize_zeroTerm hF, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    intro a
    let p : K[X] := X ^ (2 * k + 1) + ∑ i : Fin (2 * k + 1), Polynomial.C (a i) * X ^ (i : ℕ)
    have hp_deg : p.natDegree = 2 * k + 1 := by
      have hlt : (∑ i : Fin (2 * k + 1), Polynomial.C (a i) * X ^ (i : ℕ)).degree <
          (X ^ (2 * k + 1) : K[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i _
        refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        calc (Polynomial.C (a i)).degree + (X ^ (i : ℕ)).degree
            ≤ 0 + (i : ℕ) :=
              add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
          _ < (2 * k + 1 : ℕ) := by
              rw [zero_add]
              exact WithBot.coe_lt_coe.mpr i.isLt
      have hp_eq : p.degree = (X ^ (2 * k + 1) : K[X]).degree :=
        Polynomial.degree_add_eq_left_of_degree_lt hlt
      rw [Polynomial.natDegree, hp_eq, Polynomial.degree_X_pow]
      rfl
    obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p) ⟨k, hp_deg⟩
    refine ⟨fun _ => x, ?_⟩
    simpa [p, Polynomial.IsRoot, Polynomial.eval_finsetSum] using hx

/-- Conversely, any linearly ordered field interpreting `terms` that models `rcfTheory` is
`IsRealClosed`. -/
theorem isRealClosed_of_models_rcfTheory (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [orderedFieldLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) terms) (hK : K ⊨ rcfTheory) :
    IsRealClosed K := by
  refine IsRealClosed.of_linearOrderedField ?_ ?_
  · intro x hx
    have hsq := hK.realize_of_mem OrderedPuiseux.posSquareSentence (Or.inl (Or.inr rfl))
    simp only [OrderedPuiseux.posSquareSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_imp, Formula.realize_iExs, Formula.realize_equal,
      OrderedPuiseux.realize_leForm hF, OrderedPuiseux.realize_zeroTerm hF,
      OrderedPuiseux.realize_mulTerm hF, Term.realize_var, Sum.elim_inr, Sum.elim_inl] at hsq
    obtain ⟨y, hy⟩ := hsq (fun _ => x) hx
    exact ⟨y 0, hy.symm⟩
  · intro f hf
    obtain ⟨k, hk⟩ := hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      rw [natDegree_zero] at hk
      omega
    have hlc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0)
    let g : K[X] := Polynomial.C f.leadingCoeff⁻¹ * f
    have hg_monic : g.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0)]
    have hg_deg : g.natDegree = 2 * k + 1 := by
      rw [Polynomial.natDegree_C_mul hlc, hk]
    have hax := hK.realize_of_mem (OrderedPuiseux.oddPolyRootSentence k) (Or.inr ⟨k, rfl⟩)
    simp only [OrderedPuiseux.oddPolyRootSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_iExs, Formula.realize_equal, OrderedPuiseux.realize_monicPolyTerm hF,
      OrderedPuiseux.realize_zeroTerm hF, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at hax
    obtain ⟨w, hw⟩ := hax (fun i : Fin (2 * k + 1) => g.coeff i)
    refine ⟨w 0, ?_⟩
    have hg_eval : g.eval (w 0) = 0 := by
      rw [Polynomial.eval_eq_sum_range, hg_deg, Finset.sum_range_succ, ← hg_deg,
        Polynomial.coeff_natDegree, hg_monic.leadingCoeff, one_mul, hg_deg,
        add_comm, ← Fin.sum_univ_eq_sum_range (fun i => g.coeff i * (w 0) ^ i)]
      exact hw
    have hf_eval : f.leadingCoeff⁻¹ * f.eval (w 0) = 0 := by
      simpa [g] using hg_eval
    exact (mul_eq_zero.mp hf_eval).resolve_left hlc

/-- `ℝ`, equipped with `standardStructure ℝ`, is a model of `rcfTheory`. -/
theorem real_models_rcfTheory :
    letI := standardStructure ℝ
    ℝ ⊨ rcfTheory :=
  letI := real_isRealClosed
  models_rcfTheory_of_isRealClosed ℝ

/-- `ℝ⟨⟨t⟩⟩` is a model of `rcfTheory`.

Formalizes that `puR` is a model of `T = RCF` in §4.1 and Example 4.2. -/
theorem realPuiseux_models_rcfTheory :
    letI := standardStructure RealPuiseux
    RealPuiseux ⊨ rcfTheory :=
  models_rcfTheory_of_isRealClosed RealPuiseux

/-- The constant-series embedding `ℝ ↪ ℝ⟨⟨t⟩⟩` as an `orderedFieldLanguage`-embedding.

Formalizes `ℝ ⊆ ℝ⟨⟨t⟩⟩` as an `L_RCF`-substructure. -/
def realToRealPuiseuxEmb :
    letI := standardStructure ℝ
    letI := standardStructure RealPuiseux
    ℝ ↪[orderedFieldLanguage] RealPuiseux :=
  letI := standardStructure ℝ
  letI := standardStructure RealPuiseux
  { toFun := realToRealPuiseux
    inj' := realToRealPuiseux.injective
    map_fun' := by
      intro n f x
      cases f with
      | zero => exact map_zero realToRealPuiseux
      | one => exact map_one realToRealPuiseux
      | inv => exact map_inv₀ realToRealPuiseux (x 0)
      | sub => exact map_sub realToRealPuiseux (x 0) (x 1)
      | mul => exact map_mul realToRealPuiseux (x 0) (x 1)
    map_rel' := by
      intro n r x
      cases r with
      | le => exact realToRealPuiseux_le_iff (x 0) (x 1) }

@[simp]
theorem realToRealPuiseuxEmb_apply (r : ℝ) :
    (letI := standardStructure ℝ; letI := standardStructure RealPuiseux;
      realToRealPuiseuxEmb r) = realToRealPuiseux r := rfl

/-- Given Tarski–Seidenberg quantifier elimination for `rcfTheory` (not yet in Mathlib),
`ℝ ↪ ℝ⟨⟨t⟩⟩` is an elementary `orderedFieldLanguage`-embedding.

Formalizes the sentence in §4.1.

Note on Lean form: takes `hQE : EliminatesQuantifiers rcfTheory` as an explicit hypothesis
because Tarski–Seidenberg quantifier elimination for `RCF` is not yet in Mathlib. -/
def realToRealPuiseuxElemEmb (hQE : EliminatesQuantifiers rcfTheory) :
    letI := standardStructure ℝ
    letI := standardStructure RealPuiseux
    ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux :=
  letI := standardStructure ℝ
  letI := standardStructure RealPuiseux
  haveI : ℝ ⊨ rcfTheory := real_models_rcfTheory
  haveI : RealPuiseux ⊨ rcfTheory := realPuiseux_models_rcfTheory
  elementaryEmbeddingOfQE hQE realToRealPuiseuxEmb

@[simp]
theorem realToRealPuiseuxElemEmb_apply (hQE : EliminatesQuantifiers rcfTheory) (r : ℝ) :
    (letI := standardStructure ℝ; letI := standardStructure RealPuiseux;
      realToRealPuiseuxElemEmb hQE r) = realToRealPuiseux r := rfl

/-- Under Tarski–Seidenberg quantifier elimination for `rcfTheory`, `ℝ⟨⟨t⟩⟩` is a model of
`realTheory = orderedFieldLanguage.completeTheory ℝ`. -/
theorem realPuiseux_models_realTheory (hQE : EliminatesQuantifiers rcfTheory) :
    letI := standardStructure RealPuiseux
    RealPuiseux ⊨ realTheory := by
  let _ := standardStructure ℝ
  let _ := standardStructure RealPuiseux
  refine ⟨fun φ hφ => ?_⟩
  exact ((realToRealPuiseuxElemEmb hQE).map_sentence φ).mp hφ

/-! ### Part 2: Convex hull `O` of `ℝ` in `puR`, `t`-adic valuation ring, residue field `≅ ℝ`, and `T`-convexity -/

/-- The `t`-adic valuation on `ℝ⟨⟨t⟩⟩`, written multiplicatively into
`Multiplicative (WithTop ℚ)ᵒᵈ` (so `v(x) ≤ 1 ↔ 0 ≤ x.orderTop`).

Formalizes the `t`-adic valuation on `puR` in §4.1 and Example 4.2. -/
def realPuiseuxValuation : Valuation RealPuiseux (Multiplicative (WithTop ℚ)ᵒᵈ) :=
  realRationalHahnValuation.comap (puiseuxSubfield ℝ).subtype

/-- The valuation ring `O ⊆ ℝ⟨⟨t⟩⟩` of the `t`-adic valuation (Puiseux series of nonnegative
order), which coincides with the convex hull of `ℝ` in `ℝ⟨⟨t⟩⟩`.

Formalizes `O ⊆ R` in §4.1. -/
def realPuiseuxValuationRing : ValuationSubring RealPuiseux :=
  realPuiseuxValuation.valuationSubring

/-- A real Puiseux series lies in `O` iff its order is nonnegative (`0 ≤ x.orderTop`). -/
theorem mem_realPuiseuxValuationRing_iff (x : RealPuiseux) :
    x ∈ realPuiseuxValuationRing ↔ 0 ≤ (x : HahnSeries ℚ ℝ).orderTop :=
  mem_realRationalHahnRing_iff (x : HahnSeries ℚ ℝ)

/-- Comparison of the canonical valuation of `realPuiseuxValuationRing` in terms of `orderTop`. -/
theorem realPuiseuxValuationRing_valuation_lt_iff (x y : RealPuiseux) :
    realPuiseuxValuationRing.valuation x < realPuiseuxValuationRing.valuation y ↔
      (y : HahnSeries ℚ ℝ).orderTop < (x : HahnSeries ℚ ℝ).orderTop := by
  have h := Valuation.isEquiv_valuation_valuationSubring realPuiseuxValuation
  exact (h.lt_iff_lt (x := x) (y := y)).symm.trans (by
    change realRationalHahnValuation (x : HahnSeries ℚ ℝ) <
      realRationalHahnValuation (y : HahnSeries ℚ ℝ) ↔ _
    rw [realRationalHahnValuation, AddValuation.toValuation_apply, AddValuation.toValuation_apply,
      HahnSeries.addVal_apply, HahnSeries.addVal_apply]
    rfl)

/-- A real Puiseux series lies in the maximal ideal `𝓜 = O.nonunits` iff its order is strictly
positive (`0 < x.orderTop`). -/
theorem mem_realPuiseuxValuationRing_nonunits_iff (x : RealPuiseux) :
    x ∈ realPuiseuxValuationRing.nonunits ↔ (0 : WithTop ℚ) < (x : HahnSeries ℚ ℝ).orderTop := by
  rw [ValuationSubring.mem_nonunits_iff, ← map_one realPuiseuxValuationRing.valuation,
    realPuiseuxValuationRing_valuation_lt_iff, Subfield.coe_one, HahnSeries.orderTop_one]

/-- Every real constant lies in `realPuiseuxValuationRing`. -/
theorem realToRealPuiseux_mem_valuationRing (r : ℝ) :
    realToRealPuiseux r ∈ realPuiseuxValuationRing := by
  rw [mem_realPuiseuxValuationRing_iff, realToRealPuiseux_coe, HahnSeries.C_apply]
  exact HahnSeries.orderTop_single_le (a := (0 : ℚ))

/-- The valuation ring `O` of the `t`-adic valuation is precisely the convex hull of `ℝ` in
`ℝ⟨⟨t⟩⟩`: `x ∈ O ↔ ∃ a b : ℝ, a ≤ x ≤ b`.

Formalizes the identification of the convex hull of `ℝ` with the `t`-adic valuation ring in §4.1. -/
theorem realPuiseuxValuationRing_eq_convexHull (x : RealPuiseux) :
    x ∈ realPuiseuxValuationRing ↔
      ∃ a b : ℝ, realToRealPuiseux a ≤ x ∧ x ≤ realToRealPuiseux b := by
  change (x : HahnSeries ℚ ℝ) ∈ realRationalHahnRing ↔ _
  rw [hahnRing_iff_between_real_constants (x : HahnSeries ℚ ℝ)]
  refine exists_congr fun a => exists_congr fun b => ?_
  have hle1 : (letI := hahnLinearOrder; HahnSeries.single (0 : ℚ) a ≤ (x : HahnSeries ℚ ℝ)) ↔
      realToRealPuiseux a ≤ x := by
    change toLex (HahnSeries.single (0 : ℚ) a) ≤ toLex (x : HahnSeries ℚ ℝ) ↔
      toLex (realToRealPuiseux a : HahnSeries ℚ ℝ) ≤ toLex (x : HahnSeries ℚ ℝ)
    rw [realToRealPuiseux_coe, HahnSeries.C_apply]
  have hle2 : (letI := hahnLinearOrder; (x : HahnSeries ℚ ℝ) ≤ HahnSeries.single (0 : ℚ) b) ↔
      x ≤ realToRealPuiseux b := by
    change toLex (x : HahnSeries ℚ ℝ) ≤ toLex (HahnSeries.single (0 : ℚ) b) ↔
      toLex (x : HahnSeries ℚ ℝ) ≤ toLex (realToRealPuiseux b : HahnSeries ℚ ℝ)
    rw [realToRealPuiseux_coe, HahnSeries.C_apply]
  exact and_congr hle1 hle2

/-- `realPuiseuxValuationRing` is order-convex in `ℝ⟨⟨t⟩⟩`. -/
theorem realPuiseuxValuationRing_isOrderConvex : IsOrderConvex realPuiseuxValuationRing := by
  constructor
  intro a ha b hb x hx
  obtain ⟨r, _, hr, _⟩ := (realPuiseuxValuationRing_eq_convexHull a).mp ha
  obtain ⟨_, s, _, hs⟩ := (realPuiseuxValuationRing_eq_convexHull b).mp hb
  exact (realPuiseuxValuationRing_eq_convexHull x).mpr ⟨r, s, hr.trans hx.1, hx.2.trans hs⟩

/-- `realPuiseuxValuationRing` is the smallest order-convex subset of `ℝ⟨⟨t⟩⟩` containing `ℝ`. -/
theorem realPuiseuxValuationRing_eq_convexHull_minimal (S : Set RealPuiseux)
    (hS_conv : Set.OrdConnected S) (hS_real : Set.range realToRealPuiseux ⊆ S) :
    (realPuiseuxValuationRing : Set RealPuiseux) ⊆ S := by
  intro x hx
  obtain ⟨a, b, ha, hb⟩ := (realPuiseuxValuationRing_eq_convexHull x).mp hx
  exact hS_conv.out (hS_real ⟨a, rfl⟩) (hS_real ⟨b, rfl⟩) ⟨ha, hb⟩

/-- The `t`-adic valuation on `ℝ⟨⟨t⟩⟩` is nontrivial (so `O` is a proper valuation subring),
witnessed by the uniformizer `t = puiseuxRoot 1`. -/
theorem realPuiseuxValuationRing_nontrivial : realPuiseuxValuationRing.valuation.IsNontrivial := by
  rw [← exists_nonzero_maximalIdeal_iff]
  refine ⟨puiseuxRoot (k := ℝ) 1, puiseuxRoot_ne_zero 1, ?_⟩
  rw [mem_realPuiseuxValuationRing_nonunits_iff, puiseuxRoot_coe,
    HahnSeries.orderTop_single one_ne_zero]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

namespace OrderedPuiseux

/-- Inclusion of the Puiseux valuation ring into the Hahn valuation ring. -/
def realPuiseuxRingToHahnRing : realPuiseuxValuationRing →+* realRationalHahnRing where
  toFun x := ⟨(x.val : HahnSeries ℚ ℝ), x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem realPuiseux_lt_of_coeff_zero_lt {x y : RealPuiseux}
    (hx : x ∈ realPuiseuxValuationRing) (hy : y ∈ realPuiseuxValuationRing)
    (h : (x : HahnSeries ℚ ℝ).coeff 0 < (y : HahnSeries ℚ ℝ).coeff 0) : x < y := by
  have hd : y - x ∈ realPuiseuxValuationRing := sub_mem hy hx
  have hc : ((y - x : RealPuiseux) : HahnSeries ℚ ℝ).coeff 0 =
      (y : HahnSeries ℚ ℝ).coeff 0 - (x : HahnSeries ℚ ℝ).coeff 0 := HahnSeries.coeff_sub
  have hpos : 0 < ((y - x : RealPuiseux) : HahnSeries ℚ ℝ).coeff 0 := by
    rw [hc]; exact sub_pos.mpr h
  have hne : ((y - x : RealPuiseux) : HahnSeries ℚ ℝ) ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.coeff_zero] at hpos
    exact lt_irrefl _ hpos
  have hge := (mem_realPuiseuxValuationRing_iff _).mp hd
  have htop : ((y - x : RealPuiseux) : HahnSeries ℚ ℝ).orderTop = 0 := by
    apply le_antisymm _ hge
    by_contra hlt
    rw [not_le] at hlt
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt] at hpos
    exact lt_irrefl _ hpos
  have hord : ((y - x : RealPuiseux) : HahnSeries ℚ ℝ).order = 0 :=
    WithTop.coe_eq_coe.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop)
  have hlead : 0 < ((y - x : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff := by
    rw [HahnSeries.leadingCoeff_eq, hord]
    exact hpos
  exact sub_pos.mp ((realPuiseux_pos_iff (y - x)).mpr hlead)

end OrderedPuiseux

/-- The constant-coefficient ring homomorphism `O →+* ℝ`. -/
def realPuiseuxConstantCoeff : realPuiseuxValuationRing →+* ℝ :=
  hahnConstantCoefficient.comp OrderedPuiseux.realPuiseuxRingToHahnRing

@[simp]
theorem realPuiseuxConstantCoeff_apply (x : realPuiseuxValuationRing) :
    realPuiseuxConstantCoeff x = (x.val : HahnSeries ℚ ℝ).coeff 0 := rfl

theorem realPuiseuxConstantCoeff_surjective : Function.Surjective realPuiseuxConstantCoeff := by
  intro r
  refine ⟨⟨realToRealPuiseux r, realToRealPuiseux_mem_valuationRing r⟩, ?_⟩
  exact realToRealPuiseux_coeff_zero r

theorem realPuiseuxConstantCoeff_ker :
    RingHom.ker realPuiseuxConstantCoeff = IsLocalRing.maximalIdeal realPuiseuxValuationRing := by
  ext x
  rw [RingHom.mem_ker, realPuiseuxConstantCoeff_apply,
    show x ∈ IsLocalRing.maximalIdeal realPuiseuxValuationRing ↔
      x.val ∈ realPuiseuxValuationRing.nonunits from
      ValuationSubring.coe_mem_nonunits_iff.symm,
    mem_realPuiseuxValuationRing_nonunits_iff]
  have h := (mem_realPuiseuxValuationRing_iff x.val).mp x.property
  constructor
  · intro hx0
    apply h.lt_of_ne
    intro he
    have hne : (x.val : HahnSeries ℚ ℝ) ≠ 0 := by
      intro hz
      rw [hz, HahnSeries.orderTop_zero] at he
      exact WithTop.top_ne_coe he.symm
    have hord : (x.val : HahnSeries ℚ ℝ).order = 0 :=
      WithTop.coe_eq_coe.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans he.symm)
    have hc := HahnSeries.leadingCoeff_ne_zero.mpr hne
    rw [HahnSeries.leadingCoeff_eq, hord, hx0] at hc
    exact hc rfl
  · exact HahnSeries.coeff_eq_zero_of_lt_orderTop

/-- The residue field `K = O / 𝓜` of `(ℝ⟨⟨t⟩⟩, O)` is isomorphic to `ℝ` via the constant
coefficient (equivalently, the inverse of the residue map restricted to `ℝ ⊆ O`). -/
def realPuiseuxResidueEquiv : Residue realPuiseuxValuationRing ≃+* ℝ := by
  change realPuiseuxValuationRing ⧸ IsLocalRing.maximalIdeal realPuiseuxValuationRing ≃+* ℝ
  rw [← realPuiseuxConstantCoeff_ker]
  exact RingHom.quotientKerEquivOfSurjective realPuiseuxConstantCoeff_surjective

/-- On any element of `O`, `realPuiseuxResidueEquiv` sends its residue to its constant coefficient. -/
theorem realPuiseuxResidueEquiv_residue (x : realPuiseuxValuationRing) :
    realPuiseuxResidueEquiv (IsLocalRing.residue realPuiseuxValuationRing x) =
      (x.val : HahnSeries ℚ ℝ).coeff 0 := by
  unfold realPuiseuxResidueEquiv
  have h : ∀ (I J : Ideal realPuiseuxValuationRing) (heq : I = J)
      (p : (realPuiseuxValuationRing ⧸ J ≃+* ℝ) = (realPuiseuxValuationRing ⧸ I ≃+* ℝ))
      (e : realPuiseuxValuationRing ⧸ I ≃+* ℝ) (y : realPuiseuxValuationRing),
      (p.mpr e) (Ideal.Quotient.mk J y) = e (Ideal.Quotient.mk I y) := by
    intro I J heq p e y
    subst heq
    rfl
  exact (h _ _ realPuiseuxConstantCoeff_ker _ _ x).trans rfl

/-- The residue map restricted to `ℝ ⊆ O` is the inverse of `realPuiseuxResidueEquiv`. -/
theorem realPuiseuxResidueEquiv_symm_eq_residue (r : ℝ) :
    realPuiseuxResidueEquiv.symm r =
      IsLocalRing.residue realPuiseuxValuationRing
        ⟨realToRealPuiseux r, realToRealPuiseux_mem_valuationRing r⟩ := by
  apply realPuiseuxResidueEquiv.injective
  rw [RingEquiv.apply_symm_apply, realPuiseuxResidueEquiv_residue, realToRealPuiseux_coeff_zero]

/-- `realPuiseuxResidueEquiv` is an order isomorphism for the induced residue order.

Formalizes that `K` is an ordered field isomorphic to `ℝ` via `res`. -/
theorem realPuiseuxResidueEquiv_le_iff (r s : Residue realPuiseuxValuationRing) :
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    realPuiseuxResidueEquiv r ≤ realPuiseuxResidueEquiv s ↔ r ≤ s := by
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective s
  rw [realPuiseuxResidueEquiv_residue, realPuiseuxResidueEquiv_residue,
    residue_le_residue_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex]
  constructor
  · intro h
    rcases h.lt_or_eq with hlt | heq
    · exact Or.inl (OrderedPuiseux.realPuiseux_lt_of_coeff_zero_lt x.property y.property hlt).le
    · right
      apply realPuiseuxResidueEquiv.injective
      rw [realPuiseuxResidueEquiv_residue, realPuiseuxResidueEquiv_residue, heq]
  · rintro (hle | heq)
    · by_contra hn
      rw [not_le] at hn
      exact absurd hle (not_le.mpr
        (OrderedPuiseux.realPuiseux_lt_of_coeff_zero_lt y.property x.property hn))
    · have := congrArg realPuiseuxResidueEquiv heq
      rw [realPuiseuxResidueEquiv_residue, realPuiseuxResidueEquiv_residue] at this
      exact this.le

/-- The residue field isomorphism `Residue realPuiseuxValuationRing ≃o ℝ` as an `OrderIso`. -/
def realPuiseuxResidueOrderIso :
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    Residue realPuiseuxValuationRing ≃o ℝ :=
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  { toEquiv := realPuiseuxResidueEquiv.toEquiv
    map_rel_iff' := realPuiseuxResidueEquiv_le_iff _ _ }

/-- The residue field isomorphism `Residue realPuiseuxValuationRing ≃[orderedFieldLanguage] ℝ`
for the standard `orderedFieldLanguage`-structures (using `residueLinearOrder`). -/
def realPuiseuxResidueLEquiv :
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI := standardStructure (Residue realPuiseuxValuationRing)
    letI := standardStructure ℝ
    Residue realPuiseuxValuationRing ≃[orderedFieldLanguage] ℝ :=
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := standardStructure (Residue realPuiseuxValuationRing)
  letI := standardStructure ℝ
  { toEquiv := realPuiseuxResidueEquiv.toEquiv
    map_fun' := by
      intro n f x
      cases f with
      | zero => exact map_zero realPuiseuxResidueEquiv
      | one => exact map_one realPuiseuxResidueEquiv
      | inv => exact map_inv₀ realPuiseuxResidueEquiv (x 0)
      | sub => exact map_sub realPuiseuxResidueEquiv (x 0) (x 1)
      | mul => exact map_mul realPuiseuxResidueEquiv (x 0) (x 1)
    map_rel' := by
      intro n r x
      cases r with
      | le => exact realPuiseuxResidueEquiv_le_iff (x 0) (x 1) }

/-- The residue field of `(ℝ⟨⟨t⟩⟩, O)` is a model of `rcfTheory` (and of `realTheory`). -/
theorem realPuiseuxResidue_models_rcfTheory :
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI := standardStructure (Residue realPuiseuxValuationRing)
    Residue realPuiseuxValuationRing ⊨ rcfTheory := by
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ := standardStructure (Residue realPuiseuxValuationRing)
  let _ := standardStructure ℝ
  have : ℝ ⊨ rcfTheory := real_models_rcfTheory
  exact StrongHomClass.theory_model realPuiseuxResidueLEquiv.symm

theorem realPuiseuxResidue_models_realTheory :
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI := standardStructure (Residue realPuiseuxValuationRing)
    Residue realPuiseuxValuationRing ⊨ realTheory := by
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ := standardStructure (Residue realPuiseuxValuationRing)
  let _ := standardStructure ℝ
  have : ℝ ⊨ realTheory := real_model.1
  exact StrongHomClass.theory_model realPuiseuxResidueLEquiv.symm

/-! #### Elementary transfer proof of Ax. 8 (`MatchesContinuousFunctions`) and Ax. 7 (`IsTConvex`) -/

namespace OrderedPuiseux

/-- Sentence expressing that `φ : Formula (Option (Fin n))` defines a total function. -/
def totalFunctionSentence {n : ℕ} (φ : orderedFieldLanguage.Formula (Option (Fin n))) :
    orderedFieldLanguage.Sentence :=
  Formula.iAlls (Fin n)
    (Formula.iExs (Fin 1)
      (φ.relabel (fun o : Option (Fin n) => match o with
          | none => Sum.inr (0 : Fin 1)
          | some i => Sum.inl (Sum.inr i)) ⊓
        Formula.iAlls (Fin 1)
          ((φ.relabel (fun o : Option (Fin n) => match o with
              | none => Sum.inr (0 : Fin 1)
              | some i => Sum.inl (Sum.inl (Sum.inr i)))).imp
            ((Term.var (Sum.inr (0 : Fin 1))).equal (Term.var (Sum.inl (Sum.inr (0 : Fin 1))))))))

theorem realize_totalFunctionSentence {K : Type*} [orderedFieldLanguage.Structure K]
    {n : ℕ} (φ : orderedFieldLanguage.Formula (Option (Fin n))) :
    K ⊨ totalFunctionSentence φ ↔
      ∀ x : Fin n → K, ∃! y : K, φ.Realize (Option.elim' y x) := by
  simp only [totalFunctionSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_equal, Formula.realize_relabel,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h x
    obtain ⟨w, hw, huniq⟩ := h x
    refine ⟨w 0, ?_, fun z hz => ?_⟩
    · convert hw using 1
      funext a; cases a <;> rfl
    · refine huniq (fun _ => z) ?_
      convert hz using 1
      funext a; cases a <;> rfl
  · intro h x
    obtain ⟨y, hy, huniq⟩ := h x
    refine ⟨fun _ => y, ?_, fun z hz => ?_⟩
    · convert hy using 1
      funext a; cases a <;> rfl
    · apply huniq (z 0)
      convert hz using 1
      funext a; cases a <;> rfl

/-- Sentence expressing ε-δ continuity of the total function defined by `φ`. -/
def epsDeltaContinuousSentence {n : ℕ} (φ : orderedFieldLanguage.Formula (Option (Fin n))) :
    orderedFieldLanguage.Sentence :=
  Formula.iAlls (Fin n)
    (Formula.iAlls (Fin 1)
      (Formula.iAlls (Fin 1)
        ((φ.relabel (fun o : Option (Fin n) => match o with
              | none => Sum.inl (Sum.inr (0 : Fin 1))
              | some i => Sum.inl (Sum.inl (Sum.inr i))) ⊓
            ltForm zeroTerm (.var (Sum.inr (0 : Fin 1)))).imp
          (Formula.iExs (Fin 1)
            (ltForm zeroTerm (.var (Sum.inr (0 : Fin 1))) ⊓
              Formula.iAlls (Fin n)
                (Formula.iAlls (Fin 1)
                  ((φ.relabel (fun o : Option (Fin n) => match o with
                        | none => Sum.inr (0 : Fin 1)
                        | some i => Sum.inl (Sum.inr i)) ⊓
                    allFinFormula (fun i : Fin n =>
                      let dx := subTerm (.var (Sum.inl (Sum.inr i)))
                        (.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))))
                      let d := Term.var (Sum.inl (Sum.inl (Sum.inr (0 : Fin 1))))
                      ltForm (negTerm d) dx ⊓ ltForm dx d)).imp
                    (let df := subTerm (.var (Sum.inr (0 : Fin 1)))
                      (.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (0 : Fin 1)))))))
                     let e := Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inr (0 : Fin 1)))))
                     ltForm (negTerm e) df ⊓ ltForm df e))))))))

theorem realize_epsDeltaContinuousSentence {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [orderedFieldLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {n : ℕ} (φ : orderedFieldLanguage.Formula (Option (Fin n)))
    (f : (Fin n → K) → K) (hf : DefinesTotalFunction φ f) :
    K ⊨ epsDeltaContinuousSentence φ ↔
      ∀ (x : Fin n → K) (ε : K), 0 < ε →
        ∃ δ : K, 0 < δ ∧ ∀ y : Fin n → K, (∀ i, |y i - x i| < δ) → |f y - f x| < ε := by
  simp only [epsDeltaContinuousSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
    realize_ltForm hF, realize_zeroTerm hF, realize_negTerm hF, realize_subTerm hF,
    realize_allFinFormula, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  have hrel1 (x : Fin n → K) (fx ε : Fin 1 → K) :
      φ.Realize (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) x) fx) ε ∘
        fun o : Option (Fin n) => match o with
          | none => Sum.inl (Sum.inr (0 : Fin 1))
          | some i => Sum.inl (Sum.inl (Sum.inr i))) ↔
        f x = fx 0 := by
    rw [hf]
    rfl
  have hrel2 (x : Fin n → K) (fx ε δ : Fin 1 → K) (y : Fin n → K) (fy : Fin 1 → K) :
      φ.Realize (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) x) fx) ε) δ) y) fy ∘
        fun o : Option (Fin n) => match o with
          | none => Sum.inr (0 : Fin 1)
          | some i => Sum.inl (Sum.inr i)) ↔ f y = fy 0 := by
    rw [hf]
    rfl
  simp only [hrel1, hrel2, ← abs_lt]
  constructor
  · intro h x ε hε
    obtain ⟨δ, hδpos, hδ⟩ := h x (fun _ => f x) (fun _ => ε) ⟨rfl, hε⟩
    exact ⟨δ 0, hδpos, fun y hy => hδ y (fun _ => f y) ⟨rfl, hy⟩⟩
  · intro h x fx ε ⟨hfx, hε⟩
    obtain ⟨δ, hδpos, hδ⟩ := h x (ε 0) hε
    refine ⟨fun _ => δ, hδpos, fun y fy ⟨hfy, hy⟩ => ?_⟩
    rw [← hfx, ← hfy]
    exact hδ y hy

/-- In any linearly ordered field with the order topology, continuity implies ε-δ continuity. -/
theorem epsDelta_of_continuous {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (f : (Fin n → K) → K)
    (hcont : letI := Preorder.topology K; Continuous f) :
    ∀ (x : Fin n → K) (ε : K), 0 < ε →
      ∃ δ : K, 0 < δ ∧ ∀ y : Fin n → K, (∀ i, |y i - x i| < δ) → |f y - f x| < ε := by
  let _ := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  intro x ε hε
  have hmem : Set.Ioo (f x - ε) (f x + ε) ∈ nhds (f x) :=
    Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)
  have hpre : f ⁻¹' Set.Ioo (f x - ε) (f x + ε) ∈ nhds x :=
    hcont.continuousAt.preimage_mem_nhds hmem
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨I, t, ht, hsub⟩ := hpre
  have hball : ∀ i : Fin n, ∃ δi : K, 0 < δi ∧ ∀ z : K, |z - x i| < δi → z ∈ t i := by
    intro i
    obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht i)
    refine ⟨min (x i - a) (b - x i), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun z hz => ?_⟩
    have h1 := lt_of_lt_of_le hz (min_le_left _ _)
    have h2 := lt_of_lt_of_le hz (min_le_right _ _)
    apply hab
    refine ⟨?_, ?_⟩
    · linarith [(abs_lt.mp h1).1]
    · linarith [(abs_lt.mp h2).2]
  choose δi hδi_pos hδi using hball
  by_cases hn : Nonempty (Fin n)
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    refine ⟨Finset.univ.inf' hne δi, ?_, fun y hy => ?_⟩
    · rw [Finset.lt_inf'_iff]
      exact fun i _ => hδi_pos i
    · have hy_mem : y ∈ Set.pi ↑I t := by
        intro i _
        exact hδi i (y i) ((hy i).trans_le (Finset.inf'_le δi (Finset.mem_univ i)))
      have hfy := hsub hy_mem
      exact abs_lt.mpr ⟨by linarith [hfy.1], by linarith [hfy.2]⟩
  · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
    have hyx : y = x := funext fun i => (hn ⟨i⟩).elim
    rw [hyx, sub_self, abs_zero]
    exact hε

/-- On `Fin n → ℝ`, ε-δ continuity implies continuity. -/
theorem continuous_real_of_epsDelta {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (h : ∀ (x : Fin n → ℝ) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y : Fin n → ℝ, (∀ i, |y i - x i| < δ) → |f y - f x| < ε) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδpos, hδ⟩ := h x ε hε
  refine ⟨δ, hδpos, fun y hy => ?_⟩
  rw [Real.dist_eq]
  refine hδ y fun i => ?_
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist y x i).trans_lt hy

/-- Sentence expressing uniform continuity on the box `[-N, N]^n` with modulus `1/(m+1)` for
tolerance `1/(k+1)`. -/
def uniformContBoxSentence {n : ℕ} (φ : orderedFieldLanguage.Formula (Option (Fin n)))
    (N m k : ℕ) : orderedFieldLanguage.Sentence :=
  Formula.iAlls (Fin n)
    (Formula.iAlls (Fin n)
      (Formula.iAlls (Fin 1)
        (Formula.iAlls (Fin 1)
          ((φ.relabel (fun o : Option (Fin n) => match o with
                | none => Sum.inl (Sum.inr (0 : Fin 1))
                | some i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) ⊓
            φ.relabel (fun o : Option (Fin n) => match o with
                | none => Sum.inr (0 : Fin 1)
                | some i => Sum.inl (Sum.inl (Sum.inr i))) ⊓
            allFinFormula (fun i : Fin n =>
              let xi := Term.var (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
              leForm (negTerm (natTerm N)) xi ⊓ leForm xi (natTerm N)) ⊓
            allFinFormula (fun i : Fin n =>
              let yi := Term.var (Sum.inl (Sum.inl (Sum.inr i)))
              leForm (negTerm (natTerm N)) yi ⊓ leForm yi (natTerm N)) ⊓
            allFinFormula (fun i : Fin n =>
              let d := subTerm (.var (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
                (.var (Sum.inl (Sum.inl (Sum.inr i))))
              ltForm (negTerm (invNatTerm m)) d ⊓ ltForm d (invNatTerm m))).imp
            (let df := subTerm (.var (Sum.inl (Sum.inr (0 : Fin 1)))) (.var (Sum.inr (0 : Fin 1)))
             ltForm (negTerm (invNatTerm k)) df ⊓ ltForm df (invNatTerm k))))))

theorem realize_uniformContBoxSentence {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [orderedFieldLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) terms)
    {n : ℕ} (φ : orderedFieldLanguage.Formula (Option (Fin n)))
    (f : (Fin n → K) → K) (hf : DefinesTotalFunction φ f) (N m k : ℕ) :
    K ⊨ uniformContBoxSentence φ N m k ↔
      ∀ x y : Fin n → K,
        (∀ i, -(N : K) ≤ x i ∧ x i ≤ (N : K)) →
        (∀ i, -(N : K) ≤ y i ∧ y i ≤ (N : K)) →
        (∀ i, |x i - y i| < ((m + 1 : ℕ) : K)⁻¹) →
        |f x - f y| < ((k + 1 : ℕ) : K)⁻¹ := by
  simp only [uniformContBoxSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_relabel,
    realize_leForm hF, realize_ltForm hF, realize_negTerm hF, realize_natTerm hF,
    realize_invNatTerm hF, realize_subTerm hF, realize_allFinFormula,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  have hrel1 (x y : Fin n → K) (fx fy : Fin 1 → K) :
      φ.Realize (Sum.elim (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) x) y) fx) fy ∘
        fun o : Option (Fin n) => match o with
          | none => Sum.inl (Sum.inr (0 : Fin 1))
          | some i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) ↔
        f x = fx 0 := by
    rw [hf]; rfl
  have hrel2 (x y : Fin n → K) (fx fy : Fin 1 → K) :
      φ.Realize (Sum.elim (Sum.elim (Sum.elim (Sum.elim (default : Empty → K) x) y) fx) fy ∘
        fun o : Option (Fin n) => match o with
          | none => Sum.inr (0 : Fin 1)
          | some i => Sum.inl (Sum.inl (Sum.inr i))) ↔ f y = fy 0 := by
    rw [hf]; rfl
  simp only [hrel1, hrel2, ← abs_lt]
  constructor
  · intro h x y hx hy hxy
    exact h x y (fun _ => f x) (fun _ => f y) ⟨⟨⟨⟨rfl, rfl⟩, hx⟩, hy⟩, hxy⟩
  · intro h x y fx fy ⟨⟨⟨⟨hfx, hfy⟩, hx⟩, hy⟩, hxy⟩
    rw [← hfx, ← hfy]
    exact h x y hx hy hxy

/-- Every infinitesimal `d ∈ O.nonunits` is smaller in absolute value than every positive real
constant. -/
theorem abs_lt_real_of_mem_nonunits {d : RealPuiseux}
    (hd : d ∈ realPuiseuxValuationRing.nonunits) {c : ℝ} (hc : 0 < c) :
    |d| < realToRealPuiseux c := by
  have hd_pos : (0 : WithTop ℚ) < (d : HahnSeries ℚ ℝ).orderTop :=
    (mem_realPuiseuxValuationRing_nonunits_iff d).mp hd
  have hsub_pos : ∀ s : RealPuiseux, (0 : WithTop ℚ) < (s : HahnSeries ℚ ℝ).orderTop →
      s < realToRealPuiseux c := by
    intro s hs
    rw [← sub_pos, realPuiseux_pos_iff, Subfield.coe_sub, realToRealPuiseux_coe,
      HahnSeries.C_apply]
    have hord : (HahnSeries.single (0 : ℚ) c).orderTop < (s : HahnSeries ℚ ℝ).orderTop := by
      rw [HahnSeries.orderTop_single hc.ne']
      exact hs
    rw [HahnSeries.leadingCoeff_sub hord, HahnSeries.leadingCoeff_of_single]
    exact hc
  refine abs_lt.mpr ⟨?_, hsub_pos d hd_pos⟩
  have hneg_ord : (0 : WithTop ℚ) < ((-d : RealPuiseux) : HahnSeries ℚ ℝ).orderTop := by
    rw [Subfield.coe_neg, HahnSeries.orderTop_neg]
    exact hd_pos
  linarith [hsub_pos (-d) hneg_ord]

/-- Conversely, a real Puiseux series bounded in absolute value by `1 / (k + 1)` for every `k : ℕ`
lies in the maximal ideal `O.nonunits`. -/
theorem mem_nonunits_of_abs_lt_inv_nat {d : RealPuiseux}
    (h : ∀ k : ℕ, |d| < ((k + 1 : ℕ) : RealPuiseux)⁻¹) :
    d ∈ realPuiseuxValuationRing.nonunits := by
  rw [mem_realPuiseuxValuationRing_nonunits_iff]
  by_contra hle
  rw [not_lt] at hle
  have hd0 : (d : HahnSeries ℚ ℝ) ≠ 0 := by
    intro hz
    rw [hz, HahnSeries.orderTop_zero] at hle
    exact absurd hle (not_le.mpr (WithTop.coe_lt_top (0 : ℚ)))
  have hd_ne : d ≠ 0 := fun hz => hd0 (by rw [hz]; rfl)
  have hord_le : (d : HahnSeries ℚ ℝ).order ≤ 0 := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hd0] at hle
    exact WithTop.coe_le_coe.mp hle
  have hlc_pos : 0 < |(d : HahnSeries ℚ ℝ).leadingCoeff| :=
    abs_pos.mpr (HahnSeries.leadingCoeff_ne_zero.mpr hd0)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hlc_pos
  have hk_inv : ((k + 1 : ℕ) : ℝ)⁻¹ < |(d : HahnSeries ℚ ℝ).leadingCoeff| := by
    simpa [one_div, Nat.cast_add, Nat.cast_one] using hk
  have hk_cast : ((k + 1 : ℕ) : RealPuiseux)⁻¹ = realToRealPuiseux (((k + 1 : ℕ) : ℝ)⁻¹) := by
    rw [map_inv₀, map_natCast]
  have hlt := h k
  rw [hk_cast] at hlt
  have hge : realToRealPuiseux (((k + 1 : ℕ) : ℝ)⁻¹) ≤ |d| := by
    rcases le_or_gt 0 d with hd_nn | hd_neg
    · rw [abs_of_nonneg hd_nn, ← sub_nonneg, realPuiseux_nonneg_iff, Subfield.coe_sub,
        realToRealPuiseux_coe, HahnSeries.C_apply]
      have hlc_nn : 0 < (d : HahnSeries ℚ ℝ).leadingCoeff :=
        (realPuiseux_pos_iff d).mp (lt_of_le_of_ne hd_nn hd_ne.symm)
      rcases hord_le.lt_or_eq with hord_lt | hord_eq
      · have htop_lt : (d : HahnSeries ℚ ℝ).orderTop <
            (HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hd0,
            HahnSeries.orderTop_single (by positivity)]
          exact WithTop.coe_lt_coe.mpr hord_lt
        rw [HahnSeries.leadingCoeff_sub htop_lt]
        exact hlc_nn.le
      · have hsub_ord : ((d : HahnSeries ℚ ℝ) -
            HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).orderTop = 0 := by
          have h0 : ((d : HahnSeries ℚ ℝ) -
              HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).coeff 0 =
              (d : HahnSeries ℚ ℝ).leadingCoeff - ((k + 1 : ℕ) : ℝ)⁻¹ := by
            rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, HahnSeries.leadingCoeff_eq,
              hord_eq]
          have hpos0 : 0 < ((d : HahnSeries ℚ ℝ) -
              HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).coeff 0 := by
            rw [h0]
            rw [abs_of_pos hlc_nn] at hk_inv
            linarith
          have hge0 : (0 : WithTop ℚ) ≤ ((d : HahnSeries ℚ ℝ) -
              HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).orderTop := by
            refine le_trans (le_min ?_ ?_) (HahnSeries.min_orderTop_le_orderTop_sub)
            · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hd0, hord_eq]
              exact le_rfl
            · exact HahnSeries.orderTop_single_le (a := (0 : ℚ))
          apply le_antisymm _ hge0
          by_contra hgt
          rw [not_le] at hgt
          rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hgt] at hpos0
          exact lt_irrefl _ hpos0
        have hsub_ne : (d : HahnSeries ℚ ℝ) -
            HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹) ≠ 0 := by
          intro hz
          rw [hz, HahnSeries.orderTop_zero] at hsub_ord
          exact WithTop.top_ne_coe hsub_ord
        have hsub_order : ((d : HahnSeries ℚ ℝ) -
            HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).order = 0 :=
          WithTop.coe_eq_coe.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hsub_ne).trans hsub_ord)
        rw [HahnSeries.leadingCoeff_eq, hsub_order, HahnSeries.coeff_sub,
          HahnSeries.coeff_single_same, ← hord_eq, ← HahnSeries.leadingCoeff_eq]
        rw [abs_of_pos hlc_nn] at hk_inv
        linarith
    · rw [abs_of_neg hd_neg, ← sub_nonneg, realPuiseux_nonneg_iff, Subfield.coe_sub,
        Subfield.coe_neg, realToRealPuiseux_coe, HahnSeries.C_apply]
      have hlc_neg : (d : HahnSeries ℚ ℝ).leadingCoeff < 0 := by
        have hpos_neg := (realPuiseux_pos_iff (-d)).mp (neg_pos.mpr hd_neg)
        rw [Subfield.coe_neg, HahnSeries.leadingCoeff_neg] at hpos_neg
        linarith
      rcases hord_le.lt_or_eq with hord_lt | hord_eq
      · have htop_lt : (-(d : HahnSeries ℚ ℝ)).orderTop <
            (HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).orderTop := by
          rw [HahnSeries.orderTop_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero hd0,
            HahnSeries.orderTop_single (by positivity)]
          exact WithTop.coe_lt_coe.mpr hord_lt
        rw [HahnSeries.leadingCoeff_sub htop_lt, HahnSeries.leadingCoeff_neg]
        linarith
      · have hsub_ord : (-(d : HahnSeries ℚ ℝ) -
            HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).orderTop = 0 := by
          have h0 : (-(d : HahnSeries ℚ ℝ) -
              HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).coeff 0 =
              -(d : HahnSeries ℚ ℝ).leadingCoeff - ((k + 1 : ℕ) : ℝ)⁻¹ := by
            rw [HahnSeries.coeff_sub, HahnSeries.coeff_neg, HahnSeries.coeff_single_same,
              HahnSeries.leadingCoeff_eq, hord_eq]
          have hpos0 : 0 < (-(d : HahnSeries ℚ ℝ) -
              HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).coeff 0 := by
            rw [h0]
            rw [abs_of_neg hlc_neg] at hk_inv
            linarith
          have hge0 : (0 : WithTop ℚ) ≤ (-(d : HahnSeries ℚ ℝ) -
              HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).orderTop := by
            refine le_trans (le_min ?_ ?_) (HahnSeries.min_orderTop_le_orderTop_sub)
            · rw [HahnSeries.orderTop_neg, ← HahnSeries.order_eq_orderTop_of_ne_zero hd0, hord_eq]
              exact le_rfl
            · exact HahnSeries.orderTop_single_le (a := (0 : ℚ))
          apply le_antisymm _ hge0
          by_contra hgt
          rw [not_le] at hgt
          rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hgt] at hpos0
          exact lt_irrefl _ hpos0
        have hsub_ne : -(d : HahnSeries ℚ ℝ) -
            HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹) ≠ 0 := by
          intro hz
          rw [hz, HahnSeries.orderTop_zero] at hsub_ord
          exact WithTop.top_ne_coe hsub_ord
        have hsub_order : (-(d : HahnSeries ℚ ℝ) -
            HahnSeries.single (0 : ℚ) (((k + 1 : ℕ) : ℝ)⁻¹)).order = 0 :=
          WithTop.coe_eq_coe.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hsub_ne).trans hsub_ord)
        rw [HahnSeries.leadingCoeff_eq, hsub_order, HahnSeries.coeff_sub, HahnSeries.coeff_neg,
          HahnSeries.coeff_single_same, ← hord_eq, ← HahnSeries.leadingCoeff_eq]
        rw [abs_of_neg hlc_neg] at hk_inv
        linarith
  exact not_lt_of_ge hge hlt

end OrderedPuiseux

/-- **(Ax. 8) for `(ℝ⟨⟨t⟩⟩, O)` from elementarity of `ℝ ↪ ℝ⟨⟨t⟩⟩`**: every parameter-free
`orderedFieldLanguage`-definable continuous function `f : ℝ⟨⟨t⟩⟩^n → ℝ⟨⟨t⟩⟩` restricts to a
continuous function on `ℝ^n` (hence on `K^n` via `realPuiseuxResidueEquiv`) and commutes with
the residue map on `O^n`.

Formalizes (Ax. 8) in Example 4.2.

Note on Lean form: proved directly from any elementary embedding `hElem : ℝ ↪ₑ RealPuiseux`
extending `realToRealPuiseux` by transferring continuity and uniform continuity on compact boxes
`[-N, N]^n ⊆ ℝ^n` along `hElem` (no separate `ResidueSectionMatching` hypothesis is needed). -/
theorem realPuiseux_matchesContinuousFunctions_of_elemEmb
    (hElem : letI := standardStructure ℝ; letI := standardStructure RealPuiseux;
      ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux)
    (hElem_eq : ∀ r : ℝ,
      (letI := standardStructure ℝ; letI := standardStructure RealPuiseux; hElem r) =
        realToRealPuiseux r) :
    letI := standardStructure RealPuiseux
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI := standardStructure (Residue realPuiseuxValuationRing)
    letI := Preorder.topology RealPuiseux
    letI := Preorder.topology (Residue realPuiseuxValuationRing)
    MatchesContinuousFunctions orderedFieldLanguage realPuiseuxValuationRing := by
  let _ := standardStructure ℝ
  let _ := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ := standardStructure (Residue realPuiseuxValuationRing)
  let _ := Preorder.topology RealPuiseux
  let _ := Preorder.topology (Residue realPuiseuxValuationRing)
  have hFR : InterpretsOrderedFieldTerms (A := ℝ) terms := interprets_standardStructure ℝ
  have hFP : InterpretsOrderedFieldTerms (A := RealPuiseux) terms :=
    interprets_standardStructure RealPuiseux
  intro n φ f hf hcont
  -- Step 1: Transfer totality of `φ` from `RealPuiseux` to `ℝ`.
  have htotP : RealPuiseux ⊨ OrderedPuiseux.totalFunctionSentence φ := by
    rw [OrderedPuiseux.realize_totalFunctionSentence]
    intro x
    refine ⟨f x, (hf _).mpr rfl, fun z hz => ((hf _).mp hz).symm⟩
  have htotR : ℝ ⊨ OrderedPuiseux.totalFunctionSentence φ :=
    (hElem.map_sentence _).mpr htotP
  rw [OrderedPuiseux.realize_totalFunctionSentence] at htotR
  let f₀ : (Fin n → ℝ) → ℝ := fun x => Classical.choose (htotR x)
  have hf₀ : DefinesTotalFunction φ f₀ := by
    intro a
    have ha : a = Option.elim' (a none) (a ∘ some) := by
      funext i; cases i <;> rfl
    have hspec := Classical.choose_spec (htotR (a ∘ some))
    constructor
    · intro hφ
      rw [ha] at hφ
      exact (hspec.2 (a none) hφ).symm
    · intro heq
      rw [ha, ← heq]
      exact hspec.1
  have hagree : ∀ r : Fin n → ℝ, f (realToRealPuiseux ∘ r) = realToRealPuiseux (f₀ r) := by
    intro r
    have h1 : φ.Realize (Option.elim' (f₀ r) r) := (hf₀ _).mpr rfl
    have h2 : φ.Realize (hElem ∘ Option.elim' (f₀ r) r) := (hElem.map_formula φ _).mpr h1
    have h3 := (hf _).mp h2
    have hlhs : (hElem ∘ Option.elim' (f₀ r) r) ∘ some = realToRealPuiseux ∘ r := by
      funext i; exact hElem_eq (r i)
    have hrhs : (hElem ∘ Option.elim' (f₀ r) r) none = realToRealPuiseux (f₀ r) := hElem_eq (f₀ r)
    rw [hlhs, hrhs] at h3
    exact h3
  -- Step 2: Transfer ε-δ continuity from `RealPuiseux` to `ℝ`.
  have hcontP : RealPuiseux ⊨ OrderedPuiseux.epsDeltaContinuousSentence φ :=
    (OrderedPuiseux.realize_epsDeltaContinuousSentence hFP φ f hf).mpr
      (OrderedPuiseux.epsDelta_of_continuous f hcont)
  have hcontR_sent : ℝ ⊨ OrderedPuiseux.epsDeltaContinuousSentence φ :=
    (hElem.map_sentence _).mpr hcontP
  have hcont₀ : Continuous f₀ :=
    OrderedPuiseux.continuous_real_of_epsDelta f₀
      ((OrderedPuiseux.realize_epsDeltaContinuousSentence hFR φ f₀ hf₀).mp hcontR_sent)
  -- Step 3: Transport `f₀` along `realPuiseuxResidueEquiv` to the residue field.
  let e := realPuiseuxResidueLEquiv
  let eHomeo : Residue realPuiseuxValuationRing ≃ₜ ℝ :=
    letI : OrderTopology (Residue realPuiseuxValuationRing) := ⟨rfl⟩
    realPuiseuxResidueOrderIso.toHomeomorph
  let g : (Fin n → Residue realPuiseuxValuationRing) → Residue realPuiseuxValuationRing :=
    fun r => e.symm (f₀ (e ∘ r))
  have hg_def : DefinesTotalFunction φ g := by
    intro a
    rw [← e.toElementaryEmbedding.map_formula φ a, hf₀]
    change f₀ (e ∘ (a ∘ some)) = e (a none) ↔ e.symm (f₀ (e ∘ (a ∘ some))) = a none
    exact ⟨fun h => by rw [h, e.symm_apply_apply], fun h => by rw [← h, e.apply_symm_apply]⟩
  have hg_cont : Continuous g := by
    have hfun : g = fun r => eHomeo.symm (f₀ (fun i => eHomeo (r i))) := rfl
    rw [hfun]
    exact (eHomeo.symm.continuous.comp hcont₀).comp
      (continuous_pi fun i => eHomeo.continuous.comp (continuous_apply i))
  refine ⟨g, hg_def, hg_cont, fun a => ?_⟩
  -- Step 4: Transfer uniform continuity on a compact box `[-N, N]^n` to prove residue matching.
  let r : Fin n → ℝ := fun i => (a i : HahnSeries ℚ ℝ).coeff 0
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i : Fin n, (|r i| + 1))
  have hri_lt : ∀ i : Fin n, |r i| + 1 < (N : ℝ) := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (f := fun j => |r j| + 1)
      (fun j _ => by positivity) (Finset.mem_univ i)) hN
  have hdiff_nonunit : ∀ i : Fin n,
      (a i : RealPuiseux) - realToRealPuiseux (r i) ∈ realPuiseuxValuationRing.nonunits := by
    intro i
    have hmem : (a i : RealPuiseux) - realToRealPuiseux (r i) ∈ realPuiseuxValuationRing :=
      sub_mem (a i).property (realToRealPuiseux_mem_valuationRing (r i))
    let z : realPuiseuxValuationRing := ⟨_, hmem⟩
    have hz : z ∈ IsLocalRing.maximalIdeal realPuiseuxValuationRing := by
      rw [← realPuiseuxConstantCoeff_ker, RingHom.mem_ker, realPuiseuxConstantCoeff_apply]
      change ((a i : RealPuiseux) - realToRealPuiseux (r i) : HahnSeries ℚ ℝ).coeff 0 = 0
      rw [HahnSeries.coeff_sub, realToRealPuiseux_coeff_zero, sub_self]
    exact ValuationSubring.coe_mem_nonunits_iff.mpr hz
  have hbound_y : ∀ i : Fin n,
      -(N : RealPuiseux) ≤ realToRealPuiseux (r i) ∧ realToRealPuiseux (r i) ≤ (N : RealPuiseux) := by
    intro i
    have h1 : -(N : ℝ) ≤ r i ∧ r i ≤ (N : ℝ) := abs_le.mp (by linarith [hri_lt i])
    have hNcast : (N : RealPuiseux) = realToRealPuiseux (N : ℝ) := (map_natCast _ N).symm
    rw [hNcast, ← map_neg]
    exact ⟨(realToRealPuiseux_le_iff _ _).mpr h1.1, (realToRealPuiseux_le_iff _ _).mpr h1.2⟩
  have hbound_x : ∀ i : Fin n,
      -(N : RealPuiseux) ≤ (a i : RealPuiseux) ∧ (a i : RealPuiseux) ≤ (N : RealPuiseux) := by
    intro i
    have hsmall : |(a i : RealPuiseux) - realToRealPuiseux (r i)| < realToRealPuiseux 1 :=
      OrderedPuiseux.abs_lt_real_of_mem_nonunits (hdiff_nonunit i) zero_lt_one
    have hri_N : |realToRealPuiseux (r i)| + realToRealPuiseux 1 < (N : RealPuiseux) := by
      have habs : |realToRealPuiseux (r i)| = realToRealPuiseux |r i| := by
        rcases le_or_gt 0 (r i) with hr | hr
        · rw [abs_of_nonneg hr, abs_of_nonneg (by rw [← map_zero realToRealPuiseux]; exact (realToRealPuiseux_le_iff 0 _).mpr hr)]
        · rw [abs_of_neg hr, abs_of_neg (by rw [← map_zero realToRealPuiseux]; exact (realToRealPuiseux_lt_iff _ 0).mpr hr), map_neg]
      rw [habs, ← map_add, ← map_natCast realToRealPuiseux N]
      exact (realToRealPuiseux_lt_iff _ _).mpr (hri_lt i)
    have htri : |(a i : RealPuiseux)| ≤
        |(a i : RealPuiseux) - realToRealPuiseux (r i)| + |realToRealPuiseux (r i)| := by
      have hsub := abs_add_le ((a i : RealPuiseux) - realToRealPuiseux (r i)) (realToRealPuiseux (r i))
      simpa only [sub_add_cancel] using hsub
    exact abs_le.mp (le_of_lt (lt_of_le_of_lt htri (by linarith)))
  have hclose_f : ∀ k : ℕ,
      |f (fun i => (a i : RealPuiseux)) - realToRealPuiseux (f₀ r)| <
        ((k + 1 : ℕ) : RealPuiseux)⁻¹ := by
    intro k
    let B : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (-(N : ℝ)) (N : ℝ))
    have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
    have huc : UniformContinuousOn f₀ B :=
      hB_compact.uniformContinuousOn_of_continuous hcont₀.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδpos, hδ⟩ := huc ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
    have hsentR : ℝ ⊨ OrderedPuiseux.uniformContBoxSentence φ N m k := by
      rw [OrderedPuiseux.realize_uniformContBoxSentence hFR φ f₀ hf₀]
      intro x y hx hy hxy
      have hxB : x ∈ B := fun i _ => hx i
      have hyB : y ∈ B := fun i _ => hy i
      have hdist : dist x y < δ := by
        rw [dist_pi_lt_iff hδpos]
        intro i
        rw [Real.dist_eq]
        exact (hxy i).trans (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hm)
      simpa only [Real.dist_eq] using hδ x hxB y hyB hdist
    have hsentP : RealPuiseux ⊨ OrderedPuiseux.uniformContBoxSentence φ N m k :=
      (hElem.map_sentence _).mp hsentR
    rw [OrderedPuiseux.realize_uniformContBoxSentence hFP φ f hf] at hsentP
    have hstep := hsentP (fun i => (a i : RealPuiseux)) (fun i => realToRealPuiseux (r i))
      hbound_x hbound_y (fun i => by
        have hcast : ((m + 1 : ℕ) : RealPuiseux)⁻¹ =
            realToRealPuiseux (((m + 1 : ℕ) : ℝ)⁻¹) := by
          rw [map_inv₀, map_natCast]
        rw [hcast]
        exact OrderedPuiseux.abs_lt_real_of_mem_nonunits (hdiff_nonunit i) (by positivity))
    change |f (fun i => (a i : RealPuiseux)) - f (realToRealPuiseux ∘ r)| < _ at hstep
    rwa [hagree r] at hstep
  have hf_diff_nonunit :
      f (fun i => (a i : RealPuiseux)) - realToRealPuiseux (f₀ r) ∈
        realPuiseuxValuationRing.nonunits :=
    OrderedPuiseux.mem_nonunits_of_abs_lt_inv_nat hclose_f
  have hf_mem : f (fun i => (a i : RealPuiseux)) ∈ realPuiseuxValuationRing := by
    have hadd : (f (fun i => (a i : RealPuiseux)) - realToRealPuiseux (f₀ r)) +
        realToRealPuiseux (f₀ r) ∈ realPuiseuxValuationRing :=
      add_mem (realPuiseuxValuationRing.nonunits_subset hf_diff_nonunit)
        (realToRealPuiseux_mem_valuationRing (f₀ r))
    simpa only [sub_add_cancel] using hadd
  refine ⟨hf_mem, ?_⟩
  apply realPuiseuxResidueEquiv.injective
  have hr_eq : ∀ i, e (IsLocalRing.residue realPuiseuxValuationRing (a i)) = r i :=
    fun i => realPuiseuxResidueEquiv_residue (a i)
  have hgr : realPuiseuxResidueEquiv (g (fun i => IsLocalRing.residue realPuiseuxValuationRing (a i))) =
      f₀ r := by
    change e (e.symm (f₀ (e ∘ fun i => IsLocalRing.residue realPuiseuxValuationRing (a i)))) = f₀ r
    rw [e.apply_symm_apply]
    congr 1
    funext i
    exact hr_eq i
  rw [hgr, realPuiseuxResidueEquiv_residue]
  have hzero : ((f (fun i => (a i : RealPuiseux)) - realToRealPuiseux (f₀ r) : RealPuiseux) :
      HahnSeries ℚ ℝ).coeff 0 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((mem_realPuiseuxValuationRing_nonunits_iff _).mp hf_diff_nonunit)
  rw [Subfield.coe_sub, HahnSeries.coeff_sub, realToRealPuiseux_coeff_zero, sub_eq_zero] at hzero
  exact hzero

/-- **(Ax. 8) for `(ℝ⟨⟨t⟩⟩, O)` under `hQE : EliminatesQuantifiers rcfTheory`**. -/
theorem realPuiseux_matchesContinuousFunctions (hQE : EliminatesQuantifiers rcfTheory) :
    letI := standardStructure RealPuiseux
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI := standardStructure (Residue realPuiseuxValuationRing)
    letI := Preorder.topology RealPuiseux
    letI := Preorder.topology (Residue realPuiseuxValuationRing)
    MatchesContinuousFunctions orderedFieldLanguage realPuiseuxValuationRing :=
  realPuiseux_matchesContinuousFunctions_of_elemEmb
    (realToRealPuiseuxElemEmb hQE) (realToRealPuiseuxElemEmb_apply hQE)

/-- **(Ax. 7) (`T`-convexity of `O` in `ℝ⟨⟨t⟩⟩`) from elementarity of `ℝ ↪ ℝ⟨⟨t⟩⟩`**:
`realPuiseuxValuationRing` satisfies `IsTConvex orderedFieldLanguage` (van den Dries–Lewenberg
`T`-convexity): it is order-convex and closed under every parameter-free
`orderedFieldLanguage`-definable continuous function `ℝ⟨⟨t⟩⟩ → ℝ⟨⟨t⟩⟩`. -/
theorem realPuiseux_isTConvex_of_elemEmb
    (hElem : letI := standardStructure ℝ; letI := standardStructure RealPuiseux;
      ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux)
    (hElem_eq : ∀ r : ℝ,
      (letI := standardStructure ℝ; letI := standardStructure RealPuiseux; hElem r) =
        realToRealPuiseux r) :
    letI := standardStructure RealPuiseux
    letI := Preorder.topology RealPuiseux
    IsTConvex orderedFieldLanguage realPuiseuxValuationRing := by
  let _ := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ := standardStructure (Residue realPuiseuxValuationRing)
  let _ := Preorder.topology RealPuiseux
  let _ := Preorder.topology (Residue realPuiseuxValuationRing)
  refine ⟨realPuiseuxValuationRing_isOrderConvex, fun φ f hf hcont x hx => ?_⟩
  have hmatch := realPuiseux_matchesContinuousFunctions_of_elemEmb hElem hElem_eq
  have hcont_pi : Continuous f := by
    have heq : f = (fun y : RealPuiseux => f (fun _ => y)) ∘ (fun v : Fin 1 → RealPuiseux => v 0) := by
      funext v
      congr 1
      funext i
      fin_cases i
      rfl
    rw [heq]
    exact hcont.comp (continuous_apply 0)
  obtain ⟨_, _, _, hres⟩ := hmatch 1 φ f hf hcont_pi
  exact (hres (fun _ => ⟨x, hx⟩)).1

/-- **(Ax. 7) (`T`-convexity of `O` in `ℝ⟨⟨t⟩⟩`) under `hQE : EliminatesQuantifiers rcfTheory`**. -/
theorem realPuiseux_isTConvex (hQE : EliminatesQuantifiers rcfTheory) :
    letI := standardStructure RealPuiseux
    letI := Preorder.topology RealPuiseux
    IsTConvex orderedFieldLanguage realPuiseuxValuationRing :=
  realPuiseux_isTConvex_of_elemEmb
    (realToRealPuiseuxElemEmb hQE) (realToRealPuiseuxElemEmb_apply hQE)

/-- Packages `(RealPuiseux, realPuiseuxValuationRing)` as a `ProperTConvexPair` over `rcfTheory`
for `GeneralizedEuler.Section2`, combining `realPuiseux_models_rcfTheory`,
`realPuiseuxValuationRing_nontrivial`, and `realPuiseux_isTConvex hQE`. -/
def realPuiseuxProperTConvexPair (hQE : EliminatesQuantifiers rcfTheory) :
    letI := standardStructure RealPuiseux
    ProperTConvexPair rcfTheory terms RealPuiseux
      (convexStructure realPuiseuxValuationRing orderedFieldLanguage) :=
  letI := standardStructure RealPuiseux
  { field := inferInstance
    order := inferInstance
    orderedRing := inferInstance
    languageStructure := standardStructure RealPuiseux
    models := realPuiseux_models_rcfTheory
    orderedTerms := interprets_standardStructure RealPuiseux
    ring := realPuiseuxValuationRing
    proper := realPuiseuxValuationRing_nontrivial
    tConvex := realPuiseux_isTConvex hQE
    structure_eq := rfl }

/-- `(ℝ⟨⟨t⟩⟩, O)` packaged as a `ProperTConvexPair` for `T = realTheory`. -/
def realPuiseuxProperTConvexPair_realTheory (hQE : EliminatesQuantifiers rcfTheory) :
    letI := standardStructure RealPuiseux
    ProperTConvexPair realTheory terms RealPuiseux
      (convexStructure realPuiseuxValuationRing orderedFieldLanguage) :=
  letI := standardStructure RealPuiseux
  { field := inferInstance
    order := inferInstance
    orderedRing := inferInstance
    languageStructure := standardStructure RealPuiseux
    models := realPuiseux_models_realTheory hQE
    orderedTerms := interprets_standardStructure RealPuiseux
    ring := realPuiseuxValuationRing
    proper := realPuiseuxValuationRing_nontrivial
    tConvex := realPuiseux_isTConvex hQE
    structure_eq := rfl }

namespace OrderedPuiseux

/-- The constant-series substructure of `ℝ⟨⟨t⟩⟩` is maximal among `orderedFieldLanguage`-substructures
contained in `O`. -/
theorem realConstantSubstructure_maximal :
    letI := standardStructure RealPuiseux
    Maximal (fun C : orderedFieldLanguage.Substructure RealPuiseux =>
        (C : Set RealPuiseux) ⊆ realPuiseuxValuationRing)
      (letI := standardStructure ℝ; realToRealPuiseuxEmb.toHom.range) := by
  let _ := standardStructure ℝ
  let _ := standardStructure RealPuiseux
  have hF : InterpretsOrderedFieldTerms (A := RealPuiseux) terms :=
    interprets_standardStructure RealPuiseux
  refine ⟨?_, fun D hD hle => ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact realToRealPuiseux_mem_valuationRing r
  · intro x hx
    let c : RealPuiseux := realToRealPuiseux ((x : HahnSeries ℚ ℝ).coeff 0)
    have hc0 : c ∈ realToRealPuiseuxEmb.toHom.range := ⟨(x : HahnSeries ℚ ℝ).coeff 0, rfl⟩
    have hc : c ∈ D := hle hc0
    by_contra hxc
    have hne : x - c ≠ 0 := by
      intro h0
      apply hxc
      rw [sub_eq_zero.mp h0]
      exact hc0
    have hsub : x - c ∈ D := by
      have h := Term.realize_mem (S := D) terms.sub ![x, c] (fun i => by fin_cases i <;> assumption)
      rwa [hF.sub] at h
    have hinv : (x - c)⁻¹ ∈ D := by
      have h := Term.realize_mem (S := D) terms.inv ![x - c] (fun i => by fin_cases i; exact hsub)
      rwa [hF.inv] at h
    have hd : x - c ∈ realPuiseuxValuationRing := hD hsub
    have hcoeff : ((x - c : RealPuiseux) : HahnSeries ℚ ℝ).coeff 0 = 0 := by
      rw [Subfield.coe_sub, HahnSeries.coeff_sub, realToRealPuiseux_coeff_zero, sub_self]
    have hmax : (⟨x - c, hd⟩ : realPuiseuxValuationRing) ∈
        IsLocalRing.maximalIdeal realPuiseuxValuationRing := by
      rw [← realPuiseuxConstantCoeff_ker, RingHom.mem_ker, realPuiseuxConstantCoeff_apply]
      exact hcoeff
    have hunit : IsUnit (⟨x - c, hd⟩ : realPuiseuxValuationRing) :=
      IsUnit.of_mul_eq_one (b := ⟨(x - c)⁻¹, hD hinv⟩) (Subtype.ext (mul_inv_cancel₀ hne))
    exact (IsLocalRing.mem_maximalIdeal _).mp hmax hunit

end OrderedPuiseux

/-- The `TConvexResidueModel` of `(ℝ⟨⟨t⟩⟩, O)` in the interface of `GeneralizedEuler.Section2`.
The section-uniqueness clause `HasResidueSections` uses `generalized-Euler`'s literature input
`MaximalResidueSectionsAgree` (van den Dries–Lewenberg, Theorem 2.12 and Remark 2.16). -/
def realPuiseuxTConvexResidueModel (hQE : EliminatesQuantifiers rcfTheory)
    (agree : MaximalResidueSectionsAgree rcfTheory terms) :
    letI := standardStructure RealPuiseux
    TConvexResidueModel rcfTheory terms realPuiseuxValuationRing
      realPuiseuxValuationRing_isOrderConvex := by
  letI := standardStructure ℝ
  letI := standardStructure RealPuiseux
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := standardStructure (Residue realPuiseuxValuationRing)
  refine
    { structureOn := standardStructure (Residue realPuiseuxValuationRing)
      models := realPuiseuxResidue_models_rcfTheory
      order := fun _ => Iff.rfl
      matching := realPuiseux_matchesContinuousFunctions hQE
      sections := ?_ }
  refine ⟨⟨realToRealPuiseuxEmb.toHom.range, OrderedPuiseux.realConstantSubstructure_maximal.prop⟩,
    fun D hD => ?_⟩
  obtain ⟨φ, hφ⟩ := agree RealPuiseux realPuiseuxValuationRing
    (interprets_standardStructure RealPuiseux) realPuiseux_models_rcfTheory
    (realPuiseux_isTConvex hQE) realToRealPuiseuxEmb.toHom.range D
    OrderedPuiseux.realConstantSubstructure_maximal hD
  let toConst : Residue realPuiseuxValuationRing ↪[orderedFieldLanguage]
      realToRealPuiseuxEmb.toHom.range :=
    realToRealPuiseuxEmb.equivRange.toEmbedding.comp realPuiseuxResidueLEquiv.toEmbedding
  let lift : Residue realPuiseuxValuationRing ↪[orderedFieldLanguage] RealPuiseux :=
    D.subtype.comp (φ.toEmbedding.comp toConst)
  have lift_mem (r : Residue realPuiseuxValuationRing) : lift r ∈ D := (φ (toConst r)).property
  refine ⟨⟨lift, fun r => hD.prop (lift_mem r), fun r => ?_⟩, ?_⟩
  · have hc : ((toConst r : realToRealPuiseuxEmb.toHom.range) : RealPuiseux) ∈
        realPuiseuxValuationRing :=
      OrderedPuiseux.realConstantSubstructure_maximal.prop (toConst r).property
    have h := hφ (toConst r) hc (hD.prop (lift_mem r))
    change IsLocalRing.residue _ ⟨((φ (toConst r) : D) : RealPuiseux), _⟩ = r
    rw [h]
    apply realPuiseuxResidueEquiv.injective
    rw [realPuiseuxResidueEquiv_residue]
    exact realToRealPuiseux_coeff_zero (realPuiseuxResidueEquiv r)
  · ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact lift_mem r
    · intro hy
      obtain ⟨z, hz⟩ := φ.toEquiv.surjective ⟨y, hy⟩
      obtain ⟨a, ha⟩ := realToRealPuiseuxEmb.equivRange.toEquiv.surjective z
      refine ⟨realPuiseuxResidueLEquiv.symm a, ?_⟩
      change ((φ (realToRealPuiseuxEmb.equivRange
        (realPuiseuxResidueLEquiv (realPuiseuxResidueLEquiv.symm a))) : D) : RealPuiseux) = y
      rw [Language.Equiv.apply_symm_apply]
      have ha' : realToRealPuiseuxEmb.equivRange a = z := ha
      have hz' : φ z = ⟨y, hy⟩ := hz
      rw [ha', hz']

/-! ### Part 3: `RV = puR^× / (1 + 𝓜)` totally ordered, `K^+` convex subgroup, and Notation 4.1 -/

/-- The nonzero leading-term group `RV = ℝ⟨⟨t⟩⟩^× / (1 + 𝓜)`. -/
abbrev RealPuiseuxRV : Type := RV realPuiseuxValuationRing

/-- The leading-term monoid with zero `RV₀ = WithZero RV` (corresponding to `RV ∪ {∞}` in the
paper's additive convention). -/
abbrev RealPuiseuxRV0 : Type := RV0 realPuiseuxValuationRing

/-- `1 + 𝓜` is an order-convex subset of `ℝ⟨⟨t⟩⟩` (and of `ℝ⟨⟨t⟩⟩^×`). -/
theorem realPuiseuxPrincipalUnits_isConvex :
    Set.OrdConnected {x : RealPuiseux | x - 1 ∈ realPuiseuxValuationRing.nonunits} := by
  have heq : {x : RealPuiseux | x - 1 ∈ realPuiseuxValuationRing.nonunits} =
      {x : RealPuiseux | realPuiseuxValuationRing.valuation (x - 1) ∈ Set.Iio 1} := by
    ext x
    exact realPuiseuxValuationRing.mem_nonunits_iff
  rw [heq]
  exact valuativeDisc_ordConnected realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    1 (Set.Iio 1) (fun {_ _} hab hb => lt_of_le_of_lt hab hb)

/-- The principal unit group `1 + 𝓜 ⊆ ℝ⟨⟨t⟩⟩^×` is order-convex in the unit order inherited from
`ℝ⟨⟨t⟩⟩`. -/
theorem realPuiseuxPrincipalUnitGroup_isConvex :
    Set.OrdConnected
      {u : RealPuiseuxˣ | u ∈ realPuiseuxValuationRing.principalUnitGroup} := by
  constructor
  intro a ha b hb x hx
  have ha' : (a : RealPuiseux) - 1 ∈ realPuiseuxValuationRing.nonunits :=
    realPuiseuxValuationRing.mem_nonunits_iff.mpr
      ((realPuiseuxValuationRing.mem_principalUnitGroup_iff a).mp ha)
  have hb' : (b : RealPuiseux) - 1 ∈ realPuiseuxValuationRing.nonunits :=
    realPuiseuxValuationRing.mem_nonunits_iff.mpr
      ((realPuiseuxValuationRing.mem_principalUnitGroup_iff b).mp hb)
  have hx' := realPuiseuxPrincipalUnits_isConvex.out ha' hb' ⟨hx.1, hx.2⟩
  exact (realPuiseuxValuationRing.mem_principalUnitGroup_iff x).mpr
    (realPuiseuxValuationRing.mem_nonunits_iff.mp hx')

/-- The induced total order on `RV₀ = WithZero (ℝ⟨⟨t⟩⟩^× / (1 + 𝓜))`, with `0` between negative
and positive classes. -/
@[instance_reducible]
def realPuiseuxRV0LinearOrder : LinearOrder RealPuiseuxRV0 :=
  rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex

/-- The induced total order on `RV = ℝ⟨⟨t⟩⟩^× / (1 + 𝓜)` (restriction of `realPuiseuxRV0LinearOrder`).

Note on Lean form: kept as `@[instance_reducible] def` rather than a global `instance` to avoid
conflicting with `WithZero.instLinearOrder` on `RV₀ = WithZero RV` (where `0` lies between
negative and positive elements, not at the bottom). -/
@[instance_reducible]
def realPuiseuxRVLinearOrder : LinearOrder RealPuiseuxRV :=
  letI := realPuiseuxRV0LinearOrder
  LinearOrder.lift' (WithZero.coe : RealPuiseuxRV → RealPuiseuxRV0) WithZero.coe_injective

theorem realPuiseuxRV_le_iff_coe (s t : RealPuiseuxRV) :
    realPuiseuxRVLinearOrder.le s t ↔
      realPuiseuxRV0LinearOrder.le (s : RealPuiseuxRV0) (t : RealPuiseuxRV0) := Iff.rfl

theorem realPuiseuxRV_lt_iff_coe (s t : RealPuiseuxRV) :
    realPuiseuxRVLinearOrder.lt s t ↔
      realPuiseuxRV0LinearOrder.lt (s : RealPuiseuxRV0) (t : RealPuiseuxRV0) := Iff.rfl

/-- Strict comparison in `RV` holds iff every pair of representatives satisfies `x < y` in `ℝ⟨⟨t⟩⟩`. -/
theorem realPuiseuxRV_lt_iff_representatives (s t : RealPuiseuxRV) :
    letI := realPuiseuxRVLinearOrder
    s < t ↔ ∀ x y : RealPuiseuxˣ,
      rvUnit realPuiseuxValuationRing x = s → rvUnit realPuiseuxValuationRing y = t →
        (x : RealPuiseux) < (y : RealPuiseux) := by
  let _ := realPuiseuxRV0LinearOrder
  change realPuiseuxRVLinearOrder.lt s t ↔ _
  rw [realPuiseuxRV_lt_iff_coe]
  change (s : RealPuiseuxRV0) < (t : RealPuiseuxRV0) ↔ _
  rw [rv_lt_iff_all_representatives realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex]
  constructor
  · intro h x y hx hy
    exact h x y (by rw [rv_coe_unit, hx]) (by rw [rv_coe_unit, hy])
  · intro h x y hx hy
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact WithZero.coe_ne_zero hx.symm
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact WithZero.coe_ne_zero hy.symm
    let ux := Units.mk0 x hx0
    let uy := Units.mk0 y hy0
    have hux : rvUnit realPuiseuxValuationRing ux = s :=
      WithZero.coe_injective (by rw [← rv_coe_unit]; exact hx)
    have huy : rvUnit realPuiseuxValuationRing uy = t :=
      WithZero.coe_injective (by rw [← rv_coe_unit]; exact hy)
    exact h ux uy hux huy

/-- Multiplication on `RV` by a positive element is strictly monotone (making the positive
subgroup `RV^+` a linearly ordered commutative group); multiplication by a negative element
reverses order.

Note on Lean form: as in any ordered field, multiplication by positive elements preserves order
while multiplication by negative elements reverses it; `realPuiseuxRVPos` (`RV^+`) is a
`CommGroup` with `IsOrderedMonoid`. -/
theorem realPuiseuxRV_mul_pos_strictMono {a : RealPuiseuxRV}
    (ha : letI := realPuiseuxRV0LinearOrder; (0 : RealPuiseuxRV0) < (a : RealPuiseuxRV0)) :
    letI := realPuiseuxRVLinearOrder
    StrictMono (fun s : RealPuiseuxRV => a * s) := by
  intro s t hst
  let _ := realPuiseuxRV0LinearOrder
  have hst0 : (s : RealPuiseuxRV0) < (t : RealPuiseuxRV0) :=
    (realPuiseuxRV_lt_iff_coe s t).mp hst
  change realPuiseuxRVLinearOrder.lt (a * s) (a * t)
  rw [realPuiseuxRV_lt_iff_coe]
  change ((a * s : RealPuiseuxRV) : RealPuiseuxRV0) < ((a * t : RealPuiseuxRV) : RealPuiseuxRV0)
  rw [WithZero.coe_mul, WithZero.coe_mul]
  exact rv_mul_left_strictMono realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex ha hst0

theorem realPuiseuxRV_mul_neg_strictAnti {a : RealPuiseuxRV}
    (ha : letI := realPuiseuxRV0LinearOrder; (a : RealPuiseuxRV0) < 0) :
    letI := realPuiseuxRVLinearOrder
    StrictAnti (fun s : RealPuiseuxRV => a * s) := by
  intro s t hst
  have hst_ne : s ≠ t := by
    let _ := realPuiseuxRVLinearOrder
    exact ne_of_lt hst
  have hst' := (realPuiseuxRV_lt_iff_representatives s t).mp hst
  rw [realPuiseuxRV_lt_iff_representatives]
  let _ := realPuiseuxRV0LinearOrder
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have hu_neg : (u : RealPuiseux) < 0 := by
    have : rv realPuiseuxValuationRing (u : RealPuiseux) < 0 := by
      rw [rv_coe_unit]
      exact ha
    exact (rv_lt_zero_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mp this
  intro x y hx hy
  obtain ⟨x', hx'⟩ := QuotientGroup.mk'_surjective _ t
  obtain ⟨y', hy'⟩ := QuotientGroup.mk'_surjective _ s
  have h1 : rv realPuiseuxValuationRing (u * x' : RealPuiseux) = rv realPuiseuxValuationRing (x : RealPuiseux) := by
    rw [← Units.val_mul, rv_coe_unit, rv_coe_unit, map_mul, hx', hx]
  have h2 : rv realPuiseuxValuationRing (u * y' : RealPuiseux) = rv realPuiseuxValuationRing (y : RealPuiseux) := by
    rw [← Units.val_mul, rv_coe_unit, rv_coe_unit, map_mul, hy', hy]
  have hne : rv realPuiseuxValuationRing (u * x' : RealPuiseux) ≠
      rv realPuiseuxValuationRing (u * y' : RealPuiseux) := by
    rw [← Units.val_mul, ← Units.val_mul, rv_coe_unit, rv_coe_unit, ne_eq, WithZero.coe_inj,
      map_mul, map_mul, hx', hy']
    intro heq
    have hcancel := congrArg (fun w => (rvUnit realPuiseuxValuationRing u)⁻¹ * w) heq
    simp only [inv_mul_cancel_left] at hcancel
    exact hst_ne hcancel.symm
  have hlt_ux : (u * x' : RealPuiseux) < (u * y' : RealPuiseux) :=
    mul_lt_mul_of_neg_left (hst' y' x' hy' hx') hu_neg
  have hlt_rv : rv realPuiseuxValuationRing (u * x' : RealPuiseux) <
      rv realPuiseuxValuationRing (u * y' : RealPuiseux) :=
    (rv_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mpr ⟨hlt_ux, hne⟩
  rw [h1, h2] at hlt_rv
  exact ((rv_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mp hlt_rv).1

/-- The positive subgroup `RV^+ ⊆ RV`. -/
def realPuiseuxRVPosSubgroup : Subgroup RealPuiseuxRV where
  carrier := {t | letI := realPuiseuxRV0LinearOrder; (0 : RealPuiseuxRV0) < (t : RealPuiseuxRV0)}
  mul_mem' {s t} hs ht := by
    let _ := realPuiseuxRV0LinearOrder
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ s
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ t
    have hx : (0 : RealPuiseux) < x :=
      (zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mp
        (by simpa [rv_coe_unit] using hs)
    have hy : (0 : RealPuiseux) < y :=
      (zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mp
        (by simpa [rv_coe_unit] using ht)
    change (0 : RealPuiseuxRV0) < (rvUnit realPuiseuxValuationRing (x * y) : RealPuiseuxRV0)
    rw [← rv_coe_unit, zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex]
    exact mul_pos hx hy
  one_mem' := by
    let _ := realPuiseuxRV0LinearOrder
    change (0 : RealPuiseuxRV0) < (1 : RealPuiseuxRV0)
    rw [← map_one (rv realPuiseuxValuationRing),
      zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex]
    exact zero_lt_one
  inv_mem' {t} ht := by
    let _ := realPuiseuxRV0LinearOrder
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ t
    have hx : (0 : RealPuiseux) < x :=
      (zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mp
        (by simpa [rv_coe_unit] using ht)
    change (0 : RealPuiseuxRV0) < (rvUnit realPuiseuxValuationRing x⁻¹ : RealPuiseuxRV0)
    rw [← rv_coe_unit, zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex,
      Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hx

/-- `RV^+` is a linearly ordered commutative group (`IsOrderedMonoid`). -/
theorem realPuiseuxRVPos_isOrderedMonoid :
    letI := realPuiseuxRVLinearOrder
    IsOrderedMonoid realPuiseuxRVPosSubgroup := by
  let _ := realPuiseuxRVLinearOrder
  exact
    { mul_le_mul_left := fun a b hab c => by
        change (a.val * c.val : RealPuiseuxRV) ≤ b.val * c.val
        rw [mul_comm a.val c.val, mul_comm b.val c.val]
        exact (realPuiseuxRV_mul_pos_strictMono c.property).monotone hab
      mul_le_mul_right := fun a b hab c => by
        change (c.val * a.val : RealPuiseuxRV) ≤ c.val * b.val
        exact (realPuiseuxRV_mul_pos_strictMono c.property).monotone hab }

/-- The subgroup `K^+ ⊆ RV` of positive residue classes (`0 < t` and `unsignedValue t = 1`).

Formalizes `K^+` in §4.1. -/
def realPuiseuxPositiveResidueSubgroup : Subgroup RealPuiseuxRV :=
  (signedValueUnit realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).ker

instance realPuiseuxPositiveResidueSubgroup_normal :
    realPuiseuxPositiveResidueSubgroup.Normal :=
  ⟨fun n hn g => by rw [mul_comm g n, mul_inv_cancel_right]; exact hn⟩

theorem mem_realPuiseuxPositiveResidueSubgroup_iff (t : RealPuiseuxRV) :
    letI := realPuiseuxRV0LinearOrder
    t ∈ realPuiseuxPositiveResidueSubgroup ↔
      0 < (t : RealPuiseuxRV0) ∧ unsignedValue realPuiseuxValuationRing (t : RealPuiseuxRV0) = 1 :=
  signedValueUnit_eq_one_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex t

/-- `K^+` coincides with the image of `{r : Residue O | 0 < r}` under the canonical embedding
`residueRV : Residue O ↪ RV₀`. -/
theorem mem_realPuiseuxPositiveResidueSubgroup_iff_exists_pos_residue (t : RealPuiseuxRV) :
    t ∈ realPuiseuxPositiveResidueSubgroup ↔
      ∃ r : Residue realPuiseuxValuationRing,
        (letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex;
          0 < r) ∧
        (t : RealPuiseuxRV0) = residueRV realPuiseuxValuationRing r := by
  let _ := realPuiseuxRV0LinearOrder
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  rw [mem_realPuiseuxPositiveResidueSubgroup_iff]
  constructor
  · rintro ⟨ht_pos, ht_val⟩
    have hmem : (t : RealPuiseuxRV0) ∈ Set.range (residueRV realPuiseuxValuationRing) := by
      rw [range_residueRV]
      exact Or.inr ht_val
    obtain ⟨r, hr⟩ := hmem
    refine ⟨r, ?_, hr.symm⟩
    have hr_pos : residueRV realPuiseuxValuationRing 0 < residueRV realPuiseuxValuationRing r := by
      rw [residueRV_zero, hr]
      exact ht_pos
    exact (residueRV_strictMono realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).lt_iff_lt.mp hr_pos
  · rintro ⟨r, hr_pos, ht⟩
    have hr0 : r ≠ 0 := hr_pos.ne'
    refine ⟨?_, ?_⟩
    · rw [ht, ← residueRV_zero realPuiseuxValuationRing]
      exact residueRV_strictMono realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex hr_pos
    · rw [ht]
      exact unsignedValue_residueRV_of_ne_zero realPuiseuxValuationRing hr0

/-- Order-convexity of `K^+` in `RV`: with respect to `realPuiseuxRVLinearOrder`,
`realPuiseuxPositiveResidueSubgroup` is `Set.OrdConnected`, so any element of `RealPuiseuxRV`
between two elements of `K^+` also lies in `K^+`. -/
theorem realPuiseuxPositiveResidueSubgroup_isConvex :
    letI := realPuiseuxRVLinearOrder
    Set.OrdConnected (realPuiseuxPositiveResidueSubgroup : Set RealPuiseuxRV) :=
  @Set.ordConnected_def RealPuiseuxRV realPuiseuxRVLinearOrder.toPreorder _ |>.mpr
    fun s hs u hu t ⟨hst, htu⟩ => by
  have hst0 : realPuiseuxRV0LinearOrder.le (s : RealPuiseuxRV0) (t : RealPuiseuxRV0) :=
    (realPuiseuxRV_le_iff_coe s t).mp hst
  have htu0 : realPuiseuxRV0LinearOrder.le (t : RealPuiseuxRV0) (u : RealPuiseuxRV0) :=
    (realPuiseuxRV_le_iff_coe t u).mp htu
  let _ := realPuiseuxRV0LinearOrder
  rw [SetLike.mem_coe, mem_realPuiseuxPositiveResidueSubgroup_iff] at hs hu ⊢
  have ht_pos : (0 : RealPuiseuxRV0) < (t : RealPuiseuxRV0) := lt_of_lt_of_le hs.1 hst0
  refine ⟨ht_pos, ?_⟩
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective _ s
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective _ t
  obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective _ u
  have hx_pos : (0 : RealPuiseux) < x :=
    (zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mp
      (by simpa [rv_coe_unit, hx] using hs.1)
  have hy_pos : (0 : RealPuiseux) < y :=
    (zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mp
      (by simpa [rv_coe_unit, hy] using ht_pos)
  have hval_le (a b : RealPuiseuxˣ) (ha : (0 : RealPuiseux) < a)
      (hab : (rvUnit realPuiseuxValuationRing a : RealPuiseuxRV0) ≤
        rvUnit realPuiseuxValuationRing b) :
      realPuiseuxValuationRing.valuation (a : RealPuiseux) ≤
        realPuiseuxValuationRing.valuation (b : RealPuiseux) := by
    rw [← rv_coe_unit, ← rv_coe_unit,
      rv_le_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex] at hab
    rcases hab with h | h
    · exact valuation_le_of_nonneg_le realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex ha.le h
    · have := congrArg (unsignedValue realPuiseuxValuationRing) h
      rw [unsignedValue_rv, unsignedValue_rv] at this
      exact this.le
  have h1 : realPuiseuxValuationRing.valuation (x : RealPuiseux) = 1 := by
    have hs2 := hs.2
    rw [← hx, ← rv_coe_unit, unsignedValue_rv] at hs2
    exact hs2
  have h3 : realPuiseuxValuationRing.valuation (z : RealPuiseux) = 1 := by
    have hu2 := hu.2
    rw [← hz, ← rv_coe_unit, unsignedValue_rv] at hu2
    exact hu2
  have hle1 : realPuiseuxValuationRing.valuation (x : RealPuiseux) ≤
      realPuiseuxValuationRing.valuation (y : RealPuiseux) :=
    hval_le x y hx_pos (by simpa [hx, hy] using hst0)
  have hle2 : realPuiseuxValuationRing.valuation (y : RealPuiseux) ≤
      realPuiseuxValuationRing.valuation (z : RealPuiseux) :=
    hval_le y z hy_pos (by simpa [hy, hz] using htu0)
  have h2 : realPuiseuxValuationRing.valuation (y : RealPuiseux) = 1 :=
    le_antisymm (hle2.trans_eq h3) (h1 ▸ hle1)
  rw [← hy, ← rv_coe_unit, unsignedValue_rv]
  exact h2

/-! #### Notation 4.1: `Γ := RV / K^+`, `vrv : RV → Γ`, and signed valuation `v := vrv ∘ rv` -/

/-- **Notation 4.1**: The signed value group `Γ := RV / K^+` of `ℝ⟨⟨t⟩⟩` (written multiplicatively).

Formalizes Notation 4.1. -/
abbrev RealPuiseuxGamma : Type :=
  RealPuiseuxRV ⧸ realPuiseuxPositiveResidueSubgroup

/-- **Notation 4.1**: The quotient homomorphism `vrv : RV →* Γ`. -/
def realPuiseuxVrv : RealPuiseuxRV →* RealPuiseuxGamma :=
  QuotientGroup.mk' realPuiseuxPositiveResidueSubgroup

/-- **Notation 4.1**: The signed valuation homomorphism `v := vrv ∘ rv : ℝ⟨⟨t⟩⟩^× →* Γ`. -/
def realPuiseuxSignedVal : RealPuiseuxˣ →* RealPuiseuxGamma :=
  realPuiseuxVrv.comp (rvUnit realPuiseuxValuationRing)

/-- Extension of `vrv` to `RV₀ →*₀ WithZero Γ`. -/
def realPuiseuxVrv0 : RealPuiseuxRV0 →*₀ WithZero RealPuiseuxGamma :=
  WithZero.map' realPuiseuxVrv

/-- Extension of the signed valuation `v = vrv ∘ rv` to `ℝ⟨⟨t⟩⟩ →*₀ WithZero Γ`. -/
def realPuiseuxSignedVal0 : RealPuiseux →*₀ WithZero RealPuiseuxGamma :=
  realPuiseuxVrv0.comp (rv realPuiseuxValuationRing)

theorem realPuiseuxSignedVal0_coe_unit (x : RealPuiseuxˣ) :
    realPuiseuxSignedVal0 (x : RealPuiseux) = (realPuiseuxSignedVal x : WithZero RealPuiseuxGamma) := by
  change realPuiseuxVrv0 (rv realPuiseuxValuationRing (x : RealPuiseux)) = _
  rw [rv_coe_unit, realPuiseuxVrv0, WithZero.map'_coe]
  rfl

/-- `RealPuiseuxGamma = RV / K^+` is canonically isomorphic to `GeneralizedEuler.Section2.SignedValueGroup`. -/
def realPuiseuxGammaEquivSignedValueGroup :
    RealPuiseuxGamma ≃* SignedValueGroup realPuiseuxValuationRing :=
  signedValueQuotientEquiv realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex

/-- The induced total order on `WithZero RealPuiseuxGamma`, transported from
`signedValueLinearOrder` (with `0` between negative and positive signed values). -/
@[instance_reducible]
def realPuiseuxGamma0LinearOrder : LinearOrder (WithZero RealPuiseuxGamma) :=
  letI := signedValueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  LinearOrder.lift' (WithZero.map' realPuiseuxGammaEquivSignedValueGroup.toMonoidHom)
    (WithZero.map'_injective realPuiseuxGammaEquivSignedValueGroup.injective)

/-- The induced total order on `RealPuiseuxGamma`. -/
@[instance_reducible]
def realPuiseuxGammaLinearOrder : LinearOrder RealPuiseuxGamma :=
  letI := realPuiseuxGamma0LinearOrder
  LinearOrder.lift' (WithZero.coe : RealPuiseuxGamma → WithZero RealPuiseuxGamma)
    WithZero.coe_injective

/-- **Notation 4.1**: The canonical surjective homomorphism from the signed value group
`Γ = RV / K^+` onto the unsigned value group `O.ValueGroupˣ`. -/
def realPuiseuxGammaToUnsigned : RealPuiseuxGamma →* realPuiseuxValuationRing.ValueGroupˣ :=
  (signedToUnsignedValue realPuiseuxValuationRing).comp
    realPuiseuxGammaEquivSignedValueGroup.toMonoidHom

theorem realPuiseuxGammaToUnsigned_surjective : Function.Surjective realPuiseuxGammaToUnsigned := by
  intro γ
  obtain ⟨g, hg⟩ := realPuiseuxGammaEquivSignedValueGroup.surjective (1, γ)
  exact ⟨g, by simp [realPuiseuxGammaToUnsigned, hg, signedToUnsignedValue]⟩

/-- **Notation 4.1**: The kernel of `realPuiseuxGammaToUnsigned : Γ →* O.ValueGroupˣ` consists of
the two distinct elements `1` and `realPuiseuxSignedVal (-1)`, exhibiting `Γ` as a two-to-one
extension of `O.ValueGroupˣ`. -/
theorem realPuiseuxGammaToUnsigned_ker_eq_pair :
    (realPuiseuxGammaToUnsigned.ker : Set RealPuiseuxGamma) =
      {1, realPuiseuxSignedVal (-1)} ∧
      realPuiseuxSignedVal (-1) ≠ 1 := by
  have hneg_ne : realPuiseuxSignedVal (-1) ≠ 1 := by
    intro h
    have h1 := congrArg realPuiseuxGammaEquivSignedValueGroup h
    rw [map_one] at h1
    have h2 : (realPuiseuxGammaEquivSignedValueGroup (realPuiseuxSignedVal (-1))).1.val = -1 := by
      change SignType.sign (-1 : RealPuiseux) = -1
      exact sign_eq_neg_one_iff.mpr (neg_lt_zero.mpr zero_lt_one)
    have h3 := congrArg (fun p : SignedValueGroup realPuiseuxValuationRing => (p.1 : SignType)) h1
    rw [h2] at h3
    exact absurd h3 (by decide)
  refine ⟨?_, hneg_ne⟩
  ext g
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hg
    have hg2 : (realPuiseuxGammaEquivSignedValueGroup g).2 = 1 := hg
    have hs : ((realPuiseuxGammaEquivSignedValueGroup g).1 : SignType) = 1 ∨
        ((realPuiseuxGammaEquivSignedValueGroup g).1 : SignType) = -1 := by
      rcases he : ((realPuiseuxGammaEquivSignedValueGroup g).1 : SignType) with _ | _ | _
      · exact (Units.ne_zero _ he).elim
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases hs with hpos | hneg
    · left
      apply realPuiseuxGammaEquivSignedValueGroup.injective
      rw [map_one]
      exact Prod.ext (Units.ext hpos) hg2
    · right
      apply realPuiseuxGammaEquivSignedValueGroup.injective
      apply Prod.ext
      · apply Units.ext
        rw [hneg]
        change (-1 : SignType) = SignType.sign (-1 : RealPuiseux)
        exact (sign_eq_neg_one_iff.mpr (neg_lt_zero.mpr zero_lt_one)).symm
      · apply Units.ext
        rw [hg2]
        change (1 : realPuiseuxValuationRing.ValueGroup) =
          realPuiseuxValuationRing.valuation (-1 : RealPuiseux)
        rw [Valuation.map_neg, map_one]
  · rintro (rfl | rfl)
    · exact map_one _
    · apply Units.ext
      change realPuiseuxValuationRing.valuation (-1 : RealPuiseux) = 1
      rw [Valuation.map_neg, map_one]

/-! ### Part 4: Example 4.2 (`RV ≅ ℚ ⊕ ℝˣ`, lexicographic order on each sign branch, `Γ ≅ ±e^ℚ`) -/

/-- Two real Puiseux series have the same `rv` class iff they have the same leading exponent and
leading coefficient (including `0`).

Formalizes the first sentence of Example 4.2. -/
theorem realPuiseuxRV_eq_iff_leading_pair (x y : RealPuiseux) :
    rv realPuiseuxValuationRing x = rv realPuiseuxValuationRing y ↔
      (x : HahnSeries ℚ ℝ).orderTop = (y : HahnSeries ℚ ℝ).orderTop ∧
        (x : HahnSeries ℚ ℝ).leadingCoeff = (y : HahnSeries ℚ ℝ).leadingCoeff := by
  by_cases hy : y = 0
  · subst hy
    rw [map_zero, rv_eq_zero_iff, Subfield.coe_zero, HahnSeries.orderTop_zero,
      HahnSeries.leadingCoeff_zero, HahnSeries.leadingCoeff_eq_zero]
    constructor
    · rintro rfl
      exact ⟨by simp, by simp⟩
    · intro h
      exact Subtype.ext h.2
  · have hy' : (y : HahnSeries ℚ ℝ) ≠ 0 := fun h => hy (Subtype.ext h)
    rw [rv_eq_rv_iff_valuation realPuiseuxValuationRing hy,
      realPuiseuxValuationRing_valuation_lt_iff, Subfield.coe_sub]
    rw [← realRationalHahn_valuation_lt_iff,
      ← rv_eq_rv_iff_valuation realRationalHahnRing hy',
      hahn_rv_eq_iff_leading_pair]

/-- The leading-term homomorphism `ℝ⟨⟨t⟩⟩^× →* Multiplicative ℚ × ℝˣ`, sending a nonzero Puiseux
series `x` to `(q, a_q)` where `q = x.order` and `a_q = x.leadingCoeff`. -/
def realPuiseuxLeadingTerm : RealPuiseuxˣ →* Multiplicative ℚ × ℝˣ where
  toFun x :=
    (Multiplicative.ofAdd (x.val : HahnSeries ℚ ℝ).order,
      Units.mk0 (x.val : HahnSeries ℚ ℝ).leadingCoeff
        (HahnSeries.leadingCoeff_ne_zero.mpr (fun h => x.ne_zero (Subtype.ext h))))
  map_one' := by
    apply Prod.ext
    · exact congrArg Multiplicative.ofAdd HahnSeries.order_one
    · exact Units.ext HahnSeries.leadingCoeff_one
  map_mul' x y := by
    have hx : (x.val : HahnSeries ℚ ℝ) ≠ 0 := fun h => x.ne_zero (Subtype.ext h)
    have hy : (y.val : HahnSeries ℚ ℝ) ≠ 0 := fun h => y.ne_zero (Subtype.ext h)
    apply Prod.ext
    · exact congrArg Multiplicative.ofAdd (HahnSeries.order_mul hx hy)
    · exact Units.ext (HahnSeries.leadingCoeff_mul _ _)

namespace OrderedPuiseux

theorem puiseuxMonomial_ne_zero {q : ℚ} {c : ℝ} (hc : c ≠ 0) :
    puiseuxMonomial q c ≠ 0 := by
  intro h0
  have := congrArg (fun f : RealPuiseux => (f : HahnSeries ℚ ℝ).coeff q) h0
  rw [puiseuxMonomial_coe, HahnSeries.coeff_single_same, Subfield.coe_zero,
    HahnSeries.coeff_zero] at this
  exact hc this

theorem realPuiseuxLeadingTerm_monomial (q : ℚ) (c : ℝˣ) :
    realPuiseuxLeadingTerm (Units.mk0 (puiseuxMonomial q (c : ℝ))
        (puiseuxMonomial_ne_zero c.ne_zero)) =
      (Multiplicative.ofAdd q, c) := by
  apply Prod.ext
  · change Multiplicative.ofAdd ((puiseuxMonomial q (c : ℝ) : HahnSeries ℚ ℝ).order) = _
    rw [puiseuxMonomial_coe, HahnSeries.order_single c.ne_zero]
  · apply Units.ext
    change (puiseuxMonomial q (c : ℝ) : HahnSeries ℚ ℝ).leadingCoeff = (c : ℝ)
    rw [puiseuxMonomial_coe, HahnSeries.leadingCoeff_of_single]

theorem realPuiseuxLeadingTerm_eq_one_iff (x : RealPuiseuxˣ) :
    realPuiseuxLeadingTerm x = 1 ↔ x ∈ realPuiseuxValuationRing.principalUnitGroup := by
  have hx : (x.val : HahnSeries ℚ ℝ) ≠ 0 := fun h => x.ne_zero (Subtype.ext h)
  have hrv : rv realPuiseuxValuationRing (x : RealPuiseux) = rv realPuiseuxValuationRing 1 ↔
      x ∈ realPuiseuxValuationRing.principalUnitGroup := by
    rw [rv_eq_rv_iff realPuiseuxValuationRing one_ne_zero, div_one,
      realPuiseuxValuationRing.mem_principalUnitGroup_iff,
      realPuiseuxValuationRing.mem_nonunits_iff]
  rw [← hrv, realPuiseuxRV_eq_iff_leading_pair, Subfield.coe_one, HahnSeries.orderTop_one,
    HahnSeries.leadingCoeff_one, ← HahnSeries.order_eq_orderTop_of_ne_zero hx,
    show (0 : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) from rfl, WithTop.coe_eq_coe]
  constructor
  · intro h
    exact ⟨congrArg (fun p : Multiplicative ℚ × ℝˣ => p.1.toAdd) h,
      congrArg (fun p : Multiplicative ℚ × ℝˣ => (p.2 : ℝ)) h⟩
  · rintro ⟨hq, hc⟩
    exact Prod.ext (congrArg Multiplicative.ofAdd hq) (Units.ext hc)

end OrderedPuiseux

/-- **Example 4.2**: Multiplicative group isomorphism `RV ≃* Multiplicative ℚ × ℝˣ`, sending
`rv(x)` to `(q, a_q)` where `q = x.order` and `a_q = x.leadingCoeff`.

Formalizes Example 4.2.

Note on Lean form: the paper's additive notation `ℚ ⊕ ℝ^×` is written multiplicatively as
`Multiplicative ℚ × ℝˣ`. -/
def realPuiseuxRVEquiv : RealPuiseuxRV ≃* Multiplicative ℚ × ℝˣ :=
  MulEquiv.ofBijective
    (QuotientGroup.lift realPuiseuxValuationRing.principalUnitGroup realPuiseuxLeadingTerm
      (fun x hx => (OrderedPuiseux.realPuiseuxLeadingTerm_eq_one_iff x).mpr hx))
    ⟨by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro t ht
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ t
      have hx : x ∈ realPuiseuxValuationRing.principalUnitGroup :=
        (OrderedPuiseux.realPuiseuxLeadingTerm_eq_one_iff x).mp ht
      exact (QuotientGroup.eq_one_iff x).mpr hx,
    by
      rintro ⟨q, c⟩
      refine ⟨rvUnit realPuiseuxValuationRing
        (Units.mk0 (puiseuxMonomial q.toAdd (c : ℝ)) (OrderedPuiseux.puiseuxMonomial_ne_zero c.ne_zero)), ?_⟩
      exact OrderedPuiseux.realPuiseuxLeadingTerm_monomial q.toAdd c⟩

@[simp]
theorem realPuiseuxRVEquiv_rvUnit (x : RealPuiseuxˣ) :
    realPuiseuxRVEquiv (rvUnit realPuiseuxValuationRing x) = realPuiseuxLeadingTerm x := rfl

/-- The leading-term isomorphism with zero adjoined (`RV₀ ≃* WithZero (Multiplicative ℚ × ℝˣ)`),
corresponding to adding `∞` to `RV` in Example 4.2. -/
def realPuiseuxRV0Equiv : RealPuiseuxRV0 ≃* WithZero (Multiplicative ℚ × ℝˣ) where
  toFun := WithZero.map' realPuiseuxRVEquiv.toMonoidHom
  invFun := WithZero.map' realPuiseuxRVEquiv.symm.toMonoidHom
  left_inv t := by
    cases t using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [WithZero.map'_coe]
  right_inv t := by
    cases t using WithZero.recZeroCoe with
    | zero => rfl
    | coe p => simp [WithZero.map'_coe]
  map_mul' := map_mul (WithZero.map' realPuiseuxRVEquiv.toMonoidHom)

@[simp]
theorem realPuiseuxRV0Equiv_rv_ne_zero {x : RealPuiseux} (hx : x ≠ 0) :
    realPuiseuxRV0Equiv (rv realPuiseuxValuationRing x) =
      (realPuiseuxLeadingTerm (Units.mk0 x hx) : WithZero (Multiplicative ℚ × ℝˣ)) := by
  let u := Units.mk0 x hx
  change realPuiseuxRV0Equiv (rv realPuiseuxValuationRing (u : RealPuiseux)) = _
  rw [rv_coe_unit]
  exact WithZero.map'_coe realPuiseuxRVEquiv.toMonoidHom _

theorem realPuiseuxRVEquiv_symm_apply (q : ℚ) (c : ℝˣ) :
    realPuiseuxRVEquiv.symm (Multiplicative.ofAdd q, c) =
      rvUnit realPuiseuxValuationRing
        (Units.mk0 (puiseuxMonomial q (c : ℝ)) (OrderedPuiseux.puiseuxMonomial_ne_zero c.ne_zero)) := by
  apply realPuiseuxRVEquiv.injective
  rw [MulEquiv.apply_symm_apply, realPuiseuxRVEquiv_rvUnit,
    OrderedPuiseux.realPuiseuxLeadingTerm_monomial]

/-- Full coordinate description of the total order on `RV` under `realPuiseuxRVEquiv : RV ≃* ℚ ⊕ ℝˣ`. -/
theorem realPuiseuxRV_lt_iff_coords (s t : RealPuiseuxRV) :
    letI := realPuiseuxRVLinearOrder
    s < t ↔
      let p := realPuiseuxRVEquiv s
      let q := realPuiseuxRVEquiv t
      (p.1.toAdd < q.1.toAdd ∧ (p.2 : ℝ) < 0) ∨
        (q.1.toAdd < p.1.toAdd ∧ 0 < (q.2 : ℝ)) ∨
        (p.1.toAdd = q.1.toAdd ∧ (p.2 : ℝ) < (q.2 : ℝ)) := by
  rcases h1 : realPuiseuxRVEquiv s with ⟨qs, cs⟩
  rcases h2 : realPuiseuxRVEquiv t with ⟨qt, ct⟩
  have hs : s = rvUnit realPuiseuxValuationRing
      (Units.mk0 (puiseuxMonomial qs.toAdd (cs : ℝ)) (OrderedPuiseux.puiseuxMonomial_ne_zero cs.ne_zero)) := by
    rw [← realPuiseuxRVEquiv_symm_apply, eq_comm, MulEquiv.symm_apply_eq]
    exact h1.symm
  have ht : t = rvUnit realPuiseuxValuationRing
      (Units.mk0 (puiseuxMonomial qt.toAdd (ct : ℝ)) (OrderedPuiseux.puiseuxMonomial_ne_zero ct.ne_zero)) := by
    rw [← realPuiseuxRVEquiv_symm_apply, eq_comm, MulEquiv.symm_apply_eq]
    exact h2.symm
  change realPuiseuxRVLinearOrder.lt s t ↔ _
  rw [realPuiseuxRV_lt_iff_coe, hs, ht]
  let _ := realPuiseuxRV0LinearOrder
  change (rvUnit realPuiseuxValuationRing
        (Units.mk0 (puiseuxMonomial qs.toAdd (cs : ℝ)) (OrderedPuiseux.puiseuxMonomial_ne_zero cs.ne_zero)) :
        RealPuiseuxRV0) <
      (rvUnit realPuiseuxValuationRing
        (Units.mk0 (puiseuxMonomial qt.toAdd (ct : ℝ)) (OrderedPuiseux.puiseuxMonomial_ne_zero ct.ne_zero)) :
        RealPuiseuxRV0) ↔ _
  rw [← rv_coe_unit, ← rv_coe_unit,
    rv_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex]
  change (puiseuxMonomial qs.toAdd (cs : ℝ) < puiseuxMonomial qt.toAdd (ct : ℝ) ∧
      rv realPuiseuxValuationRing (puiseuxMonomial qs.toAdd (cs : ℝ)) ≠
        rv realPuiseuxValuationRing (puiseuxMonomial qt.toAdd (ct : ℝ))) ↔ _
  have hlt_iff : puiseuxMonomial qs.toAdd (cs : ℝ) < puiseuxMonomial qt.toAdd (ct : ℝ) ↔
      letI := hahnLinearOrder
      HahnSeries.single qs.toAdd (cs : ℝ) < HahnSeries.single qt.toAdd (ct : ℝ) := by
    change toLex (HahnSeries.single qs.toAdd (cs : ℝ)) < toLex (HahnSeries.single qt.toAdd (ct : ℝ)) ↔ _
    rfl
  have hrv_ne : rv realPuiseuxValuationRing (puiseuxMonomial qs.toAdd (cs : ℝ)) ≠
        rv realPuiseuxValuationRing (puiseuxMonomial qt.toAdd (ct : ℝ)) ↔
      rv realRationalHahnRing (HahnSeries.single qs.toAdd (cs : ℝ)) ≠
        rv realRationalHahnRing (HahnSeries.single qt.toAdd (ct : ℝ)) := by
    rw [ne_eq, ne_eq, realPuiseuxRV_eq_iff_leading_pair, hahn_rv_eq_iff_leading_pair,
      puiseuxMonomial_coe, puiseuxMonomial_coe]
  rw [hlt_iff, hrv_ne]
  let _ := hahnLinearOrder
  let _ := hahnIsStrictOrderedRing
  let _ := rvLinearOrder realRationalHahnRing hahnRing_isOrderConvex
  rw [← rv_lt_rv_iff realRationalHahnRing hahnRing_isOrderConvex,
    hahn_rv_single_lt_iff cs.ne_zero ct.ne_zero]

/-- **Example 4.2** (positive branch): restricted to `ℚ ⊕ ℝ^+`, the order on `RV` is the
lexicographic order on `ℚᵒᵈ × ℝ^+` (equivalently `e^ℚ × ℝ^+` via `q ↦ e^{-q}`, i.e.
lexicographic in `(e^{-q}, a_q)`).

Formalizes Example 4.2.

Note on Lean form: because `t` is infinitesimal (`0 < t < 1`), larger exponent `q` means smaller
positive series `a_q t^q`, so on `ℚ ⊕ ℝ^+` the first coordinate is ordered by `OrderDual ℚ`
(equivalently `q ↦ e^{-q}` in `ℝ`), matching the paper's `e^{-q}` in the signed valuation formula. -/
theorem realPuiseuxRV_pos_lt_iff_lex (s t : RealPuiseuxRV)
    (hs : 0 < ((realPuiseuxRVEquiv s).2 : ℝ)) (ht : 0 < ((realPuiseuxRVEquiv t).2 : ℝ)) :
    letI := realPuiseuxRVLinearOrder
    s < t ↔
      toLex (OrderDual.toDual (realPuiseuxRVEquiv s).1.toAdd, ((realPuiseuxRVEquiv s).2 : ℝ)) <
        toLex (OrderDual.toDual (realPuiseuxRVEquiv t).1.toAdd, ((realPuiseuxRVEquiv t).2 : ℝ)) := by
  let _ := realPuiseuxRVLinearOrder
  rw [realPuiseuxRV_lt_iff_coords, Prod.Lex.lt_iff]
  simp only [ofLex_toLex, OrderDual.toDual_lt_toDual, EmbeddingLike.apply_eq_iff_eq,
    hs.not_gt, and_false, false_or, ht, and_true]

/-- **Example 4.2** (negative branch): restricted to `ℚ ⊕ ℝ^-`, the order on `RV` is the standard
lexicographic order on `ℚ × ℝ^-`.

Formalizes Example 4.2. -/
theorem realPuiseuxRV_neg_lt_iff_lex (s t : RealPuiseuxRV)
    (hs : ((realPuiseuxRVEquiv s).2 : ℝ) < 0) (ht : ((realPuiseuxRVEquiv t).2 : ℝ) < 0) :
    letI := realPuiseuxRVLinearOrder
    s < t ↔
      toLex ((realPuiseuxRVEquiv s).1.toAdd, ((realPuiseuxRVEquiv s).2 : ℝ)) <
        toLex ((realPuiseuxRVEquiv t).1.toAdd, ((realPuiseuxRVEquiv t).2 : ℝ)) := by
  let _ := realPuiseuxRVLinearOrder
  rw [realPuiseuxRV_lt_iff_coords, Prod.Lex.lt_iff]
  simp only [ofLex_toLex, hs, and_true, ht.not_gt, and_false, false_or]

/-- **Example 4.2** (global sign-reversal obstruction): the order on `RV` cannot match a single
lexicographic order on `ℚ × ℝˣ` across both sign branches at once, since `(0, -1) < (1, -1)` on
the negative branch while `(1, 1) < (0, 1)` on the positive branch. -/
theorem realPuiseuxRV_not_global_lex :
    letI := realPuiseuxRVLinearOrder
    realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (0 : ℚ), (-1 : ℝˣ)) <
      realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (1 : ℚ), (-1 : ℝˣ)) ∧
    realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (1 : ℚ), (1 : ℝˣ)) <
      realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (0 : ℚ), (1 : ℝˣ)) := by
  let _ := realPuiseuxRVLinearOrder
  constructor
  · rw [realPuiseuxRV_lt_iff_coords]
    simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
    left
    exact ⟨zero_lt_one, by norm_num⟩
  · rw [realPuiseuxRV_lt_iff_coords]
    simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
    right; left
    exact ⟨zero_lt_one, by norm_num⟩

/-- The subgroup `e^ℚ ⊆ ℝˣ`. -/
def expRatSubgroup : Subgroup ℝˣ where
  carrier := {u : ℝˣ | ∃ q : ℚ, (u : ℝ) = Real.exp (q : ℝ)}
  mul_mem' := by
    rintro u v ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p + q, ?_⟩
    change (u : ℝ) * (v : ℝ) = Real.exp ((p + q : ℚ) : ℝ)
    rw [hp, hq, Rat.cast_add, Real.exp_add]
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by
    rintro u ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    rw [Units.val_inv_eq_inv_val, hq, Rat.cast_neg, Real.exp_neg]

/-- **Example 4.2**: The multiplicative group isomorphism `Multiplicative ℚ ≃* expRatSubgroup`
sending `q` to `Real.exp (q.toAdd : ℝ)`. -/
def ratEquivExpRatSubgroup : Multiplicative ℚ ≃* expRatSubgroup :=
  let f : Multiplicative ℚ →* expRatSubgroup :=
    { toFun := fun q =>
        ⟨Units.mk0 (Real.exp (q.toAdd : ℝ)) (Real.exp_pos _).ne', ⟨q.toAdd, rfl⟩⟩
      map_one' := by
        apply Subtype.ext; apply Units.ext
        change Real.exp ((0 : ℚ) : ℝ) = 1
        simp
      map_mul' := fun p q => by
        apply Subtype.ext; apply Units.ext
        change Real.exp (((p.toAdd + q.toAdd : ℚ) : ℝ)) =
          Real.exp (p.toAdd : ℝ) * Real.exp (q.toAdd : ℝ)
        rw [Rat.cast_add, Real.exp_add] }
  MulEquiv.ofBijective f
    ⟨fun p q h => by
      have h1 : Real.exp (p.toAdd : ℝ) = Real.exp (q.toAdd : ℝ) :=
        congrArg (fun u : expRatSubgroup => ((u : ℝˣ) : ℝ)) h
      have h2 : (p.toAdd : ℝ) = (q.toAdd : ℝ) := Real.exp_injective h1
      have h3 : p.toAdd = q.toAdd := Rat.cast_injective h2
      exact congrArg Multiplicative.ofAdd h3,
    by
      rintro ⟨u, q, hq⟩
      refine ⟨Multiplicative.ofAdd q, ?_⟩
      apply Subtype.ext; apply Units.ext
      exact hq.symm⟩

/-- **Example 4.2**: The subgroup `±e^ℚ := e^ℚ ∪ -e^ℚ` of `ℝˣ`. It consists of all units `u : ℝˣ`
whose underlying real number equals `Real.exp (q : ℝ)` or `-Real.exp (q : ℝ)` for some `q : ℚ`. -/
def signedExpRatSubgroup : Subgroup ℝˣ where
  carrier := {u : ℝˣ | ∃ q : ℚ, (u : ℝ) = Real.exp (q : ℝ) ∨ (u : ℝ) = -Real.exp (q : ℝ)}
  mul_mem' := by
    rintro u v ⟨p, hp | hp⟩ ⟨q, hq | hq⟩
    · exact ⟨p + q, Or.inl (by change (u : ℝ) * v = _; rw [hp, hq, Rat.cast_add, Real.exp_add])⟩
    · exact ⟨p + q, Or.inr (by change (u : ℝ) * v = _; rw [hp, hq, Rat.cast_add, Real.exp_add, mul_neg])⟩
    · exact ⟨p + q, Or.inr (by change (u : ℝ) * v = _; rw [hp, hq, Rat.cast_add, Real.exp_add, neg_mul])⟩
    · exact ⟨p + q, Or.inl (by change (u : ℝ) * v = _; rw [hp, hq, Rat.cast_add, Real.exp_add, neg_mul_neg])⟩
  one_mem' := ⟨0, Or.inl (by simp)⟩
  inv_mem' := by
    rintro u ⟨q, hq | hq⟩
    · exact ⟨-q, Or.inl (by rw [Units.val_inv_eq_inv_val, hq, Rat.cast_neg, Real.exp_neg])⟩
    · exact ⟨-q, Or.inr (by rw [Units.val_inv_eq_inv_val, hq, Rat.cast_neg, Real.exp_neg, inv_neg])⟩

theorem mem_signedExpRatSubgroup_iff (u : ℝˣ) :
    u ∈ signedExpRatSubgroup ↔
      (u : ℝ) ∈ Set.range (fun q : ℚ => Real.exp (q : ℝ)) ∪
        Set.range (fun q : ℚ => -Real.exp (q : ℝ)) := by
  change (∃ q : ℚ, (u : ℝ) = Real.exp (q : ℝ) ∨ (u : ℝ) = -Real.exp (q : ℝ)) ↔ _
  simp only [Set.mem_union, Set.mem_range, eq_comm]
  exact exists_or

namespace OrderedPuiseux

def rvToSignedExpRat : RealPuiseuxRV →* signedExpRatSubgroup where
  toFun t :=
    let p := realPuiseuxRVEquiv t
    let val : ℝ := hahnSignedCoordinateHom p
    have hval_ne : val ≠ 0 := by
      dsimp only [val]
      change (if (p.2 : ℝ) < 0 then (-1 : ℝ) else 1) * Real.exp (-(p.1.toAdd : ℝ)) ≠ 0
      split_ifs <;> positivity
    ⟨Units.mk0 val hval_ne, by
      refine ⟨-p.1.toAdd, ?_⟩
      change (if (p.2 : ℝ) < 0 then (-1 : ℝ) else 1) * Real.exp (-(p.1.toAdd : ℝ)) =
        Real.exp ((-p.1.toAdd : ℚ) : ℝ) ∨
        (if (p.2 : ℝ) < 0 then (-1 : ℝ) else 1) * Real.exp (-(p.1.toAdd : ℝ)) =
          -Real.exp ((-p.1.toAdd : ℚ) : ℝ)
      rw [Rat.cast_neg]
      split_ifs
      · right; ring
      · left; ring⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change hahnSignedCoordinateHom (realPuiseuxRVEquiv 1) = 1
    rw [map_one, map_one]
  map_mul' s t := by
    apply Subtype.ext; apply Units.ext
    change hahnSignedCoordinateHom (realPuiseuxRVEquiv (s * t)) =
      hahnSignedCoordinateHom (realPuiseuxRVEquiv s) * hahnSignedCoordinateHom (realPuiseuxRVEquiv t)
    rw [map_mul, map_mul]

theorem rvToSignedExpRat_eq_one_iff (t : RealPuiseuxRV) :
    rvToSignedExpRat t = 1 ↔ t ∈ realPuiseuxPositiveResidueSubgroup := by
  let _ := realPuiseuxRV0LinearOrder
  rw [mem_realPuiseuxPositiveResidueSubgroup_iff]
  have h1 : rvToSignedExpRat t = 1 ↔ hahnSignedCoordinateHom (realPuiseuxRVEquiv t) = 1 := by
    constructor
    · intro h
      exact congrArg (fun u : signedExpRatSubgroup => ((u : ℝˣ) : ℝ)) h
    · intro h
      apply Subtype.ext; apply Units.ext
      exact h
  rw [h1]
  rcases hq : realPuiseuxRVEquiv t with ⟨q, c⟩
  have ht : t = rvUnit realPuiseuxValuationRing
      (Units.mk0 (puiseuxMonomial q.toAdd (c : ℝ)) (puiseuxMonomial_ne_zero c.ne_zero)) := by
    rw [← realPuiseuxRVEquiv_symm_apply, eq_comm, MulEquiv.symm_apply_eq]
    exact hq.symm
  rw [show (q, c) = (Multiplicative.ofAdd q.toAdd, c) from rfl, hahnSignedCoordinateHom_eq_one_iff]
  rw [ht, ← rv_coe_unit, zero_lt_rv_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex,
    unsignedValue_rv, Units.val_mk0]
  have hpos_iff : (0 : RealPuiseux) < puiseuxMonomial q.toAdd (c : ℝ) ↔ 0 < (c : ℝ) := by
    rw [realPuiseux_pos_iff, puiseuxMonomial_coe, HahnSeries.leadingCoeff_of_single]
  have hval_iff : realPuiseuxValuationRing.valuation (puiseuxMonomial q.toAdd (c : ℝ)) = 1 ↔
      q.toAdd = 0 := by
    rw [valuation_eq_one_iff_mem_and_inv,
      mem_realPuiseuxValuationRing_iff, mem_realPuiseuxValuationRing_iff,
      puiseuxMonomial_coe, HahnSeries.orderTop_single c.ne_zero]
    have hinv_eq : (puiseuxMonomial q.toAdd (c : ℝ))⁻¹ =
        puiseuxMonomial (-q.toAdd) (c : ℝ)⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      change (puiseuxMonomial q.toAdd (c : ℝ) : HahnSeries ℚ ℝ) *
        (puiseuxMonomial (-q.toAdd) (c : ℝ)⁻¹ : HahnSeries ℚ ℝ) = 1
      rw [puiseuxMonomial_coe, puiseuxMonomial_coe, HahnSeries.single_mul_single, add_neg_cancel,
        mul_inv_cancel₀ c.ne_zero, HahnSeries.single_zero_one]
    rw [hinv_eq, puiseuxMonomial_coe, HahnSeries.orderTop_single (inv_ne_zero c.ne_zero)]
    simp only [puiseuxMonomial_ne_zero c.ne_zero, ne_eq, not_false_eq_true, true_and]
    rw [← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; simp [h]
  rw [hpos_iff, hval_iff, and_comm]

theorem rvToSignedExpRat_surjective : Function.Surjective rvToSignedExpRat := by
  rintro ⟨u, q, hq | hq⟩
  · refine ⟨realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (-q), (1 : ℝˣ)), ?_⟩
    apply Subtype.ext; apply Units.ext
    change hahnSignedCoordinateHom (realPuiseuxRVEquiv
      (realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (-q), (1 : ℝˣ)))) = (u : ℝ)
    rw [MulEquiv.apply_symm_apply]
    change (if ((1 : ℝˣ) : ℝ) < 0 then (-1 : ℝ) else 1) * Real.exp (-((-q : ℚ) : ℝ)) = (u : ℝ)
    rw [hq]
    simp
  · refine ⟨realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (-q), (-1 : ℝˣ)), ?_⟩
    apply Subtype.ext; apply Units.ext
    change hahnSignedCoordinateHom (realPuiseuxRVEquiv
      (realPuiseuxRVEquiv.symm (Multiplicative.ofAdd (-q), (-1 : ℝˣ)))) = (u : ℝ)
    rw [MulEquiv.apply_symm_apply]
    change (if ((-1 : ℝˣ) : ℝ) < 0 then (-1 : ℝ) else 1) * Real.exp (-((-q : ℚ) : ℝ)) = (u : ℝ)
    rw [hq]
    simp

end OrderedPuiseux

/-- **Example 4.2**: The canonical group isomorphism `Γ = RV / K^+ ≃* ±e^ℚ ⊆ ℝˣ` sending
`v(x) = vrv(rv(x))` with leading term `(q, a_q)` to `sgn(a_q) e^{-q}`.

Formalizes Example 4.2. -/
def realPuiseuxGammaEquivSignedExp : RealPuiseuxGamma ≃* signedExpRatSubgroup :=
  MulEquiv.ofBijective
    (QuotientGroup.lift realPuiseuxPositiveResidueSubgroup OrderedPuiseux.rvToSignedExpRat
      (fun t ht => (OrderedPuiseux.rvToSignedExpRat_eq_one_iff t).mpr ht))
    ⟨by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro g hg
      obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective _ g
      exact (QuotientGroup.eq_one_iff t).mpr ((OrderedPuiseux.rvToSignedExpRat_eq_one_iff t).mp hg),
    by
      intro u
      obtain ⟨t, rfl⟩ := OrderedPuiseux.rvToSignedExpRat_surjective u
      exact ⟨realPuiseuxVrv t, rfl⟩⟩

/-- **Example 4.2**: Explicit formula `x ↦ sgn(a_q) e^{-q}` for the signed valuation under
`realPuiseuxGammaEquivSignedExp`. -/
theorem realPuiseuxGammaEquivSignedExp_signedVal (x : RealPuiseuxˣ) :
    ((realPuiseuxGammaEquivSignedExp (realPuiseuxSignedVal x) : ℝˣ) : ℝ) =
      ((SignType.sign (x.val : HahnSeries ℚ ℝ).leadingCoeff : ℤ) : ℝ) *
        Real.exp (-((x.val : HahnSeries ℚ ℝ).order : ℝ)) := by
  have hlc_ne : (x.val : HahnSeries ℚ ℝ).leadingCoeff ≠ 0 :=
    HahnSeries.leadingCoeff_ne_zero.mpr (fun h => x.ne_zero (Subtype.ext h))
  change (if (x.val : HahnSeries ℚ ℝ).leadingCoeff < 0 then (-1 : ℝ) else 1) *
    Real.exp (-((x.val : HahnSeries ℚ ℝ).order : ℝ)) = _
  rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
  · simp [hneg, sign_eq_neg_one_iff.mpr hneg]
  · simp [hpos.not_gt, sign_eq_one_iff.mpr hpos]

/-- Global lexicographic order characterization on `RV` using the signed valuation
`x ↦ sgn(a_q) e^{-q}` as the first coordinate and `a_q` as the second coordinate. -/
theorem realPuiseuxRV_lt_iff_signedExp_lex (s t : RealPuiseuxRV) :
    letI := realPuiseuxRVLinearOrder
    s < t ↔
      toLex (((realPuiseuxGammaEquivSignedExp (realPuiseuxVrv s) : ℝˣ) : ℝ),
          ((realPuiseuxRVEquiv s).2 : ℝ)) <
        toLex (((realPuiseuxGammaEquivSignedExp (realPuiseuxVrv t) : ℝˣ) : ℝ),
          ((realPuiseuxRVEquiv t).2 : ℝ)) := by
  let _ := realPuiseuxRVLinearOrder
  rw [realPuiseuxRV_lt_iff_coords, Prod.Lex.lt_iff]
  set p := realPuiseuxRVEquiv s
  set q := realPuiseuxRVEquiv t
  have hsp : ((realPuiseuxGammaEquivSignedExp (realPuiseuxVrv s) : ℝˣ) : ℝ) =
      (if (p.2 : ℝ) < 0 then (-1 : ℝ) else 1) * Real.exp (-(p.1.toAdd : ℝ)) := rfl
  have htq : ((realPuiseuxGammaEquivSignedExp (realPuiseuxVrv t) : ℝˣ) : ℝ) =
      (if (q.2 : ℝ) < 0 then (-1 : ℝ) else 1) * Real.exp (-(q.1.toAdd : ℝ)) := rfl
  rw [hsp, htq]
  simp only [ofLex_toLex]
  rcases lt_or_gt_of_ne p.2.ne_zero with hp | hp <;> rcases lt_or_gt_of_ne q.2.ne_zero with hq | hq
  · simp only [hp, hq, ↓reduceIte, neg_one_mul, neg_lt_neg_iff, Real.exp_lt_exp,
      Rat.cast_lt, neg_inj, Real.exp_eq_exp, Rat.cast_inj, hq.not_gt, and_false, false_or, and_true]
  · simp only [hp, hq, hq.not_gt, ↓reduceIte, neg_one_mul, one_mul, and_true]
    have hlt_exp : -Real.exp (-(p.1.toAdd : ℝ)) < Real.exp (-(q.1.toAdd : ℝ)) :=
      (neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _)
    simp only [hlt_exp, true_or, iff_true]
    rcases lt_trichotomy p.1.toAdd q.1.toAdd with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, hp.trans hq⟩)
    · exact Or.inr (Or.inl h)
  · simp only [hp.not_gt, hq, ↓reduceIte, neg_one_mul, one_mul]
    have hgt_exp : -Real.exp (-(q.1.toAdd : ℝ)) < Real.exp (-(p.1.toAdd : ℝ)) :=
      (neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _)
    simp only [hgt_exp.not_gt, hgt_exp.ne', false_and, or_self, iff_false]
    rintro (⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩)
    · exact h1
    · exact hq.not_gt h2
    · exact (hq.trans hp).not_gt h3
  · simp only [hp.not_gt, hq.not_gt, ↓reduceIte, one_mul, Real.exp_lt_exp, neg_lt_neg_iff,
      Rat.cast_lt, Real.exp_eq_exp, neg_inj, Rat.cast_inj, hq, and_false, false_or, and_true]

/-- The isomorphism `Γ ≃* ±e^ℚ ⊆ ℝˣ` also preserves the total order (for the induced order on
`Γ` and the subspace order on `±e^ℚ ⊆ ℝ`). -/
theorem realPuiseuxGammaEquivSignedExp_lt_iff (a b : RealPuiseuxGamma) :
    letI := realPuiseuxGammaLinearOrder
    a < b ↔
      ((realPuiseuxGammaEquivSignedExp a : ℝˣ) : ℝ) <
        ((realPuiseuxGammaEquivSignedExp b : ℝˣ) : ℝ) := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective realPuiseuxPositiveResidueSubgroup a
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective realPuiseuxPositiveResidueSubgroup b
  have hlt_gamma : realPuiseuxGammaLinearOrder.lt (realPuiseuxVrv s) (realPuiseuxVrv t) ↔
      realPuiseuxRVLinearOrder.le s t ∧ realPuiseuxVrv s ≠ realPuiseuxVrv t := by
    change (signedValueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).lt
        (signedValue realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex (s : RealPuiseuxRV0))
        (signedValue realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex (t : RealPuiseuxRV0)) ↔ _
    rw [signedValue_lt_iff realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex]
    refine and_congr (realPuiseuxRV_le_iff_coe s t).symm ?_
    constructor
    · intro hne heq
      apply hne
      have := congrArg realPuiseuxGammaEquivSignedValueGroup heq
      exact congrArg WithZero.coe this
    · intro hne heq
      apply hne
      apply realPuiseuxGammaEquivSignedValueGroup.injective
      exact WithZero.coe_injective heq
  let _ := realPuiseuxRVLinearOrder
  change realPuiseuxGammaLinearOrder.lt (realPuiseuxVrv s) (realPuiseuxVrv t) ↔ _
  rw [hlt_gamma]
  change (s ≤ t ∧ realPuiseuxVrv s ≠ realPuiseuxVrv t) ↔ _
  rw [le_iff_lt_or_eq, realPuiseuxRV_lt_iff_signedExp_lex, Prod.Lex.lt_iff]
  simp only [ofLex_toLex]
  have hne_iff : realPuiseuxVrv s ≠ realPuiseuxVrv t ↔
      ((realPuiseuxGammaEquivSignedExp (realPuiseuxVrv s) : ℝˣ) : ℝ) ≠
        ((realPuiseuxGammaEquivSignedExp (realPuiseuxVrv t) : ℝˣ) : ℝ) := by
    rw [ne_eq, ne_eq, not_iff_not]
    constructor
    · intro h; rw [h]
    · intro h
      apply realPuiseuxGammaEquivSignedExp.injective
      apply Subtype.ext; apply Units.ext
      exact h
  rw [hne_iff]
  constructor
  · rintro ⟨(hlt | ⟨heq, _⟩) | rfl, hne⟩
    · exact hlt
    · exact (hne heq).elim
    · exact (hne rfl).elim
  · intro hlt
    exact ⟨Or.inl (Or.inl hlt), hlt.ne⟩

/-- Order isomorphism `Γ ≃o ±e^ℚ ⊆ ℝˣ` (ordering `signedExpRatSubgroup` by the real order). -/
def realPuiseuxGammaOrderIsoSignedExp :
    letI := realPuiseuxGammaLinearOrder
    letI : LinearOrder signedExpRatSubgroup :=
      LinearOrder.lift' (fun u : signedExpRatSubgroup => ((u : ℝˣ) : ℝ))
        (fun _ _ h => Subtype.ext (Units.ext h))
    RealPuiseuxGamma ≃o signedExpRatSubgroup :=
  letI := realPuiseuxGammaLinearOrder
  letI : LinearOrder signedExpRatSubgroup :=
    LinearOrder.lift' (fun u : signedExpRatSubgroup => ((u : ℝˣ) : ℝ))
      (fun _ _ h => Subtype.ext (Units.ext h))
  { toEquiv := realPuiseuxGammaEquivSignedExp.toEquiv
    map_rel_iff' := by
      intro a b
      rw [← not_lt, ← not_lt]
      exact not_congr (realPuiseuxGammaEquivSignedExp_lt_iff b a).symm }

/-! ### Part 5: `(ℝ⟨⟨t⟩⟩, O)` satisfies `GeneralizedEuler.Section2.TCVFAxioms` -/

/-- Parameter-free quantifier-free formula in `orderedFieldLanguage` defining the graph of the
rational power function `x ↦ x^q` (extended by `0` on `x ≤ 0`). -/
def rationalPowerGraph (q : ℚ) : orderedFieldLanguage.Formula (Fin 2) :=
  let x : orderedFieldLanguage.Term (Fin 2) := .var 0
  let y : orderedFieldLanguage.Term (Fin 2) := .var 1
  (OrderedPuiseux.ltForm OrderedPuiseux.zeroTerm x ⊓
    OrderedPuiseux.ltForm OrderedPuiseux.zeroTerm y ⊓
    (OrderedPuiseux.powTerm y q.den).equal (OrderedPuiseux.zpowTerm x q.num)) ⊔
  (OrderedPuiseux.leForm x OrderedPuiseux.zeroTerm ⊓ y.equal OrderedPuiseux.zeroTerm)

namespace OrderedPuiseux

theorem realize_rationalPowerGraph {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] [orderedFieldLanguage.Structure K]
    (hF : InterpretsOrderedFieldTerms (A := K) terms) (q : ℚ) (v : Fin 2 → K) :
    (rationalPowerGraph q).Realize v ↔ totalFieldPower (rcfRatPow K q) (v 0) = v 1 := by
  simp only [rationalPowerGraph, Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
    realize_ltForm hF, realize_leForm hF, realize_zeroTerm hF, realize_powTerm hF,
    realize_zpowTerm hF, Term.realize_var]
  by_cases hx : 0 < v 0
  · simp only [hx, true_and, not_le.mpr hx, false_and, or_false]
    rw [totalFieldPower_positive (rcfRatPow K q) ⟨v 0, hx⟩]
    constructor
    · rintro ⟨hy, hpow⟩
      exact congrArg Subtype.val (rcfRatPow_eq_of_pow_den q ⟨v 0, hx⟩ ⟨v 1, hy⟩ hpow)
    · intro h
      rw [← h]
      exact ⟨(rcfRatPow K q ⟨v 0, hx⟩).property, rcfRatPow_pow_den q ⟨v 0, hx⟩⟩
  · have hle : v 0 ≤ 0 := not_lt.mp hx
    simp only [hx, false_and, hle, true_and, false_or]
    rw [totalFieldPower_of_not_pos (rcfRatPow K q) hx, eq_comm]

end OrderedPuiseux

/-- Named rational field powers on `ℝ⟨⟨t⟩⟩` defined by `rationalPowerGraph`. -/
def realPuiseuxNamedFieldPowers :
    letI := standardStructure RealPuiseux
    NamedFieldPowers RealPuiseux rationalPowerGraph :=
  letI := standardStructure RealPuiseux
  { pow := OrderedPuiseux.rcfRatPow RealPuiseux
    defines := OrderedPuiseux.realize_rationalPowerGraph (interprets_standardStructure RealPuiseux)
    zero := OrderedPuiseux.rcfRatPow_zero
    one := OrderedPuiseux.rcfRatPow_one
    add := OrderedPuiseux.rcfRatPow_add
    mul := OrderedPuiseux.rcfRatPow_mul }

/-- The rational power operation `P_q : RV₀ → RV₀` on `ℝ⟨⟨t⟩⟩`: sends `(r, c)` with `c > 0` to
`(q * r, c^q)` and sends all nonpositive elements to `0`. -/
def realPuiseuxRVPow (q : ℚ) (t : RealPuiseuxRV0) : RealPuiseuxRV0 :=
  WithZero.recZeroCoe 0
    (fun u : RealPuiseuxRV =>
      let p := realPuiseuxRVEquiv u
      if h : 0 < (p.2 : ℝ) then
        (realPuiseuxRVEquiv.symm
          (Multiplicative.ofAdd (q * p.1.toAdd),
            Units.mk0 ((p.2 : ℝ) ^ (q : ℝ)) (Real.rpow_pos_of_pos h _).ne') : RealPuiseuxRV0)
      else 0) t

/-- The rational RV powers satisfy `NamedRVPowers` (agree with field powers, vanish on nonpositive
elements, and preserve valuation units). -/
def realPuiseuxNamedRVPowers :
    NamedRVPowers realPuiseuxValuationRing (OrderedPuiseux.rcfRatPow RealPuiseux) where
  pow := realPuiseuxRVPow
  agrees := by
    intro q x
    let y := OrderedPuiseux.rcfRatPow RealPuiseux q x
    have hx_ne : (x : RealPuiseux) ≠ 0 := x.property.ne'
    have hy_ne : (y : RealPuiseux) ≠ 0 := y.property.ne'
    have hx_lc : 0 < ((x : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff :=
      (realPuiseux_pos_iff x).mp x.property
    have hy_lc : 0 < ((y : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff :=
      (realPuiseux_pos_iff y).mp y.property
    have hpow : (y : RealPuiseux) ^ q.den = (x : RealPuiseux) ^ q.num :=
      OrderedPuiseux.rcfRatPow_pow_den q x
    have hlt_eq : realPuiseuxLeadingTerm (Units.mk0 (y : RealPuiseux) hy_ne) ^ q.den =
        realPuiseuxLeadingTerm (Units.mk0 (x : RealPuiseux) hx_ne) ^ q.num := by
      rw [← map_pow, ← map_zpow]
      congr 1
      apply Units.ext
      simpa using hpow
    have hord_eq : ((y : RealPuiseux) : HahnSeries ℚ ℝ).order =
        q * ((x : RealPuiseux) : HahnSeries ℚ ℝ).order := by
      have h1 := congrArg (fun p : Multiplicative ℚ × ℝˣ => p.1.toAdd) hlt_eq
      change (q.den : ℕ) • ((y : RealPuiseux) : HahnSeries ℚ ℝ).order =
        q.num • ((x : RealPuiseux) : HahnSeries ℚ ℝ).order at h1
      simp only [nsmul_eq_mul, zsmul_eq_mul] at h1
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
      rw [← hq, div_mul_eq_mul_div, eq_div_iff hd, mul_comm _ (q.den : ℚ), h1]
    have hlc_eq : ((y : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff =
        ((x : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff ^ (q : ℝ) := by
      have h1u : (realPuiseuxLeadingTerm (Units.mk0 (y : RealPuiseux) hy_ne)).2 ^ q.den =
          (realPuiseuxLeadingTerm (Units.mk0 (x : RealPuiseux) hx_ne)).2 ^ q.num := by
        have h := congrArg (MonoidHom.snd (Multiplicative ℚ) ℝˣ) hlt_eq
        simpa only [map_pow, map_zpow, MonoidHom.coe_snd] using h
      have h1 : ((y : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff ^ q.den =
          ((x : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff ^ q.num := by
        have h := congrArg Units.val h1u
        simpa only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, realPuiseuxLeadingTerm,
          MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0] using h
      let _ := real_isRealClosed
      have h2 := OrderedPuiseux.rcfRatPow_eq_of_pow_den q
        ⟨((x : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff, hx_lc⟩
        ⟨((y : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff, hy_lc⟩ h1
      have h3 := OrderedPuiseux.rcfRatPow_real q
        ⟨((x : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff, hx_lc⟩
      have h4 := congrArg Subtype.val h2
      exact h4.symm.trans h3
    change realPuiseuxRVPow q (rv realPuiseuxValuationRing (Units.mk0 (x : RealPuiseux) hx_ne : RealPuiseux)) =
      rv realPuiseuxValuationRing (Units.mk0 (y : RealPuiseux) hy_ne : RealPuiseux)
    rw [rv_coe_unit, rv_coe_unit, realPuiseuxRVPow, WithZero.recZeroCoe_coe]
    have hx_lc' : 0 < ((realPuiseuxRVEquiv (rvUnit realPuiseuxValuationRing (Units.mk0 (x : RealPuiseux) hx_ne))).2 : ℝ) :=
      hx_lc
    rw [dite_eq_left hx_lc', WithZero.coe_inj]
    apply realPuiseuxRVEquiv.injective
    rw [MulEquiv.apply_symm_apply]
    apply Prod.ext
    · dsimp only
      rw [realPuiseuxRVEquiv_rvUnit, realPuiseuxRVEquiv_rvUnit]
      exact congrArg Multiplicative.ofAdd hord_eq.symm
    · apply Units.ext
      change ((realPuiseuxRVEquiv (rvUnit realPuiseuxValuationRing (Units.mk0 (x : RealPuiseux) hx_ne))).2 : ℝ) ^ (q : ℝ) =
        ((realPuiseuxRVEquiv (rvUnit realPuiseuxValuationRing (Units.mk0 (y : RealPuiseux) hy_ne))).2 : ℝ)
      rw [realPuiseuxRVEquiv_rvUnit, realPuiseuxRVEquiv_rvUnit]
      exact hlc_eq.symm
  offPositive := by
    intro q t ht
    cases t using WithZero.recZeroCoe with
    | zero => rfl
    | coe u =>
      rw [realPuiseuxRVPow, WithZero.recZeroCoe_coe, dite_eq_right]
      intro hpos
      apply ht
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ u
      have hx_pos : (0 : RealPuiseux) < (x : RealPuiseux) :=
        (realPuiseux_pos_iff (x : RealPuiseux)).mpr hpos
      exact ⟨⟨x, hx_pos⟩, rv_coe_unit realPuiseuxValuationRing x⟩
  units := by
    intro q x hx
    let y := OrderedPuiseux.rcfRatPow RealPuiseux q x
    have hx_ne : (x : RealPuiseux) ≠ 0 := x.property.ne'
    have hy_ne : (y : RealPuiseux) ≠ 0 := y.property.ne'
    have hpow : (y : RealPuiseux) ^ q.den = (x : RealPuiseux) ^ q.num :=
      OrderedPuiseux.rcfRatPow_pow_den q x
    have hval_pow : realPuiseuxValuationRing.valuation (y : RealPuiseux) ^ q.den = 1 := by
      rw [← map_pow, hpow, map_zpow₀, hx, one_zpow]
    have hy_val_ne : realPuiseuxValuationRing.valuation (y : RealPuiseux) ≠ 0 :=
      (map_ne_zero realPuiseuxValuationRing.valuation).mpr hy_ne
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : realPuiseuxValuationRing.valuation (y : RealPuiseux) ^ q.den < 1 := by
        simpa only [one_pow] using pow_lt_pow_left₀ hlt zero_le q.den_nz
      exact h1.ne hval_pow
    · have h1 : 1 < realPuiseuxValuationRing.valuation (y : RealPuiseux) ^ q.den := by
        simpa only [one_pow] using pow_lt_pow_left₀ hgt zero_le_one q.den_nz
      exact h1.ne' hval_pow

/-- The canonical `L_RCF^RV`-structure (`SortedStructure orderedFieldLanguage ℚ`) on
`(ℝ⟨⟨t⟩⟩, RV₀(ℝ⟨⟨t⟩⟩))` with the standard ordered-field structure on `VF` and `Residue O`
and the rational RV powers `realPuiseuxRVPow`.

Formalizes Example 4.2. -/
def realPuiseuxTCVFStructure :
    SortedStructure orderedFieldLanguage ℚ (CanonicalSort realPuiseuxValuationRing) :=
  letI := standardStructure RealPuiseux
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := standardStructure (Residue realPuiseuxValuationRing)
  canonicalStructure realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow

/-- **Example 4.2**: `(ℝ⟨⟨t⟩⟩, O)` satisfies `GeneralizedEuler.Section2.CanonicalTCVFModel`
for `T = rcfTheory` given an elementary embedding `hElem : ℝ ↪ₑ RealPuiseux` (hence given
`hQE : EliminatesQuantifiers rcfTheory`). -/
theorem realPuiseux_canonicalTCVFModel_of_elemEmb
    (hElem : letI := standardStructure ℝ; letI := standardStructure RealPuiseux;
      ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux)
    (hElem_eq : ∀ r : ℝ,
      (letI := standardStructure ℝ; letI := standardStructure RealPuiseux; hElem r) =
        realToRealPuiseux r) :
    letI := standardStructure RealPuiseux
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI := standardStructure (Residue realPuiseuxValuationRing)
    letI := Preorder.topology RealPuiseux
    letI := Preorder.topology (Residue realPuiseuxValuationRing)
    CanonicalTCVFModel realPuiseuxValuationRing rcfTheory
      (OrderedPuiseux.rcfRatPow RealPuiseux) realPuiseuxRVPow := by
  let _ := standardStructure RealPuiseux
  let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ := standardStructure (Residue realPuiseuxValuationRing)
  let _ := Preorder.topology RealPuiseux
  let _ := Preorder.topology (Residue realPuiseuxValuationRing)
  exact
    { fieldModel := realPuiseux_models_rcfTheory
      residueModel := realPuiseuxResidue_models_rcfTheory
      nontrivial := realPuiseuxValuationRing_nontrivial
      tConvex := realPuiseux_isTConvex_of_elemEmb hElem hElem_eq
      matching := realPuiseux_matchesContinuousFunctions_of_elemEmb hElem hElem_eq
      power := fun q => ⟨realPuiseuxNamedRVPowers.agrees q, realPuiseuxNamedRVPowers.offPositive q⟩ }

/-- **Example 4.2**: `(ℝ⟨⟨t⟩⟩, O)` satisfies `GeneralizedEuler.Section2.CanonicalTCVFModel`
for `T = rcfTheory` under Tarski–Seidenberg quantifier elimination
`hQE : EliminatesQuantifiers rcfTheory`.

Formalizes Example 4.2. -/
theorem realPuiseux_canonicalTCVFModel (hQE : EliminatesQuantifiers rcfTheory) :
    letI := standardStructure RealPuiseux
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI := standardStructure (Residue realPuiseuxValuationRing)
    letI := Preorder.topology RealPuiseux
    letI := Preorder.topology (Residue realPuiseuxValuationRing)
    CanonicalTCVFModel realPuiseuxValuationRing rcfTheory
      (OrderedPuiseux.rcfRatPow RealPuiseux) realPuiseuxRVPow :=
  realPuiseux_canonicalTCVFModel_of_elemEmb
    (realToRealPuiseuxElemEmb hQE) (realToRealPuiseuxElemEmb_apply hQE)

/-- **Example 4.2**: `(ℝ⟨⟨t⟩⟩, O)` with its canonical `L_RCF^RV`-structure
`realPuiseuxTCVFStructure` satisfies all axioms (Ax. 1)–(Ax. 10) of
`GeneralizedEuler.Section2.TCVFAxioms` for `T = rcfTheory`, given an elementary embedding
`hElem : ℝ ↪ₑ RealPuiseux` extending `realToRealPuiseux`.

Formalizes Example 4.2.

Note on Lean form: all axioms except (Ax. 7) and (Ax. 8) are proved unconditionally from the
real-closed valued field structure of `RealPuiseux`; (Ax. 7) and (Ax. 8) are proved from `hElem`
(which follows from `hQE : EliminatesQuantifiers rcfTheory`) via compactness and uniform continuity
on `[-N, N]^n ⊆ ℝ^n`. -/
theorem realPuiseux_tcvfAxioms_of_elemEmb
    (hElem : letI := standardStructure ℝ; letI := standardStructure RealPuiseux;
      ℝ ↪ₑ[orderedFieldLanguage] RealPuiseux)
    (hElem_eq : ∀ r : ℝ,
      (letI := standardStructure ℝ; letI := standardStructure RealPuiseux; hElem r) =
        realToRealPuiseux r) :
    letI : Field (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : IsStrictOrderedRing (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : orderedFieldLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
      standardStructure RealPuiseux
    letI : CommGroupWithZero (CanonicalSort realPuiseuxValuationRing .rv) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) := realPuiseuxRV0LinearOrder
    TCVFAxioms rcfTheory terms rationalPowerGraph realPuiseuxTCVFStructure
      realPuiseuxValuationRing := by
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ : IsOrderedRing (Residue realPuiseuxValuationRing) :=
    residue_isOrderedRing realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let _ : LinearOrder RealPuiseuxRV0 := realPuiseuxRV0LinearOrder
  let _ : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
  let _ : TopologicalSpace (Residue realPuiseuxValuationRing) :=
    Preorder.topology (Residue realPuiseuxValuationRing)
  have hO := realPuiseuxValuationRing_isOrderConvex
  have hrv (x : RealPuiseux) : realPuiseuxTCVFStructure.rvMap x = rv realPuiseuxValuationRing x :=
    canonicalStructure_rvMap realPuiseuxValuationRing hO realPuiseuxRVPow x
  have pos_iff (t : RealPuiseuxRV0) : IsPositiveRV realPuiseuxValuationRing t ↔ 0 < t :=
    isPositiveRV_iff_pos realPuiseuxValuationRing hO
  have value_mono (x y : RealPuiseux) (hx : 0 < rv realPuiseuxValuationRing x)
      (hxy : rv realPuiseuxValuationRing x ≤ rv realPuiseuxValuationRing y) :
      realPuiseuxValuationRing.valuation x ≤ realPuiseuxValuationRing.valuation y := by
    have hx' : 0 < x := (zero_lt_rv_iff realPuiseuxValuationRing hO).mp hx
    rcases (rv_le_rv_iff realPuiseuxValuationRing hO).mp hxy with h | h
    · exact valuation_le_of_nonneg_le realPuiseuxValuationRing hO hx'.le h
    · have h' := congrArg (unsignedValue realPuiseuxValuationRing) h
      rw [unsignedValue_rv, unsignedValue_rv] at h'
      exact h'.le
  let ι : Residue realPuiseuxValuationRing ↪ RealPuiseuxRV0 :=
    ⟨residueRV realPuiseuxValuationRing, residueRV_injective realPuiseuxValuationRing⟩
  have unitIff (t : RealPuiseuxRV0) :
      unsignedValue realPuiseuxValuationRing t = 1 ↔ t ∈ Set.range ι ∧ t ≠ 0 := by
    change unsignedValue realPuiseuxValuationRing t = 1 ↔
      t ∈ Set.range (residueRV realPuiseuxValuationRing) ∧ t ≠ 0
    rw [range_residueRV]
    constructor
    · intro ht
      refine ⟨Or.inr ht, fun h0 => ?_⟩
      rw [h0, map_zero] at ht
      exact zero_ne_one ht
    · rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h
  have leIff (r s : Residue realPuiseuxValuationRing) :
      Structure.RelMap terms.le ![r, s] ↔ ι r ≤ ι s :=
    (residueRV_strictMono realPuiseuxValuationRing hO).le_iff_le.symm
  have resOn : ∀ {n} (f : orderedFieldLanguage.Functions n)
      (a : SortedArgs (CanonicalSort realPuiseuxValuationRing) (List.replicate n .rv))
      (r : Fin n → Residue realPuiseuxValuationRing),
      homogeneousArgs a = ι ∘ r →
        realPuiseuxTCVFStructure.funMap (.residue f) a = ι (Structure.funMap f r) := by
    intro n f a r har
    change extendResidueOperation realPuiseuxValuationRing (Structure.funMap f)
      (homogeneousArgs a) = residueRV realPuiseuxValuationRing (Structure.funMap f r)
    rw [har]
    exact extendResidueOperation_on_residue realPuiseuxValuationRing _ r
  have resOff : ∀ {n} (f : orderedFieldLanguage.Functions n)
      (a : SortedArgs (CanonicalSort realPuiseuxValuationRing) (List.replicate n .rv)),
      (∃ i, homogeneousArgs a i ∉ Set.range ι) →
        realPuiseuxTCVFStructure.funMap (.residue f) a = 0 := by
    intro n f a hex
    change extendResidueOperation realPuiseuxValuationRing (Structure.funMap f)
      (homogeneousArgs a) = 0
    exact extendResidueOperation_off_residue realPuiseuxValuationRing _ hex
  have powRes (e : ℚ) (r s : Residue realPuiseuxValuationRing) (hr : 0 < ι r)
      (hrs : (rationalPowerGraph e).Realize ![r, s]) :
      realPuiseuxRVPow e (ι r) = ι s := by
    have hr_pos : 0 < r := by
      have : residueRV realPuiseuxValuationRing 0 < residueRV realPuiseuxValuationRing r := by
        rw [residueRV_zero]; exact hr
      exact (residueRV_strictMono realPuiseuxValuationRing hO).lt_iff_lt.mp this
    have hrR_pos : 0 < realPuiseuxResidueEquiv r := by
      rw [← map_zero realPuiseuxResidueEquiv]
      exact realPuiseuxResidueOrderIso.lt_iff_lt.mpr hr_pos
    have hrsR : letI := standardStructure ℝ
        (rationalPowerGraph e).Realize ![realPuiseuxResidueEquiv r, realPuiseuxResidueEquiv s] := by
      let _ := standardStructure ℝ
      have hmap := realPuiseuxResidueLEquiv.toElementaryEmbedding.map_formula (rationalPowerGraph e) ![r, s]
      have hcomp : (realPuiseuxResidueLEquiv : Residue realPuiseuxValuationRing → ℝ) ∘ ![r, s] =
          ![realPuiseuxResidueEquiv r, realPuiseuxResidueEquiv s] := by
        funext i; fin_cases i <;> rfl
      change (rationalPowerGraph e).Realize ((realPuiseuxResidueLEquiv : Residue realPuiseuxValuationRing → ℝ) ∘ ![r, s]) ↔ _ at hmap
      rw [hcomp] at hmap
      exact hmap.mpr hrs
    have hsR : realPuiseuxResidueEquiv s = (realPuiseuxResidueEquiv r) ^ (e : ℝ) := by
      let _ := standardStructure ℝ
      let _ := real_isRealClosed
      have hdef := (OrderedPuiseux.realize_rationalPowerGraph (interprets_standardStructure ℝ) e
        ![realPuiseuxResidueEquiv r, realPuiseuxResidueEquiv s]).mp hrsR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdef
      rw [totalFieldPower_positive (OrderedPuiseux.rcfRatPow ℝ e) ⟨realPuiseuxResidueEquiv r, hrR_pos⟩,
        OrderedPuiseux.rcfRatPow_real] at hdef
      exact hdef.symm
    have hLiftR : realPuiseuxResidueEquiv.symm (realPuiseuxResidueEquiv r) = r :=
      realPuiseuxResidueEquiv.symm_apply_apply r
    have hιr : ι r = rv realPuiseuxValuationRing (realToRealPuiseux (realPuiseuxResidueEquiv r)) := by
      have hres := realPuiseuxResidueEquiv_symm_eq_residue (realPuiseuxResidueEquiv r)
      rw [hLiftR] at hres
      have h1 := residueRV_residue_of_ne_zero realPuiseuxValuationRing
        ⟨realToRealPuiseux (realPuiseuxResidueEquiv r),
          realToRealPuiseux_mem_valuationRing (realPuiseuxResidueEquiv r)⟩
        (hres ▸ hr_pos.ne')
      change residueRV realPuiseuxValuationRing r = _
      simpa only [← hres] using h1
    have hιs : ι s = rv realPuiseuxValuationRing (realToRealPuiseux (realPuiseuxResidueEquiv s)) := by
      have hs_pos : 0 < realPuiseuxResidueEquiv s := by
        rw [hsR]; exact Real.rpow_pos_of_pos hrR_pos _
      have hs0 : s ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hs_pos
        exact lt_irrefl _ hs_pos
      have hres := realPuiseuxResidueEquiv_symm_eq_residue (realPuiseuxResidueEquiv s)
      rw [realPuiseuxResidueEquiv.symm_apply_apply] at hres
      have h1 := residueRV_residue_of_ne_zero realPuiseuxValuationRing
        ⟨realToRealPuiseux (realPuiseuxResidueEquiv s),
          realToRealPuiseux_mem_valuationRing (realPuiseuxResidueEquiv s)⟩
        (hres ▸ hs0)
      change residueRV realPuiseuxValuationRing s = _
      simpa only [← hres] using h1
    rw [hιr, hιs, hsR]
    let x : PositiveField RealPuiseux :=
      ⟨realToRealPuiseux (realPuiseuxResidueEquiv r),
        by rw [← map_zero realToRealPuiseux]; exact (realToRealPuiseux_lt_iff _ _).mpr hrR_pos⟩
    change realPuiseuxNamedRVPowers.pow e (rv realPuiseuxValuationRing x.val) = _
    rw [realPuiseuxNamedRVPowers.agrees e x]
    have hrcf_eq : (OrderedPuiseux.rcfRatPow RealPuiseux e x : RealPuiseux) =
        realToRealPuiseux ((realPuiseuxResidueEquiv r) ^ (e : ℝ)) := by
      let y : PositiveField RealPuiseux :=
        ⟨realToRealPuiseux ((realPuiseuxResidueEquiv r) ^ (e : ℝ)),
          by rw [← map_zero realToRealPuiseux]; exact (realToRealPuiseux_lt_iff _ _).mpr (Real.rpow_pos_of_pos hrR_pos _)⟩
      have heq := OrderedPuiseux.rcfRatPow_eq_of_pow_den e x y (by
        change (realToRealPuiseux ((realPuiseuxResidueEquiv r) ^ (e : ℝ))) ^ e.den =
          (realToRealPuiseux (realPuiseuxResidueEquiv r)) ^ e.num
        rw [← map_pow, ← map_zpow₀]
        congr 1
        let _ := real_isRealClosed
        have h1 := OrderedPuiseux.rcfRatPow_pow_den e ⟨realPuiseuxResidueEquiv r, hrR_pos⟩
        rwa [OrderedPuiseux.rcfRatPow_real] at h1)
      exact congrArg Subtype.val heq
    rw [hrcf_eq]
  exact
    { funMap_vf := fun _ _ => rfl
      relMap_vf := fun _ _ => Iff.rfl
      funMap_rvZero := fun _ => rfl
      funMap_rvOne := fun _ => rfl
      funMap_rvMul := fun _ _ => rfl
      funMap_rvInv := fun _ => rfl
      relMap_rvLE := fun _ _ => Iff.rfl
      orderedTerms := interprets_standardStructure RealPuiseux
      fieldModel := realPuiseux_models_rcfTheory
      rv_mul := fun x y => by simp only [hrv]; exact map_mul (rv realPuiseuxValuationRing) x y
      rv_eq_zero := fun x => by rw [hrv]; exact rv_eq_zero_iff realPuiseuxValuationRing
      rv_surjective := fun t => by
        obtain ⟨x, hx⟩ := rv_surjective realPuiseuxValuationRing t
        exact ⟨x, (hrv x).trans hx⟩
      rv_lt := fun s t => by
        simp only [hrv]
        exact rv_lt_iff_all_representatives realPuiseuxValuationRing hO
      unit_one := map_one (unsignedValue realPuiseuxValuationRing)
      unit_mul := fun s t hs ht => by
        change unsignedValue realPuiseuxValuationRing s = 1 at hs
        change unsignedValue realPuiseuxValuationRing t = 1 at ht
        change unsignedValue realPuiseuxValuationRing (s * t) = 1
        rw [map_mul, hs, ht, one_mul]
      unit_inv := fun t ht => by
        change unsignedValue realPuiseuxValuationRing t = 1 at ht
        exact (map_inv₀ (unsignedValue realPuiseuxValuationRing) t).trans (by rw [ht, inv_one])
      not_unit_zero := by
        change ¬unsignedValue realPuiseuxValuationRing 0 = 1
        rw [map_zero]
        exact zero_ne_one
      unit_nontrivial := by
        refine ⟨rv realPuiseuxValuationRing (-1), ?_, ?_⟩
        · change unsignedValue realPuiseuxValuationRing (rv realPuiseuxValuationRing (-1)) = 1
          rw [unsignedValue_rv, Valuation.map_neg, map_one]
        · have h1 : rv realPuiseuxValuationRing (-1) < 0 :=
            (rv_lt_zero_iff realPuiseuxValuationRing hO).mpr (by norm_num)
          have h2 : (0 : RealPuiseuxRV0) < rv realPuiseuxValuationRing 1 :=
            (zero_lt_rv_iff realPuiseuxValuationRing hO).mpr one_pos
          rw [map_one] at h2
          exact (h1.trans h2).ne
      unit_convex := fun s t u hs hst htu hsu huu => by
        change unsignedValue realPuiseuxValuationRing s = 1 at hsu
        change unsignedValue realPuiseuxValuationRing u = 1 at huu
        change unsignedValue realPuiseuxValuationRing t = 1
        obtain ⟨x, rfl⟩ := rv_surjective realPuiseuxValuationRing s
        obtain ⟨y, rfl⟩ := rv_surjective realPuiseuxValuationRing t
        obtain ⟨z, rfl⟩ := rv_surjective realPuiseuxValuationRing u
        rw [unsignedValue_rv] at hsu huu ⊢
        have hy : 0 < rv realPuiseuxValuationRing y := lt_of_lt_of_le hs hst
        exact le_antisymm (huu ▸ value_mono y z hy htu) (hsu ▸ value_mono x y hs hst)
      mem_ring := fun x => by
        simp only [hrv]
        change x ∈ realPuiseuxValuationRing ↔
          ∃ y : RealPuiseux, unsignedValue realPuiseuxValuationRing (rv realPuiseuxValuationRing y) = 1 ∧
            rv realPuiseuxValuationRing |x| ≤ rv realPuiseuxValuationRing |y|
        constructor
        · intro hx
          rcases (mem_valuationRing_iff_rvOrder realPuiseuxValuationRing hO x).mp hx with h | h
          · refine ⟨1, by rw [map_one, map_one], ?_⟩
            rw [rvAbs_rv] at h
            rwa [abs_one, map_one]
          · exact ⟨x, h, le_rfl⟩
        · rintro ⟨y, hy, hle⟩
          rw [unsignedValue_rv] at hy
          apply (realPuiseuxValuationRing.valuation_le_one_iff x).mp
          rw [← hy, ← valuation_abs realPuiseuxValuationRing x,
            ← valuation_abs realPuiseuxValuationRing y]
          rcases (rv_le_rv_iff realPuiseuxValuationRing hO).mp hle with h | h
          · exact valuation_le_of_nonneg_le realPuiseuxValuationRing hO (abs_nonneg x) h
          · have h' := congrArg (unsignedValue realPuiseuxValuationRing) h
            rw [unsignedValue_rv, unsignedValue_rv] at h'
            exact h'.le
      nontrivial := realPuiseuxValuationRing_nontrivial
      tConvex := realPuiseux_isTConvex_of_elemEmb hElem hElem_eq
      residueSort := ⟨standardStructure (Residue realPuiseuxValuationRing), ι,
        residueRV_zero realPuiseuxValuationRing, unitIff,
        fun x hx => (residueRV_residue_of_ne_zero realPuiseuxValuationRing x hx).trans (hrv x).symm,
        realPuiseuxResidue_models_rcfTheory,
        interprets_standardStructure (Residue realPuiseuxValuationRing),
        leIff, resOn, resOff,
        realPuiseux_matchesContinuousFunctions_of_elemEmb hElem hElem_eq, powRes⟩
      power_pos := fun e x y hx hxy => by
        have hy : (OrderedPuiseux.rcfRatPow RealPuiseux e ⟨x, hx⟩ : RealPuiseux) = y :=
          (totalFieldPower_positive (OrderedPuiseux.rcfRatPow RealPuiseux e) ⟨x, hx⟩).symm.trans
            ((realPuiseuxNamedFieldPowers.defines e ![x, y]).mp hxy)
        rw [hrv, hrv]
        change realPuiseuxRVPow e (rv realPuiseuxValuationRing x) = rv realPuiseuxValuationRing y
        rw [← hy]
        exact realPuiseuxNamedRVPowers.agrees e ⟨x, hx⟩
      power_nonpos := fun e t ht =>
        realPuiseuxNamedRVPowers.offPositive e t (fun hp => (not_lt.mpr ht) ((pos_iff t).mp hp))
      power_pos_of_pos := fun e t ht =>
        (pos_iff _).mp (leadingTermPower_pos realPuiseuxValuationRing
          (realPuiseuxNamedRVPowers.agrees e) ((pos_iff t).mpr ht))
      power_zero := fun t ht =>
        (leadingTermPower_scalarLaws realPuiseuxValuationRing realPuiseuxNamedRVPowers.agrees
          OrderedPuiseux.rcfRatPow_zero OrderedPuiseux.rcfRatPow_one
          OrderedPuiseux.rcfRatPow_add OrderedPuiseux.rcfRatPow_mul ((pos_iff t).mpr ht)).1
      power_one := fun t ht =>
        (leadingTermPower_scalarLaws realPuiseuxValuationRing realPuiseuxNamedRVPowers.agrees
          OrderedPuiseux.rcfRatPow_zero OrderedPuiseux.rcfRatPow_one
          OrderedPuiseux.rcfRatPow_add OrderedPuiseux.rcfRatPow_mul ((pos_iff t).mpr ht)).2.1
      power_mul := fun e s t hs ht =>
        leadingTermPower_mul realPuiseuxValuationRing (realPuiseuxNamedRVPowers.agrees e)
          ((pos_iff s).mpr hs) ((pos_iff t).mpr ht)
      power_add := fun e e' t ht =>
        (leadingTermPower_scalarLaws realPuiseuxValuationRing realPuiseuxNamedRVPowers.agrees
          OrderedPuiseux.rcfRatPow_zero OrderedPuiseux.rcfRatPow_one
          OrderedPuiseux.rcfRatPow_add OrderedPuiseux.rcfRatPow_mul ((pos_iff t).mpr ht)).2.2.1 e e'
      power_comp := fun e e' t ht =>
        (leadingTermPower_scalarLaws realPuiseuxValuationRing realPuiseuxNamedRVPowers.agrees
          OrderedPuiseux.rcfRatPow_zero OrderedPuiseux.rcfRatPow_one
          OrderedPuiseux.rcfRatPow_add OrderedPuiseux.rcfRatPow_mul ((pos_iff t).mpr ht)).2.2.2 e e'
      power_strictMono := fun e he s hs t ht hst =>
        leadingTermPower_positive_exponent realPuiseuxValuationRing hO
          (OrderedPuiseux.rcfRatPow RealPuiseux) realPuiseuxRVPow
          realPuiseuxNamedRVPowers.agrees OrderedPuiseux.rcfRatPow_one
          OrderedPuiseux.rcfRatPow_mul
          (fun _ hd => OrderedPuiseux.rcfRatPow_strictMono hd) he
          ((pos_iff s).mpr hs) ((pos_iff t).mpr ht) hst }

/-- **Example 4.2**: `(ℝ⟨⟨t⟩⟩, O)` satisfies `GeneralizedEuler.Section2.TCVFAxioms`
for `T = rcfTheory` under Tarski–Seidenberg quantifier elimination
`hQE : EliminatesQuantifiers rcfTheory`.

Formalizes Example 4.2. -/
theorem realPuiseux_tcvfAxioms (hQE : EliminatesQuantifiers rcfTheory) :
    letI : Field (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : IsStrictOrderedRing (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : orderedFieldLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
      standardStructure RealPuiseux
    letI : CommGroupWithZero (CanonicalSort realPuiseuxValuationRing .rv) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) := realPuiseuxRV0LinearOrder
    TCVFAxioms rcfTheory terms rationalPowerGraph realPuiseuxTCVFStructure
      realPuiseuxValuationRing :=
  realPuiseux_tcvfAxioms_of_elemEmb
    (realToRealPuiseuxElemEmb hQE) (realToRealPuiseuxElemEmb_apply hQE)

/-- **Example 4.2** (for `realTheory = orderedFieldLanguage.completeTheory ℝ`):
`(ℝ⟨⟨t⟩⟩, O)` satisfies `GeneralizedEuler.Section2.TCVFAxioms` for `T = realTheory` under
Tarski–Seidenberg quantifier elimination `hQE : EliminatesQuantifiers rcfTheory`.

Formalizes Example 4.2 (with `T = Th(ℝ)`, matching the paper's assumption that `T` is complete). -/
theorem realPuiseux_tcvfAxioms_realTheory (hQE : EliminatesQuantifiers rcfTheory) :
    letI : Field (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : IsStrictOrderedRing (CanonicalSort realPuiseuxValuationRing .vf) := inferInstance
    letI : orderedFieldLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
      standardStructure RealPuiseux
    letI : CommGroupWithZero (CanonicalSort realPuiseuxValuationRing .rv) := inferInstance
    letI : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) := realPuiseuxRV0LinearOrder
    TCVFAxioms realTheory terms rationalPowerGraph realPuiseuxTCVFStructure
      realPuiseuxValuationRing := by
  let _ : orderedFieldLanguage.Structure (CanonicalSort realPuiseuxValuationRing .vf) :=
    standardStructure RealPuiseux
  let _ : LinearOrder (CanonicalSort realPuiseuxValuationRing .rv) := realPuiseuxRV0LinearOrder
  have h := realPuiseux_tcvfAxioms hQE
  obtain ⟨S, ι, h1, h2, h3, _, h5, h6, h7, h8, h9, h10⟩ := h.residueSort
  exact
    { funMap_vf := h.funMap_vf
      relMap_vf := h.relMap_vf
      funMap_rvZero := h.funMap_rvZero
      funMap_rvOne := h.funMap_rvOne
      funMap_rvMul := h.funMap_rvMul
      funMap_rvInv := h.funMap_rvInv
      relMap_rvLE := h.relMap_rvLE
      orderedTerms := h.orderedTerms
      fieldModel := realPuiseux_models_realTheory hQE
      rv_mul := h.rv_mul
      rv_eq_zero := h.rv_eq_zero
      rv_surjective := h.rv_surjective
      rv_lt := h.rv_lt
      unit_one := h.unit_one
      unit_mul := h.unit_mul
      unit_inv := h.unit_inv
      not_unit_zero := h.not_unit_zero
      unit_nontrivial := h.unit_nontrivial
      unit_convex := h.unit_convex
      mem_ring := h.mem_ring
      nontrivial := h.nontrivial
      tConvex := h.tConvex
      residueSort := ⟨S, ι, h1, h2, h3, by
        let _ := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        let _ := standardStructure ℝ
        let _ := S
        have hS_eq : S = standardStructure (Residue realPuiseuxValuationRing) := by
          ext n f x
          · cases f with
            | zero =>
              have hz := h5.zero
              simp only [terms, Term.realize] at hz
              convert hz using 1
              congr 1; funext i; exact i.elim0
            | one =>
              have ho := h5.one
              simp only [terms, Term.realize] at ho
              convert ho using 1
              congr 1; funext i; exact i.elim0
            | inv =>
              have hi := h5.inv x
              simp only [terms, Term.realize] at hi
              exact hi
            | sub =>
              have hs := h5.sub x
              simp only [terms, Term.realize] at hs
              exact hs
            | mul =>
              have hm := h5.mul x
              simp only [terms, Term.realize] at hm
              exact hm
          · cases f with
            | le =>
              exact h5.le x
        rw [hS_eq]
        exact realPuiseuxResidue_models_realTheory, h5, h6, h7, h8, h9, h10⟩
      power_pos := h.power_pos
      power_nonpos := h.power_nonpos
      power_pos_of_pos := h.power_pos_of_pos
      power_zero := h.power_zero
      power_one := h.power_one
      power_mul := h.power_mul
      power_add := h.power_add
      power_comp := h.power_comp
      power_strictMono := h.power_strictMono }

end MotivicMilnor.Section4
