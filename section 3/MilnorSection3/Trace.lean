import MilnorSection2.Setting
import MilnorSection2.ValueHull
import MilnorSection2.Integral
import MilnorSection2.Retraction
import MilnorSection3.RealGround
import «section 2».CMinimality
import Section6.FunctionalClosure
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundVFSemiring
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundFiniteVFCoproducts
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVSemiring
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVGradedComparison
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVProductLaws
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVProductDistributivity
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundGammaSemiring
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRESGradedSemiring
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundCitedUnmeasuredIntegral
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionRestrictions
import HilbertMathlib.Foundation.Grothendieck.PositivePresentationSurjectivity
import Theorem23

/-!
# Section 3.1 · Traces, functional closedness, `M`-constructible categories, and the integral `∫_M`

Formalization of the opening of Section 3.1 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin), from the definition of traces `X(M)` through the descent of the motivic
integral to an isomorphism `∫_M : K VF_M ≃+* K RV_M[*] / (P − 1)` (leaving out the single
sentence on piecewise `GL_k(ℤ)`-transformations in `Γ` which is being corrected).

## Contents

1. **Substructures `M ⊇ S` with `rv` surjective** (`TraceSubstructure P`, `HenselianSubstructure P`)
   for any standing ground `P : PaperGround U`, with concrete instantiations for `M = ℂ((t))` and
   `M = puR = ℝ⟨⟨t⟩⟩` inside `closedRealLaurentKummerGround` and `closedPuiseuxPaperGround`.
2. **Traces `X(M)` and `f : X → Γ`** (Item 1): traces of definable sets `X ⊆ VF^n × RV^m`,
   quantifier-free definability of `X(M)` in `M`, proof that `f(X(M)) ⊆ ℚ ⊗ Γ(M)` for definable
   `f : X → Γ`, and the `M = ℂ((t))` example (`Γ(ℂ((t))) = ℤ`, `γ ∈ Γ` definable iff `γ ∈ ℚ`, and
   `f(X(M)) ⊄ Γ(M)`).
3. **Henselianity, functional closedness, and non-constructible images** (Item 2):
   `(VF(M), O(M))` henselian ↔ `M` definably closed with `Γ(M)` nontrivial ([Forey–Yin, Lemma 2.11]);
   functional closedness (`f(X(M)) ⊆ Y(M)` for definable `f : X → Y` without `Γ`-coordinates);
   definable bijections restrict to bijections of traces; `Γ[k]`-morphisms restrict to bijections of
   traces; and the `M = puR`, `f(x) = x^2` example showing `f(VF(puR)) = {x ∈ puR | 0 ≤ x}`, while
   on a punctured valuation ball around `0` any definable subset of `VF` is either wholly inside
   or wholly outside.
4. **Definition 3.1 (`M`-constructible categories)** (Item 3): the categories (in fact groupoids)
   `RV_M[k]`, `VF_M`, `VF_M[k]`, `Γ_M[k]`, `RES_M[k]`, well-definedness of identities and
   composition, and an example showing `U(M) ≅ V(M)` in `RV_M[1]` need not lift to `U ≅ V` in `RV[1]`.
5. **`M`-constructible Grothendieck semirings and congruences** (Item 4): `K₊VF_M`, `K₊RV_M[*]`,
   `K₊Γ_M[*]`, `K₊RES_M[*]`, the semiring congruences `F_M`, `R_M`, `G_M`, pulling back `R_M`
   along `K₊RES[*] ↪ K₊RV[*]` together with the induced ideal of `!K RES`, and the quotient
   isomorphisms
   `K₊VF_M ≃+* K₊VF_* / F_M`, etc.
6. **Descent of the integral** (Item 5): `∫` induces a canonical ring isomorphism
   `∫_M : K VF_M ≃+* K RV_M[*] / (P − 1)` commuting with `theorem_2_4_vfIntegral`.
7. **Why `S` cannot be taken to be `puR`**: `t^{1/2} ∈ puR` is definable over `ℝ((t))` in `puR`
   (using squares / the ordering), but not definable over `ℝ((t))` in `U`, and not quantifier-free
   definable over `ℝ((t))` in `puR`.

## Conventions

* Following `MilnorSection2` and `RealGround`, the paper's additive value group `Γ` is written
  multiplicatively (`Values.Gamma`, with `1 < v(t)` for `v(t) = 1 > 0`), while Mathlib's `Valuation`
  `P.v : Valuation (VF U) P.G` uses Krull order (`P.v x < 1` for `x ∈ M`, `P.v x < γ` for `x` close
  to `0`).
* Paper-level definitions and theorems live in `MotivicMilnor.Section3`; auxiliary lemmas and
  constructions live in `MotivicMilnor.Section3.Trace`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section6
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open Algebra.GrothendieckAddGroup
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

/-! ### Part 1: Substructures `M ⊇ S` with `rv` surjective, and henselian substructures -/

section Substructures

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]

/-- A substructure `M` of the ambient ACVF model `U` containing the parameter space `P.S`, whose
`VF`-sort is a field and in which `rv : VF(M) → RV(M)` is surjective.

Formalizes the standing setting of Section 3.1 before the henselianity assumption.

In Lean, `fieldBase : VFGeneratedFieldBase sub` records the standing substructure convention that
`VF(M)` is a subfield of `VF(U)` together with surjectivity of `rv` onto `RV(M)` (including `rv(0)`). -/
structure TraceSubstructure (P : PaperGround U) where
  /-- The underlying `LRV`-substructure `M` of `U`. -/
  sub : LRV.Substructure U
  /-- Containment of the parameter space `S ⊆ M`. -/
  S_le : P.S ≤ sub
  /-- The underlying `VF` subfield `VF(M)` and surjectivity of `rv` in `M`. -/
  fieldBase : VFGeneratedFieldBase sub

namespace TraceSubstructure

variable {P : PaperGround U}

/-- The underlying valued field `VF(M)` of `M` as a subfield of `VF(U)`. -/
abbrev field (M : TraceSubstructure P) : Subfield (VF U) := M.fieldBase.field

/-- The value group `Γ(M) = vfFieldGamma VF(M)` of `M` as a subgroup of `Γ(U)`. -/
abbrev gamma (M : TraceSubstructure P) : Subgroup (Values.Gamma (M := U)) := vfFieldGamma M.field

/-- Carrier-set containment `(P.S : Set U) ⊆ (M.sub : Set U)`. -/
theorem S_subset (M : TraceSubstructure P) : (P.S : Set U) ⊆ (M.sub : Set U) := M.S_le

/-- Surjectivity of `rv` in `M`: every `RV`-sort element of `M` is `rv a` for some `a ∈ VF(M)`. -/
theorem rv_surjective (M : TraceSubstructure P) (t : RVInfinity U) (ht : t.val ∈ M.sub) :
    ∃ a : VF U, a.val ∈ M.sub ∧ rv U a = t := by
  obtain ⟨a, ha⟩ := M.fieldBase.rv_lift t.val ht t.property
  exact ⟨a.val, (M.fieldBase.mem_iff a.val).mp a.property, Subtype.ext ha⟩

/-- Field-subtype form of surjectivity of `rv` in `M`. -/
theorem rv_surjective_field (M : TraceSubstructure P) (t : RVInfinity U) (ht : t.val ∈ M.sub) :
    ∃ a : M.field, rv U a.val = t := by
  obtain ⟨a, ha⟩ := M.fieldBase.rv_lift t.val ht t.property
  exact ⟨a, Subtype.ext ha⟩

/-- `VF(S) ≤ VF(M)` since `S ⊆ M`. -/
theorem field_ge (M : TraceSubstructure P) : P.field ≤ M.field := by
  intro a ha
  exact (M.fieldBase.mem_iff a).mpr (M.S_le ((P.B₀.mem_iff a).mp ha))

/-- `Γ(S) ≤ Γ(M)` since `VF(S) ≤ VF(M)`. -/
theorem gamma_ge (M : TraceSubstructure P) : P.gamma ≤ M.gamma := by
  change P.context.gamma ≤ vfFieldGamma M.field
  rw [P.gamma_eq]
  exact RealGround.vfFieldGamma_mono M.field_ge

/-- `VF(M)` contains a nonzero element with valuation `≠ 1`, inherited from `S`. -/
theorem hnt (M : TraceSubstructure P) : ∃ a : M.field, a ≠ 0 ∧ P.v a.val ≠ 1 := by
  obtain ⟨a, ha0, hav⟩ := P.hntB
  refine ⟨⟨a.val, M.field_ge a.property⟩, ?_, hav⟩
  intro h0
  exact ha0 (Subtype.ext (congrArg (fun x : M.field => x.val) h0))

/-- `Γ(M)` is nontrivial, inherited from `Γ(S)`. -/
theorem nontrivial_gamma (M : TraceSubstructure P) : Nontrivial M.gamma := by
  obtain ⟨γ, hγ, hne⟩ := P.gamma_nontrivial
  exact ⟨⟨⟨γ, RealGround.vfFieldGamma_mono M.field_ge hγ⟩, 1, fun h => hne (congrArg Subtype.val h)⟩⟩

/-- Canonical `TraceSubstructure P` generated by any subfield `F ≤ VF(U)` containing `VF(S)`. -/
def ofSubfield (P : PaperGround U) (F : Subfield (VF U)) (hF : P.field ≤ F) :
    TraceSubstructure P where
  sub := vfFieldSubstructure P.hc F
  S_le := by
    rw [P.real_eq_vfFieldSubstructure]
    exact RealGround.vfFieldSubstructure_mono P.hc hF
  fieldBase := vfFieldSubstructureBase P.hc F

@[simp] theorem ofSubfield_field (P : PaperGround U) (F : Subfield (VF U)) (hF : P.field ≤ F) :
    (ofSubfield P F hF).field = F := rfl

end TraceSubstructure

/-- A substructure `M` of `U` containing `S` in which `rv` is surjective and whose underlying
valued field `(VF(M), O(M))` is henselian.

Formalizes the standing hypothesis from the second paragraph of Section 3.1 onwards. -/
structure HenselianSubstructure (P : PaperGround U) extends TraceSubstructure P where
  /-- The valuation ring `O(M)` of `VF(M)` is a henselian local ring. -/
  henselian : HenselianLocalRing (P.v.comap fieldBase.field.subtype).valuationSubring

/-- The parameter space `S` itself is a henselian `TraceSubstructure` of `U`. -/
def PaperGround.selfHenselianSubstructure (P : PaperGround U) : HenselianSubstructure P where
  sub := P.S
  S_le := le_refl _
  fieldBase := P.B₀
  henselian := P.henselian

end Substructures

/-! ### Auxiliary lemmas (`MotivicMilnor.Section3.Trace`) -/

namespace Trace

/-! #### Henselianity of the real Puiseux field `puR = ℝ⟨⟨t⟩⟩` -/

section RealPuiseuxHenselian

/-- A finite collection of real Puiseux series lies in a single finite Laurent level
`ℝ((t^{1/N}))` (`laurentToRational hN`). -/
theorem realPuiseux_finset_common_level {ι : Type*} (s : Finset ι) (f : ι → RealPuiseux) :
    ∃ (N : ℕ) (hN : 0 < N), ∀ i ∈ s,
      (f i : HahnSeries ℚ ℝ) ∈ (laurentToRational (k := ℝ) hN).fieldRange := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by omega, fun _ hi => False.elim (Finset.notMem_empty _ hi)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN, hNs⟩ := ih
    obtain ⟨m, hm, g, hg⟩ := puiseuxSeries_finite_level (f a)
    refine ⟨N * m, Nat.mul_pos hN hm, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact laurentToRational_level_mono hm (Nat.mul_pos hN hm) (dvd_mul_left m N) ⟨g, hg⟩
    · exact laurentToRational_level_mono hN (Nat.mul_pos hN hm) (dvd_mul_right N m) (hNs i his)

/-- Under any compatible valuation on a Puiseux ambient `A`, a real Puiseux series lies in the
valuation ring iff all its negative-exponent coefficients vanish. -/
theorem ambientRealPuiseuxHom_val_le_one_iff (A : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF A.N) G)
    (hv : ∀ x y : VF A.N, VFValued.predV x y ↔ v x ≤ v y)
    (r : RealPuiseux) :
    v (ambientRealPuiseuxHom A r) ≤ 1 ↔ ∀ q : ℚ, q < 0 → (r : HahnSeries ℚ ℝ).coeff q = 0 := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  let p : ComplexPuiseux := realPuiseuxToComplexPuiseux r
  have h1 : v (ambientRealPuiseuxHom A r) ≤ 1 ↔ VFValued.predV (ambientRealPuiseuxHom A r) 1 := by
    rw [← map_one v, hv]
  have h2 : VFValued.predV (ambientRealPuiseuxHom A r) 1 ↔
      VFValued.predV (taggedFieldEquiv.symm p) (1 : VF Carrier) := by
    have h1eq : (1 : VF A.N) = elementaryVFFieldHom A.e (1 : VF Carrier) :=
      (map_one (elementaryVFFieldHom A.e)).symm
    rw [h1eq]
    exact elementaryVFFieldHom_predV A.e (taggedFieldEquiv.symm p) 1
  have h3 : VFValued.predV (taggedFieldEquiv.symm p) (1 : VF Carrier) ↔
      puiseuxValuation ℂ p ≤ 1 := by
    have htag := taggedFieldEquiv_valuation (taggedFieldEquiv.symm p) (1 : VF Carrier)
    simpa only [RingEquiv.apply_symm_apply, map_one] using htag
  have h4 : puiseuxValuation ℂ p ≤ 1 ↔ (0 : WithTop ℚ) ≤ (p : HahnSeries ℚ ℂ).orderTop := Iff.rfl
  have h5 : (0 : WithTop ℚ) ≤ (p : HahnSeries ℚ ℂ).orderTop ↔
      ∀ q : ℚ, q < 0 → (p : HahnSeries ℚ ℂ).coeff q = 0 := by
    constructor
    · intro hle q hq
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hq) hle
    · intro hq
      by_cases hp0 : (p : HahnSeries ℚ ℂ) = 0
      · rw [hp0, HahnSeries.orderTop_zero]
        exact le_top
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hp0, ← WithTop.coe_zero, WithTop.coe_le_coe]
        by_contra hlt
        exact HahnSeries.leadingCoeff_ne_zero.mpr hp0
          (HahnSeries.leadingCoeff_eq.trans (hq _ (not_le.mp hlt)))
  have h6 : (∀ q : ℚ, q < 0 → (p : HahnSeries ℚ ℂ).coeff q = 0) ↔
      ∀ q : ℚ, q < 0 → (r : HahnSeries ℚ ℝ).coeff q = 0 := by
    constructor
    · intro hq q hlt
      have h : ((r : HahnSeries ℚ ℝ).coeff q : ℂ) = 0 := hq q hlt
      exact Complex.ofReal_eq_zero.mp h
    · intro hq q hlt
      change ((r : HahnSeries ℚ ℝ).coeff q : ℂ) = 0
      rw [hq q hlt, Complex.ofReal_zero]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- Under any compatible valuation on a Puiseux ambient `A`, a real Puiseux series lies in the
maximal ideal (`v < 1`) iff all its nonpositive-exponent coefficients vanish. -/
theorem ambientRealPuiseuxHom_val_lt_one_iff (A : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF A.N) G)
    (hv : ∀ x y : VF A.N, VFValued.predV x y ↔ v x ≤ v y)
    (r : RealPuiseux) :
    v (ambientRealPuiseuxHom A r) < 1 ↔ ∀ q : ℚ, q ≤ 0 → (r : HahnSeries ℚ ℝ).coeff q = 0 := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  let p : ComplexPuiseux := realPuiseuxToComplexPuiseux r
  have hlt_iff : v (ambientRealPuiseuxHom A r) < 1 ↔ ¬ (1 ≤ v (ambientRealPuiseuxHom A r)) :=
    lt_iff_not_ge
  have h1 : 1 ≤ v (ambientRealPuiseuxHom A r) ↔ VFValued.predV 1 (ambientRealPuiseuxHom A r) := by
    rw [← map_one v, hv]
  have h2 : VFValued.predV 1 (ambientRealPuiseuxHom A r) ↔
      VFValued.predV (1 : VF Carrier) (taggedFieldEquiv.symm p) := by
    have h1eq : (1 : VF A.N) = elementaryVFFieldHom A.e (1 : VF Carrier) :=
      (map_one (elementaryVFFieldHom A.e)).symm
    rw [h1eq]
    exact elementaryVFFieldHom_predV A.e 1 (taggedFieldEquiv.symm p)
  have h3 : VFValued.predV (1 : VF Carrier) (taggedFieldEquiv.symm p) ↔
      1 ≤ puiseuxValuation ℂ p := by
    have htag := taggedFieldEquiv_valuation (1 : VF Carrier) (taggedFieldEquiv.symm p)
    simpa only [RingEquiv.apply_symm_apply, map_one] using htag
  have h4 : ¬ (1 ≤ puiseuxValuation ℂ p) ↔ (0 : WithTop ℚ) < (p : HahnSeries ℚ ℂ).orderTop := by
    rw [← lt_iff_not_ge]
    rfl
  have h5 : (0 : WithTop ℚ) < (p : HahnSeries ℚ ℂ).orderTop ↔
      ∀ q : ℚ, q ≤ 0 → (p : HahnSeries ℚ ℂ).coeff q = 0 := by
    constructor
    · intro hlt q hq
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hq) hlt
    · intro hq
      by_cases hp0 : (p : HahnSeries ℚ ℂ) = 0
      · rw [hp0, HahnSeries.orderTop_zero]
        exact WithTop.coe_lt_top 0
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hp0, ← WithTop.coe_zero, WithTop.coe_lt_coe]
        by_contra hle
        exact HahnSeries.leadingCoeff_ne_zero.mpr hp0
          (HahnSeries.leadingCoeff_eq.trans (hq _ (not_lt.mp hle)))
  have h6 : (∀ q : ℚ, q ≤ 0 → (p : HahnSeries ℚ ℂ).coeff q = 0) ↔
      ∀ q : ℚ, q ≤ 0 → (r : HahnSeries ℚ ℝ).coeff q = 0 := by
    constructor
    · intro hq q hle
      have h : ((r : HahnSeries ℚ ℝ).coeff q : ℂ) = 0 := hq q hle
      exact Complex.ofReal_eq_zero.mp h
    · intro hq q hle
      change ((r : HahnSeries ℚ ℝ).coeff q : ℂ) = 0
      rw [hq q hle, Complex.ofReal_zero]
  exact hlt_iff.trans ((not_congr (h1.trans (h2.trans h3))).trans (h4.trans (h5.trans h6)))

/-- Ring homomorphism `PowerSeries ℝ →+* O(ambientRealPuiseuxSubfield A)` at finite level `N > 0`,
sending `t ↦ t^{1/N}`. -/
def realPowerSeriesLevelHom (A : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF A.N) G)
    (hv : ∀ x y : VF A.N, VFValued.predV x y ↔ v x ≤ v y)
    {N : ℕ} (hN : 0 < N) :
    PowerSeries ℝ →+* (v.comap (ambientRealPuiseuxSubfield A).subtype).valuationSubring where
  toFun F :=
    ⟨⟨ambientRealPuiseuxHom A (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F)),
      ⟨laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F), rfl⟩⟩, by
      change v (ambientRealPuiseuxHom A (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F))) ≤ 1
      rw [ambientRealPuiseuxHom_val_le_one_iff A v hv]
      intro q hq
      by_cases hmem : q ∈ Set.range (rationalExponentMap N)
      · obtain ⟨z, rfl⟩ := hmem
        have hcoeff : (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F) :
            HahnSeries ℚ ℝ).coeff (rationalExponentMap N z) =
            (HahnSeries.ofPowerSeries ℤ ℝ F).coeff z := HahnSeries.embDomain_coeff
        rw [hcoeff]
        apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨n, hn⟩
        have hz0 : (0 : ℤ) ≤ z := hn ▸ Int.natCast_nonneg n
        have hq0 : (0 : ℚ) ≤ rationalExponentMap N z := by
          change (0 : ℚ) ≤ (z : ℚ) / N
          exact div_nonneg (by exact_mod_cast hz0) (Nat.cast_nonneg N)
        exact not_lt_of_ge hq0 hq
      · exact HahnSeries.embDomain_of_notMem_range hmem⟩
  map_zero' := by apply Subtype.ext; apply Subtype.ext; simp only [map_zero]; rfl
  map_one' := by apply Subtype.ext; apply Subtype.ext; simp only [map_one]; rfl
  map_add' F₁ F₂ := by apply Subtype.ext; apply Subtype.ext; simp only [map_add]; rfl
  map_mul' F₁ F₂ := by apply Subtype.ext; apply Subtype.ext; simp only [map_mul]; rfl

theorem realPowerSeriesLevelHom_injective (A : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF A.N) G)
    (hv : ∀ x y : VF A.N, VFValued.predV x y ↔ v x ≤ v y)
    {N : ℕ} (hN : 0 < N) :
    Function.Injective (realPowerSeriesLevelHom A v hv hN) := by
  intro F₁ F₂ h
  have h1 : ambientRealPuiseuxHom A (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F₁)) =
      ambientRealPuiseuxHom A (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F₂)) :=
    congrArg (fun x => x.val.val) h
  have h2 := (ambientRealPuiseuxHom A).injective h1
  have h3 : laurentToRational hN (HahnSeries.ofPowerSeries ℤ ℝ F₁) =
      laurentToRational hN (HahnSeries.ofPowerSeries ℤ ℝ F₂) := congrArg Subtype.val h2
  exact HahnSeries.ofPowerSeries_injective ((laurentToRational hN).injective h3)

theorem powerSeries_mem_maximalIdeal_iff {K : Type*} [Field K] (F : PowerSeries K) :
    F ∈ IsLocalRing.maximalIdeal (PowerSeries K) ↔ PowerSeries.constantCoeff F = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]

theorem realPowerSeriesLevelHom_mem_maximalIdeal_iff (A : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF A.N) G)
    (hv : ∀ x y : VF A.N, VFValued.predV x y ↔ v x ≤ v y)
    {N : ℕ} (hN : 0 < N) (F : PowerSeries ℝ) :
    realPowerSeriesLevelHom A v hv hN F ∈
        IsLocalRing.maximalIdeal (v.comap (ambientRealPuiseuxSubfield A).subtype).valuationSubring ↔
      F ∈ IsLocalRing.maximalIdeal (PowerSeries ℝ) := by
  rw [Valuation.mem_maximalIdeal_iff, powerSeries_mem_maximalIdeal_iff]
  change v (ambientRealPuiseuxHom A (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F))) < 1 ↔
    PowerSeries.constantCoeff F = 0
  rw [ambientRealPuiseuxHom_val_lt_one_iff A v hv]
  constructor
  · intro h
    have h0 := h 0 (le_refl 0)
    have hq0 : (0 : ℚ) = rationalExponentMap N 0 := by simp [rationalExponentMap]
    rw [hq0] at h0
    have hcoeff : (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F) :
        HahnSeries ℚ ℝ).coeff (rationalExponentMap N 0) =
        (HahnSeries.ofPowerSeries ℤ ℝ F).coeff 0 := HahnSeries.embDomain_coeff
    rw [hcoeff] at h0
    have hc : (HahnSeries.ofPowerSeries ℤ ℝ F).coeff (0 : ℕ) = PowerSeries.coeff 0 F :=
      HahnSeries.ofPowerSeries_apply_coeff F 0
    simpa only [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff] using hc.symm.trans h0
  · intro h0 q hq
    by_cases hmem : q ∈ Set.range (rationalExponentMap N)
    · obtain ⟨z, rfl⟩ := hmem
      have hcoeff : (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F) :
          HahnSeries ℚ ℝ).coeff (rationalExponentMap N z) =
          (HahnSeries.ofPowerSeries ℤ ℝ F).coeff z := HahnSeries.embDomain_coeff
      rw [hcoeff]
      rcases lt_or_eq_of_le hq with hlt | heq
      · apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨n, hn⟩
        have hz0 : (0 : ℤ) ≤ z := hn ▸ Int.natCast_nonneg n
        have hq0 : (0 : ℚ) ≤ rationalExponentMap N z :=
          div_nonneg (by exact_mod_cast hz0) (Nat.cast_nonneg N)
        exact not_lt_of_ge hq0 hlt
      · have hz0 : z = 0 := rationalExponentMap_injective hN (heq.trans (by simp [rationalExponentMap]))
        subst hz0
        have hc : (HahnSeries.ofPowerSeries ℤ ℝ F).coeff (0 : ℕ) = PowerSeries.coeff 0 F :=
          HahnSeries.ofPowerSeries_apply_coeff F 0
        rw [PowerSeries.coeff_zero_eq_constantCoeff] at hc
        simpa only [Nat.cast_zero] using hc.trans h0
    · exact HahnSeries.embDomain_of_notMem_range hmem

/-- Every element of `O(ambientRealPuiseuxSubfield A)` whose underlying Puiseux series lies in the
level `N` Laurent field is in the image of `realPowerSeriesLevelHom A v hv hN`. -/
theorem exists_realPowerSeriesLevelHom_of_mem_level (A : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF A.N) G)
    (hv : ∀ x y : VF A.N, VFValued.predV x y ↔ v x ≤ v y)
    {N : ℕ} (hN : 0 < N)
    (x : (v.comap (ambientRealPuiseuxSubfield A).subtype).valuationSubring)
    (r : RealPuiseux) (hrx : ambientRealPuiseuxHom A r = x.val.val)
    (hmem : (r : HahnSeries ℚ ℝ) ∈ (laurentToRational (k := ℝ) hN).fieldRange) :
    ∃ F : PowerSeries ℝ, realPowerSeriesLevelHom A v hv hN F = x := by
  obtain ⟨g, hg⟩ := hmem
  have hvle : v (ambientRealPuiseuxHom A r) ≤ 1 := hrx.symm ▸ x.property
  have hneg_r := (ambientRealPuiseuxHom_val_le_one_iff A v hv r).mp hvle
  have hneg_g : ∀ z : ℤ, z < 0 → g.coeff z = 0 := by
    intro z hz
    have hqz : rationalExponentMap N z < 0 :=
      div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hz) (Nat.cast_pos.mpr hN)
    have hc : (laurentToRational hN g).coeff (rationalExponentMap N z) = g.coeff z :=
      HahnSeries.embDomain_coeff
    rw [← hc, hg]
    exact hneg_r _ hqz
  let F : PowerSeries ℝ := PowerSeries.mk fun n : ℕ => g.coeff n
  have hFg : HahnSeries.ofPowerSeries ℤ ℝ F = g := by
    ext z
    cases z with
    | ofNat n =>
      change (HahnSeries.ofPowerSeries ℤ ℝ F).coeff (n : ℤ) = g.coeff (n : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    | negSucc n =>
      rw [hneg_g (Int.negSucc n) (Int.negSucc_lt_zero n)]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨m, hm⟩
      exact (Int.negSucc_lt_zero n).not_ge (hm ▸ Int.natCast_nonneg m)
  refine ⟨F, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change ambientRealPuiseuxHom A (laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ F)) = x.val.val
  rw [hFg, ← hrx]
  congr 1
  exact Subtype.ext hg

/-- The valuation ring of the embedded real Puiseux field `puR = ℝ⟨⟨t⟩⟩` in any Puiseux ambient
`A` is a henselian local ring (every polynomial over `O(puR)` has coefficients in a single level
`ℝ⟦t^{1/N}⟧ ≃+* PowerSeries ℝ`, which is henselian). -/
theorem ambientRealPuiseux_henselian (A : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF A.N) G)
    (hv : ∀ x y : VF A.N, VFValued.predV x y ↔ v x ≤ v y) :
    HenselianLocalRing (v.comap (ambientRealPuiseuxSubfield A).subtype).valuationSubring := by
  let R := (v.comap (ambientRealPuiseuxSubfield A).subtype).valuationSubring
  refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
  intro f hf a₀ hfa₀ hu₀
  let pre (x : R) : RealPuiseux := Classical.choose x.val.property
  have hpre (x : R) : ambientRealPuiseuxHom A (pre x) = x.val.val :=
    Classical.choose_spec x.val.property
  let idx := Fin (f.natDegree + 2)
  let elems : idx → RealPuiseux := fun i =>
    if h : i.val = f.natDegree + 1 then pre a₀ else pre (f.coeff i.val)
  obtain ⟨N, hN, hNmem⟩ := realPuiseux_finset_common_level Finset.univ elems
  let ι : PowerSeries ℝ →+* R := realPowerSeriesLevelHom A v hv hN
  have hι_inj : Function.Injective ι := realPowerSeriesLevelHom_injective A v hv hN
  have ha₀_mem : (pre a₀ : HahnSeries ℚ ℝ) ∈ (laurentToRational (k := ℝ) hN).fieldRange := by
    have h := hNmem ⟨f.natDegree + 1, by omega⟩ (Finset.mem_univ _)
    simpa only [elems, ↓reduceDIte] using h
  obtain ⟨A₀, hA₀⟩ := exists_realPowerSeriesLevelHom_of_mem_level A v hv hN a₀ (pre a₀) (hpre a₀) ha₀_mem
  have hcoeff_lift (k : ℕ) : ∃ c : PowerSeries ℝ, ι c = f.coeff k := by
    by_cases hk : k ≤ f.natDegree
    · have hm := hNmem ⟨k, by omega⟩ (Finset.mem_univ _)
      have hne : k ≠ f.natDegree + 1 := by omega
      have hm' : (pre (f.coeff k) : HahnSeries ℚ ℝ) ∈ (laurentToRational (k := ℝ) hN).fieldRange := by
        simpa only [elems, hne, ↓reduceDIte] using hm
      exact exists_realPowerSeriesLevelHom_of_mem_level A v hv hN (f.coeff k) (pre (f.coeff k))
        (hpre (f.coeff k)) hm'
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
  choose c hc using hcoeff_lift
  let g : Polynomial (PowerSeries ℝ) := ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (c k)
  have hg_map : g.map ι = f := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_map]
    dsimp only [g]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k < f.natDegree + 1
    · rw [Finset.sum_ite_eq' (Finset.range (f.natDegree + 1)) k c]
      simp only [Finset.mem_range, hk, ↓reduceIte]
      exact hc k
    · rw [Finset.sum_ite_eq' (Finset.range (f.natDegree + 1)) k c]
      simp only [Finset.mem_range, hk, ↓reduceIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hg_monic : g.Monic := by
    have hdeg : g.natDegree ≤ f.natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hlead : ι (g.coeff f.natDegree) = 1 := by
      rw [← Polynomial.coeff_map, hg_map]
      exact hf.leadingCoeff
    have hg_coeff : g.coeff f.natDegree = 1 := hι_inj (hlead.trans (map_one ι).symm)
    have hdeg_eq : g.natDegree = f.natDegree := by
      apply le_antisymm hdeg
      exact Polynomial.le_natDegree_of_ne_zero (by rw [hg_coeff]; exact one_ne_zero)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hg_coeff]
  have hga₀ : g.eval A₀ ∈ IsLocalRing.maximalIdeal (PowerSeries ℝ) := by
    rw [← realPowerSeriesLevelHom_mem_maximalIdeal_iff A v hv hN]
    change ι (g.eval A₀) ∈ IsLocalRing.maximalIdeal R
    rw [← Polynomial.eval_map_apply, hg_map, hA₀]
    exact hfa₀
  have hgu₀ : IsUnit (g.derivative.eval A₀) := by
    have hnotmem : g.derivative.eval A₀ ∉ IsLocalRing.maximalIdeal (PowerSeries ℝ) := by
      intro hmem
      have hmemR : ι (g.derivative.eval A₀) ∈ IsLocalRing.maximalIdeal R :=
        (realPowerSeriesLevelHom_mem_maximalIdeal_iff A v hv hN _).mpr hmem
      have heq : ι (g.derivative.eval A₀) = f.derivative.eval a₀ := by
        rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hg_map, hA₀]
      rw [heq] at hmemR
      exact IsLocalRing.notMem_maximalIdeal.mpr hu₀ hmemR
    exact IsLocalRing.notMem_maximalIdeal.mp hnotmem
  let _ : HenselianLocalRing (PowerSeries ℝ) := powerSeries_henselianLocalRing ℝ
  obtain ⟨B, hBg, hBA⟩ := HenselianLocalRing.is_henselian g hg_monic A₀ hga₀ hgu₀
  refine ⟨ι B, ?_, ?_⟩
  · change f.eval (ι B) = 0
    rw [← hg_map, Polynomial.eval_map_apply, hBg, map_zero]
  · rw [← hA₀, ← map_sub]
    exact (realPowerSeriesLevelHom_mem_maximalIdeal_iff A v hv hN _).mpr hBA

end RealPuiseuxHenselian

/-! #### Eliminating `Γ(S)` parameters over `PaperGround` -/

section GammaParamElimination

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]

/-- Over `PaperGround U`, every `Γ(S)`-tuple `γ : Fin k → Gamma U` has an `RV`-code in
`((volumeGammaSpace P.hc).power (Fin k)).domain` whose entries all lie in `P.S`. -/
theorem exists_gammaTuple_code_in_S (P : PaperGround U) {k : ℕ}
    (γ : Fin k → Values.Gamma (M := U)) (hγ : ∀ i, γ i ∈ P.B_Γ.gamma) :
    ∃ c : ((volumeGammaSpace P.hc).power (Fin k)).domain,
      ((volumeGammaSpace P.hc).power (Fin k)).decode c = γ ∧
        ∀ j, c.val j ∈ P.S := by
  have hrep : ∀ i : Fin k, ∃ t : U, ∃ (htRV : iRV t) (htNe : t ≠ iRVZero), t ∈ P.S ∧
      Values.gammaOf ⟨t, htRV⟩ htNe = γ i := by
    intro i
    obtain ⟨c, hc0, hγc⟩ := (mem_gamma_iff_exists_field P (γ i)).mp (hγ i)
    have hcS : c.val.val ∈ P.S := (P.B₀.mem_iff c.val).mp c.property
    have hrvS : iRv c.val.val ∈ P.S :=
      P.S.fun_mem Fn.rvMap ![c.val.val] (by intro j; fin_cases j; exact hcS)
    have hrvSort : iRV (iRv c.val.val) := (rv U c.val).property
    have hrvNe : iRv c.val.val ≠ iRVZero := by
      intro h0
      exact hc0 (Subtype.ext ((DiamondIntegral.Section2.rv_eq_zero_iff c.val).mp (Subtype.ext h0)))
    refine ⟨iRv c.val.val, hrvSort, hrvNe, hrvS, ?_⟩
    apply Subtype.ext
    exact hγc.symm
  choose t htRV htNe htS htVal using hrep
  let code : Fin k × Fin 1 → U := fun ij => t ij.1
  have hcodeDom : code ∈ ((volumeGammaSpace P.hc).power (Fin k)).domain :=
    fun i => ⟨htRV i, htNe i⟩
  refine ⟨⟨code, hcodeDom⟩, ?_, fun ij => htS ij.1⟩
  funext i
  exact htVal i

/-- Over `PaperGround U`, every `GammaGroundDefinable P.hc P.B_Γ` subset of a definable space `Q`
is already `P.S`-definable (`Q.Definable (P.S : Set U) A`), since every `γ ∈ P.B_Γ.gamma = Γ(S)`
admits an `RV`-code in `P.S`. -/
theorem gammaGroundDefinable_to_real (P : PaperGround U) {Q : Space LRV U} {A : Set Q.Carrier}
    (hA : GammaGroundDefinable P.hc P.B_Γ Q A) :
    Q.Definable (P.S : Set U) A := by
  obtain ⟨k, γ, hγ, hIm⟩ := hA
  obtain ⟨c, hcDec, hcS⟩ := exists_gammaTuple_code_in_S P γ hγ
  have hreal := hIm.over_real_code c hcDec
  have hsub : realCodeParameters (P.S : Set U) c ⊆ (P.S : Set U) := by
    rintro x (hx | ⟨j, rfl⟩)
    · exact hx
    · exact hcS j
  exact hreal.mono _ hsub

/-- Over `PaperGround U`, `GammaGroundDefinable P.hc P.B_Γ Q A` is equivalent to real `P.S`-definability
`Q.Definable (P.S : Set U) A`. -/
theorem gammaGroundDefinable_iff_real (P : PaperGround U) {Q : Space LRV U} {A : Set Q.Carrier} :
    GammaGroundDefinable P.hc P.B_Γ Q A ↔ Q.Definable (P.S : Set U) A :=
  ⟨gammaGroundDefinable_to_real P, fun h => GammaGroundDefinable.of_real (B := P.B_Γ) h⟩

/-- Unpacking a `GammaGroundMap` between two injectively coded spaces into a `Set.Definable`
partial graph over `P.S` on the raw code indices. -/
theorem gammaGroundMap_raw_partialGraph_definable (P : PaperGround U)
    {Q R : Space LRV U}
    (codeR : R.Carrier → R.Index → U)
    (hRmem : ∀ y : R.Carrier, codeR y ∈ R.domain)
    (hRdec : ∀ d : R.domain, codeR (R.decode d) = d.val)
    {A : GammaGroundDefSet P.hc P.B_Γ Q} {B : GammaGroundDefSet P.hc P.B_Γ R}
    (f : GammaGroundMap A B) :
    let rawA : Set (Q.Index → U) := Q.preimage A.carrier
    let rawF : rawA → R.Index → U := fun a => codeR (f ⟨Q.decode ⟨a.val, a.property.1⟩, a.property.2⟩).val
    (P.S : Set U).Definable LRV rawA ∧
      (P.S : Set U).Definable LRV (SpecialTransformations.Section6.partialGraph rawA rawF) := by
  intro rawA rawF
  have hA : (P.S : Set U).Definable LRV rawA := gammaGroundDefinable_to_real P A.definable
  have hG : (P.S : Set U).Definable LRV ((Q.prod R).preimage {z | ∃ a : A, a.val = z.1 ∧ (f a).val = z.2}) :=
    gammaGroundDefinable_to_real P f.graph_definable
  refine ⟨hA, ?_⟩
  have hEq : SpecialTransformations.Section6.partialGraph rawA rawF =
      (Q.prod R).preimage {z | ∃ a : A, a.val = z.1 ∧ (f a).val = z.2} := by
    ext z
    simp only [SpecialTransformations.Section6.partialGraph, Set.mem_ofPred_eq, Space.preimage]
    constructor
    · rintro ⟨⟨hzQ, hzA⟩, hfz⟩
      refine ⟨⟨hzQ, ?_⟩, ?_⟩
      · rw [← hfz]
        exact hRmem _
      · refine ⟨⟨Q.decode ⟨z ∘ Sum.inl, hzQ⟩, hzA⟩, rfl, ?_⟩
        have hdecR : codeR (R.decode ⟨z ∘ Sum.inr, hfz ▸ hRmem _⟩) = z ∘ Sum.inr := hRdec _
        have hinjR : Function.Injective codeR := fun y₁ y₂ h => by
          obtain ⟨d₁, rfl⟩ := R.onto y₁
          obtain ⟨d₂, rfl⟩ := R.onto y₂
          rw [hRdec d₁, hRdec d₂] at h
          exact congrArg R.decode (Subtype.ext h)
        apply hinjR
        exact hfz.trans hdecR.symm
    · rintro ⟨⟨hzQ, hzR⟩, a, ha, hfa⟩
      have haQ : a.val = Q.decode ⟨z ∘ Sum.inl, hzQ⟩ := ha
      have ha' : a = ⟨Q.decode ⟨z ∘ Sum.inl, hzQ⟩, haQ ▸ a.property⟩ := Subtype.ext haQ
      refine ⟨⟨hzQ, haQ ▸ a.property⟩, ?_⟩
      change codeR (f ⟨Q.decode ⟨z ∘ Sum.inl, hzQ⟩, haQ ▸ a.property⟩).val = z ∘ Sum.inr
      rw [← ha', hfa]
      exact hRdec ⟨z ∘ Sum.inr, hzR⟩
  rwa [hEq]

/-- Functional closedness of a `DclClosed` set in `LRV` applied to any `GammaGroundMap` between
injectively coded spaces (such as `rawMixedSpace`, `rawVFSpace`, `rawRVSpace`). -/
theorem gammaGroundMap_preserves_substructure (P : PaperGround U)
    {X : Set U} (hSX : (P.S : Set U) ⊆ X)
    (hfc : SpecialTransformations.Section6.FunctionallyClosed (L := LRV) X)
    {Q R : Space LRV U}
    (codeQ : Q.Carrier → Q.Index → U)
    (hQmem : ∀ x : Q.Carrier, codeQ x ∈ Q.domain)
    (hQdec : ∀ c : Q.domain, codeQ (Q.decode c) = c.val)
    (codeR : R.Carrier → R.Index → U)
    (hRmem : ∀ y : R.Carrier, codeR y ∈ R.domain)
    (hRdec : ∀ d : R.domain, codeR (R.decode d) = d.val)
    {A : GammaGroundDefSet P.hc P.B_Γ Q} {B : GammaGroundDefSet P.hc P.B_Γ R}
    (f : GammaGroundMap A B) (a : A) (haX : ∀ i, codeQ a.val i ∈ X) :
    ∀ j, codeR (f a).val j ∈ X := by
  haveI : Finite Q.Index := Q.finiteIndex
  haveI : Finite R.Index := R.finiteIndex
  obtain ⟨hrawA, hrawG⟩ := gammaGroundMap_raw_partialGraph_definable P codeR hRmem hRdec f
  have hinjQ : Function.Injective codeQ := fun x₁ x₂ h => by
    obtain ⟨c₁, rfl⟩ := Q.onto x₁
    obtain ⟨c₂, rfl⟩ := Q.onto x₂
    rw [hQdec c₁, hQdec c₂] at h
    exact congrArg Q.decode (Subtype.ext h)
  have hdecA : Q.decode ⟨codeQ a.val, hQmem a.val⟩ = a.val := hinjQ (hQdec ⟨codeQ a.val, hQmem a.val⟩)
  have hmemA : codeQ a.val ∈ Q.preimage A.carrier := ⟨hQmem a.val, hdecA.symm ▸ a.property⟩
  have hres := hfc Q.Index R.Index (Q.preimage A.carrier)
    (fun u => codeR (f ⟨Q.decode ⟨u.val, u.property.1⟩, u.property.2⟩).val)
    (hrawA.mono hSX) (hrawG.mono hSX) ⟨codeQ a.val, hmemA⟩ haX
  intro j
  have heq : (⟨Q.decode ⟨codeQ a.val, hQmem a.val⟩, hdecA.symm ▸ a.property⟩ : A) = a :=
    Subtype.ext hdecA
  simpa only [heq] using hres j

end GammaParamElimination

/-! #### Divisible hull helpers and Puiseux rational value group -/

section PuiseuxRationalGamma

/-- The finite value `v(x) ∈ Values.Gamma` of a nonzero element `x : VF U`. -/
def vfGammaOfNeZero {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (x : VF U) (hx : x ≠ 0) :
    Values.Gamma (M := U) :=
  Values.gammaOf (rv U x) (fun h => hx ((DiamondIntegral.Section2.rv_eq_zero_iff x).mp (Subtype.ext h)))

@[simp] theorem vfGammaOfNeZero_val {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (x : VF U) (hx : x ≠ 0) :
    (vfGammaOfNeZero x hx).val = Values.vfValueHom x := rfl

theorem vfGammaOfNeZero_mul {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    (x y : VF U) (hx : x ≠ 0) (hy : y ≠ 0) :
    vfGammaOfNeZero (x * y) (mul_ne_zero hx hy) =
      vfGammaOfNeZero x hx * vfGammaOfNeZero y hy := by
  apply Subtype.ext
  exact map_mul Values.vfValueHom x y

theorem puiseuxMonomial_one_ne_zero (q : ℚ) : puiseuxMonomial (k := ℂ) q 1 ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : ComplexPuiseux => (s : HahnSeries ℚ ℂ).coeff q) h0
  simp [puiseuxMonomial_coe, coeff_single_same] at hc

/-- Canonical embedding of `ℚ` (written multiplicatively) into `Values.Gamma (M := A.N)` for any
Puiseux ambient `A`, sending `q ↦ v(t^q)`. -/
def ambientPuiseuxGamma (A : PuiseuxAmbient) (q : ℚ) : Values.Gamma (M := A.N) :=
  vfGammaOfNeZero (ambientComplexPuiseuxHom A (puiseuxMonomial q 1))
    ((map_ne_zero (ambientComplexPuiseuxHom A)).mpr (puiseuxMonomial_one_ne_zero q))

theorem ambientPuiseuxGamma_add (A : PuiseuxAmbient) (q₁ q₂ : ℚ) :
    ambientPuiseuxGamma A (q₁ + q₂) = ambientPuiseuxGamma A q₁ * ambientPuiseuxGamma A q₂ := by
  have hmul : puiseuxMonomial (k := ℂ) q₁ 1 * puiseuxMonomial q₂ 1 = puiseuxMonomial (q₁ + q₂) 1 := by
    apply Subtype.ext
    change HahnSeries.single q₁ (1 : ℂ) * HahnSeries.single q₂ (1 : ℂ) = HahnSeries.single (q₁ + q₂) (1 : ℂ)
    rw [HahnSeries.single_mul_single, one_mul]
  apply Subtype.ext
  change Values.vfValueHom (ambientComplexPuiseuxHom A (puiseuxMonomial (q₁ + q₂) 1)) =
    Values.vfValueHom (ambientComplexPuiseuxHom A (puiseuxMonomial q₁ 1)) *
      Values.vfValueHom (ambientComplexPuiseuxHom A (puiseuxMonomial q₂ 1))
  rw [← hmul, map_mul]
  exact map_mul Values.vfValueHom _ _

theorem ambientPuiseuxGamma_zero (A : PuiseuxAmbient) :
    ambientPuiseuxGamma A 0 = 1 := by
  have h1 : puiseuxMonomial (k := ℂ) 0 1 = 1 := by
    apply Subtype.ext
    change HahnSeries.single (0 : ℚ) (1 : ℂ) = 1
    rfl
  apply Subtype.ext
  change Values.vfValueHom (ambientComplexPuiseuxHom A (puiseuxMonomial 0 1)) = (1 : Values.Gamma (M := A.N)).val
  rw [h1, map_one]
  exact Values.vf_value_one

theorem ambientPuiseuxGamma_one (A : PuiseuxAmbient) :
    ambientPuiseuxGamma A 1 = (puiseuxKummerGround A).tGamma := by
  have ht : puiseuxMonomial (k := ℂ) 1 1 =
      complexLaurentToComplexPuiseux (HahnSeries.single (1 : ℤ) (1 : ℂ)) := by
    apply Subtype.ext
    ext q
    change (HahnSeries.single (1 : ℚ) (1 : ℂ)).coeff q =
      (laurentToRational (k := ℂ) (n := 1) (by omega) (HahnSeries.single (1 : ℤ) (1 : ℂ))).coeff q
    by_cases hq : q = 1
    · subst hq
      have h1 : (1 : ℚ) = rationalExponentMap 1 1 := by simp [rationalExponentMap]
      rw [h1]
      have hc : (laurentToRational (k := ℂ) (n := 1) (by omega)
          (HahnSeries.single (1 : ℤ) (1 : ℂ))).coeff (rationalExponentMap 1 1) =
          (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff 1 := HahnSeries.embDomain_coeff
      rw [hc, ← h1, coeff_single_same, coeff_single_same]
    · rw [coeff_single_of_ne hq]
      by_cases hmem : q ∈ Set.range (rationalExponentMap 1)
      · obtain ⟨z, rfl⟩ := hmem
        have hc : (laurentToRational (k := ℂ) (n := 1) (by omega)
            (HahnSeries.single (1 : ℤ) (1 : ℂ))).coeff (rationalExponentMap 1 z) =
            (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff z := HahnSeries.embDomain_coeff
        rw [hc]
        have hz : z ≠ 1 := by
          intro h
          apply hq
          subst h
          simp [rationalExponentMap]
        rw [coeff_single_of_ne hz]
      · exact (HahnSeries.embDomain_of_notMem_range hmem).symm
  apply Subtype.ext
  change Values.vfValueHom (ambientComplexPuiseuxHom A (puiseuxMonomial 1 1)) =
    Values.vfValueHom (Kummer.ambientUniformizer A).val
  rw [ht]
  rfl

theorem ambientPuiseuxGamma_nsmul (A : PuiseuxAmbient) (n : ℕ) (q : ℚ) :
    ambientPuiseuxGamma A (n * q) = (ambientPuiseuxGamma A q) ^ n := by
  induction n with
  | zero => simp [ambientPuiseuxGamma_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ambientPuiseuxGamma_add, ih, pow_succ]

theorem ambientPuiseuxGamma_zsmul (A : PuiseuxAmbient) (z : ℤ) (q : ℚ) :
    ambientPuiseuxGamma A (z * q) = (ambientPuiseuxGamma A q) ^ z := by
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using
      ambientPuiseuxGamma_nsmul A n q
  | negSucc n =>
    have hmul : ((Int.negSucc n : ℤ) : ℚ) * q + (((n + 1 : ℕ) : ℚ) * q) = 0 := by
      push_cast; ring
    have h0 : ambientPuiseuxGamma A (((Int.negSucc n : ℤ) : ℚ) * q) *
        ambientPuiseuxGamma A (((n + 1 : ℕ) : ℚ) * q) = 1 := by
      rw [← ambientPuiseuxGamma_add, hmul, ambientPuiseuxGamma_zero]
    rw [ambientPuiseuxGamma_nsmul] at h0
    rw [zpow_negSucc]
    exact eq_inv_of_mul_eq_one_left h0

theorem ambientPuiseuxGamma_pow_denom (A : PuiseuxAmbient) (q : ℚ) :
    (ambientPuiseuxGamma A q) ^ q.den = (puiseuxKummerGround A).tGamma ^ q.num := by
  rw [← ambientPuiseuxGamma_nsmul, ← ambientPuiseuxGamma_one, ← ambientPuiseuxGamma_zsmul]
  congr 1
  rw [mul_one, mul_comm, Rat.mul_den_eq_num]

/-- In any `LinearOrderedCommGroup`, `x ^ n = y ^ n` with `n ≠ 0` implies `x = y`. -/
theorem eq_of_pow_eq_pow {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    {x y : G} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (ne_of_lt (pow_lt_pow_left' hn hlt))
  · exact heq
  · exact absurd h (ne_of_gt (pow_lt_pow_left' hn hgt))

theorem ambientPuiseuxGamma_injective (A : PuiseuxAmbient) :
    Function.Injective (ambientPuiseuxGamma A) := by
  intro q₁ q₂ h
  have htpos : (1 : Values.Gamma (M := A.N)) < (puiseuxKummerGround A).tGamma :=
    (puiseuxKummerGround A).uniformizer_val_pos
  have h1 : (puiseuxKummerGround A).tGamma ^ (q₁.num * (q₂.den : ℤ)) =
      (puiseuxKummerGround A).tGamma ^ (q₂.num * (q₁.den : ℤ)) := by
    calc (puiseuxKummerGround A).tGamma ^ (q₁.num * (q₂.den : ℤ))
        = ((puiseuxKummerGround A).tGamma ^ q₁.num) ^ q₂.den := by rw [zpow_mul, zpow_natCast]
      _ = ((ambientPuiseuxGamma A q₁) ^ q₁.den) ^ q₂.den := by rw [ambientPuiseuxGamma_pow_denom]
      _ = ((ambientPuiseuxGamma A q₂) ^ q₂.den) ^ q₁.den := by rw [h, ← pow_mul, mul_comm, pow_mul]
      _ = ((puiseuxKummerGround A).tGamma ^ q₂.num) ^ q₁.den := by rw [ambientPuiseuxGamma_pow_denom]
      _ = (puiseuxKummerGround A).tGamma ^ (q₂.num * (q₁.den : ℤ)) := by rw [zpow_mul, zpow_natCast]
  have hstrict : StrictMono (fun z : ℤ => (puiseuxKummerGround A).tGamma ^ z) :=
    zpow_right_strictMono htpos
  have hz := hstrict.injective h1
  have hq1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
  have hq2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
  have hrat : (q₁ : ℚ) * q₁.den * q₂.den = (q₂ : ℚ) * q₂.den * q₁.den := by
    rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]
    exact_mod_cast hz
  have hmul : q₁ * (q₁.den * q₂.den) = q₂ * (q₁.den * q₂.den) := by linarith
  exact mul_right_cancel₀ (mul_ne_zero hq1 hq2) hmul

theorem ambientPuiseuxGamma_mem_laurentGamma_iff (A : PuiseuxAmbient) (q : ℚ) :
    ambientPuiseuxGamma A q ∈ (puiseuxPaperGround A).gamma ↔ ∃ z : ℤ, q = z := by
  have hgam : (puiseuxPaperGround A).gamma = Subgroup.zpowers (puiseuxKummerGround A).tGamma :=
    (puiseuxKummerGround A).gamma_eq_zpowers
  rw [hgam]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ambientPuiseuxGamma_injective A ?_⟩
    rw [← hz, ← mul_one (z : ℚ), ambientPuiseuxGamma_zsmul, ambientPuiseuxGamma_one]
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    change (puiseuxKummerGround A).tGamma ^ z = ambientPuiseuxGamma A (z : ℚ)
    rw [← ambientPuiseuxGamma_one, ← ambientPuiseuxGamma_zsmul, mul_one]

/-- In any Puiseux ambient `A`, an element `γ ∈ Γ` lies in the divisible hull `ℚ ⊗ Γ(ℂ((t)))` iff
`γ = ambientPuiseuxGamma A q` for some `q : ℚ`. -/
theorem mem_divisibleHull_laurentGamma_iff_exists_rat (A : PuiseuxAmbient)
    (γ : Values.Gamma (M := A.N)) :
    (∃ n : ℕ, n ≠ 0 ∧ γ ^ n ∈ (puiseuxPaperGround A).gamma) ↔
      ∃ q : ℚ, γ = ambientPuiseuxGamma A q := by
  have hgam : (puiseuxPaperGround A).gamma = Subgroup.zpowers (puiseuxKummerGround A).tGamma :=
    (puiseuxKummerGround A).gamma_eq_zpowers
  rw [hgam]
  constructor
  · rintro ⟨n, hn, hpow⟩
    obtain ⟨z, hz⟩ := hpow
    refine ⟨(z : ℚ) / n, ?_⟩
    apply eq_of_pow_eq_pow hn
    rw [← hz, ← ambientPuiseuxGamma_nsmul]
    have hmul : (n : ℚ) * ((z : ℚ) / n) = (z : ℚ) * 1 := by
      have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
    rw [hmul, ambientPuiseuxGamma_zsmul, ambientPuiseuxGamma_one]
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, q.den_nz, ⟨q.num, (ambientPuiseuxGamma_pow_denom A q).symm⟩⟩

end PuiseuxRationalGamma

/-! #### C-minimality near zero for definable subsets of `VF` -/

section NearZero

/-- Every ball in an `ACVF` model with compatible valuation `v : Valuation (VF U) G` either
contains all nonzero points of sufficiently small valuation or omits all nonzero points of
sufficiently small valuation. -/
theorem isBall_contains_or_omits_near_zero {U : Type} [LRV.Structure U] [hU : U ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF U) G)
    (hv : ∀ x y : VF U, VFValued.predV x y ↔ v x ≤ v y)
    {b : Set U} (hb : SpecialTransformations.Milestone0.IsBall b) :
    ∃ γ : G, 0 < γ ∧
      ((∀ x : VF U, x ≠ 0 → v x < γ → x.val ∈ b) ∨
        (∀ x : VF U, x ≠ 0 → v x < γ → x.val ∉ b)) := by
  rcases hb with rfl | ⟨a, t, haVF, htRV, ht0, rfl⟩ | (⟨a, t, haVF, htRV, ht0, rfl⟩ | ⟨a, haVF, rfl⟩)
  · -- b = VF
    exact ⟨1, zero_lt_one, Or.inl (fun x _ _ => x.property)⟩
  · -- b = closed ball {x ∈ VF | iLe t (iRv (x - a))}
    let a' : VF U := ⟨a, haVF⟩
    obtain ⟨r, hr⟩ := CanonicalRV.encodedRv_surjective (⟨t, htRV⟩ : CanonicalRV.RVSort U)
    have hrval : iRv r.val = t := congrArg Subtype.val hr
    have hr0 : r ≠ 0 := fun h0 => ht0 (hrval.symm.trans (h0 ▸ RVCalc.rv_zero_eq hU))
    have hvr_pos : 0 < v r := lt_of_le_of_ne zero_le (Ne.symm (v.ne_zero_iff.mpr hr0))
    have hmem (x : VF U) : x.val ∈ {y : U | iVF y ∧ iLe t (iRv (iVFAdd y (iVFNeg a)))} ↔
        v (x - a') ≤ v r := by
      simp only [Set.mem_ofPred_eq, x.property, true_and]
      have hsub : iVFAdd x.val (iVFNeg a) = (x - a').val := rfl
      rw [hsub, ← hrval]
      exact hv (x - a') r
    rcases le_or_gt (v a') (v r) with hle | hgt
    · refine ⟨v r, hvr_pos, Or.inl fun x _ hxv => (hmem x).mpr ?_⟩
      have htri : v (x - a') ≤ max (v x) (v (-a')) := v.map_add x (-a')
      rw [Valuation.map_neg] at htri
      exact htri.trans (max_le hxv.le hle)
    · have hva_pos : 0 < v a' := lt_trans hvr_pos hgt
      refine ⟨v a', hva_pos, Or.inr fun x _ hxv hxm => ?_⟩
      have hle' := (hmem x).mp hxm
      have heq : v (x - a') = v a' := by
        have h1 : v (-a' + x) = v (-a') := v.map_add_eq_of_lt_left (by rwa [Valuation.map_neg])
        rw [Valuation.map_neg] at h1
        simpa only [neg_add_eq_sub] using h1
      exact not_lt_of_ge hle' (heq ▸ hgt)
  · -- b = open ball {x ∈ VF | iLe t (iRv (x - a)) ∧ ¬ iLe (iRv (x - a)) t}
    let a' : VF U := ⟨a, haVF⟩
    obtain ⟨r, hr⟩ := CanonicalRV.encodedRv_surjective (⟨t, htRV⟩ : CanonicalRV.RVSort U)
    have hrval : iRv r.val = t := congrArg Subtype.val hr
    have hr0 : r ≠ 0 := fun h0 => ht0 (hrval.symm.trans (h0 ▸ RVCalc.rv_zero_eq hU))
    have hvr_pos : 0 < v r := lt_of_le_of_ne zero_le (Ne.symm (v.ne_zero_iff.mpr hr0))
    have hmem (x : VF U) : x.val ∈ {y : U | iVF y ∧ iLe t (iRv (iVFAdd y (iVFNeg a))) ∧
          ¬ iLe (iRv (iVFAdd y (iVFNeg a))) t} ↔ v (x - a') < v r := by
      simp only [Set.mem_ofPred_eq, x.property, true_and]
      have hsub : iVFAdd x.val (iVFNeg a) = (x - a').val := rfl
      rw [hsub, ← hrval]
      have h1 : iLe (iRv r.val) (iRv (x - a').val) ↔ v (x - a') ≤ v r := hv (x - a') r
      have h2 : iLe (iRv (x - a').val) (iRv r.val) ↔ v r ≤ v (x - a') := hv r (x - a')
      rw [h1, h2, lt_iff_le_not_ge]
    rcases lt_or_ge (v a') (v r) with hlt | hge
    · refine ⟨v r, hvr_pos, Or.inl fun x _ hxv => (hmem x).mpr ?_⟩
      have htri : v (x - a') ≤ max (v x) (v (-a')) := v.map_add x (-a')
      rw [Valuation.map_neg] at htri
      exact lt_of_le_of_lt htri (max_lt hxv hlt)
    · have hva_pos : 0 < v a' := lt_of_lt_of_le hvr_pos hge
      refine ⟨v a', hva_pos, Or.inr fun x _ hxv hxm => ?_⟩
      have hlt' := (hmem x).mp hxm
      have heq : v (x - a') = v a' := by
        have h1 : v (-a' + x) = v (-a') := v.map_add_eq_of_lt_left (by rwa [Valuation.map_neg])
        rw [Valuation.map_neg] at h1
        simpa only [neg_add_eq_sub] using h1
      exact not_le_of_gt (heq ▸ hlt') hge
  · -- b = point {a}
    let a' : VF U := ⟨a, haVF⟩
    by_cases ha0 : a' = 0
    · refine ⟨1, zero_lt_one, Or.inr fun x hx0 _ hxm => ?_⟩
      have hxa : x = a' := Subtype.ext hxm.2
      exact hx0 (hxa.trans ha0)
    · have hva_pos : 0 < v a' := lt_of_le_of_ne zero_le (Ne.symm (v.ne_zero_iff.mpr ha0))
      refine ⟨v a', hva_pos, Or.inr fun x _ hxv hxm => ?_⟩
      have hxa : x = a' := Subtype.ext hxm.2
      exact lt_irrefl (v a') (hxa ▸ hxv)

/-- For every finite Boolean combination `s` of balls in an `ACVF` model, there exists `γ > 0`
such that `s` either contains or is disjoint from `{x ≠ 0 | v x < γ}`. -/
theorem isBoolComb_balls_contains_or_omits_near_zero {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF]
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF U) G)
    (hv : ∀ x y : VF U, VFValued.predV x y ↔ v x ≤ v y)
    {s : Set U} (hs : SpecialTransformations.Milestone0.IsBoolComb {b | SpecialTransformations.Milestone0.IsBall b} s) :
    ∃ γ : G, 0 < γ ∧
      ((∀ x : VF U, x ≠ 0 → v x < γ → x.val ∈ s) ∨
        (∀ x : VF U, x ≠ 0 → v x < γ → x.val ∉ s)) := by
  induction hs with
  | basic hb => exact isBall_contains_or_omits_near_zero v hv hb
  | univ => exact ⟨1, zero_lt_one, Or.inl fun _ _ _ => Set.mem_univ _⟩
  | compl _ ih =>
    obtain ⟨γ, hγ, hin | hout⟩ := ih
    · exact ⟨γ, hγ, Or.inr fun x hx hxv hx' => hx' (hin x hx hxv)⟩
    · exact ⟨γ, hγ, Or.inl fun x hx hxv => hout x hx hxv⟩
  | union _ _ ih₁ ih₂ =>
    obtain ⟨γ₁, hγ₁, h₁⟩ := ih₁
    obtain ⟨γ₂, hγ₂, h₂⟩ := ih₂
    refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
    rcases h₁ with hin₁ | hout₁
    · exact Or.inl fun x hx hxv => Or.inl (hin₁ x hx (lt_of_lt_of_le hxv (min_le_left _ _)))
    · rcases h₂ with hin₂ | hout₂
      · exact Or.inl fun x hx hxv => Or.inr (hin₂ x hx (lt_of_lt_of_le hxv (min_le_right _ _)))
      · exact Or.inr fun x hx hxv hxU => by
          rcases hxU with h | h
          · exact hout₁ x hx (lt_of_lt_of_le hxv (min_le_left _ _)) h
          · exact hout₂ x hx (lt_of_lt_of_le hxv (min_le_right _ _)) h

end NearZero

/-! #### Nonnegative elements and squares in `RealPuiseux` -/

section RealPuiseuxSquares

/-- Nonnegativity in the ordered real Puiseux field `ℝ⟨⟨t⟩⟩`: `y = 0` or its leading coefficient
is positive (`0 < y.leadingCoeff`). -/
def realPuiseuxNonneg (y : RealPuiseux) : Prop :=
  y = 0 ∨ 0 < (y : HahnSeries ℚ ℝ).leadingCoeff

/-- The valuation ring `O(ℝ⟨⟨t⟩⟩)` is henselian directly on `RealPuiseux` (using `PuiseuxAmbient`
transport or direct finite-level lift). Here we lift `X^2 - (1 + u)` directly in `PowerSeries ℝ`
for `u` of positive order! -/
theorem realPuiseux_exists_sq_one_add_of_orderTop_pos (u : RealPuiseux)
    (hu : (0 : WithTop ℚ) < (u : HahnSeries ℚ ℝ).orderTop) :
    ∃ w : RealPuiseux, w ^ 2 = 1 + u := by
  obtain ⟨N, hN, g, hg⟩ := puiseuxSeries_finite_level u
  have hneg_g : ∀ z : ℤ, z ≤ 0 → g.coeff z = 0 := by
    intro z hz
    have hqz : rationalExponentMap N z ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hz) (Nat.cast_nonneg N)
    have hc : (laurentToRational hN g).coeff (rationalExponentMap N z) = g.coeff z :=
      HahnSeries.embDomain_coeff
    rw [← hc, hg]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hqz) hu)
  let F : PowerSeries ℝ := PowerSeries.mk fun n : ℕ => g.coeff n
  have hFg : HahnSeries.ofPowerSeries ℤ ℝ F = g := by
    ext z
    cases z with
    | ofNat n =>
      change (HahnSeries.ofPowerSeries ℤ ℝ F).coeff (n : ℤ) = g.coeff (n : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    | negSucc n =>
      rw [hneg_g (Int.negSucc n) (Int.negSucc_lt_zero n).le]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨m, hm⟩
      exact (Int.negSucc_lt_zero n).not_ge (hm ▸ Int.natCast_nonneg m)
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    exact hneg_g 0 (le_refl 0)
  let p : Polynomial (PowerSeries ℝ) := Polynomial.X ^ 2 - Polynomial.C (1 + F)
  have hp_monic : p.Monic := by
    dsimp only [p]
    refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2) ?_
    calc (Polynomial.C (1 + F)).degree ≤ 0 := Polynomial.degree_C_le
      _ < (Polynomial.X ^ 2 : Polynomial (PowerSeries ℝ)).degree := by
        rw [Polynomial.degree_X_pow]; decide
  have hp1 : p.eval 1 ∈ IsLocalRing.maximalIdeal (PowerSeries ℝ) := by
    rw [powerSeries_mem_maximalIdeal_iff]
    dsimp only [p]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      one_pow, sub_add_cancel_left, map_neg, hF0, neg_zero]
  have hp'1 : IsUnit (p.derivative.eval 1) := by
    have hderiv : p.derivative = Polynomial.C (2 : PowerSeries ℝ) * Polynomial.X := by
      dsimp only [p]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [map_ofNat]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let _ : HenselianLocalRing (PowerSeries ℝ) := powerSeries_henselianLocalRing ℝ
  obtain ⟨W, hWp, _⟩ := HenselianLocalRing.is_henselian p hp_monic 1 hp1 hp'1
  have hWsq : W ^ 2 = 1 + F := by
    have hWp' : p.eval W = 0 := hWp
    dsimp only [p] at hWp'
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hWp'
    exact sub_eq_zero.mp hWp'
  refine ⟨laurentToPuiseux hN (HahnSeries.ofPowerSeries ℤ ℝ W), ?_⟩
  rw [← map_pow, ← map_pow, hWsq, map_add, map_one, map_add, map_one, hFg]
  congr 1
  exact Subtype.ext hg

/-- An element of `RealPuiseux = ℝ⟨⟨t⟩⟩` is a square iff it is nonnegative (`y = 0` or its
leading coefficient is positive). -/
theorem realPuiseux_isSquare_iff_nonneg (y : RealPuiseux) :
    (∃ x : RealPuiseux, x ^ 2 = y) ↔ realPuiseuxNonneg y := by
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x = 0
    · left; rw [hx, zero_pow (by omega)]
    · right
      have hx' : (x : HahnSeries ℚ ℝ) ≠ 0 := fun h => hx (Subtype.ext h)
      have hsq : ((x ^ 2 : RealPuiseux) : HahnSeries ℚ ℝ) = (x : HahnSeries ℚ ℝ) * (x : HahnSeries ℚ ℝ) := by
        rw [sq]; rfl
      rw [hsq, HahnSeries.leadingCoeff_mul]
      exact mul_self_pos.mpr (HahnSeries.leadingCoeff_ne_zero.mpr hx')
  · rintro (rfl | hpos)
    · exact ⟨0, by simp⟩
    · set q : ℚ := (y : HahnSeries ℚ ℝ).order
      set c : ℝ := (y : HahnSeries ℚ ℝ).leadingCoeff
      have hc0 : c ≠ 0 := ne_of_gt hpos
      have hy0 : (y : HahnSeries ℚ ℝ) ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp hc0
      let m : RealPuiseux := puiseuxMonomial q c
      have hm0 : m ≠ 0 := fun h => hc0 (by
        have h' := congrArg (fun s : RealPuiseux => (s : HahnSeries ℚ ℝ).coeff q) h
        simpa only [m, puiseuxMonomial_coe, coeff_single_same, Subfield.coe_zero, coeff_zero] using h')
      let u : RealPuiseux := m⁻¹ * y - 1
      have hmy : m * (1 + u) = y := by
        dsimp only [u]
        rw [add_sub_cancel, mul_inv_cancel_left₀ hm0]
      have hu_pos : (0 : WithTop ℚ) < (u : HahnSeries ℚ ℝ).orderTop := by
        have hmu : (m : HahnSeries ℚ ℝ) * (u : HahnSeries ℚ ℝ) = (y : HahnSeries ℚ ℝ) - (m : HahnSeries ℚ ℝ) := by
          have : m * u = y - m := by
            dsimp only [u]; rw [mul_sub, mul_inv_cancel_left₀ hm0, mul_one]
          exact congrArg Subtype.val this
        have hord_m : (m : HahnSeries ℚ ℝ).orderTop = (q : WithTop ℚ) := by
          change (HahnSeries.single q c).orderTop = (q : WithTop ℚ)
          exact HahnSeries.orderTop_single hc0
        have hord_sub : (q : WithTop ℚ) < ((y : HahnSeries ℚ ℝ) - (m : HahnSeries ℚ ℝ)).orderTop := by
          by_cases h0 : (y : HahnSeries ℚ ℝ) - (m : HahnSeries ℚ ℝ) = 0
          · rw [h0, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top q
          · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, WithTop.coe_lt_coe]
            by_contra hle
            have hle' := not_lt.mp hle
            set r := ((y : HahnSeries ℚ ℝ) - (m : HahnSeries ℚ ℝ)).order
            have hr_ne : ((y : HahnSeries ℚ ℝ) - (m : HahnSeries ℚ ℝ)).coeff r ≠ 0 := by
              rw [← HahnSeries.leadingCoeff_eq]
              exact HahnSeries.leadingCoeff_ne_zero.mpr h0
            apply hr_ne
            rw [HahnSeries.coeff_sub]
            rcases lt_or_eq_of_le hle' with hlt | heq
            · have hy_r : (y : HahnSeries ℚ ℝ).coeff r = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_orderTop
                  (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy0]; exact WithTop.coe_lt_coe.mpr hlt)
              have hm_r : (m : HahnSeries ℚ ℝ).coeff r = 0 := by
                change (HahnSeries.single q c).coeff r = 0
                exact HahnSeries.coeff_single_of_ne (ne_of_lt hlt)
              rw [hy_r, hm_r, sub_self]
            · rw [heq]
              have hy_q : (y : HahnSeries ℚ ℝ).coeff q = c := HahnSeries.leadingCoeff_eq.symm
              have hm_q : (m : HahnSeries ℚ ℝ).coeff q = c := HahnSeries.coeff_single_same q c
              rw [hy_q, hm_q, sub_self]
        rw [← hmu, HahnSeries.orderTop_mul, hord_m] at hord_sub
        cases h : (u : HahnSeries ℚ ℝ).orderTop with
        | top => exact WithTop.coe_lt_top 0
        | coe a =>
          rw [h, ← WithTop.coe_add, WithTop.coe_lt_coe] at hord_sub
          exact WithTop.coe_lt_coe.mpr (by linarith)
      obtain ⟨w, hw⟩ := realPuiseux_exists_sq_one_add_of_orderTop_pos u hu_pos
      let s : RealPuiseux := puiseuxMonomial (q / 2) (Real.sqrt c)
      have hs2 : s ^ 2 = m := by
        apply Subtype.ext
        change (HahnSeries.single (q / 2) (Real.sqrt c)) ^ 2 = HahnSeries.single q c
        rw [sq, HahnSeries.single_mul_single, add_halves, Real.mul_self_sqrt (le_of_lt hpos)]
      refine ⟨s * w, ?_⟩
      rw [mul_pow, hs2, hw, hmy]

end RealPuiseuxSquares

end Trace

/-! ### Concrete substructures `M = ℂ((t))` and `M = puR` in any Puiseux ambient -/

section ConcreteSubstructures

/-- `M = puR = ℝ⟨⟨t⟩⟩` as a `TraceSubstructure` over `S = ℝ((t))` in any Puiseux ambient `A`,
built from `ambientRealPuiseuxSubfield A` and `ambientRealLaurentSubfield_le_realPuiseux A`. -/
def realPuiseuxTraceSubstructure (A : PuiseuxAmbient) :
    TraceSubstructure (realLaurentPaperGround A) :=
  TraceSubstructure.ofSubfield (realLaurentPaperGround A)
    (ambientRealPuiseuxSubfield A) (ambientRealLaurentSubfield_le_realPuiseux A)

/-- `M = puR = ℝ⟨⟨t⟩⟩` as a `HenselianSubstructure` over `S = ℝ((t))` in any Puiseux ambient `A`. -/
def realPuiseuxHenselianSubstructure (A : PuiseuxAmbient) :
    HenselianSubstructure (realLaurentPaperGround A) where
  __ := realPuiseuxTraceSubstructure A
  henselian := Trace.ambientRealPuiseux_henselian A
    Values.presentationValuation Values.presentation_compatible

/-- `M = puR = ℝ⟨⟨t⟩⟩` as a `HenselianSubstructure` over `closedRealLaurentKummerGround`
in the concrete closed Puiseux ambient `DiamondIntegral.Section8.Closed.ambient`. -/
def closedRealPuiseuxHenselianSubstructure :
    HenselianSubstructure closedRealLaurentKummerGround.toPaperGround :=
  realPuiseuxHenselianSubstructure DiamondIntegral.Section8.Closed.ambient

/-- `M = ℂ((t))` as a `TraceSubstructure` over `S = ℝ((t))` in any Puiseux ambient `A`. -/
def complexLaurentTraceSubstructure (A : PuiseuxAmbient) :
    TraceSubstructure (realLaurentPaperGround A) :=
  TraceSubstructure.ofSubfield (realLaurentPaperGround A)
    (ambientComplexLaurentSubfield A) (ambientRealLaurentSubfield_le_complexLaurent A)

/-- `M = ℂ((t))` as a `HenselianSubstructure` over `S = ℝ((t))` in any Puiseux ambient `A`. -/
def complexLaurentHenselianSubstructure (A : PuiseuxAmbient) :
    HenselianSubstructure (realLaurentPaperGround A) where
  __ := complexLaurentTraceSubstructure A
  henselian := ambientLaurent_henselian A
    Values.presentationValuation Values.presentation_compatible

/-- `M = ℂ((t))` as a `HenselianSubstructure` over `closedRealLaurentKummerGround` in the concrete
closed Puiseux ambient `DiamondIntegral.Section8.Closed.ambient`. -/
def closedComplexLaurentHenselianSubstructure :
    HenselianSubstructure closedRealLaurentKummerGround.toPaperGround :=
  complexLaurentHenselianSubstructure DiamondIntegral.Section8.Closed.ambient

/-- `M = ℂ((t))` as a `HenselianSubstructure` over `closedPuiseuxPaperGround` (`S = M = ℂ((t))`). -/
def closedPuiseuxSelfHenselianSubstructure :
    HenselianSubstructure closedPuiseuxPaperGround :=
  PaperGround.selfHenselianSubstructure closedPuiseuxPaperGround

end ConcreteSubstructures

/-! ### Part 2 (Item 1): Traces `X(M)`, QF-definability in `M`, and `f : X → Γ` into `ℚ ⊗ Γ(M)` -/

section TracesAndGammaMaps

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- The `M`-rational points `VF(M)^n` inside `VF(U)^n`. -/
def TraceSubstructure.vfPoints (M : TraceSubstructure P) (n : ℕ) : Set (Fin n → VF U) :=
  {x | ∀ i, (x i).val ∈ M.sub}

/-- The `M`-rational points `RV(M)^m` inside `RV(U)^m`. -/
def TraceSubstructure.rvPoints (M : TraceSubstructure P) (m : ℕ) : Set (Fin m → CanonicalRV.RVSort U) :=
  {t | ∀ j, (t j).val ∈ M.sub}

/-- The `M`-rational points `VF(M)^n × RV(M)^m` inside `VF(U)^n × RV(U)^m`. -/
def TraceSubstructure.mixedPoints (M : TraceSubstructure P) (n m : ℕ) :
    Set (DiamondIntegral.Section2.Mixed U n m) :=
  {q | (∀ i, (q.1 i).val ∈ M.sub) ∧ (∀ j, (q.2 j).val ∈ M.sub)}

/-- The `M`-rational points `Γ(M)^k` inside `Γ(U)^k`. -/
def TraceSubstructure.gammaPoints (M : TraceSubstructure P) (k : ℕ) :
    Set (Fin k → Values.Gamma (M := U)) :=
  {g | ∀ i, g i ∈ M.gamma}

/-- **Trace of a definable set `X ⊆ VF^n × RV^m` in `M`**.

Defined as `X ∩ M.mixedPoints n m`. -/
def TraceSubstructure.trace (M : TraceSubstructure P) {n m : ℕ}
    (X : Set (DiamondIntegral.Section2.Mixed U n m)) :
    Set (DiamondIntegral.Section2.Mixed U n m) :=
  X ∩ M.mixedPoints n m

/-- Trace of a set `X ⊆ VF^n` in `M`: `X(M) = X ∩ VF(M)^n`. -/
def TraceSubstructure.vfTrace (M : TraceSubstructure P) {n : ℕ} (X : Set (Fin n → VF U)) :
    Set (Fin n → VF U) :=
  X ∩ M.vfPoints n

/-- Trace of a set `X ⊆ RV^m` in `M`: `X(M) = X ∩ RV(M)^m`. -/
def TraceSubstructure.rvTrace (M : TraceSubstructure P) {m : ℕ}
    (X : Set (Fin m → CanonicalRV.RVSort U)) : Set (Fin m → CanonicalRV.RVSort U) :=
  X ∩ M.rvPoints m

/-- Trace of a set `X ⊆ Γ^k` in `M`: `X(M) = X ∩ Γ(M)^k`. -/
def TraceSubstructure.gammaTrace (M : TraceSubstructure P) {k : ℕ}
    (X : Set (Fin k → Values.Gamma (M := U))) : Set (Fin k → Values.Gamma (M := U)) :=
  X ∩ M.gammaPoints k

/-- **Quantifier-free definability of traces (`M`-constructible sets)**.

For any `S`-definable subset `X ⊆ VF^n × RV^m` (encoded as a `GammaGroundDefSet` over `P.B_Γ`,
equivalently `rawMixedSpace.Definable P.S`), there is a quantifier-free `LRV`-formula `ψ` with
parameters in `P.S ⊆ M` whose realization in the substructure `M.sub` cuts out the raw code set of
the trace `X(M)` (restricted to tuples of `M`-points of the appropriate sorts). -/
theorem trace_isQF_definable_in_sub (M : TraceSubstructure P) {n m : ℕ}
    (X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n m)) :
    ∃ (k : ℕ) (p : Fin k → M.sub) (ψ : LRV.BoundedFormula (Fin k) (n + m)),
      ψ.IsQF ∧
      (∀ i, (p i).val ∈ P.S) ∧
      ∀ (x : Fin n → VF U) (t : Fin m → CanonicalRV.RVSort U)
        (hx : ∀ i, (x i).val ∈ M.sub) (ht : ∀ j, (t j).val ∈ M.sub),
        (x, t) ∈ M.trace X.carrier ↔
          ψ.Realize p (Fin.append (fun i => ⟨(x i).val, hx i⟩) (fun j => ⟨(t j).val, ht j⟩)) := by
  have hreal : (P.S : Set U).Definable LRV ((rawMixedSpace (M := U) n m).preimage X.carrier) :=
    Trace.gammaGroundDefinable_to_real P X.definable
  let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  have hfin : (P.S : Set U).Definable LRV
      ((fun z : Fin (n + m) → U => z ∘ e.symm) ⁻¹' (rawMixedSpace (M := U) n m).preimage X.carrier) :=
    hreal.preimage_comp e.symm
  obtain ⟨B, hBS, hB⟩ := Set.definable_iff_finitely_definable.mp hfin
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hB
  let eqv : ↥B ≃ Fin B.card := Finset.equivFin B
  let pM : Fin B.card → M.sub := fun i => ⟨(eqv.symm i).val, M.S_le (hBS (eqv.symm i).property)⟩
  let pU : Fin B.card → U := fun i => (pM i).val
  let χ' : LRV.BoundedFormula (Fin B.card) (n + m) :=
    BoundedFormula.relabel
      (Sum.elim (fun b : ↥B => Sum.inl (eqv b)) (fun j : Fin (n + m) => Sum.inr (Fin.castAdd 0 j)))
      φ
  obtain ⟨ψ, hψqf, hψeq⟩ := LocalAssembly.fullQE (Fin B.card) (n + m) χ'
  refine ⟨B.card, pM, ψ, hψqf, fun i => hBS (eqv.symm i).property, fun x t hx ht => ?_⟩
  let wM : Fin (n + m) → M.sub := Fin.append (fun i => ⟨(x i).val, hx i⟩) (fun j => ⟨(t j).val, ht j⟩)
  let wU : Fin (n + m) → U := fun i => (wM i).val
  have hsub_real : ψ.Realize pM wM ↔ ψ.Realize pU wU := by
    have hp : (M.sub.subtype : M.sub → U) ∘ pM = pU := rfl
    have hw : (M.sub.subtype : M.sub → U) ∘ wM = wU := rfl
    rw [← hp, ← hw]
    exact (hψqf.realize_embedding M.sub.subtype).symm
  rw [hsub_real]
  have hcan : U ⊨ CanonicalTheory.CanonicalACVF :=
    CanonicalTheory.model_CanonicalACVF_iff.mpr ⟨inferInstance, P.hc⟩
  rw [(hψeq U hcan pU wU).symm]
  have hχ' : χ'.Realize pU wU ↔ φ.Realize (Sum.elim (Subtype.val : ↥B → U) wU) := by
    dsimp only [χ']
    rw [BoundedFormula.realize_relabel]
    have h1 : (wU ∘ Fin.natAdd (n + m + 0) : Fin 0 → U) = default := funext fun i => i.elim0
    have h2 : (Sum.elim pU (wU ∘ Fin.castAdd 0) ∘
        Sum.elim (fun b : ↥B => Sum.inl (eqv b)) (fun j : Fin (n + m) => Sum.inr (Fin.castAdd 0 j))) =
        Sum.elim (Subtype.val : ↥B → U) wU := by
      funext a
      cases a with
      | inl b => simp [pU, pM]
      | inr j => rfl
    rw [h1, h2]
    rfl
  rw [hχ']
  have hφw : φ.Realize (Sum.elim (Subtype.val : ↥B → U) wU) ↔
      wU ∘ e.symm ∈ (rawMixedSpace (M := U) n m).preimage X.carrier := by
    have h := congrArg (fun s : Set (Fin (n + m) → U) => wU ∈ s) hφ
    exact (Iff.of_eq h).symm
  rw [hφw]
  have hwU_eq : wU ∘ e.symm = mixedValues (x, t) := by
    funext idx
    cases idx with
    | inl i =>
      change wU (finSumFinEquiv (Sum.inl i)) = (x i).val
      simp [wU, wM, finSumFinEquiv_apply_left, Fin.append_left]
    | inr j =>
      change wU (finSumFinEquiv (Sum.inr j)) = (t j).val
      simp [wU, wM, finSumFinEquiv_apply_right, Fin.append_right]
  rw [hwU_eq]
  change ((x, t) ∈ X.carrier ∧ (x, t) ∈ M.mixedPoints n m) ↔
    ∃ hdom : mixedValues (x, t) ∈ (rawMixedSpace (M := U) n m).domain,
      (rawMixedSpace (M := U) n m).decode ⟨mixedValues (x, t), hdom⟩ ∈ X.carrier
  rw [and_iff_left ⟨hx, ht⟩]
  constructor
  · intro hX
    exact ⟨mixedValues_mem_domain (x, t), by rw [decode_mixedValues]; exact hX⟩
  · rintro ⟨hdom, hdec⟩
    rwa [decode_mixedValues] at hdec

/-- The divisible hull `ℚ ⊗ Γ(M)` of `M.gamma` inside `Γ(U)` (written multiplicatively:
`γ ∈ M.divisibleHull ↔ ∃ d : ℕ, d ≠ 0 ∧ γ ^ d ∈ M.gamma`). -/
def TraceSubstructure.divisibleHull (M : TraceSubstructure P) :
    Subgroup (Values.Gamma (M := U)) where
  carrier := {γ | ∃ d : ℕ, d ≠ 0 ∧ γ ^ d ∈ M.gamma}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    rw [mul_pow, pow_mul, mul_comm m n, pow_mul]
    exact M.gamma.mul_mem (M.gamma.pow_mem hx n) (M.gamma.pow_mem hy m)
  inv_mem' := by
    rintro x ⟨m, hm, hx⟩
    refine ⟨m, hm, ?_⟩
    rw [inv_pow]
    exact M.gamma.inv_mem hx

theorem TraceSubstructure.mem_divisibleHull_iff (M : TraceSubstructure P)
    (γ : Values.Gamma (M := U)) :
    γ ∈ M.divisibleHull ↔ ∃ d : ℕ, d ≠ 0 ∧ γ ^ d ∈ M.gamma := Iff.rfl

theorem TraceSubstructure.gamma_le_divisibleHull (M : TraceSubstructure P) :
    M.gamma ≤ M.divisibleHull :=
  fun _ h => ⟨1, one_ne_zero, by simpa using h⟩

/-- **Image of a trace under a definable function into `Γ` lies in the divisible hull `ℚ ⊗ Γ(M)`**.

Formalized in `TraceSubstructure P` (without assuming henselianity), with `Γ` written
multiplicatively (`M.divisibleHull` = `{γ ∈ Γ(U) | ∃ d : ℕ, d ≠ 0 ∧ γ ^ d ∈ M.gamma}`). -/
theorem gammaMap_image_trace_subset_divisibleHull (M : TraceSubstructure P) {n m : ℕ}
    (X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n m))
    (f : GammaGroundMap X (GammaGroundDefSet.univ P.hc P.B_Γ (volumeGammaSpace P.hc)))
    (a : X) (ha : a.val ∈ M.mixedPoints n m) :
    (f a).val ∈ M.divisibleHull := by
  set γ : Values.Gamma (M := U) := (f a).val
  have hG : (P.S : Set U).Definable LRV
      (((rawMixedSpace (M := U) n m).prod (volumeGammaSpace P.hc)).preimage
        {z | ∃ u : X, u.val = z.1 ∧ (f u).val = z.2}) :=
    Trace.gammaGroundDefinable_to_real P f.graph_definable
  have hG_M : (M.sub : Set U).Definable LRV
      (((rawMixedSpace (M := U) n m).prod (volumeGammaSpace P.hc)).preimage
        {z | ∃ u : X, u.val = z.1 ∧ (f u).val = z.2}) :=
    hG.mono M.S_subset
  have haM : ∀ i : Fin n ⊕ Fin m, mixedValues a.val i ∈ (M.sub : Set U) := by
    intro i
    cases i with
    | inl j => exact ha.1 j
    | inr j => exact ha.2 j
  let F : (Fin 1 → U) → (Fin n ⊕ Fin m) ⊕ Fin 1 → U := fun z => Sum.elim (mixedValues a.val) z
  have hF : (M.sub : Set U).DefinableMap LRV F := by
    intro idx
    cases idx with
    | inl i => exact LRV.definableFun_const (Fin 1) (haM i)
    | inr j => exact Set.DefinableFun.proj LRV
  have hpull : (M.sub : Set U).Definable LRV
      {z : Fin 1 → U | z 0 ∈ Values.gammaPullback {γ}} := by
    have hEq : {z : Fin 1 → U | z 0 ∈ Values.gammaPullback {γ}} =
        F ⁻¹' (((rawMixedSpace (M := U) n m).prod (volumeGammaSpace P.hc)).preimage
          {z | ∃ u : X, u.val = z.1 ∧ (f u).val = z.2}) := by
      ext z
      change z 0 ∈ Values.gammaPullback {γ} ↔
        ∃ hdom : F z ∈ ((rawMixedSpace (M := U) n m).prod (volumeGammaSpace P.hc)).domain,
          ∃ u : X, u.val = (((rawMixedSpace (M := U) n m).prod (volumeGammaSpace P.hc)).decode ⟨F z, hdom⟩).1 ∧
            (f u).val = (((rawMixedSpace (M := U) n m).prod (volumeGammaSpace P.hc)).decode ⟨F z, hdom⟩).2
      constructor
      · intro hz
        obtain ⟨u, hu, huv⟩ := (mem_gammaPullback_singleton_iff γ (z 0)).mp hz
        have hzdom : z ∈ (volumeGammaSpace P.hc).domain := by
          refine ⟨?_, ?_⟩
          · rw [← hu]; exact u.val.property
          · rw [← hu]; intro h0; exact u.property (Subtype.ext h0)
        have hdom : F z ∈ ((rawMixedSpace (M := U) n m).prod (volumeGammaSpace P.hc)).domain :=
          ⟨mixedValues_mem_domain a.val, hzdom⟩
        refine ⟨hdom, a, ?_, ?_⟩
        · exact (decode_mixedValues a.val).symm
        · change γ = Values.gammaOf ⟨z 0, hzdom.1⟩ hzdom.2
          rw [← huv]
          apply Subtype.ext
          have : (⟨z 0, hzdom.1⟩ : CanonicalRV.RVSort U) = u.val := Subtype.ext hu.symm
          change (rvFiniteValue u).val = Values.vrv ⟨z 0, hzdom.1⟩
          rw [this]
          rfl
      · rintro ⟨hdom, u, hu, hfu⟩
        have hdom2 : z ∈ (volumeGammaSpace P.hc).domain := hdom.2
        have hua : u = a := by
          apply Subtype.ext
          exact hu.trans (decode_mixedValues a.val)
        subst hua
        have hval : γ = Values.gammaOf ⟨z 0, hdom2.1⟩ hdom2.2 := hfu
        have hrv : iRV (z 0) := hdom2.1
        have hnz : z 0 ≠ iRVZero := hdom2.2
        refine ⟨hrv, hnz, ?_⟩
        exact Set.mem_singleton_iff.mpr (Subtype.ext (congrArg Subtype.val hval.symm))
    rw [hEq]
    exact hG_M.preimage_map hF
  let V : Set U := vfFieldNames M.field
  have hV : ∀ x ∈ V, iVF x := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hMsub : (M.sub : Set U) ⊆ algebraicClosureSet V := by
    intro x hx
    obtain ⟨σ, hd⟩ := M.fieldBase.definable_over_fieldNames x hx
    exact ⟨σ, hd.algebraic⟩
  have hnt : ∃ x : vfAlgebraicClosureField V, x ≠ 0 ∧ P.v x.val ≠ 1 := by
    obtain ⟨a₀, ha₀0, ha₀v⟩ := M.hnt
    have haV : a₀.val.val ∈ V := ⟨a₀.val, a₀.property, rfl⟩
    have haAlg : a₀.val ∈ vfAlgebraicClosureField V :=
      (mem_vfAlgebraicClosureField V a₀.val).mpr
        (definableClosureAt_of_mem (σ := .vf) haV a₀.val.property).algebraic
    refine ⟨⟨a₀.val, haAlg⟩, ?_, ha₀v⟩
    intro he
    exact ha₀0 (Subtype.ext (congrArg (fun x : vfAlgebraicClosureField V => x.val) he))
  obtain ⟨d, hd, c, hcField, hc0, hpow⟩ :=
    DiamondIntegral.Section3.remark_3_14 P.hc P.h00 P.v P.hv V (M.sub : Set U)
      hV hMsub hnt γ hpull
  have hsub : vfParameterField V ≤ M.field := by
    apply Subfield.closure_le.mpr
    rintro x ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = x) ▸ hy
  have hcM : c ∈ M.field := hsub hcField
  refine ⟨d, hd, ?_⟩
  refine ⟨Units.mk0 ⟨c, hcM⟩ (fun h => hc0 (congrArg Subtype.val h)), ?_⟩
  apply Subtype.ext
  rw [vfFieldGammaMap_val]
  exact hpow.symm

/-- **Example `M = ℂ((t))` (definable values in `Γ` equal `ℚ`)**.

Formalized in the concrete Puiseux ambient `DiamondIntegral.Section8.Closed.ambient` over
`closedPuiseuxPaperGround` (`M = ℂ((t))`): `Γ(ℂ((t))) = Subgroup.zpowers (v(t)) ≅ ℤ`, and an
element `γ ∈ Γ` is `ℂ((t))`-definable iff `γ ∈ ℚ ⊗ Γ(ℂ((t)))`, equivalently iff
`γ = ambientPuiseuxGamma q` for a unique `q : ℚ`. -/
theorem complexLaurent_gamma_definable_iff_rational
    (γ : Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N)) :
    GammaParameters.GammaDefinableClosureAtBase closedPuiseuxPaperGround.BT γ ↔
      ∃ q : ℚ, γ = Trace.ambientPuiseuxGamma DiamondIntegral.Section8.Closed.ambient q :=
  (remark_2_1_divisibleHull closedPuiseuxPaperGround γ).trans
    (Trace.mem_divisibleHull_laurentGamma_iff_exists_rat DiamondIntegral.Section8.Closed.ambient γ)

/-- **Example showing `f(X(M))` need not lie in `Γ(M)` (for `M = ℂ((t))` over `S = ℝ((t))`)**.

In `closedRealLaurentKummerGround` (`S = ℝ((t))`) with `M = ℂ((t))`
(`closedComplexLaurentHenselianSubstructure`), take `X = {(x, ·) ∈ VF^1 × RV^0 | x ≠ 0}` and
`f : X → Γ` sending `x ↦ (1/2) v(x)` (the unique `γ ∈ Γ` with `γ^2 = v(x)`). Then `f` is
`S`-definable, `t ∈ X(M)`, `f(t) = v(t^{1/2}) ∈ ℚ ⊗ Γ(M)`, and `f(t) ∉ Γ(M)`. -/
theorem exists_gammaMap_image_trace_not_subset_gamma :
    let P := closedRealLaurentKummerGround.toPaperGround
    let M := closedComplexLaurentHenselianSubstructure.toTraceSubstructure
    ∃ (X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := DiamondIntegral.Section8.Closed.ambient.N) 1 0))
      (f : GammaGroundMap X (GammaGroundDefSet.univ P.hc P.B_Γ (volumeGammaSpace P.hc)))
      (a : X),
      a.val ∈ M.mixedPoints 1 0 ∧ (f a).val ∉ M.gamma := by
  let A := DiamondIntegral.Section8.Closed.ambient
  let P := closedRealLaurentKummerGround.toPaperGround
  let M := closedComplexLaurentHenselianSubstructure.toTraceSubstructure
  -- Define X = {(x, ·) ∈ VF^1 × RV^0 | x 0 ≠ 0}.
  have hXdef_vf : (P.S : Set A.N).Definable LRV
      ((rawVFSpace (M := A.N) 1).preimage {x : Fin 1 → VF A.N | x 0 ≠ 0}) := by
    have hdom := (rawVFSpace (M := A.N) 1).definable_domain (P.S : Set A.N)
    have h0 : (P.S : Set A.N).DefinableFun LRV (fun _ : Fin 1 → A.N => Transfer.iVFZero (M := A.N)) :=
      (Set.DefinableFun.of_empty (M := A.N) (A := (P.S : Set A.N))
        (Set.DefinableFun.fun_symbol (M := A.N) (L := LRV) Fn.vfZero)).comp (fun i : Fin 0 => i.elim0)
    have hne : (P.S : Set A.N).Definable LRV {z : Fin 1 → A.N | z 0 ≠ Transfer.iVFZero} := by
      simpa only [Set.compl_ofPred] using ((Set.DefinableFun.proj LRV (i := (0 : Fin 1))).ofPred_eq h0).compl
    have hEq : (rawVFSpace (M := A.N) 1).preimage {x : Fin 1 → VF A.N | x 0 ≠ 0} =
        (rawVFSpace (M := A.N) 1).domain ∩ {z : Fin 1 → A.N | z 0 ≠ Transfer.iVFZero} := by
      ext z
      constructor
      · rintro ⟨hz, hxz⟩
        refine ⟨hz, ?_⟩
        change z (0 : Fin 1) ≠ Transfer.iVFZero
        rw [← Integral.rawVFSpace1_decode_zero z hz]
        exact fun h => hxz (Subtype.ext h)
      · rintro ⟨hz, hz0⟩
        refine ⟨hz, fun h => hz0 ?_⟩
        rw [← Integral.rawVFSpace1_decode_zero z hz, h]
        rfl
    change (P.S : Set A.N).Definable LRV ((rawVFSpace (M := A.N) 1).preimage {x : Fin 1 → VF A.N | x 0 ≠ 0})
    rw [hEq]
    exact hdom.inter hne
  let Xvf : GammaGroundDefSet P.hc P.B_Γ (rawVFSpace (M := A.N) 1) :=
    ⟨{x | x 0 ≠ 0}, GammaGroundDefinable.of_real (B := P.B_Γ) hXdef_vf⟩
  let X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := A.N) 1 0) :=
    Xvf.prod (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace (M := A.N) 0))
  -- For every nonzero x ∈ VF A.N, there is a unique γ ∈ Gamma with γ^2 = vfGammaOfNeZero x hx.
  have hex_sqrt : ∀ (x : VF A.N) (hx : x ≠ 0),
      ∃! γ : Values.Gamma (M := A.N), γ ^ 2 = Trace.vfGammaOfNeZero x hx := by
    intro x hx
    letI : IsAlgClosed (VF A.N) := VFAlgClosed.isAlgClosed_vfType
    let poly : Polynomial (VF A.N) := Polynomial.X ^ 2 - Polynomial.C x
    have hdeg : poly.degree ≠ 0 := by
      dsimp only [poly]
      have h2 : (Polynomial.X ^ 2 : Polynomial (VF A.N)).degree = 2 := Polynomial.degree_X_pow 2
      have hC : (Polynomial.C x : Polynomial (VF A.N)).degree < (Polynomial.X ^ 2 : Polynomial (VF A.N)).degree :=
        lt_of_le_of_lt Polynomial.degree_C_le (by rw [h2]; decide)
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hC, h2]
      decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root poly hdeg
    have hysq : y * y = x := by
      have hy' : poly.eval y = 0 := hy
      dsimp only [poly] at hy'
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sq] at hy'
      exact sub_eq_zero.mp hy'
    have hy0 : y ≠ 0 := fun h => hx (by rw [← hysq, h, zero_mul])
    have hySqGam : (Trace.vfGammaOfNeZero y hy0) ^ 2 = Trace.vfGammaOfNeZero x hx := by
      rw [sq, ← Trace.vfGammaOfNeZero_mul y y hy0 hy0]
      apply Subtype.ext
      simp only [Trace.vfGammaOfNeZero_val, hysq]
    refine ⟨Trace.vfGammaOfNeZero y hy0, hySqGam, fun γ hγ => ?_⟩
    exact Trace.eq_of_pow_eq_pow (n := 2) (by omega) (hγ.trans hySqGam.symm)
  let fGam : X → Values.Gamma (M := A.N) :=
    fun a => Classical.choose (hex_sqrt (a.val.1 0) a.property.1)
  let fFun : X → GammaGroundDefSet.univ P.hc P.B_Γ (volumeGammaSpace P.hc) :=
    fun a => ⟨fGam a, Set.mem_univ _⟩
  have hfSq : ∀ a : X, (fGam a) ^ 2 = Trace.vfGammaOfNeZero (a.val.1 0) a.property.1 :=
    fun a => (Classical.choose_spec (hex_sqrt (a.val.1 0) a.property.1)).1
  have hfGraph : GammaGroundDefinable P.hc P.B_Γ
      ((rawMixedSpace (M := A.N) 1 0).prod (volumeGammaSpace P.hc))
      {z | ∃ a : X, a.val = z.1 ∧ (fFun a).val = z.2} := by
    apply GammaGroundDefinable.of_real (B := P.B_Γ)
    let Q := (rawMixedSpace (M := A.N) 1 0).prod (volumeGammaSpace P.hc)
    have hdom := Q.definable_domain (P.S : Set A.N)
    have hXpre := (Trace.gammaGroundDefinable_to_real P X.definable).preimage_comp
      (Sum.inl : (rawMixedSpace (M := A.N) 1 0).Index → Q.Index)
    let idxGam : Q.Index := Sum.inr (0 : Fin 1)
    let idxVf : Q.Index := Sum.inl (Sum.inl (0 : Fin 1))
    let fSqRV : (Q.Index → A.N) → A.N := fun z =>
      Structure.funMap (L := LRV) Fn.rvMul ![z idxGam, z idxGam]
    let fVfRV : (Q.Index → A.N) → A.N := fun z => iRv (z idxVf)
    have hfSqRV : (P.S : Set A.N).DefinableFun LRV fSqRV :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := A.N) (L := LRV) Fn.rvMul)).comp
        (fun i => by fin_cases i <;> exact Set.DefinableFun.proj LRV)
    have hfVfRV : (P.S : Set A.N).DefinableFun LRV fVfRV :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := A.N) (L := LRV) Fn.rvMap)).comp
        (fun i => by fin_cases i; exact Set.DefinableFun.proj LRV)
    have hrel_le : (P.S : Set A.N).Definable LRV {w : Fin 2 → A.N | iLe (w 0) (w 1)} := by
      refine Set.definable_iff_exists_formula_sum.mpr
        ⟨BoundedFormula.rel Rel.rvLe (fun i : Fin 2 => Term.var (Sum.inl (Sum.inr i))), ?_⟩
      ext w
      change iLe (w 0) (w 1) ↔
        Structure.RelMap (L := LRV) Rel.rvLe (fun i : Fin 2 => w i)
      have hw : (![w 0, w 1] : Fin 2 → A.N) = fun i : Fin 2 => w i := by
        funext i; fin_cases i <;> rfl
      rw [iLe, hw]
    have hle1 : (P.S : Set A.N).Definable LRV {z : Q.Index → A.N | iLe (fSqRV z) (fVfRV z)} := by
      have hmap : (P.S : Set A.N).DefinableMap LRV (fun z : Q.Index → A.N => ![fSqRV z, fVfRV z]) :=
        fun i => by fin_cases i; exact hfSqRV; exact hfVfRV
      exact hrel_le.preimage_map hmap
    have hle2 : (P.S : Set A.N).Definable LRV {z : Q.Index → A.N | iLe (fVfRV z) (fSqRV z)} := by
      have hmap : (P.S : Set A.N).DefinableMap LRV (fun z : Q.Index → A.N => ![fVfRV z, fSqRV z]) :=
        fun i => by fin_cases i; exact hfVfRV; exact hfSqRV
      exact hrel_le.preimage_map hmap
    have hEq : Q.preimage {z | ∃ a : X, a.val = z.1 ∧ (fFun a).val = z.2} =
        Q.domain ∩ (((fun z : Q.Index → A.N => z ∘ Sum.inl) ⁻¹'
          (rawMixedSpace (M := A.N) 1 0).preimage X.carrier) ∩
          ({z : Q.Index → A.N | iLe (fSqRV z) (fVfRV z)} ∩
            {z : Q.Index → A.N | iLe (fVfRV z) (fSqRV z)})) := by
      ext z
      simp only [Space.preimage, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hzdom, a, ha, hfa⟩
        have ha1 : a.val = (rawMixedSpace (M := A.N) 1 0).decode ⟨z ∘ Sum.inl, hzdom.1⟩ := ha
        refine ⟨hzdom, ⟨hzdom.1, ha1 ▸ a.property⟩, ?_⟩
        have hdec1 : ((rawMixedSpace (M := A.N) 1 0).decode ⟨z ∘ Sum.inl, hzdom.1⟩).1 0 = a.val.1 0 :=
          congrFun (congrArg Prod.fst ha1.symm) 0
        have hz0 : z idxVf = (a.val.1 0).val := by
          have h := congrFun (mixedValues_decode (M := A.N) ⟨z ∘ Sum.inl, hzdom.1⟩) (.inl (0 : Fin 1))
          change (((rawMixedSpace (M := A.N) 1 0).decode ⟨z ∘ Sum.inl, hzdom.1⟩).1 0).val = z idxVf at h
          rw [← h, hdec1]
        have hgam : Values.gammaOf ⟨z idxGam, hzdom.2.1⟩ hzdom.2.2 = fGam a := hfa.symm
        have hsq : (Values.gammaOf ⟨z idxGam, hzdom.2.1⟩ hzdom.2.2) ^ 2 =
            Trace.vfGammaOfNeZero (a.val.1 0) a.property.1 := by
          rw [hgam, hfSq a]
        let gRV : CanonicalRV.RVSort A.N := ⟨z idxGam, hzdom.2.1⟩
        have hv_eq : Values.vrv (gRV * gRV) = Values.vrv (rv A.N (a.val.1 0)) := by
          have h1 : Values.vrv (gRV * gRV) =
              ((Values.gammaOf gRV hzdom.2.2) ^ 2).val := by
            rw [sq]
            exact RVOperations.vrv_mul gRV gRV
          have h2 : Values.vrv (rv A.N (a.val.1 0)) =
              (Trace.vfGammaOfNeZero (a.val.1 0) a.property.1).val := rfl
          rw [h1, h2, hsq]
        have hle' : iLe (gRV * gRV).val (rv A.N (a.val.1 0)).val ∧
            iLe (rv A.N (a.val.1 0)).val (gRV * gRV).val :=
          (Values.vrv_eq_iff (gRV * gRV) (rv A.N (a.val.1 0))).mp hv_eq
        have hmul : (gRV * gRV).val = fSqRV z := RVOperations.mul_val gRV gRV
        have hvf : (rv A.N (a.val.1 0)).val = fVfRV z := by
          change iRv (a.val.1 0).val = iRv (z idxVf)
          rw [hz0]
        simpa only [hmul, hvf] using hle'
      · rintro ⟨hzdom, ⟨_, hXmem⟩, hle⟩
        let dec1 := (rawMixedSpace (M := A.N) 1 0).decode ⟨z ∘ Sum.inl, hzdom.1⟩
        let dec2 : Values.Gamma (M := A.N) := (volumeGammaSpace P.hc).decode ⟨z ∘ Sum.inr, hzdom.2⟩
        let a : X := ⟨dec1, hXmem⟩
        refine ⟨hzdom, a, rfl, ?_⟩
        have hz0 : z idxVf = (a.val.1 0).val := by
          have h := congrFun (mixedValues_decode (M := A.N) ⟨z ∘ Sum.inl, hzdom.1⟩) (.inl (0 : Fin 1))
          exact h.symm
        let gRV : CanonicalRV.RVSort A.N := ⟨z idxGam, hzdom.2.1⟩
        have hmul : (gRV * gRV).val = fSqRV z := RVOperations.mul_val gRV gRV
        have hvf : (rv A.N (a.val.1 0)).val = fVfRV z := by
          change iRv (a.val.1 0).val = iRv (z idxVf)
          rw [hz0]
        have hle' : Values.sameValue (gRV * gRV) (rv A.N (a.val.1 0)) := by
          change iLe (gRV * gRV).val (rv A.N (a.val.1 0)).val ∧
            iLe (rv A.N (a.val.1 0)).val (gRV * gRV).val
          simpa only [hmul, hvf] using hle
        have hv_eq : Values.vrv (gRV * gRV) = Values.vrv (rv A.N (a.val.1 0)) :=
          (Values.vrv_eq_iff (gRV * gRV) (rv A.N (a.val.1 0))).mpr hle'
        have hsq : dec2 ^ 2 = Trace.vfGammaOfNeZero (a.val.1 0) a.property.1 := by
          apply Subtype.ext
          rw [sq]
          have h1 : (dec2 * dec2).val = Values.vrv (gRV * gRV) := (RVOperations.vrv_mul gRV gRV).symm
          have h2 : Values.vrv (rv A.N (a.val.1 0)) =
              (Trace.vfGammaOfNeZero (a.val.1 0) a.property.1).val := rfl
          exact h1.trans (hv_eq.trans h2)
        exact ((Classical.choose_spec (hex_sqrt (a.val.1 0) a.property.1)).2 dec2 hsq).symm
    change (P.S : Set A.N).Definable LRV (Q.preimage {z | ∃ a : X, a.val = z.1 ∧ (fFun a).val = z.2})
    rw [hEq]
    exact hdom.inter (hXpre.inter (hle1.inter hle2))
  let f : GammaGroundMap X (GammaGroundDefSet.univ P.hc P.B_Γ (volumeGammaSpace P.hc)) :=
    ⟨fFun, hfGraph⟩
  -- Evaluate f at the uniformizer t ∈ X(ℂ((t))).
  let tVF : VF A.N := closedRealLaurentKummerGround.uniformizer.val
  have ht0 : tVF ≠ 0 := fun h =>
    closedRealLaurentKummerGround.uniformizer_ne_zero (Subtype.ext h)
  let a : X := ⟨(fun _ => tVF, Fin.elim0), ⟨ht0, Set.mem_univ _⟩⟩
  have haM : a.val ∈ M.mixedPoints 1 0 := by
    refine ⟨fun _ => ?_, fun j => j.elim0⟩
    have hmem : tVF ∈ M.field :=
      ambientRealLaurentSubfield_le_complexLaurent A closedRealLaurentKummerGround.uniformizer.property
    exact (M.fieldBase.mem_iff tVF).mp hmem
  refine ⟨X, f, a, haM, ?_⟩
  intro hmem
  have hsq : (fGam a) ^ 2 = (puiseuxKummerGround A).tGamma := by
    have h1 : (fGam a) ^ 2 = Trace.vfGammaOfNeZero tVF ht0 := hfSq a
    rw [h1]
    apply Subtype.ext
    have ht_eq : tVF = (puiseuxKummerGround A).uniformizer.val :=
      realLaurentKummerGround_uniformizer_eq_complex A
    change Values.vfValueHom tVF = Values.vfValueHom (puiseuxKummerGround A).uniformizer.val
    rw [ht_eq]
  have hhalf : fGam a = Trace.ambientPuiseuxGamma A ((1 : ℚ) / 2) := by
    apply Trace.eq_of_pow_eq_pow (n := 2) (by omega)
    rw [hsq, ← Trace.ambientPuiseuxGamma_nsmul]
    have h1 : ((2 : ℕ) : ℚ) * ((1 : ℚ) / 2) = 1 := by norm_num
    rw [h1, Trace.ambientPuiseuxGamma_one]
  have hmem' : Trace.ambientPuiseuxGamma A ((1 : ℚ) / 2) ∈ (puiseuxPaperGround A).gamma := by
    rw [← hhalf]
    exact hmem
  obtain ⟨z, hz⟩ := (Trace.ambientPuiseuxGamma_mem_laurentGamma_iff A ((1 : ℚ) / 2)).mp hmem'
  have h2z : (2 * z : ℚ) = 1 := by linarith
  have h2zi : (2 * z : ℤ) = 1 := by exact_mod_cast h2z
  omega

end TracesAndGammaMaps

/-! ### Part 3 (Item 2): Henselianity ↔ `dcl M = M` + nontrivial `Γ(M)`, functional closedness,
and the `M = puR`, `f(x) = x^2` non-constructibility example -/

section HenselianAndFunctionalClosedness

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- **[Forey–Yin, Lemma 2.11] (general VF-generated substructure form)**.

Because Mathlib's `HenselianLocalRing` holds vacuously for trivially valued fields (`O = VF`),
the paper's convention that a valued field has nontrivial valuation is stated explicitly here as
`Nontrivial (vfFieldGamma B.field)`. When `M` contains `S` (`TraceSubstructure P`), nontriviality
of `Γ(M)` is automatic from `Γ(S)`, giving `henselian_iff_dcl_closed_and_nontrivial_gamma`. -/
theorem henselian_and_nontrivial_gamma_iff_dcl_closed (P : PaperGround U)
    (sub : LRV.Substructure U) (B : VFGeneratedFieldBase sub) :
    (HenselianLocalRing (P.v.comap B.field.subtype).valuationSubring ∧
      Nontrivial (vfFieldGamma B.field)) ↔
      (definableClosure (sub : Set U) = (sub : Set U) ∧
        Nontrivial (vfFieldGamma B.field)) := by
  have hnt_of_nontriv : Nontrivial (vfFieldGamma B.field) →
      ∃ a : B.field, a ≠ 0 ∧ P.v a.val ≠ 1 := by
    intro hnt
    obtain ⟨⟨γ₁, hγ₁⟩, ⟨γ₂, hγ₂⟩, hne⟩ := hnt
    have hex : ∃ γ ∈ vfFieldGamma B.field, γ ≠ 1 := by
      by_cases h1 : γ₁ = 1
      · refine ⟨γ₂, hγ₂, fun h2 => hne (Subtype.ext (h1.trans h2.symm))⟩
      · exact ⟨γ₁, hγ₁, h1⟩
    obtain ⟨γ, ⟨u, rfl⟩, hne1⟩ := hex
    refine ⟨(u : B.field), u.ne_zero, fun hv1 => hne1 ?_⟩
    apply Subtype.ext
    rw [vfFieldGammaMap_val]
    have hveq : P.v ((u : B.field) : VF U) = P.v (1 : VF U) := by rw [hv1, map_one]
    exact ((vfValue_eq_iff P.v P.hv ((u : B.field) : VF U) 1).mpr hveq).trans Values.vf_value_one
  constructor
  · rintro ⟨hH, hnt⟩
    exact ⟨(DiamondIntegral.Section2.lemma_2_11 P.v P.hv P.hc P.h00 sub B
      (hnt_of_nontriv hnt)).mpr hH, hnt⟩
  · rintro ⟨hdcl, hnt⟩
    exact ⟨(DiamondIntegral.Section2.lemma_2_11 P.v P.hv P.hc P.h00 sub B
      (hnt_of_nontriv hnt)).mp hdcl, hnt⟩

/-- **[Forey–Yin, Lemma 2.11] (for `M : TraceSubstructure P`, containing `S`)**.

For any `M : TraceSubstructure P`, `(VF(M), 𝒪(M))` is henselian if and only if
`definableClosure M = M` and `M.gamma` is nontrivial. -/
theorem henselian_iff_dcl_closed_and_nontrivial_gamma (M : TraceSubstructure P) :
    HenselianLocalRing (P.v.comap M.field.subtype).valuationSubring ↔
      definableClosure (M.sub : Set U) = (M.sub : Set U) ∧ Nontrivial M.gamma := by
  have hiff := henselian_and_nontrivial_gamma_iff_dcl_closed P M.sub M.fieldBase
  have hnt := M.nontrivial_gamma
  tauto

/-- For a henselian substructure `M : HenselianSubstructure P`, `dcl(M) = M`. -/
theorem HenselianSubstructure.dcl_closed (M : HenselianSubstructure P) :
    definableClosure (M.sub : Set U) = (M.sub : Set U) :=
  ((henselian_iff_dcl_closed_and_nontrivial_gamma M.toTraceSubstructure).mp M.henselian).1

/-- For a henselian substructure `M`, `M.sub` satisfies `DclClosed` (every `M`-definable singleton
lies in `M`). -/
theorem HenselianSubstructure.dclClosed (M : HenselianSubstructure P) :
    SpecialTransformations.Section6.DclClosed (L := LRV) (M.sub : Set U) := by
  intro b hb
  have hd : b ∈ definableClosure (M.sub : Set U) :=
    (mem_definableClosure_iff_raw P.hc (M.sub : Set U) b).mpr hb
  exact M.dcl_closed ▸ hd

/-- **Functional closedness (model-theoretic `Set.Definable` form)**.

For any henselian substructure `M : HenselianSubstructure P`, `(M.sub : Set U)` is functionally
closed in the sense of `SpecialTransformations.Section6.FunctionallyClosed`, deduced from
`M.dclClosed`. -/
theorem HenselianSubstructure.functionallyClosed (M : HenselianSubstructure P) :
    SpecialTransformations.Section6.FunctionallyClosed (L := LRV) (M.sub : Set U) :=
  SpecialTransformations.Section6.functionallyClosed_of_dclClosed M.dclClosed

/-- **Functional closedness for `GammaGroundMap` between mixed `VF^n × RV^m` spaces**.

For any `GammaGroundMap f : X → Y` between definable mixed sets over `P`, if `a ∈ X` has all
coordinates in `M`, then `(f a).val` also has all coordinates in `M`. -/
theorem HenselianSubstructure.map_mixed_mem_trace (M : HenselianSubstructure P)
    {n₁ m₁ n₂ m₂ : ℕ}
    {X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₁ m₁)}
    {Y : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₂ m₂)}
    (f : GammaGroundMap X Y) (a : X) (ha : a.val ∈ M.mixedPoints n₁ m₁) :
    (f a).val ∈ M.mixedPoints n₂ m₂ := by
  have ha' : ∀ i : (rawMixedSpace (M := U) n₁ m₁).Index, mixedValues a.val i ∈ (M.sub : Set U) :=
    fun i => match i with | .inl j => ha.1 j | .inr j => ha.2 j
  have hres := Trace.gammaGroundMap_preserves_substructure P M.S_subset M.functionallyClosed
    (Q := rawMixedSpace (M := U) n₁ m₁) (R := rawMixedSpace (M := U) n₂ m₂)
    mixedValues mixedValues_mem_domain mixedValues_decode
    mixedValues mixedValues_mem_domain mixedValues_decode
    f a ha'
  exact ⟨fun i => hres (.inl i), fun j => hres (.inr j)⟩

/-- Set-image form of functional closedness on mixed spaces: `f(X(M)) ⊆ Y(M)`. -/
theorem HenselianSubstructure.map_trace_subset (M : HenselianSubstructure P)
    {n₁ m₁ n₂ m₂ : ℕ}
    {X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₁ m₁)}
    {Y : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₂ m₂)}
    (f : GammaGroundMap X Y) :
    (fun a : X => (f a).val) '' {a : X | a.val ∈ M.trace X.carrier} ⊆ M.trace Y.carrier := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨(f a).property, M.map_mixed_mem_trace f a ha.2⟩

/-- Functional closedness for `GammaGroundMap` between `RV` spaces. -/
theorem HenselianSubstructure.map_rv_mem_trace (M : HenselianSubstructure P)
    {m₁ m₂ : ℕ}
    {X : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) m₁)}
    {Y : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) m₂)}
    (f : GammaGroundMap X Y) (a : X) (ha : a.val ∈ M.rvPoints m₁) :
    (f a).val ∈ M.rvPoints m₂ :=
  Trace.gammaGroundMap_preserves_substructure P M.S_subset M.functionallyClosed
    (Q := rawRVSpace (M := U) m₁) (R := rawRVSpace (M := U) m₂)
    rvValues Set.mem_range_self
    (fun c => Space.ofEmbedding_decode rvValues rvValues_injective (rawRVSpace (M := U) m₁).domain_definable c)
    rvValues Set.mem_range_self
    (fun c => Space.ofEmbedding_decode rvValues rvValues_injective (rawRVSpace (M := U) m₂).domain_definable c)
    f a ha

/-- Functional closedness for `GammaGroundMap` between `VF` spaces. -/
theorem HenselianSubstructure.map_vf_mem_trace (M : HenselianSubstructure P)
    {n₁ n₂ : ℕ}
    {X : GammaGroundDefSet P.hc P.B_Γ (rawVFSpace (M := U) n₁)}
    {Y : GammaGroundDefSet P.hc P.B_Γ (rawVFSpace (M := U) n₂)}
    (f : GammaGroundMap X Y) (a : X) (ha : a.val ∈ M.vfPoints n₁) :
    (f a).val ∈ M.vfPoints n₂ :=
  Trace.gammaGroundMap_preserves_substructure P M.S_subset M.functionallyClosed
    (Q := rawVFSpace (M := U) n₁) (R := rawVFSpace (M := U) n₂)
    vfValues Set.mem_range_self
    (fun c => Space.ofEmbedding_decode vfValues vfValues_injective (rawVFSpace (M := U) n₁).domain_definable c)
    vfValues Set.mem_range_self
    (fun c => Space.ofEmbedding_decode vfValues vfValues_injective (rawVFSpace (M := U) n₂).domain_definable c)
    f a ha

/-- **Definable bijections restrict to bijections of traces (mixed `VF^n × RV^m` spaces)**. -/
def HenselianSubstructure.traceEquivOfMixedBijection (M : HenselianSubstructure P)
    {n₁ m₁ n₂ m₂ : ℕ}
    {X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₁ m₁)}
    {Y : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n₂ m₂)}
    (F : GammaGroundBijection X Y) :
    M.trace X.carrier ≃ M.trace Y.carrier where
  toFun a := ⟨(F.map ⟨a.val, a.property.1⟩).val,
    ⟨(F.map ⟨a.val, a.property.1⟩).property, M.map_mixed_mem_trace F.map ⟨a.val, a.property.1⟩ a.property.2⟩⟩
  invFun b := ⟨(F.symm.map ⟨b.val, b.property.1⟩).val,
    ⟨(F.symm.map ⟨b.val, b.property.1⟩).property,
      M.map_mixed_mem_trace F.symm.map ⟨b.val, b.property.1⟩ b.property.2⟩⟩
  left_inv a := by
    apply Subtype.ext
    have h := F.map.inverse_apply F.bijective ⟨a.val, a.property.1⟩
    exact congrArg (Subtype.val : X → _) h
  right_inv b := by
    apply Subtype.ext
    have h := F.map.apply_inverse F.bijective ⟨b.val, b.property.1⟩
    exact congrArg (Subtype.val : Y → _) h

/-- **Definable bijections restrict to bijections of traces (`RV` spaces)**. -/
def HenselianSubstructure.traceEquivOfRVBijection (M : HenselianSubstructure P)
    {m₁ m₂ : ℕ}
    {X : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) m₁)}
    {Y : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) m₂)}
    (F : GammaGroundBijection X Y) :
    M.rvTrace X.carrier ≃ M.rvTrace Y.carrier where
  toFun a := ⟨(F.map ⟨a.val, a.property.1⟩).val,
    ⟨(F.map ⟨a.val, a.property.1⟩).property, M.map_rv_mem_trace F.map ⟨a.val, a.property.1⟩ a.property.2⟩⟩
  invFun b := ⟨(F.symm.map ⟨b.val, b.property.1⟩).val,
    ⟨(F.symm.map ⟨b.val, b.property.1⟩).property,
      M.map_rv_mem_trace F.symm.map ⟨b.val, b.property.1⟩ b.property.2⟩⟩
  left_inv a := by
    apply Subtype.ext
    have h := F.map.inverse_apply F.bijective ⟨a.val, a.property.1⟩
    exact congrArg (Subtype.val : X → _) h
  right_inv b := by
    apply Subtype.ext
    have h := F.map.apply_inverse F.bijective ⟨b.val, b.property.1⟩
    exact congrArg (Subtype.val : Y → _) h

/-- **Every `Γ[k]`-morphism (`GammaGroundGammaHom`) restricts to a bijection of `M`-traces**:
because a `Γ[k]`-morphism admits a definable `RV`-code contraction lift `f : A.codeLift ≃ B.codeLift`,
functional closedness of `M` on `RV`-codes forces `F(A(M)) ⊆ B(M)` and `F⁻¹(B(M)) ⊆ A(M)`. -/
theorem HenselianSubstructure.gammaHom_mem_trace (M : HenselianSubstructure P) {k : ℕ}
    {A B : GammaGroundGammaObject P.hc P.B_Γ k} (F : GammaGroundGammaHom A B)
    (a : A.Carrier) (ha : a.2.val ∈ M.gammaPoints k) :
    (F.bijection.equiv a).2.val ∈ M.gammaPoints k := by
  obtain ⟨f, hf⟩ := F.contraction
  have hcode_exists : ∀ l : Fin k, ∃ t : U, ∃ (htRV : iRV t) (htNe : t ≠ iRVZero), t ∈ M.sub ∧
      Values.gammaOf ⟨t, htRV⟩ htNe = a.2.val l := by
    intro l
    obtain ⟨u, hu⟩ := ha l
    have huM : ((u : M.field) : VF U).val ∈ M.sub := (M.fieldBase.mem_iff _).mp (u : M.field).property
    have hrvM : iRv ((u : M.field) : VF U).val ∈ M.sub :=
      M.sub.fun_mem Fn.rvMap ![((u : M.field) : VF U).val] (by intro j; fin_cases j; exact huM)
    have hrvSort : iRV (iRv ((u : M.field) : VF U).val) := (rv U (u : M.field).val).property
    have hrvNe : iRv ((u : M.field) : VF U).val ≠ iRVZero := by
      intro h0
      exact u.ne_zero (Subtype.ext ((DiamondIntegral.Section2.rv_eq_zero_iff (u : M.field).val).mp (Subtype.ext h0)))
    refine ⟨iRv ((u : M.field) : VF U).val, hrvSort, hrvNe, hrvM, ?_⟩
    apply Subtype.ext
    rw [← hu, vfFieldGammaMap_val]
    rfl
  choose t htRV htNe htM htVal using hcode_exists
  let cVal : Fin k × Fin 1 → U := fun ij => t ij.1
  have hcDom : cVal ∈ ((volumeGammaSpace P.hc).power (Fin k)).domain := fun l => ⟨htRV l, htNe l⟩
  let c : ((volumeGammaSpace P.hc).power (Fin k)).domain := ⟨cVal, hcDom⟩
  have hcDec : ((volumeGammaSpace P.hc).power (Fin k)).decode c = a.2.val := funext htVal
  have hcPiece : c ∈ (A.codeLift.piece a.1).carrier := by
    change ((volumeGammaSpace P.hc).power (Fin k)).decode c ∈ (A.piece a.1).carrier
    rw [hcDec]
    exact a.2.property
  let cA : A.codeLift.Carrier := ⟨a.1, ⟨c, hcPiece⟩⟩
  let dB : B.codeLift.Carrier := f.equiv cA
  have hdecEq : B.decode dB = F.bijection.equiv a := by
    have h := hf cA
    have hAdec : A.decode cA = a := by
      cases a with
      | mk i ga =>
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hcDec))
    rwa [hAdec] at h
  have hdM : ∀ idx : Fin k × Fin 1, dB.2.val.val idx ∈ M.sub := by
    let Q := codeSpace ((volumeGammaSpace P.hc).power (Fin k))
    have hbr : (P.S : Set U).Definable LRV
        ((Q.prod Q).preimage {z | gammaGroundFamilyGraph A.codeLift B.codeLift f.equiv a.1 dB.1 z.1 z.2}) :=
      Trace.gammaGroundDefinable_to_real P (f.definable a.1 dB.1)
    have hbrM : (M.sub : Set U).Definable LRV
        ((Q.prod Q).preimage {z | gammaGroundFamilyGraph A.codeLift B.codeLift f.equiv a.1 dB.1 z.1 z.2}) :=
      hbr.mono M.S_subset
    have hsing : (M.sub : Set U).Definable LRV ({dB.2.val.val} : Set (Fin k × Fin 1 → U)) := by
      apply SpecialTransformations.Section6.singleton_of_unique_relation hbrM cVal (fun ij => htM ij.1) dB.2.val.val
      intro y
      change (∃ hdom : Sum.elim cVal y ∈ (Q.prod Q).domain,
        gammaGroundFamilyGraph A.codeLift B.codeLift f.equiv a.1 dB.1
          ((Q.prod Q).decode ⟨Sum.elim cVal y, hdom⟩).1
          ((Q.prod Q).decode ⟨Sum.elim cVal y, hdom⟩).2) ↔ y = dB.2.val.val
      constructor
      · rintro ⟨hdom, ca, db, hca, hdb, hfeq⟩
        have hca_eq : ca = ⟨c, hcPiece⟩ := by
          apply Subtype.ext; apply Subtype.ext
          exact congrArg Subtype.val hca
        rw [hca_eq] at hfeq
        have hdb_eq : db = dB.2 := by
          have : (⟨dB.1, db⟩ : B.codeLift.Carrier) = dB := hfeq.symm
          exact eq_of_heq (Sigma.mk.inj this).2
        rw [← hdb_eq]
        exact (congrArg (fun x : ((volumeGammaSpace P.hc).power (Fin k)).domain => x.val) hdb).symm
      · rintro rfl
        refine ⟨⟨hcDom, dB.2.val.property⟩, ⟨c, hcPiece⟩, dB.2, Subtype.ext rfl, Subtype.ext rfl, rfl⟩
    intro idx
    exact M.dclClosed _ (SpecialTransformations.Section6.singleton_tuple_coordinates hsing idx)
  intro l
  let idx0 : ((volumeGammaSpace P.hc).power (Fin k)).Index := (l, (0 : Fin 1))
  have hval_l : (F.bijection.equiv a).2.val l =
      Values.gammaOf ⟨dB.2.val.val idx0, (dB.2.val.property l).1⟩ (dB.2.val.property l).2 :=
    congrArg (fun x : B.Carrier => x.2.val l) hdecEq.symm
  rw [hval_l]
  have hrM : dB.2.val.val idx0 ∈ M.sub := hdM (l, (0 : Fin 1))
  obtain ⟨x, hx⟩ := M.rv_surjective_field ⟨dB.2.val.val idx0, (dB.2.val.property l).1⟩ hrM
  have hx0 : x ≠ 0 := by
    intro h0
    apply (dB.2.val.property l).2
    have hrv0 : rv U x.val = rvZero U := by
      have hxval : x.val = 0 := congrArg Subtype.val h0
      rw [hxval]
      exact DiamondIntegral.Section2.rv_zero
    exact congrArg Subtype.val (hx.symm.trans hrv0)
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply Subtype.ext
  rw [vfFieldGammaMap_val]
  change Values.vrv (rv U x.val) = Values.vrv ⟨dB.2.val.val idx0, (dB.2.val.property l).1⟩
  rw [hx]

/-- **C-minimality near `0` for definable subsets of `VF`**.

Formalized for any `P : PaperGround U` and any definable subset `D ⊆ VF U` (over an arbitrary
parameter set `A : Set U`, and in particular for any `GammaGroundDefSet P.hc P.B_Γ (rawVFSpace 1)`). -/
theorem definable_vf_contains_or_omits_near_zero (P : PaperGround U) (A : Set U)
    (D : Set (VF U)) (hD : A.Definable₁ LRV (Subtype.val '' D)) :
    ∃ γ : P.G, 0 < γ ∧
      ((∀ x : VF U, x ≠ 0 → P.v x < γ → x ∈ D) ∨
        (∀ x : VF U, x ≠ 0 → P.v x < γ → x ∉ D)) := by
  have hsub : Subtype.val '' D ⊆ {x : U | sortEval .vf x} := by
    rintro _ ⟨x, _, rfl⟩; exact x.property
  have hAt : DefinableAt A .vf (Subtype.val '' D) := raw_definable_sorted P.hc A _ .vf hD hsub
  have hbool := DiamondIntegral.Section2.c_minimal_ground_base A (Subtype.val '' D) hAt
  obtain ⟨γ, hγ, hnear⟩ := Trace.isBoolComb_balls_contains_or_omits_near_zero P.v P.hv hbool
  have hmem (x : VF U) : x.val ∈ Subtype.val '' D ↔ x ∈ D :=
    ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  refine ⟨γ, hγ, ?_⟩
  rcases hnear with hin | hout
  · exact Or.inl fun x hx0 hxv => (hmem x).mp (hin x hx0 hxv)
  · exact Or.inr fun x hx0 hxv h => hout x hx0 hxv ((hmem x).mpr h)

/-- **Example `M = puR`, `f(x) = x^2` (image equals the set of nonnegative elements)**.

First part: inside `VF(puR)` (transported into `DiamondIntegral.Section8.Closed.ambient.N`), the
image of the squaring map `x ↦ x^2` on `VF(puR)` is precisely the set of nonnegative elements of
`puR` (`y = 0 ∨ 0 < y.leadingCoeff`). -/
theorem realPuiseux_sq_image_eq_nonneg (A : PuiseuxAmbient) (y : RealPuiseux) :
    (∃ x : ambientRealPuiseuxSubfield A, (x.val ^ 2 : VF A.N) = ambientRealPuiseuxHom A y) ↔
      Trace.realPuiseuxNonneg y := by
  rw [← Trace.realPuiseux_isSquare_iff_nonneg y]
  constructor
  · rintro ⟨⟨_, ⟨x, rfl⟩⟩, hsq⟩
    refine ⟨x, (ambientRealPuiseuxHom A).injective ?_⟩
    rw [map_pow]
    exact hsq
  · rintro ⟨x, rfl⟩
    exact ⟨⟨ambientRealPuiseuxHom A x, ⟨x, rfl⟩⟩, (map_pow (ambientRealPuiseuxHom A) x 2).symm⟩

/-- **Example `M = puR`, `f(x) = x^2` (non-constructibility of the image)**.

In `closedRealLaurentKummerGround` with `M = closedRealPuiseuxHenselianSubstructure` (`M = puR`),
the squaring map `f(x) = x^2` on `VF` is a definable `GammaGroundMap` (`rawVFSpace 1 → rawVFSpace 1`),
and there is no `S`-definable (nor `P.B_Γ`-definable, nor even `ℂ⟨⟨t⟩⟩`-definable) subset
`D ⊆ VF U` whose trace `D(puR)` equals the image `{x^2 | x ∈ VF(puR)}`. -/
theorem realPuiseux_sq_image_not_constructible :
    let A := DiamondIntegral.Section8.Closed.ambient
    let P := closedRealLaurentKummerGround.toPaperGround
    let M := closedRealPuiseuxHenselianSubstructure
    ∃ f : GammaGroundMap (GammaGroundDefSet.univ P.hc P.B_Γ (rawVFSpace (M := A.N) 1))
        (GammaGroundDefSet.univ P.hc P.B_Γ (rawVFSpace (M := A.N) 1)),
      (∀ x, (f x).val 0 = (x.val 0) ^ 2) ∧
      ¬ ∃ D : GammaGroundDefSet P.hc P.B_Γ (rawVFSpace (M := A.N) 1),
          M.vfTrace D.carrier = (fun x : Fin 1 → VF A.N => fun _ => (x 0) ^ 2) '' M.vfPoints 1 := by
  let A := DiamondIntegral.Section8.Closed.ambient
  let P := closedRealLaurentKummerGround.toPaperGround
  let M := closedRealPuiseuxHenselianSubstructure
  -- Construct the definable squaring map `x ↦ x^2` on `rawVFSpace 1`.
  let Fcode : (Fin 1 → A.N) → (Fin 1 → A.N) := fun z _ => iVFMul (z 0) (z 0)
  have hFcode : (P.S : Set A.N).DefinableMap LRV Fcode := by
    intro _
    exact (Set.DefinableFun.of_empty (M := A.N) (A := (P.S : Set A.N))
      (Set.DefinableFun.fun_symbol (M := A.N) (L := LRV) Fn.vfMul)).comp
      (fun j => by fin_cases j <;> exact Set.DefinableFun.proj LRV)
  have hFdom : ∀ c : (rawVFSpace (M := A.N) 1).domain, Fcode c.val ∈ (rawVFSpace (M := A.N) 1).domain := by
    intro c
    let x := (rawVFSpace (M := A.N) 1).decode c
    refine ⟨fun _ => (x 0) ^ 2, ?_⟩
    funext i
    have hi := Integral.rawVFSpace1_decode_zero c.val c.property
    change (x 0 ^ 2).val = iVFMul (c.val (0 : Fin 1)) (c.val (0 : Fin 1))
    rw [sq]
    change iVFMul (x 0).val (x 0).val = iVFMul (c.val (0 : Fin 1)) (c.val (0 : Fin 1))
    rw [hi]
  let sqMap : Map (DefSet.univ (rawVFSpace (M := A.N) 1) (P.S : Set A.N))
      (DefSet.univ (rawVFSpace (M := A.N) 1) (P.S : Set A.N)) :=
    Map.ofCodes (DefSet.univ (rawVFSpace (M := A.N) 1) (P.S : Set A.N))
      (fun x _ => (x 0) ^ 2) Fcode hFcode hFdom (fun c => by
        apply vfValues_injective
        funext i
        have hi : i = 0 := Fin.fin_one_eq_zero i
        subst hi
        have h1 := Integral.rawVFSpace1_decode_zero (Fcode c.val) (hFdom c)
        have h2 := Integral.rawVFSpace1_decode_zero c.val c.property
        change (((rawVFSpace (M := A.N) 1).decode ⟨Fcode c.val, hFdom c⟩ : Fin 1 → VF A.N) 0).val =
          (((((rawVFSpace (M := A.N) 1).decode c : Fin 1 → VF A.N) 0) ^ 2 : VF A.N)).val
        rw [h1, sq]
        change iVFMul (c.val (0 : Fin 1)) (c.val (0 : Fin 1)) =
          iVFMul (((rawVFSpace (M := A.N) 1).decode c : Fin 1 → VF A.N) 0).val
            (((rawVFSpace (M := A.N) 1).decode c : Fin 1 → VF A.N) 0).val
        rw [h2])
  let f : GammaGroundMap (GammaGroundDefSet.univ P.hc P.B_Γ (rawVFSpace (M := A.N) 1))
      (GammaGroundDefSet.univ P.hc P.B_Γ (rawVFSpace (M := A.N) 1)) :=
    GammaGroundMap.ofGlobal _ _ sqMap (fun _ => Set.mem_univ _)
  refine ⟨f, fun _ => rfl, ?_⟩
  rintro ⟨D, hD⟩
  -- Pull back `D` along the elementary embedding `A.e : Carrier ↪ₑ[LRV] A.N` into `ℂ⟨⟨t⟩⟩`!
  letI : LRV.Structure Carrier := canonicalInterpret
  letI : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  have hDreal : (P.S : Set A.N).Definable LRV
      ((rawVFSpace (M := A.N) 1).preimage D.carrier : Set (Fin 1 → A.N)) :=
    Trace.gammaGroundDefinable_to_real P D.definable
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hDreal
  -- Every parameter `s ∈ P.S` lies in the range of `A.e : Carrier ↪ₑ[LRV] A.N`.
  have hS_in_range : ∀ s ∈ (P.S : Set A.N), ∃ c : Carrier, A.e c = s := by
    intro s hs
    rcases hs with ⟨a, ⟨g, rfl⟩, rfl⟩ | ⟨_, ⟨a, ⟨g, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨Sum.inl (realLaurentToComplexPuiseux g), rfl⟩
    · refine ⟨Sum.inr (rvOfField (realLaurentToComplexPuiseux g)), ?_⟩
      exact (ambientPuiseux_rv_val A.e (realLaurentToComplexPuiseux g)).symm
  let PS := (P.S : Set A.N)
  choose preS hpreS using fun s : PS => hS_in_range s.val s.property
  let DC : Set Carrier := {x : Carrier | iVF x ∧ φ.Realize (Sum.elim preS (fun _ : Fin 1 => x))}
  have hDC_def : (Set.range preS).Definable₁ LRV DC := by
    let ψ : LRV.Formula (↥(Set.range preS) ⊕ Fin 1) :=
      Formula.relabel (Sum.elim (fun s : PS => Sum.inl ⟨preS s, Set.mem_range_self s⟩) Sum.inr) φ
    have hψ : (Set.range preS).Definable LRV {z : Fin 1 → Carrier | φ.Realize (Sum.elim preS z)} := by
      refine Set.definable_iff_exists_formula_sum.mpr ⟨ψ, ?_⟩
      ext z
      change φ.Realize (Sum.elim preS z) ↔ ψ.Realize (Sum.elim (Subtype.val : ↥(Set.range preS) → Carrier) z)
      dsimp only [ψ]
      rw [Formula.realize_relabel]
      have hc : (Sum.elim (Subtype.val : ↥(Set.range preS) → Carrier) z ∘
          Sum.elim (fun s : PS => Sum.inl ⟨preS s, Set.mem_range_self s⟩) Sum.inr) =
          Sum.elim preS z := by
        funext a; cases a <;> rfl
      rw [hc]
    have hvf : (Set.range preS).Definable LRV {z : Fin 1 → Carrier | iVF (z 0)} :=
      (definableAt_sort (Set.range preS) .vf).raw_definable
    have hEq : {z : Fin 1 → Carrier | z 0 ∈ DC} =
        {z : Fin 1 → Carrier | iVF (z 0)} ∩ {z : Fin 1 → Carrier | φ.Realize (Sum.elim preS z)} := by
      ext z
      have hz : (fun _ : Fin 1 => z 0) = z := funext fun i => by rw [Fin.fin_one_eq_zero i]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, DC, hz]
    change (Set.range preS).Definable LRV {z : Fin 1 → Carrier | z 0 ∈ DC}
    rw [hEq]
    exact hvf.inter hψ
  have hDC_sub : DC ⊆ {x : Carrier | sortEval .vf x} := fun _ hx => hx.1
  have hDC_at : DefinableAt (Set.range preS) .vf DC :=
    raw_definable_sorted (M := Carrier) canonicalInterpret_isCanonical (Set.range preS) DC .vf hDC_def hDC_sub
  have hDC_bool := DiamondIntegral.Section2.c_minimal_ground_base (M := Carrier) (Set.range preS) DC hDC_at
  -- Apply near-zero uniformity inside `Carrier` (`ℂ⟨⟨t⟩⟩`) using `puiseuxValuation ℂ`.
  let vC : Valuation (VF Carrier) (Multiplicative (OrderDual (WithTop ℚ))) :=
    (puiseuxValuation ℂ).comap taggedFieldEquiv.toRingHom
  have hvC : ∀ x y : VF Carrier, VFValued.predV x y ↔ vC x ≤ vC y :=
    fun x y => taggedFieldEquiv_valuation x y
  obtain ⟨γ, hγpos, hnear⟩ := Trace.isBoolComb_balls_contains_or_omits_near_zero vC hvC hDC_bool
  -- Extract a rational exponent `q : ℚ` with `puiseuxValuation ℂ (puiseuxMonomial q 1) < γ`.
  have hγ_ne_top : OrderDual.ofDual (Multiplicative.toAdd γ) ≠ (⊤ : WithTop ℚ) := by
    intro htop
    have hγ0 : γ = 0 := by
      change γ = Multiplicative.ofAdd (OrderDual.toDual (⊤ : WithTop ℚ))
      rw [← htop]
      rfl
    exact ne_of_gt hγpos hγ0
  obtain ⟨q₀, hq₀⟩ := WithTop.ne_top_iff_exists.mp hγ_ne_top
  let q : ℚ := q₀ + 1
  have hq_lt : puiseuxValuation ℂ (puiseuxMonomial q (1 : ℂ)) < γ := by
    have hne : puiseuxMonomial q (1 : ℂ) ≠ 0 := Trace.puiseuxMonomial_one_ne_zero q
    rw [DiamondIntegral.Section8.PuiseuxValues.puiseuxValuation_eq _ hne]
    have hord : ((puiseuxMonomial q (1 : ℂ) : ComplexPuiseux) : HahnSeries ℚ ℂ).order = q := by
      change (HahnSeries.single q (1 : ℂ)).order = q
      exact HahnSeries.order_single one_ne_zero
    rw [hord]
    have hγeq : γ = Multiplicative.ofAdd (OrderDual.toDual (q₀ : WithTop ℚ)) := by
      rw [hq₀]; rfl
    rw [hγeq]
    change (q₀ : WithTop ℚ) < (q : WithTop ℚ)
    exact WithTop.coe_lt_coe.mpr (by dsimp only [q]; linarith)
  -- Helper: membership of `r : RealPuiseux` in `DC` agrees with `ambientRealPuiseuxHom A r ∈ D(puR)`.
  have hmem_iff (r : RealPuiseux) :
      (taggedFieldEquiv.symm (realPuiseuxToComplexPuiseux r) : VF Carrier).val ∈ DC ↔
        Trace.realPuiseuxNonneg r := by
    let pC : ComplexPuiseux := realPuiseuxToComplexPuiseux r
    let xC : VF Carrier := taggedFieldEquiv.symm pC
    have h1 : xC.val ∈ DC ↔ φ.Realize (Sum.elim preS (fun _ : Fin 1 => xC.val)) :=
      ⟨fun h => h.2, fun h => ⟨xC.property, h⟩⟩
    have h2 : φ.Realize (Sum.elim preS (fun _ : Fin 1 => xC.val)) ↔
        φ.Realize (Sum.elim (Subtype.val : PS → A.N) (fun _ : Fin 1 => (ambientRealPuiseuxHom A r).val)) := by
      have hm := A.e.map_formula φ (Sum.elim preS (fun _ : Fin 1 => xC.val))
      have hcomp : A.e ∘ Sum.elim preS (fun _ : Fin 1 => xC.val) =
          Sum.elim (Subtype.val : PS → A.N) (fun _ : Fin 1 => (ambientRealPuiseuxHom A r).val) := by
        funext a
        cases a with
        | inl s => exact hpreS s
        | inr _ => rfl
      rw [hcomp] at hm
      exact hm.symm
    have h3 : φ.Realize (Sum.elim (Subtype.val : PS → A.N) (fun _ : Fin 1 => (ambientRealPuiseuxHom A r).val)) ↔
        (fun _ : Fin 1 => ambientRealPuiseuxHom A r) ∈ M.vfTrace D.carrier := by
      have hmemD : φ.Realize (Sum.elim (Subtype.val : PS → A.N) (fun _ : Fin 1 => (ambientRealPuiseuxHom A r).val)) ↔
          (fun _ : Fin 1 => (ambientRealPuiseuxHom A r).val) ∈ (rawVFSpace (M := A.N) 1).preimage D.carrier := by
        have h := congrArg (fun s : Set (Fin 1 → A.N) => (fun _ : Fin 1 => (ambientRealPuiseuxHom A r).val) ∈ s) hφ
        exact (Iff.of_eq h).symm
      rw [hmemD]
      have hrM : (fun _ : Fin 1 => ambientRealPuiseuxHom A r) ∈ M.vfPoints 1 := fun _ =>
        (M.fieldBase.mem_iff _).mp ⟨r, rfl⟩
      rw [TraceSubstructure.vfTrace, Set.mem_inter_iff, and_iff_left hrM]
      constructor
      · rintro ⟨hdom, hdec⟩
        have hdec_eq : (rawVFSpace (M := A.N) 1).decode ⟨fun _ => (ambientRealPuiseuxHom A r).val, hdom⟩ =
            fun _ => ambientRealPuiseuxHom A r := by
          funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          exact Subtype.ext (Integral.rawVFSpace1_decode_zero _ hdom)
        exact hdec_eq ▸ hdec
      · intro hDm
        have hdom : (fun _ : Fin 1 => (ambientRealPuiseuxHom A r).val) ∈ (rawVFSpace (M := A.N) 1).domain :=
          ⟨fun _ => ambientRealPuiseuxHom A r, rfl⟩
        refine ⟨hdom, ?_⟩
        have hdec_eq : (rawVFSpace (M := A.N) 1).decode ⟨fun _ => (ambientRealPuiseuxHom A r).val, hdom⟩ =
            fun _ => ambientRealPuiseuxHom A r := by
          funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          exact Subtype.ext (Integral.rawVFSpace1_decode_zero _ hdom)
        exact hdec_eq.symm ▸ hDm
    rw [h1, h2, h3, hD]
    rw [← realPuiseux_sq_image_eq_nonneg A r]
    constructor
    · rintro ⟨x, hxM, hxsq⟩
      refine ⟨⟨x 0, (M.fieldBase.mem_iff (x 0)).mpr (hxM 0)⟩, ?_⟩
      exact congrFun hxsq 0
    · rintro ⟨x, hxsq⟩
      refine ⟨fun _ => x.val, fun _ => (M.fieldBase.mem_iff x.val).mp x.property, ?_⟩
      funext i
      exact hxsq
  -- Evaluate at `r₊ = t^q` (nonnegative, nonzero) and `r₋ = -t^q` (negative, nonzero), both of valuation `< γ`!
  let rPos : RealPuiseux := puiseuxMonomial q (1 : ℝ)
  let rNeg : RealPuiseux := puiseuxMonomial q (-1 : ℝ)
  let xPos : VF Carrier := taggedFieldEquiv.symm (realPuiseuxToComplexPuiseux rPos)
  let xNeg : VF Carrier := taggedFieldEquiv.symm (realPuiseuxToComplexPuiseux rNeg)
  have hxPos0 : xPos ≠ 0 := by
    intro h0
    have h1 : realPuiseuxToComplexPuiseux rPos = 0 := by
      have := congrArg taggedFieldEquiv h0
      simpa only [xPos, RingEquiv.apply_symm_apply, map_zero] using this
    have hc := congrArg (fun s : ComplexPuiseux => (s : HahnSeries ℚ ℂ).coeff q) h1
    simp [rPos, realPuiseuxToComplexPuiseux, RealGround.puiseuxMapRingHom_coeff,
      puiseuxMonomial_coe, coeff_single_same] at hc
  have hxNeg0 : xNeg ≠ 0 := by
    intro h0
    have h1 : realPuiseuxToComplexPuiseux rNeg = 0 := by
      have := congrArg taggedFieldEquiv h0
      simpa only [xNeg, RingEquiv.apply_symm_apply, map_zero] using this
    have hc := congrArg (fun s : ComplexPuiseux => (s : HahnSeries ℚ ℂ).coeff q) h1
    simp [rNeg, realPuiseuxToComplexPuiseux, RealGround.puiseuxMapRingHom_coeff,
      puiseuxMonomial_coe, coeff_single_same] at hc
  have hvPos : vC xPos < γ := by
    change puiseuxValuation ℂ (taggedFieldEquiv xPos) < γ
    simpa only [xPos, RingEquiv.apply_symm_apply, rPos, realPuiseuxToComplexPuiseux,
      RealGround.puiseuxMapRingHom_single, map_one] using hq_lt
  have hvNeg : vC xNeg < γ := by
    have hneg_eq : xNeg = -xPos := by
      apply taggedFieldEquiv.injective
      rw [map_neg]
      simp only [xNeg, xPos, RingEquiv.apply_symm_apply, rNeg, rPos, realPuiseuxToComplexPuiseux,
        RealGround.puiseuxMapRingHom_single, map_neg, map_one]
      apply Subtype.ext
      change HahnSeries.single q (-1 : ℂ) = -HahnSeries.single q (1 : ℂ)
      exact HahnSeries.single_neg q 1
    rw [hneg_eq, Valuation.map_neg]
    exact hvPos
  have hPos_in : xPos.val ∈ DC := (hmem_iff rPos).mpr (Or.inr (by
    change 0 < (HahnSeries.single q (1 : ℝ)).leadingCoeff
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_single one_ne_zero, HahnSeries.coeff_single_same]
    exact zero_lt_one))
  have hNeg_out : xNeg.val ∉ DC := by
    rw [hmem_iff rNeg]
    rintro (h0 | hpos)
    · apply hxNeg0
      change taggedFieldEquiv.symm (realPuiseuxToComplexPuiseux rNeg) = 0
      rw [h0, map_zero, map_zero]
    · change 0 < (HahnSeries.single q (-1 : ℝ)).leadingCoeff at hpos
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_single (by norm_num : (-1 : ℝ) ≠ 0),
        HahnSeries.coeff_single_same] at hpos
      linarith
  rcases hnear with hin | hout
  · exact hNeg_out (hin xNeg hxNeg0 hvNeg)
  · exact hout xPos hxPos0 hvPos hPos_in

end HenselianAndFunctionalClosedness

/-! ### Part 4 (Item 3, Definition 3.1): The `M`-constructible categories
`RV_M[k]`, `VF_M`, `VF_M[k]`, `Γ_M[k]`, `RES_M[k]` -/

namespace Trace

section BijectionRestrictions

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- Transport set membership along an equality of sets without requiring motive inference. -/
theorem mem_of_eq {α : Type*} {s t : Set α} (h : s = t) {x : α} (hx : x ∈ s) : x ∈ t := h ▸ hx

/-- Extensionality for sigma types of subtypes `Σ i, P i`. -/
theorem sigma_subtype_ext {ι : Type*} {α : Type*} {Q : ι → Set α}
    {x y : Σ i, Q i} (h₁ : x.1 = y.1) (h₂ : x.2.val = y.2.val) : x = y := by
  cases x with
  | mk i a =>
    cases y with
    | mk j b =>
      dsimp only at h₁ h₂
      subst h₁
      exact congrArg (Sigma.mk i) (Subtype.ext h₂)

/-- Domain restriction of a `GammaGroundBijection` to a definable subset `X ⊆ A`. -/
def gammaGroundBijection_restrictDomain {Sp₁ Sp₂ : Space LRV U}
    {A : GammaGroundDefSet P.hc P.B_Γ Sp₁} {B : GammaGroundDefSet P.hc P.B_Γ Sp₂}
    (F : GammaGroundBijection A B)
    (X : GammaGroundDefSet P.hc P.B_Γ Sp₁) (hX : X.carrier ⊆ A.carrier) :
    GammaGroundBijection X (F.symm.inverseImage X) :=
  (F.symm.restrictTarget X hX).symm

theorem gammaGroundBijection_restrictDomain_apply {Sp₁ Sp₂ : Space LRV U}
    {A : GammaGroundDefSet P.hc P.B_Γ Sp₁} {B : GammaGroundDefSet P.hc P.B_Γ Sp₂}
    (F : GammaGroundBijection A B)
    (X : GammaGroundDefSet P.hc P.B_Γ Sp₁) (hX : X.carrier ⊆ A.carrier) (x : X) :
    ((gammaGroundBijection_restrictDomain F X hX).map x).val =
      (F.map ⟨x.val, hX x.property⟩).val := by
  let G := F.symm.restrictTarget X hX
  have h1 := G.map.apply_inverse G.bijective x
  have h2 : (F.symm.map ⟨(G.symm.map x).val, F.symm.inverseImage_subset X (G.symm.map x).property⟩).val = x.val :=
    congrArg (Subtype.val : X → _) h1
  have h3 : F.symm.map ⟨(G.symm.map x).val, F.symm.inverseImage_subset X (G.symm.map x).property⟩ =
      ⟨x.val, hX x.property⟩ := Subtype.ext h2
  have h4 := congrArg F.map h3
  have h5 := F.map.apply_inverse F.bijective
    ⟨(G.symm.map x).val, F.symm.inverseImage_subset X (G.symm.map x).property⟩
  exact congrArg (Subtype.val : B → _) (h5.symm.trans h4)

/-- General composition of witness bijections over subsets `pts₁, pts₂, pts₃` preserved in both
directions by definable bijections. -/
theorem gammaGroundBijection_compose_witness {Sp₁ Sp₂ Sp₃ : Space LRV U}
    {pts₁ : Set Sp₁.Carrier} {pts₂ : Set Sp₂.Carrier} {pts₃ : Set Sp₃.Carrier}
    {T₁ : Set Sp₁.Carrier} {T₂ : Set Sp₂.Carrier} {T₃ : Set Sp₃.Carrier}
    {U₁ : GammaGroundDefSet P.hc P.B_Γ Sp₁} {V₁ : GammaGroundDefSet P.hc P.B_Γ Sp₂}
    (hU₁ : U₁.carrier ∩ pts₁ = T₁) (hV₁ : V₁.carrier ∩ pts₂ = T₂)
    (F : GammaGroundBijection U₁ V₁)
    (hF_fwd : ∀ a : U₁, a.val ∈ pts₁ → (F.map a).val ∈ pts₂)
    (_ : ∀ b : V₁, b.val ∈ pts₂ → (F.symm.map b).val ∈ pts₁)
    {V₂ : GammaGroundDefSet P.hc P.B_Γ Sp₂} {W₂ : GammaGroundDefSet P.hc P.B_Γ Sp₃}
    (hV₂ : V₂.carrier ∩ pts₂ = T₂) (hW₂ : W₂.carrier ∩ pts₃ = T₃)
    (G : GammaGroundBijection V₂ W₂)
    (_ : ∀ b : V₂, b.val ∈ pts₂ → (G.map b).val ∈ pts₃)
    (hG_bwd : ∀ c : W₂, c.val ∈ pts₃ → (G.symm.map c).val ∈ pts₂) :
    ∃ (U' : GammaGroundDefSet P.hc P.B_Γ Sp₁)
      (W' : GammaGroundDefSet P.hc P.B_Γ Sp₃)
      (hU' : U'.carrier ∩ pts₁ = T₁) (_ : W'.carrier ∩ pts₃ = T₃)
      (H : GammaGroundBijection U' W'),
      ∀ (a : Sp₁.Carrier) (ha : a ∈ T₁),
        let fa := F.map ⟨a, (mem_of_eq hU₁.symm ha).1⟩
        let hfaV₁ : fa.val ∈ V₁.carrier ∩ pts₂ := ⟨fa.property, hF_fwd _ (mem_of_eq hU₁.symm ha).2⟩
        let hfa2 : fa.val ∈ V₂.carrier := (mem_of_eq hV₂.symm (mem_of_eq hV₁ hfaV₁)).1
        (H.map ⟨a, (mem_of_eq hU'.symm ha).1⟩).val = (G.map ⟨fa.val, hfa2⟩).val := by
  let V' : GammaGroundDefSet P.hc P.B_Γ Sp₂ := V₁.inter V₂
  have hV'_sub1 : V'.carrier ⊆ V₁.carrier := fun _ h => h.1
  have hV'_sub2 : V'.carrier ⊆ V₂.carrier := fun _ h => h.2
  let F' : GammaGroundBijection (F.inverseImage V') V' := F.restrictTarget V' hV'_sub1
  let G' : GammaGroundBijection V' (G.symm.inverseImage V') :=
    gammaGroundBijection_restrictDomain G V' hV'_sub2
  let H : GammaGroundBijection (F.inverseImage V') (G.symm.inverseImage V') := G'.comp F'
  have hU' : (F.inverseImage V').carrier ∩ pts₁ = T₁ := by
    ext x
    rw [← hU₁]
    constructor
    · rintro ⟨⟨a, hax, _⟩, hxp⟩
      exact ⟨hax ▸ a.property, hxp⟩
    · rintro ⟨hxU₁, hxp⟩
      have hfx_pts : (F.map ⟨x, hxU₁⟩).val ∈ pts₂ := hF_fwd ⟨x, hxU₁⟩ hxp
      have hfx_T₂ : (F.map ⟨x, hxU₁⟩).val ∈ T₂ := mem_of_eq hV₁ ⟨(F.map ⟨x, hxU₁⟩).property, hfx_pts⟩
      have hfx_V₂ : (F.map ⟨x, hxU₁⟩).val ∈ V₂.carrier := (mem_of_eq hV₂.symm hfx_T₂).1
      exact ⟨⟨⟨x, hxU₁⟩, rfl, (F.map ⟨x, hxU₁⟩).property, hfx_V₂⟩, hxp⟩
  have hW' : (G.symm.inverseImage V').carrier ∩ pts₃ = T₃ := by
    ext z
    rw [← hW₂]
    constructor
    · rintro ⟨⟨c, hcz, _⟩, hzp⟩
      exact ⟨hcz ▸ c.property, hzp⟩
    · rintro ⟨hzW₂, hzp⟩
      have hgz_pts : (G.symm.map ⟨z, hzW₂⟩).val ∈ pts₂ := hG_bwd ⟨z, hzW₂⟩ hzp
      have hgz_T₂ : (G.symm.map ⟨z, hzW₂⟩).val ∈ T₂ := mem_of_eq hV₂ ⟨(G.symm.map ⟨z, hzW₂⟩).property, hgz_pts⟩
      have hgz_V₁ : (G.symm.map ⟨z, hzW₂⟩).val ∈ V₁.carrier := (mem_of_eq hV₁.symm hgz_T₂).1
      exact ⟨⟨⟨z, hzW₂⟩, rfl, hgz_V₁, (G.symm.map ⟨z, hzW₂⟩).property⟩, hzp⟩
  refine ⟨F.inverseImage V', G.symm.inverseImage V', hU', hW', H, ?_⟩
  intro a ha
  change (G'.map (F'.map ⟨a, (mem_of_eq hU'.symm ha).1⟩)).val = _
  rw [gammaGroundBijection_restrictDomain_apply G V' hV'_sub2]
  rfl

/-- Shrinking any witness bijection `F : U₁ ≃ V₁` inside arbitrary ambient definable lifts `U₀, V₀`
with the same traces `T₁, T₂`. -/
theorem gammaGroundBijection_shrink_witness {Sp₁ Sp₂ : Space LRV U}
    {pts₁ : Set Sp₁.Carrier} {pts₂ : Set Sp₂.Carrier}
    {T₁ : Set Sp₁.Carrier} {T₂ : Set Sp₂.Carrier}
    {U₁ U₀ : GammaGroundDefSet P.hc P.B_Γ Sp₁} {V₁ V₀ : GammaGroundDefSet P.hc P.B_Γ Sp₂}
    (hU₁ : U₁.carrier ∩ pts₁ = T₁) (hV₁ : V₁.carrier ∩ pts₂ = T₂)
    (hU₀ : U₀.carrier ∩ pts₁ = T₁) (hV₀ : V₀.carrier ∩ pts₂ = T₂)
    (F : GammaGroundBijection U₁ V₁)
    (hF_fwd : ∀ a : U₁, a.val ∈ pts₁ → (F.map a).val ∈ pts₂)
    (hF_bwd : ∀ b : V₁, b.val ∈ pts₂ → (F.symm.map b).val ∈ pts₁) :
    ∃ (U' : GammaGroundDefSet P.hc P.B_Γ Sp₁)
      (V' : GammaGroundDefSet P.hc P.B_Γ Sp₂)
      (_ : U'.carrier ⊆ U₀.carrier) (_ : V'.carrier ⊆ V₀.carrier)
      (hU'_tr : T₁ ⊆ U'.carrier) (_ : T₂ ⊆ V'.carrier)
      (H : GammaGroundBijection U' V'),
      ∀ (a : Sp₁.Carrier) (ha : a ∈ T₁),
        (H.map ⟨a, hU'_tr ha⟩).val = (F.map ⟨a, (mem_of_eq hU₁.symm ha).1⟩).val := by
  let V₁' : GammaGroundDefSet P.hc P.B_Γ Sp₂ := V₁.inter V₀
  have hV₁'_sub1 : V₁'.carrier ⊆ V₁.carrier := fun _ h => h.1
  have hV₁'_sub0 : V₁'.carrier ⊆ V₀.carrier := fun _ h => h.2
  let F₁ : GammaGroundBijection (F.inverseImage V₁') V₁' := F.restrictTarget V₁' hV₁'_sub1
  let U' : GammaGroundDefSet P.hc P.B_Γ Sp₁ := (F.inverseImage V₁').inter U₀
  have hU'_sub1 : U'.carrier ⊆ (F.inverseImage V₁').carrier := fun _ h => h.1
  have hU'_sub0 : U'.carrier ⊆ U₀.carrier := fun _ h => h.2
  let H : GammaGroundBijection U' (F₁.symm.inverseImage U') :=
    gammaGroundBijection_restrictDomain F₁ U' hU'_sub1
  have hV'_sub0 : (F₁.symm.inverseImage U').carrier ⊆ V₀.carrier :=
    fun _ h => hV₁'_sub0 (F₁.symm.inverseImage_subset U' h)
  have hU'_tr : T₁ ⊆ U'.carrier := by
    intro a ha
    have ha1 := mem_of_eq hU₁.symm ha
    have ha0 := mem_of_eq hU₀.symm ha
    have hfa_pts : (F.map ⟨a, ha1.1⟩).val ∈ pts₂ := hF_fwd ⟨a, ha1.1⟩ ha1.2
    have hfa_T₂ : (F.map ⟨a, ha1.1⟩).val ∈ T₂ := mem_of_eq hV₁ ⟨(F.map ⟨a, ha1.1⟩).property, hfa_pts⟩
    exact ⟨⟨⟨a, ha1.1⟩, rfl, (F.map ⟨a, ha1.1⟩).property, (mem_of_eq hV₀.symm hfa_T₂).1⟩, ha0.1⟩
  have hV'_tr : T₂ ⊆ (F₁.symm.inverseImage U').carrier := by
    intro b hb
    have hb1 := mem_of_eq hV₁.symm hb
    have hb0 := mem_of_eq hV₀.symm hb
    have hfb_pts : (F.symm.map ⟨b, hb1.1⟩).val ∈ pts₁ := hF_bwd ⟨b, hb1.1⟩ hb1.2
    have hfb_T₁ : (F.symm.map ⟨b, hb1.1⟩).val ∈ T₁ :=
      mem_of_eq hU₁ ⟨(F.symm.map ⟨b, hb1.1⟩).property, hfb_pts⟩
    have hfb_inv : (F₁.symm.map ⟨b, hb1.1, hb0.1⟩).val = (F.symm.map ⟨b, hb1.1⟩).val := by
      have h1 := F₁.map.apply_inverse F₁.bijective ⟨b, hb1.1, hb0.1⟩
      have h2 : (F.map ⟨(F₁.symm.map ⟨b, hb1.1, hb0.1⟩).val,
          F.inverseImage_subset V₁' (F₁.symm.map ⟨b, hb1.1, hb0.1⟩).property⟩).val = b :=
        congrArg (Subtype.val : V₁' → _) h1
      have h3 := congrArg F.symm.map (Subtype.ext h2 : F.map _ = ⟨b, hb1.1⟩)
      have h4 := F.map.inverse_apply F.bijective
        ⟨(F₁.symm.map ⟨b, hb1.1, hb0.1⟩).val,
          F.inverseImage_subset V₁' (F₁.symm.map ⟨b, hb1.1, hb0.1⟩).property⟩
      exact congrArg (Subtype.val : U₁ → _) (h4.symm.trans h3)
    refine ⟨⟨b, hb1.1, hb0.1⟩, rfl, ?_⟩
    rw [hfb_inv]
    exact hU'_tr hfb_T₁
  refine ⟨U', F₁.symm.inverseImage U', hU'_sub0, hV'_sub0, hU'_tr, hV'_tr, H, ?_⟩
  intro a ha
  rw [gammaGroundBijection_restrictDomain_apply F₁ U' hU'_sub1]
  rfl

/-- Helper: finite union of `GammaGroundDefinable` sets indexed by a `Finite` type. -/
theorem gammaGroundDefinable_iUnion_finite {Sp : Space LRV U} {ι : Type} [Finite ι]
    {S : ι → Set Sp.Carrier} (h : ∀ i, GammaGroundDefinable P.hc P.B_Γ Sp (S i)) :
    GammaGroundDefinable P.hc P.B_Γ Sp (⋃ i, S i) := by
  letI : Fintype ι := Fintype.ofFinite ι
  have hf : ∀ s : Finset ι, GammaGroundDefinable P.hc P.B_Γ Sp {x | ∃ i ∈ s, x ∈ S i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      apply (GammaGroundDefSet.empty P.hc P.B_Γ Sp).definable.congr
      intro x
      change x ∈ (∅ : Set Sp.Carrier) ↔ _
      simp
    | @insert i s _ ih =>
      apply ((h i).union ih).congr
      intro x; simp
  apply (hf Finset.univ).congr
  intro x; simp

/-- Preimage of a definable sub-family `Y ⊆ B` under a `GammaGroundFamilyBijection`. -/
def gammaGroundFamilyBijection_preimage {Sp₁ Sp₂ : Space LRV U}
    {A : GammaGroundFiniteFamily P.hc P.B_Γ Sp₁} {B : GammaGroundFiniteFamily P.hc P.B_Γ Sp₂}
    (F : GammaGroundFamilyBijection A B)
    (Y : Fin B.tags → GammaGroundDefSet P.hc P.B_Γ Sp₂) :
    Fin A.tags → GammaGroundDefSet P.hc P.B_Γ Sp₁ := fun i =>
  { carrier := {x | ∃ hx : x ∈ (A.piece i).carrier,
      let b := F.equiv ⟨i, ⟨x, hx⟩⟩
      b.2.val ∈ (Y b.1).carrier}
    definable := by
      have hpiece : ∀ j : Fin B.tags, GammaGroundDefinable P.hc P.B_Γ Sp₁
          {x | ∃ y, gammaGroundFamilyGraph A B F.equiv i j x y ∧ y ∈ (Y j).carrier} := by
        intro j
        have hrel : GammaGroundDefinable P.hc P.B_Γ (Sp₁.prod Sp₂)
            {z | gammaGroundFamilyGraph A B F.equiv i j z.1 z.2 ∧ z.2 ∈ (Y j).carrier} :=
          (F.definable i j).inter ((Y j).definable.preimage (universalProductSnd Sp₁ Sp₂ P.B_Γ.real))
        apply (hrel.image (universalProductFst Sp₁ Sp₂ P.B_Γ.real)).congr
        intro x
        constructor
        · rintro ⟨z, hz, hzx⟩
          exact ⟨z.2, hzx ▸ hz.1, hz.2⟩
        · rintro ⟨y, hgr, hy⟩
          exact ⟨(x, y), ⟨hgr, hy⟩, rfl⟩
      apply (gammaGroundDefinable_iUnion_finite hpiece).congr
      intro x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, y, ⟨a, b, rfl, rfl, hab⟩, hy⟩
        refine ⟨a.property, ?_⟩
        change (F.equiv ⟨i, a⟩).2.val ∈ (Y (F.equiv ⟨i, a⟩).1).carrier
        rw [hab]
        exact hy
      · rintro ⟨hx, hmem⟩
        let b := F.equiv ⟨i, ⟨x, hx⟩⟩
        exact ⟨b.1, b.2.val, ⟨⟨x, hx⟩, b.2, rfl, rfl, rfl⟩, hmem⟩ }

/-- Restrict a `GammaGroundFamilyBijection` to a definable target sub-family `Y ⊆ B`. -/
def gammaGroundFamilyBijection_restrictTarget {Sp₁ Sp₂ : Space LRV U}
    {A : GammaGroundFiniteFamily P.hc P.B_Γ Sp₁} {B : GammaGroundFiniteFamily P.hc P.B_Γ Sp₂}
    (F : GammaGroundFamilyBijection A B)
    (Y : Fin B.tags → GammaGroundDefSet P.hc P.B_Γ Sp₂)
    (hY : ∀ j, (Y j).carrier ⊆ (B.piece j).carrier) :
    GammaGroundFamilyBijection ⟨A.tags, gammaGroundFamilyBijection_preimage F Y⟩ ⟨B.tags, Y⟩ where
  equiv :=
    { toFun := fun a =>
        let b := F.equiv ⟨a.1, ⟨a.2.val, a.2.property.1⟩⟩
        ⟨b.1, ⟨b.2.val, a.2.property.2⟩⟩
      invFun := fun b =>
        let a := F.equiv.symm ⟨b.1, ⟨b.2.val, hY b.1 b.2.property⟩⟩
        ⟨a.1, ⟨a.2.val, a.2.property, by
          have h := F.equiv.apply_symm_apply ⟨b.1, ⟨b.2.val, hY b.1 b.2.property⟩⟩
          change (F.equiv a).2.val ∈ (Y (F.equiv a).1).carrier
          rw [h]
          exact b.2.property⟩⟩
      left_inv := fun a => by
        let b := F.equiv ⟨a.1, ⟨a.2.val, a.2.property.1⟩⟩
        have hb : (⟨b.1, ⟨b.2.val, hY b.1 a.2.property.2⟩⟩ : B.Carrier) = b := rfl
        have hinv : F.equiv.symm ⟨b.1, ⟨b.2.val, hY b.1 a.2.property.2⟩⟩ =
            ⟨a.1, ⟨a.2.val, a.2.property.1⟩⟩ := by
          rw [hb]
          exact F.equiv.symm_apply_apply _
        exact sigma_subtype_ext
          (congrArg (Sigma.fst : A.Carrier → Fin A.tags) hinv)
          (congrArg (fun x : A.Carrier => x.2.val) hinv)
      right_inv := fun b => by
        have h := F.equiv.apply_symm_apply ⟨b.1, ⟨b.2.val, hY b.1 b.2.property⟩⟩
        exact sigma_subtype_ext
          (congrArg (Sigma.fst : B.Carrier → Fin B.tags) h)
          (congrArg (fun x : B.Carrier => x.2.val) h) }
  definable := by
    intro i j
    have hsub : GammaGroundDefinable P.hc P.B_Γ (Sp₁.prod Sp₂)
        ({z | gammaGroundFamilyGraph A B F.equiv i j z.1 z.2} ∩
          {z | z.1 ∈ (gammaGroundFamilyBijection_preimage F Y i).carrier} ∩
          {z | z.2 ∈ (Y j).carrier}) :=
      ((F.definable i j).inter
        ((gammaGroundFamilyBijection_preimage F Y i).definable.preimage
          (universalProductFst Sp₁ Sp₂ P.B_Γ.real))).inter
        ((Y j).definable.preimage (universalProductSnd Sp₁ Sp₂ P.B_Γ.real))
    apply GammaGroundDefinable.congr hsub
    intro z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨a, b, ha, hb, hab⟩, hx⟩, hy⟩
      refine ⟨⟨z.1, hx⟩, ⟨z.2, hy⟩, rfl, rfl, ?_⟩
      have ha' : a = ⟨z.1, hx.1⟩ := Subtype.ext ha
      have hb' : b = ⟨z.2, hY j hy⟩ := Subtype.ext hb
      rw [ha', hb'] at hab
      exact sigma_subtype_ext
        (congrArg (Sigma.fst : B.Carrier → Fin B.tags) hab)
        (congrArg (fun x : B.Carrier => x.2.val) hab)
    · rintro ⟨a, b, ha, hb, hab⟩
      have hx : z.1 ∈ (gammaGroundFamilyBijection_preimage F Y i).carrier := ha ▸ a.property
      have hy : z.2 ∈ (Y j).carrier := hb ▸ b.property
      refine ⟨⟨⟨⟨z.1, hx.1⟩, ⟨z.2, hY j hy⟩, rfl, rfl, ?_⟩, hx⟩, hy⟩
      have ha' : a = ⟨z.1, hx⟩ := Subtype.ext ha
      have hb' : b = ⟨z.2, hy⟩ := Subtype.ext hb
      rw [ha', hb'] at hab
      exact sigma_subtype_ext
        (congrArg (Sigma.fst : (⟨B.tags, Y⟩ : GammaGroundFiniteFamily P.hc P.B_Γ Sp₂).Carrier → Fin B.tags) hab)
        (congrArg (fun x : (⟨B.tags, Y⟩ : GammaGroundFiniteFamily P.hc P.B_Γ Sp₂).Carrier => x.2.val) hab)

/-- Restrict a `GammaGroundGammaHom` (including its `RV`-code contraction lift) to a definable
target sub-family `Y ⊆ B`. -/
def gammaHom_restrictTarget {k : ℕ}
    {A B : GammaGroundGammaObject P.hc P.B_Γ k}
    (F : GammaGroundGammaHom A B)
    (Y : Fin B.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
    (hY : ∀ j, (Y j).carrier ⊆ (B.piece j).carrier) :
    GammaGroundGammaHom ⟨A.tags, gammaGroundFamilyBijection_preimage F.bijection Y⟩ ⟨B.tags, Y⟩ where
  bijection := gammaGroundFamilyBijection_restrictTarget F.bijection Y hY
  contraction := by
    obtain ⟨f, hf⟩ := F.contraction
    let A' : GammaGroundGammaObject P.hc P.B_Γ k :=
      ⟨A.tags, gammaGroundFamilyBijection_preimage F.bijection Y⟩
    let B' : GammaGroundGammaObject P.hc P.B_Γ k := ⟨B.tags, Y⟩
    have hYcode : ∀ j, (B'.codeLift.piece j).carrier ⊆ (B.codeLift.piece j).carrier :=
      fun j _ hc => hY j hc
    let f' := gammaGroundFamilyBijection_restrictTarget f B'.codeLift.piece hYcode
    have hpiece_eq : ∀ i, (gammaGroundFamilyBijection_preimage f B'.codeLift.piece i).carrier =
        (A'.codeLift.piece i).carrier := by
      intro i
      ext c
      constructor
      · rintro ⟨hcA, hfcY⟩
        change ((volumeGammaSpace P.hc).power (Fin k)).decode c ∈ (A'.piece i).carrier
        refine ⟨hcA, ?_⟩
        have hdec := hf ⟨i, ⟨c, hcA⟩⟩
        change (F.bijection.equiv (A.decode ⟨i, ⟨c, hcA⟩⟩)).2.val ∈
          (Y (F.bijection.equiv (A.decode ⟨i, ⟨c, hcA⟩⟩)).1).carrier
        rw [← hdec]
        exact hfcY
      · intro hcA'
        have hcA : c ∈ (A.codeLift.piece i).carrier := hcA'.1
        refine ⟨hcA, ?_⟩
        have hdec := hf ⟨i, ⟨c, hcA⟩⟩
        change ((volumeGammaSpace P.hc).power (Fin k)).decode (f.equiv ⟨i, ⟨c, hcA⟩⟩).2.val ∈
          (Y (f.equiv ⟨i, ⟨c, hcA⟩⟩).1).carrier
        change (B.decode (f.equiv ⟨i, ⟨c, hcA⟩⟩)).2.val ∈
          (Y (B.decode (f.equiv ⟨i, ⟨c, hcA⟩⟩)).1).carrier
        rw [hdec]
        exact hcA'.2
    let eA : GammaGroundFamilyBijection A'.codeLift
        ⟨A.codeLift.tags, gammaGroundFamilyBijection_preimage f B'.codeLift.piece⟩ :=
      { equiv :=
          { toFun := fun a => ⟨a.1, ⟨a.2.val, mem_of_eq (hpiece_eq a.1).symm a.2.property⟩⟩
            invFun := fun a => ⟨a.1, ⟨a.2.val, mem_of_eq (hpiece_eq a.1) a.2.property⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        definable := by
          intro i j
          apply GammaGroundRelationDefinable.congr (GammaGroundFamilyDefinable.id A'.codeLift i j)
          intro x y
          constructor
          · rintro ⟨a, b, rfl, rfl, hab⟩
            refine ⟨a, ⟨b.val, mem_of_eq (hpiece_eq j).symm b.property⟩, rfl, rfl, ?_⟩
            exact sigma_subtype_ext
              (congrArg (Sigma.fst : A'.codeLift.Carrier → Fin A'.codeLift.tags) hab)
              (congrArg (fun q : A'.codeLift.Carrier => q.2.val) hab)
          · rintro ⟨a, b, rfl, rfl, hab⟩
            refine ⟨a, ⟨b.val, mem_of_eq (hpiece_eq j) b.property⟩, rfl, rfl, ?_⟩
            exact sigma_subtype_ext
              (congrArg (Sigma.fst : (⟨A.codeLift.tags, gammaGroundFamilyBijection_preimage f B'.codeLift.piece⟩ :
                GammaGroundFiniteFamily P.hc P.B_Γ (codeSpace ((volumeGammaSpace P.hc).power (Fin k)))).Carrier →
                  Fin A.codeLift.tags) hab)
              (congrArg (fun q : (⟨A.codeLift.tags, gammaGroundFamilyBijection_preimage f B'.codeLift.piece⟩ :
                GammaGroundFiniteFamily P.hc P.B_Γ (codeSpace ((volumeGammaSpace P.hc).power (Fin k)))).Carrier => q.2.val) hab) }
    refine ⟨f'.comp eA, ?_⟩
    intro c
    have hdec := hf ⟨c.1, ⟨c.2.val, c.2.property.1⟩⟩
    exact sigma_subtype_ext
      (congrArg (Sigma.fst : B.Carrier → Fin B.tags) hdec)
      (congrArg (fun q : B.Carrier => q.2.val) hdec)

end BijectionRestrictions

end Trace

section ConstructibleCategories

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-! #### `RV_M[k]` (Definition 3.1) -/

/-- **Objects of `RV_M[k]` (Definition 3.1)**.

An object of `RV_M[k]` packages an arity, a carrier `M.rvTrace D.carrier`, and a volume map
restricted from a finite-fiber nonzero definable map `vol : D → (RV^×)^k`. -/
structure TraceRVObj (M : HenselianSubstructure P) (k : ℕ) where
  arity : ℕ
  carrier : Set (Fin arity → CanonicalRV.RVSort U)
  volume : carrier → (Fin k → CanonicalRV.RVSort U)
  isTrace :
    ∃ (D : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) arity))
      (vol : GammaGroundMap D (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace (M := U) k))),
      vol.FiniteFibres ∧
      (∀ a : D, ∀ i, ((vol a).val i).val ≠ iRVZero) ∧
      ∃ hC : carrier = M.rvTrace D.carrier,
        ∀ a : carrier, volume a = (vol ⟨a.val, (Trace.mem_of_eq hC a.property).1⟩).val

/-- The trace object `U(M) = (U(M), f |_{U(M)})` in `RV_M[k]` associated with `U ∈ RV[k]`. -/
def HenselianSubstructure.rvTraceObj (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k) : TraceRVObj M k where
  arity := V.arity
  carrier := M.rvTrace V.domain.carrier
  volume a := (V.volume ⟨a.val, a.property.1⟩).val
  isTrace := ⟨V.domain, V.volume, V.finite, V.nonzero, rfl, fun _ => rfl⟩

theorem TraceRVObj.exists_lift {M : HenselianSubstructure P} {k : ℕ} (T : TraceRVObj M k) :
    ∃ V : GammaGroundRVObject P.hc P.B_Γ k, M.rvTraceObj V = T := by
  cases T with
  | mk arity carrier volume isTrace =>
    obtain ⟨D, vol, hfin, hnz, hC, hvol⟩ := isTrace
    refine ⟨⟨arity, D, vol, hfin, hnz⟩, ?_⟩
    subst hC
    have hveq : (fun a : M.rvTrace D.carrier => (vol ⟨a.val, a.property.1⟩).val) = volume :=
      funext fun a => (hvol a).symm
    cases hveq
    rfl

/-- **Morphisms of `RV_M[k]` (Definition 3.1)**.

We store the underlying bijection `T₁.carrier ≃ T₂.carrier` together with the existence of a
witnessing definable bijection `F : U' ≃ V'` with `U'(M) = T₁.carrier` and `V'(M) = T₂.carrier`;
`traceRVHom_iff_exists_restriction` proves that this is equivalent to the exact restriction
formulation for any chosen lifts `U, V ∈ RV[k]` of `T₁, T₂`. -/
structure TraceRVHom {M : HenselianSubstructure P} {k : ℕ} (T₁ T₂ : TraceRVObj M k) where
  toEquiv : T₁.carrier ≃ T₂.carrier
  exists_witness :
    ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) T₁.arity))
      (V' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) T₂.arity))
      (hU : M.rvTrace U'.carrier = T₁.carrier)
      (_ : M.rvTrace V'.carrier = T₂.carrier)
      (F : GammaGroundBijection U' V'),
      ∀ a : T₁.carrier, (F.map ⟨a.val, (Trace.mem_of_eq hU.symm a.property).1⟩).val = (toEquiv a).val

@[ext] theorem TraceRVHom.ext {M : HenselianSubstructure P} {k : ℕ}
    {T₁ T₂ : TraceRVObj M k} {f g : TraceRVHom T₁ T₂} (h : f.toEquiv = g.toEquiv) : f = g := by
  cases f; cases g; cases h; rfl

/-- The identity morphism in `RV_M[k]` is well-defined. -/
def TraceRVHom.id {M : HenselianSubstructure P} {k : ℕ} (T : TraceRVObj M k) :
    TraceRVHom T T where
  toEquiv := Equiv.refl _
  exists_witness := by
    obtain ⟨V, rfl⟩ := T.exists_lift
    exact ⟨V.domain, V.domain, rfl, rfl, GammaGroundBijection.id V.domain, fun _ => rfl⟩

/-- Composition of morphisms in `RV_M[k]` is well-defined (intersecting intermediate definable
restrictions). -/
def TraceRVHom.comp {M : HenselianSubstructure P} {k : ℕ} {T₁ T₂ T₃ : TraceRVObj M k}
    (g : TraceRVHom T₂ T₃) (f : TraceRVHom T₁ T₂) : TraceRVHom T₁ T₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  exists_witness := by
    obtain ⟨U₁, V₁, hU₁, hV₁, F, hF⟩ := f.exists_witness
    obtain ⟨V₂, W₂, hV₂, hW₂, G, hG⟩ := g.exists_witness
    obtain ⟨U', W', hU', hW', H, hH⟩ := Trace.gammaGroundBijection_compose_witness
      hU₁ hV₁ F (fun a ha => M.map_rv_mem_trace F.map a ha)
      (fun b hb => M.map_rv_mem_trace F.symm.map b hb)
      hV₂ hW₂ G (fun b hb => M.map_rv_mem_trace G.map b hb)
      (fun c hc => M.map_rv_mem_trace G.symm.map c hc)
    refine ⟨U', W', hU', hW', H, fun a => ?_⟩
    have h1 := hH a.val a.property
    have h2 : (F.map ⟨a.val, (Trace.mem_of_eq hU₁.symm a.property).1⟩).val = (f.toEquiv a).val := hF a
    let fa := F.map ⟨a.val, (Trace.mem_of_eq hU₁.symm a.property).1⟩
    have hfa2 : fa.val ∈ V₂.carrier :=
      (Trace.mem_of_eq hV₂.symm (Trace.mem_of_eq hV₁
        ⟨fa.property, M.map_rv_mem_trace F.map _ (Trace.mem_of_eq hU₁.symm a.property).2⟩)).1
    have h3 : (⟨fa.val, hfa2⟩ : V₂) =
        ⟨(f.toEquiv a).val, (Trace.mem_of_eq hV₂.symm (f.toEquiv a).property).1⟩ := Subtype.ext h2
    exact h1.trans ((congrArg (fun x : V₂ => (G.map x).val) h3).trans (hG (f.toEquiv a)))

/-- Inverse of a morphism in `RV_M[k]`. -/
def TraceRVHom.symm {M : HenselianSubstructure P} {k : ℕ} {T₁ T₂ : TraceRVObj M k}
    (f : TraceRVHom T₁ T₂) : TraceRVHom T₂ T₁ where
  toEquiv := f.toEquiv.symm
  exists_witness := by
    obtain ⟨U', V', hU, hV, F, hF⟩ := f.exists_witness
    refine ⟨V', U', hV, hU, F.symm, fun b => ?_⟩
    have ha := hF (f.toEquiv.symm b)
    rw [Equiv.apply_symm_apply] at ha
    have h1 : F.map ⟨(f.toEquiv.symm b).val, (Trace.mem_of_eq hU.symm (f.toEquiv.symm b).property).1⟩ =
        ⟨b.val, (Trace.mem_of_eq hV.symm b.property).1⟩ := Subtype.ext ha
    have h2 := congrArg F.symm.map h1
    have h3 := F.map.inverse_apply F.bijective
      ⟨(f.toEquiv.symm b).val, (Trace.mem_of_eq hU.symm (f.toEquiv.symm b).property).1⟩
    exact congrArg (Subtype.val : U' → _) (h2.symm.trans h3)

/-- `RV_M[k]` forms a category (in fact a groupoid). -/
instance traceRVObjGroupoid (M : HenselianSubstructure P) (k : ℕ) : Groupoid (TraceRVObj M k) where
  Hom := TraceRVHom
  id := TraceRVHom.id
  comp f g := g.comp f
  inv := TraceRVHom.symm
  id_comp _ := TraceRVHom.ext (Equiv.refl_trans _)
  comp_id _ := TraceRVHom.ext (Equiv.trans_refl _)
  assoc _ _ _ := TraceRVHom.ext (Equiv.trans_assoc _ _ _)
  inv_comp _ := TraceRVHom.ext (Equiv.symm_trans_self _)
  comp_inv _ := TraceRVHom.ext (Equiv.self_trans_symm _)

/-- Restriction of an `RV[k]`-morphism to a morphism in `RV_M[k]`. -/
def HenselianSubstructure.rvTraceHomOfBijection (M : HenselianSubstructure P) {k : ℕ}
    {V₁ V₂ : GammaGroundRVObject P.hc P.B_Γ k} (F : V₁ ⟶ V₂) :
    M.rvTraceObj V₁ ⟶ M.rvTraceObj V₂ where
  toEquiv := M.traceEquivOfRVBijection F
  exists_witness := ⟨V₁.domain, V₂.domain, rfl, rfl, F, fun _ => rfl⟩

/-- The trace functor `RV[k] ⥤ RV_M[k]` sending `U ↦ U(M)` and `F ↦ F |_{U(M)}`. -/
def HenselianSubstructure.rvTraceFunctor (M : HenselianSubstructure P) {k : ℕ} :
    GammaGroundRVObject P.hc P.B_Γ k ⥤ TraceRVObj M k where
  obj := M.rvTraceObj
  map F := M.rvTraceHomOfBijection F
  map_id _ := TraceRVHom.ext (Equiv.ext fun _ => rfl)
  map_comp _ _ := TraceRVHom.ext (Equiv.ext fun _ => rfl)

/-- **Exact Definition 3.1 characterization of morphisms in `RV_M[k]`**:
for any `U, V ∈ RV[k]`, a bijection `e : U(M) ≃ V(M)` is an `RV_M[k]`-morphism if and only if
there exist definable restrictions `U(M) ⊆ U' ⊆ U` and `V(M) ⊆ V' ⊆ V` and an `RV[k]`-morphism
`F : U' ⟶ V'` restricting to `e` on `U(M)`. -/
theorem traceRVHom_iff_exists_restriction (M : HenselianSubstructure P) {k : ℕ}
    (V₁ V₂ : GammaGroundRVObject P.hc P.B_Γ k)
    (e : (M.rvTraceObj V₁).carrier ≃ (M.rvTraceObj V₂).carrier) :
    (∃ f : M.rvTraceObj V₁ ⟶ M.rvTraceObj V₂, f.toEquiv = e) ↔
      ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V₁.arity))
        (V' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V₂.arity))
        (hU'_sub : U'.carrier ⊆ V₁.domain.carrier) (hV'_sub : V'.carrier ⊆ V₂.domain.carrier)
        (hU'_tr : M.rvTrace V₁.domain.carrier ⊆ U'.carrier)
        (_ : M.rvTrace V₂.domain.carrier ⊆ V'.carrier)
        (F : V₁.restrict U' hU'_sub ⟶ V₂.restrict V' hV'_sub),
        ∀ a : (M.rvTraceObj V₁).carrier, (F.map ⟨a.val, hU'_tr a.property⟩).val = (e a).val := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨U₁, W₁, hU₁, hW₁, F, hF⟩ := f.exists_witness
    obtain ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, H, hH⟩ :=
      Trace.gammaGroundBijection_shrink_witness
        hU₁ hW₁ rfl rfl F
        (fun a ha => M.map_rv_mem_trace F.map a ha)
        (fun b hb => M.map_rv_mem_trace F.symm.map b hb)
    exact ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, H,
      fun a => (hH a.val a.property).trans (hF a)⟩
  · rintro ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, F, hF⟩
    have hU : M.rvTrace U'.carrier = M.rvTrace V₁.domain.carrier :=
      Set.Subset.antisymm (fun _ h => ⟨hU'_sub h.1, h.2⟩) (fun _ h => ⟨hU'_tr h, h.2⟩)
    have hV : M.rvTrace V'.carrier = M.rvTrace V₂.domain.carrier :=
      Set.Subset.antisymm (fun _ h => ⟨hV'_sub h.1, h.2⟩) (fun _ h => ⟨hV'_tr h, h.2⟩)
    exact ⟨⟨e, U', V', hU, hV, F, fun a => hF a⟩, rfl⟩

/-! #### `VF_M` and `VF_M[k]` (Definition 3.1) -/

/-- **Objects of `VF_M` (Definition 3.1)**.

An object of `VF_M` packages arities `vfArity`, `rvArity` and a carrier `M.trace D.carrier` for
some definable set `D` with finite `RV`-fibers over `VF`. -/
structure TraceVFObj (M : HenselianSubstructure P) where
  vfArity : ℕ
  rvArity : ℕ
  carrier : Set (DiamondIntegral.Section2.Mixed U vfArity rvArity)
  isTrace :
    ∃ D : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) vfArity rvArity),
      (∀ a : Fin vfArity → VF U, {t | (a, t) ∈ D.carrier}.Finite) ∧
      carrier = M.trace D.carrier

/-- The trace object `A(M)` in `VF_M` associated with `A ∈ VF_*`. -/
def HenselianSubstructure.vfTraceObj (M : HenselianSubstructure P)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ) : TraceVFObj M where
  vfArity := A.vfArity
  rvArity := A.rvArity
  carrier := M.trace A.domain.carrier
  isTrace := ⟨A.domain, A.finite, rfl⟩

theorem TraceVFObj.exists_lift {M : HenselianSubstructure P} (T : TraceVFObj M) :
    ∃ A : GammaGroundFiniteVFObject P.hc P.B_Γ, M.vfTraceObj A = T := by
  cases T with
  | mk vfArity rvArity carrier isTrace =>
    obtain ⟨D, hfin, hC⟩ := isTrace
    refine ⟨⟨vfArity, rvArity, D, hfin⟩, ?_⟩
    subst hC
    rfl

/-- **Morphisms of `VF_M` (Definition 3.1)**:
bijections `F |_{A(M)} : A(M) ≃ B(M)` witnessed by a definable bijection `F : A' ≃ B'` between
definable sets with `A'(M) = A(M)` and `B'(M) = B(M)`. -/
structure TraceVFHom {M : HenselianSubstructure P} (T₁ T₂ : TraceVFObj M) where
  toEquiv : T₁.carrier ≃ T₂.carrier
  exists_witness :
    ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) T₁.vfArity T₁.rvArity))
      (V' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) T₂.vfArity T₂.rvArity))
      (hU : M.trace U'.carrier = T₁.carrier)
      (_ : M.trace V'.carrier = T₂.carrier)
      (F : GammaGroundBijection U' V'),
      ∀ a : T₁.carrier, (F.map ⟨a.val, (Trace.mem_of_eq hU.symm a.property).1⟩).val = (toEquiv a).val

@[ext] theorem TraceVFHom.ext {M : HenselianSubstructure P}
    {T₁ T₂ : TraceVFObj M} {f g : TraceVFHom T₁ T₂} (h : f.toEquiv = g.toEquiv) : f = g := by
  cases f; cases g; cases h; rfl

/-- The identity morphism in `VF_M` is well-defined. -/
def TraceVFHom.id {M : HenselianSubstructure P} (T : TraceVFObj M) : TraceVFHom T T where
  toEquiv := Equiv.refl _
  exists_witness := by
    obtain ⟨A, rfl⟩ := T.exists_lift
    exact ⟨A.domain, A.domain, rfl, rfl, GammaGroundBijection.id A.domain, fun _ => rfl⟩

/-- Composition of morphisms in `VF_M` is well-defined. -/
def TraceVFHom.comp {M : HenselianSubstructure P} {T₁ T₂ T₃ : TraceVFObj M}
    (g : TraceVFHom T₂ T₃) (f : TraceVFHom T₁ T₂) : TraceVFHom T₁ T₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  exists_witness := by
    obtain ⟨U₁, V₁, hU₁, hV₁, F, hF⟩ := f.exists_witness
    obtain ⟨V₂, W₂, hV₂, hW₂, G, hG⟩ := g.exists_witness
    obtain ⟨U', W', hU', hW', H, hH⟩ := Trace.gammaGroundBijection_compose_witness
      hU₁ hV₁ F (fun a ha => M.map_mixed_mem_trace F.map a ha)
      (fun b hb => M.map_mixed_mem_trace F.symm.map b hb)
      hV₂ hW₂ G (fun b hb => M.map_mixed_mem_trace G.map b hb)
      (fun c hc => M.map_mixed_mem_trace G.symm.map c hc)
    refine ⟨U', W', hU', hW', H, fun a => ?_⟩
    have h1 := hH a.val a.property
    have h2 : (F.map ⟨a.val, (Trace.mem_of_eq hU₁.symm a.property).1⟩).val = (f.toEquiv a).val := hF a
    let fa := F.map ⟨a.val, (Trace.mem_of_eq hU₁.symm a.property).1⟩
    have hfa2 : fa.val ∈ V₂.carrier :=
      (Trace.mem_of_eq hV₂.symm (Trace.mem_of_eq hV₁
        ⟨fa.property, M.map_mixed_mem_trace F.map _ (Trace.mem_of_eq hU₁.symm a.property).2⟩)).1
    have h3 : (⟨fa.val, hfa2⟩ : V₂) =
        ⟨(f.toEquiv a).val, (Trace.mem_of_eq hV₂.symm (f.toEquiv a).property).1⟩ := Subtype.ext h2
    exact h1.trans ((congrArg (fun x : V₂ => (G.map x).val) h3).trans (hG (f.toEquiv a)))

/-- Inverse of a morphism in `VF_M`. -/
def TraceVFHom.symm {M : HenselianSubstructure P} {T₁ T₂ : TraceVFObj M}
    (f : TraceVFHom T₁ T₂) : TraceVFHom T₂ T₁ where
  toEquiv := f.toEquiv.symm
  exists_witness := by
    obtain ⟨U', V', hU, hV, F, hF⟩ := f.exists_witness
    refine ⟨V', U', hV, hU, F.symm, fun b => ?_⟩
    have ha := hF (f.toEquiv.symm b)
    rw [Equiv.apply_symm_apply] at ha
    have h1 : F.map ⟨(f.toEquiv.symm b).val, (Trace.mem_of_eq hU.symm (f.toEquiv.symm b).property).1⟩ =
        ⟨b.val, (Trace.mem_of_eq hV.symm b.property).1⟩ := Subtype.ext ha
    have h2 := congrArg F.symm.map h1
    have h3 := F.map.inverse_apply F.bijective
      ⟨(f.toEquiv.symm b).val, (Trace.mem_of_eq hU.symm (f.toEquiv.symm b).property).1⟩
    exact congrArg (Subtype.val : U' → _) (h2.symm.trans h3)

/-- `VF_M` forms a category (in fact a groupoid). -/
instance traceVFObjGroupoid (M : HenselianSubstructure P) : Groupoid (TraceVFObj M) where
  Hom := TraceVFHom
  id := TraceVFHom.id
  comp f g := g.comp f
  inv := TraceVFHom.symm
  id_comp _ := TraceVFHom.ext (Equiv.refl_trans _)
  comp_id _ := TraceVFHom.ext (Equiv.trans_refl _)
  assoc _ _ _ := TraceVFHom.ext (Equiv.trans_assoc _ _ _)
  inv_comp _ := TraceVFHom.ext (Equiv.symm_trans_self _)
  comp_inv _ := TraceVFHom.ext (Equiv.self_trans_symm _)

/-- Restriction of a `VF_*`-morphism to a morphism in `VF_M`. -/
def HenselianSubstructure.vfTraceHomOfBijection (M : HenselianSubstructure P)
    {A B : GammaGroundFiniteVFObject P.hc P.B_Γ} (F : A ⟶ B) :
    M.vfTraceObj A ⟶ M.vfTraceObj B where
  toEquiv := M.traceEquivOfMixedBijection F
  exists_witness := ⟨A.domain, B.domain, rfl, rfl, F, fun _ => rfl⟩

/-- The trace functor `VF_* ⥤ VF_M` sending `A ↦ A(M)` and `F ↦ F |_{A(M)}`. -/
def HenselianSubstructure.vfTraceFunctor (M : HenselianSubstructure P) :
    GammaGroundFiniteVFObject P.hc P.B_Γ ⥤ TraceVFObj M where
  obj := M.vfTraceObj
  map F := M.vfTraceHomOfBijection F
  map_id _ := TraceVFHom.ext (Equiv.ext fun _ => rfl)
  map_comp _ _ := TraceVFHom.ext (Equiv.ext fun _ => rfl)

/-- **Exact Definition 3.1 characterization of morphisms in `VF_M`**:
for any `A, B ∈ VF_*`, a bijection `e : A(M) ≃ B(M)` is a `VF_M`-morphism iff there exist
definable restrictions `A(M) ⊆ A' ⊆ A` and `B(M) ⊆ B' ⊆ B` and a `VF_*`-morphism `F : A' ⟶ B'`
restricting to `e`. -/
theorem traceVFHom_iff_exists_restriction (M : HenselianSubstructure P)
    (A B : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (e : (M.vfTraceObj A).carrier ≃ (M.vfTraceObj B).carrier) :
    (∃ f : M.vfTraceObj A ⟶ M.vfTraceObj B, f.toEquiv = e) ↔
      ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) A.vfArity A.rvArity))
        (V' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) B.vfArity B.rvArity))
        (hU'_sub : U'.carrier ⊆ A.domain.carrier) (hV'_sub : V'.carrier ⊆ B.domain.carrier)
        (hU'_tr : M.trace A.domain.carrier ⊆ U'.carrier)
        (_ : M.trace B.domain.carrier ⊆ V'.carrier)
        (F : A.restrict U' hU'_sub ⟶ B.restrict V' hV'_sub),
        ∀ a : (M.vfTraceObj A).carrier, (F.map ⟨a.val, hU'_tr a.property⟩).val = (e a).val := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨U₁, V₁, hU₁, hV₁, F, hF⟩ := f.exists_witness
    obtain ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, H, hH⟩ :=
      Trace.gammaGroundBijection_shrink_witness
        hU₁ hV₁ rfl rfl F
        (fun a ha => M.map_mixed_mem_trace F.map a ha)
        (fun b hb => M.map_mixed_mem_trace F.symm.map b hb)
    exact ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, H,
      fun a => (hH a.val a.property).trans (hF a)⟩
  · rintro ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, F, hF⟩
    have hU : M.trace U'.carrier = M.trace A.domain.carrier :=
      Set.Subset.antisymm (fun _ h => ⟨hU'_sub h.1, h.2⟩) (fun _ h => ⟨hU'_tr h, h.2⟩)
    have hV : M.trace V'.carrier = M.trace B.domain.carrier :=
      Set.Subset.antisymm (fun _ h => ⟨hV'_sub h.1, h.2⟩) (fun _ h => ⟨hV'_tr h, h.2⟩)
    exact ⟨⟨e, U', V', hU, hV, F, fun a => hF a⟩, rfl⟩

/-- Dimension-bounded property cutting out the full subcategory `VF_M[k]` inside `VF_M`. -/
def traceVFDimProperty (M : HenselianSubstructure P) (k : ℕ) : ObjectProperty (TraceVFObj M) :=
  letI := P.valued
  fun T => ∃ A : GammaGroundVFObject P.hc P.B_Γ k,
    M.vfTraceObj (GammaGroundFiniteVFObject.ofBound A) = T

/-- **The dimension-bounded `M`-constructible category `VF_M[k]` (Definition 3.1)**.

Full subcategory of `TraceVFObj M` consisting of those objects of the form
`M.vfTraceObj (GammaGroundFiniteVFObject.ofBound A)` for some `A` of `VF`-arity `≤ k`. -/
abbrev TraceVFDimObj (M : HenselianSubstructure P) (k : ℕ) :=
  (traceVFDimProperty M k).FullSubcategory

/-- `VF_M[k] ⊆ VF_M[l]` for `k ≤ l`. -/
theorem traceVFDimProperty_mono (M : HenselianSubstructure P) {k l : ℕ} (hkl : k ≤ l) :
    traceVFDimProperty M k ≤ traceVFDimProperty M l := by
  letI := P.valued
  rintro T ⟨A, rfl⟩
  exact ⟨A.raise hkl, rfl⟩

/-- `VF_M = ⋃_k VF_M[k]`: every object `T ∈ VF_M` belongs to `VF_M[k]` for `k = T.vfArity`. -/
theorem traceVFObj_mem_dim (M : HenselianSubstructure P) (T : TraceVFObj M) :
    traceVFDimProperty M T.vfArity T := by
  letI := P.valued
  obtain ⟨A, rfl⟩ := T.exists_lift
  exact ⟨A.toBound, rfl⟩

/-- Exact Definition 3.1 restriction characterization for morphisms in `VF_M[k]`. -/
theorem traceVFDimHom_iff_exists_restriction (M : HenselianSubstructure P) (k : ℕ) :
    letI := P.valued
    ∀ (A B : GammaGroundVFObject P.hc P.B_Γ k)
      (e : (M.vfTraceObj (GammaGroundFiniteVFObject.ofBound A)).carrier ≃
        (M.vfTraceObj (GammaGroundFiniteVFObject.ofBound B)).carrier),
      (∃ f : (⟨M.vfTraceObj (GammaGroundFiniteVFObject.ofBound A), ⟨A, rfl⟩⟩ : TraceVFDimObj M k) ⟶
          ⟨M.vfTraceObj (GammaGroundFiniteVFObject.ofBound B), ⟨B, rfl⟩⟩, f.hom.toEquiv = e) ↔
        ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) A.vfArity A.rvArity))
          (V' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) B.vfArity B.rvArity))
          (hU'_sub : U'.carrier ⊆ A.domain.carrier) (hV'_sub : V'.carrier ⊆ B.domain.carrier)
          (hU'_tr : M.trace A.domain.carrier ⊆ U'.carrier)
          (_ : M.trace B.domain.carrier ⊆ V'.carrier)
          (F : A.restrict U' hU'_sub ⟶ B.restrict V' hV'_sub),
          ∀ a : (M.vfTraceObj (GammaGroundFiniteVFObject.ofBound A)).carrier,
            (F.map ⟨a.val, hU'_tr a.property⟩).val = (e a).val := by
  letI := P.valued
  intro A B e
  have h := traceVFHom_iff_exists_restriction M
    (GammaGroundFiniteVFObject.ofBound A) (GammaGroundFiniteVFObject.ofBound B) e
  constructor
  · rintro ⟨f, hf⟩
    exact h.mp ⟨f.hom, hf⟩
  · intro hr
    obtain ⟨f, hf⟩ := h.mpr hr
    exact ⟨ObjectProperty.homMk f, hf⟩

/-! #### `RES_M[k]` (Definition 3.1) -/

/-- The finite-valuation-support property cutting out `RES_M[k]` as a full subcategory of `RV_M[k]`. -/
def traceResProperty (M : HenselianSubstructure P) (k : ℕ) : ObjectProperty (TraceRVObj M k) :=
  fun T => ∃ V : GammaGroundRESObject P.hc P.B_Γ k, M.rvTraceObj V.obj = T

/-- **The category `RES_M[k]` (Definition 3.1)**.

Full subcategory of `TraceRVObj M k` consisting of those objects of the form `M.rvTraceObj V.obj`
for some `V ∈ RES[k]`. -/
abbrev TraceRESObj (M : HenselianSubstructure P) (k : ℕ) :=
  (traceResProperty M k).FullSubcategory

/-- The trace object `U(M)` in `RES_M[k]` associated with `U ∈ RES[k]`. -/
def HenselianSubstructure.resTraceObj (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRESObject P.hc P.B_Γ k) : TraceRESObj M k :=
  ⟨M.rvTraceObj V.obj, ⟨V, rfl⟩⟩

/-- The trace functor `RES[k] ⥤ RES_M[k]`. -/
def HenselianSubstructure.resTraceFunctor (M : HenselianSubstructure P) {k : ℕ} :
    GammaGroundRESObject P.hc P.B_Γ k ⥤ TraceRESObj M k where
  obj := M.resTraceObj
  map F := ObjectProperty.homMk (M.rvTraceHomOfBijection F.hom)
  map_id _ := by
    apply InducedCategory.hom_ext
    exact TraceRVHom.ext (Equiv.ext fun _ => rfl)
  map_comp _ _ := by
    apply InducedCategory.hom_ext
    exact TraceRVHom.ext (Equiv.ext fun _ => rfl)

/-- Exact Definition 3.1 restriction characterization for morphisms in `RES_M[k]`. -/
theorem traceRESHom_iff_exists_restriction (M : HenselianSubstructure P) {k : ℕ}
    (V₁ V₂ : GammaGroundRESObject P.hc P.B_Γ k)
    (e : (M.resTraceObj V₁).obj.carrier ≃ (M.resTraceObj V₂).obj.carrier) :
    (∃ f : M.resTraceObj V₁ ⟶ M.resTraceObj V₂, f.hom.toEquiv = e) ↔
      ∃ (U' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V₁.obj.arity))
        (V' : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V₂.obj.arity))
        (hU'_sub : U'.carrier ⊆ V₁.obj.domain.carrier) (hV'_sub : V'.carrier ⊆ V₂.obj.domain.carrier)
        (hU'_tr : M.rvTrace V₁.obj.domain.carrier ⊆ U'.carrier)
        (_ : M.rvTrace V₂.obj.domain.carrier ⊆ V'.carrier)
        (F : V₁.restrict U' hU'_sub ⟶ V₂.restrict V' hV'_sub),
        ∀ a : (M.resTraceObj V₁).obj.carrier, (F.hom.map ⟨a.val, hU'_tr a.property⟩).val = (e a).val := by
  have h := traceRVHom_iff_exists_restriction M V₁.obj V₂.obj e
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, F, hF⟩ := h.mp ⟨f.hom, hf⟩
    exact ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, ObjectProperty.homMk F, hF⟩
  · rintro ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, F, hF⟩
    obtain ⟨f, hf⟩ := h.mpr ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, F.hom, hF⟩
    exact ⟨ObjectProperty.homMk f, hf⟩

/-! #### `Γ_M[k]` (Definition 3.1) -/

/-- **Objects of `Γ_M[k]` (Definition 3.1)**.

An object of `Γ_M[k]` consists of a finite index `tags : ℕ` and pieces `piece i ⊆ Γ(U)^k`, each of
which is the `M`-trace `M.gammaTrace (D i).carrier` of a definable set `D i`. -/
structure TraceGammaObj (M : HenselianSubstructure P) (k : ℕ) where
  tags : ℕ
  piece : Fin tags → Set (Fin k → Values.Gamma (M := U))
  isTrace :
    ∃ D : Fin tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)),
      ∀ i, piece i = M.gammaTrace (D i).carrier

/-- Underlying tagged carrier `Σ i, T.piece i` of an object `T ∈ Γ_M[k]`. -/
def TraceGammaObj.Carrier {M : HenselianSubstructure P} {k : ℕ} (T : TraceGammaObj M k) :=
  Σ i : Fin T.tags, T.piece i

/-- The trace object `A(M)` in `Γ_M[k]` associated with `A ∈ Γ[k]`. -/
def HenselianSubstructure.gammaTraceObj (M : HenselianSubstructure P) {k : ℕ}
    (A : GammaGroundGammaObject P.hc P.B_Γ k) : TraceGammaObj M k where
  tags := A.tags
  piece i := M.gammaTrace (A.piece i).carrier
  isTrace := ⟨A.piece, fun _ => rfl⟩

theorem TraceGammaObj.exists_lift {M : HenselianSubstructure P} {k : ℕ} (T : TraceGammaObj M k) :
    ∃ A : GammaGroundGammaObject P.hc P.B_Γ k, M.gammaTraceObj A = T := by
  cases T with
  | mk tags piece isTrace =>
    obtain ⟨D, hD⟩ := isTrace
    refine ⟨⟨tags, D⟩, ?_⟩
    have hp : (fun i => M.gammaTrace (D i).carrier) = piece := funext fun i => (hD i).symm
    cases hp
    rfl

/-- **Morphisms of `Γ_M[k]` (Definition 3.1)**:
bijections `T₁.Carrier ≃ T₂.Carrier` witnessed by a `Γ[k]`-morphism `F : A' ⟶ B'` between
definable families with `A'(M) = T₁` and `B'(M) = T₂`. -/
structure TraceGammaHom {M : HenselianSubstructure P} {k : ℕ} (T₁ T₂ : TraceGammaObj M k) where
  toEquiv : T₁.Carrier ≃ T₂.Carrier
  exists_witness :
    ∃ (D₁ : Fin T₁.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
      (D₂ : Fin T₂.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
      (h₁ : ∀ i, M.gammaTrace (D₁ i).carrier = T₁.piece i)
      (_ : ∀ j, M.gammaTrace (D₂ j).carrier = T₂.piece j)
      (F : GammaGroundGammaHom ⟨T₁.tags, D₁⟩ ⟨T₂.tags, D₂⟩),
      ∀ a : T₁.Carrier,
        let fa := F.bijection.equiv ⟨a.1, ⟨a.2.val, (Trace.mem_of_eq (h₁ a.1).symm a.2.property).1⟩⟩
        fa.1 = (toEquiv a).1 ∧ fa.2.val = (toEquiv a).2.val

@[ext] theorem TraceGammaHom.ext {M : HenselianSubstructure P} {k : ℕ}
    {T₁ T₂ : TraceGammaObj M k} {f g : TraceGammaHom T₁ T₂} (h : f.toEquiv = g.toEquiv) : f = g := by
  cases f; cases g; cases h; rfl

/-- The identity morphism in `Γ_M[k]` is well-defined. -/
def TraceGammaHom.id {M : HenselianSubstructure P} {k : ℕ} (T : TraceGammaObj M k) :
    TraceGammaHom T T where
  toEquiv := Equiv.refl _
  exists_witness := by
    obtain ⟨A, rfl⟩ := T.exists_lift
    exact ⟨A.piece, A.piece, fun _ => rfl, fun _ => rfl, GammaGroundGammaHom.id A,
      fun _ => ⟨rfl, rfl⟩⟩

/-- Inverse of a morphism in `Γ_M[k]`. -/
def TraceGammaHom.symm {M : HenselianSubstructure P} {k : ℕ} {T₁ T₂ : TraceGammaObj M k}
    (f : TraceGammaHom T₁ T₂) : TraceGammaHom T₂ T₁ where
  toEquiv := f.toEquiv.symm
  exists_witness := by
    obtain ⟨D₁, D₂, h₁, h₂, F, hF⟩ := f.exists_witness
    refine ⟨D₂, D₁, h₂, h₁, F.symm, fun b => ?_⟩
    let a := f.toEquiv.symm b
    have ha := hF a
    have hba : f.toEquiv a = b := Equiv.apply_symm_apply _ _
    let B : GammaGroundGammaObject P.hc P.B_Γ k := ⟨T₂.tags, D₂⟩
    let A : GammaGroundGammaObject P.hc P.B_Γ k := ⟨T₁.tags, D₁⟩
    have h1 : F.bijection.equiv ⟨a.1, ⟨a.2.val, (Trace.mem_of_eq (h₁ a.1).symm a.2.property).1⟩⟩ =
        ⟨b.1, ⟨b.2.val, (Trace.mem_of_eq (h₂ b.1).symm b.2.property).1⟩⟩ :=
      Trace.sigma_subtype_ext (ha.1.trans (congrArg Sigma.fst hba))
        (ha.2.trans (congrArg (fun x : T₂.Carrier => x.2.val) hba))
    have h2 := congrArg F.bijection.equiv.symm h1
    rw [Equiv.symm_apply_apply] at h2
    exact ⟨congrArg (Sigma.fst : A.Carrier → Fin T₁.tags) h2.symm,
      congrArg (fun x : A.Carrier => x.2.val) h2.symm⟩

/-- Composition of morphisms in `Γ_M[k]` is well-defined (intersecting intermediate definable
families and restricting both bijections and their `RV`-code contraction lifts). -/
def TraceGammaHom.comp {M : HenselianSubstructure P} {k : ℕ} {T₁ T₂ T₃ : TraceGammaObj M k}
    (g : TraceGammaHom T₂ T₃) (f : TraceGammaHom T₁ T₂) : TraceGammaHom T₁ T₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  exists_witness := by
    obtain ⟨D₁, E₁, hD₁, hE₁, F, hF⟩ := f.exists_witness
    obtain ⟨E₂, W₂, hE₂, hW₂, G, hG⟩ := g.exists_witness
    let E' : Fin T₂.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)) :=
      fun j => (E₁ j).inter (E₂ j)
    let F' := Trace.gammaHom_restrictTarget F E' (fun j _ h => h.1)
    let Ginv' := Trace.gammaHom_restrictTarget G.symm E' (fun j _ h => h.2)
    let H := Ginv'.symm.comp F'
    let D' := Trace.gammaGroundFamilyBijection_preimage F.bijection E'
    let W' := Trace.gammaGroundFamilyBijection_preimage G.symm.bijection E'
    have hD' : ∀ i, M.gammaTrace (D' i).carrier = T₁.piece i := by
      intro i
      ext x
      rw [← hD₁ i]
      constructor
      · rintro ⟨hx, hxm⟩
        exact ⟨hx.1, hxm⟩
      · rintro ⟨hx, hxm⟩
        refine ⟨⟨hx, ?_⟩, hxm⟩
        let fa := F.bijection.equiv ⟨i, ⟨x, hx⟩⟩
        have hfam : fa.2.val ∈ M.gammaPoints k := M.gammaHom_mem_trace F ⟨i, ⟨x, hx⟩⟩ hxm
        have hfaT₂ : fa.2.val ∈ T₂.piece fa.1 := Trace.mem_of_eq (hE₁ fa.1) ⟨fa.2.property, hfam⟩
        exact ⟨fa.2.property, (Trace.mem_of_eq (hE₂ fa.1).symm hfaT₂).1⟩
    have hW' : ∀ l, M.gammaTrace (W' l).carrier = T₃.piece l := by
      intro l
      ext z
      rw [← hW₂ l]
      constructor
      · rintro ⟨hz, hzm⟩
        exact ⟨hz.1, hzm⟩
      · rintro ⟨hz, hzm⟩
        refine ⟨⟨hz, ?_⟩, hzm⟩
        let gz := G.symm.bijection.equiv ⟨l, ⟨z, hz⟩⟩
        have hgzm : gz.2.val ∈ M.gammaPoints k := M.gammaHom_mem_trace G.symm ⟨l, ⟨z, hz⟩⟩ hzm
        have hgzT₂ : gz.2.val ∈ T₂.piece gz.1 := Trace.mem_of_eq (hE₂ gz.1) ⟨gz.2.property, hgzm⟩
        exact ⟨(Trace.mem_of_eq (hE₁ gz.1).symm hgzT₂).1, gz.2.property⟩
    refine ⟨D', W', hD', hW', H, fun a => ?_⟩
    have hfa := hF a
    let fa_mid : (⟨T₂.tags, E'⟩ : GammaGroundGammaObject P.hc P.B_Γ k).Carrier :=
      F'.bijection.equiv ⟨a.1, ⟨a.2.val, (Trace.mem_of_eq (hD' a.1).symm a.2.property).1⟩⟩
    have hmid_eq : fa_mid.1 = (f.toEquiv a).1 ∧ fa_mid.2.val = (f.toEquiv a).2.val := hfa
    have hga := hG (f.toEquiv a)
    let w_val : (⟨T₃.tags, W'⟩ : GammaGroundGammaObject P.hc P.B_Γ k).Carrier :=
      ⟨(g.toEquiv (f.toEquiv a)).1, ⟨(g.toEquiv (f.toEquiv a)).2.val,
        (Trace.mem_of_eq (hW' _).symm (g.toEquiv (f.toEquiv a)).2.property).1⟩⟩
    have hGinv_w : Ginv'.bijection.equiv w_val = fa_mid := by
      have hG_eq : G.bijection.equiv ⟨(f.toEquiv a).1,
          ⟨(f.toEquiv a).2.val, (Trace.mem_of_eq (hE₂ _).symm (f.toEquiv a).2.property).1⟩⟩ =
          ⟨w_val.1, ⟨w_val.2.val, w_val.2.property.1⟩⟩ :=
        Trace.sigma_subtype_ext hga.1 hga.2
      have hGsymm := congrArg G.bijection.equiv.symm hG_eq
      rw [Equiv.symm_apply_apply] at hGsymm
      exact Trace.sigma_subtype_ext
        ((congrArg (Sigma.fst : (⟨T₂.tags, E₂⟩ : GammaGroundGammaObject P.hc P.B_Γ k).Carrier → Fin T₂.tags)
          hGsymm.symm).trans hmid_eq.1.symm)
        ((congrArg (fun x : (⟨T₂.tags, E₂⟩ : GammaGroundGammaObject P.hc P.B_Γ k).Carrier => x.2.val)
          hGsymm.symm).trans hmid_eq.2.symm)
    have hH_eq : H.bijection.equiv ⟨a.1, ⟨a.2.val, (Trace.mem_of_eq (hD' a.1).symm a.2.property).1⟩⟩ = w_val := by
      change Ginv'.bijection.equiv.symm fa_mid = w_val
      rw [← hGinv_w, Equiv.symm_apply_apply]
    exact ⟨congrArg (Sigma.fst : (⟨T₃.tags, W'⟩ : GammaGroundGammaObject P.hc P.B_Γ k).Carrier → Fin T₃.tags) hH_eq,
      congrArg (fun x : (⟨T₃.tags, W'⟩ : GammaGroundGammaObject P.hc P.B_Γ k).Carrier => x.2.val) hH_eq⟩

/-- `Γ_M[k]` forms a category (in fact a groupoid). -/
instance traceGammaObjGroupoid (M : HenselianSubstructure P) (k : ℕ) :
    Groupoid (TraceGammaObj M k) where
  Hom := TraceGammaHom
  id := TraceGammaHom.id
  comp f g := g.comp f
  inv := TraceGammaHom.symm
  id_comp _ := TraceGammaHom.ext (Equiv.refl_trans _)
  comp_id _ := TraceGammaHom.ext (Equiv.trans_refl _)
  assoc _ _ _ := TraceGammaHom.ext (Equiv.trans_assoc _ _ _)
  inv_comp _ := TraceGammaHom.ext (Equiv.symm_trans_self _)
  comp_inv _ := TraceGammaHom.ext (Equiv.self_trans_symm _)

/-- Restriction of a `Γ[k]`-morphism to a morphism in `Γ_M[k]`. -/
def HenselianSubstructure.gammaTraceHomOfHom (M : HenselianSubstructure P) {k : ℕ}
    {A B : GammaGroundGammaObject P.hc P.B_Γ k} (F : A ⟶ B) :
    M.gammaTraceObj A ⟶ M.gammaTraceObj B where
  toEquiv :=
    { toFun := fun a =>
        let b := F.bijection.equiv ⟨a.1, ⟨a.2.val, a.2.property.1⟩⟩
        ⟨b.1, ⟨b.2.val, b.2.property, M.gammaHom_mem_trace F ⟨a.1, ⟨a.2.val, a.2.property.1⟩⟩ a.2.property.2⟩⟩
      invFun := fun b =>
        let a := F.symm.bijection.equiv ⟨b.1, ⟨b.2.val, b.2.property.1⟩⟩
        ⟨a.1, ⟨a.2.val, a.2.property, M.gammaHom_mem_trace F.symm ⟨b.1, ⟨b.2.val, b.2.property.1⟩⟩ b.2.property.2⟩⟩
      left_inv := fun a => by
        have h := F.bijection.equiv.symm_apply_apply ⟨a.1, ⟨a.2.val, a.2.property.1⟩⟩
        exact Trace.sigma_subtype_ext
          (congrArg (Sigma.fst : A.Carrier → Fin A.tags) h)
          (congrArg (fun x : A.Carrier => x.2.val) h)
      right_inv := fun b => by
        have h := F.bijection.equiv.apply_symm_apply ⟨b.1, ⟨b.2.val, b.2.property.1⟩⟩
        exact Trace.sigma_subtype_ext
          (congrArg (Sigma.fst : B.Carrier → Fin B.tags) h)
          (congrArg (fun x : B.Carrier => x.2.val) h) }
  exists_witness := ⟨A.piece, B.piece, fun _ => rfl, fun _ => rfl, F, fun _ => ⟨rfl, rfl⟩⟩

/-- The trace functor `Γ[k] ⥤ Γ_M[k]` sending `A ↦ A(M)` and `F ↦ F |_{A(M)}`. -/
def HenselianSubstructure.gammaTraceFunctor (M : HenselianSubstructure P) {k : ℕ} :
    GammaGroundGammaObject P.hc P.B_Γ k ⥤ TraceGammaObj M k where
  obj := M.gammaTraceObj
  map F := M.gammaTraceHomOfHom F
  map_id _ := TraceGammaHom.ext (Equiv.ext fun _ => rfl)
  map_comp _ _ := TraceGammaHom.ext (Equiv.ext fun _ => rfl)

/-- **Exact Definition 3.1 characterization of morphisms in `Γ_M[k]`**:
for any `A, B ∈ Γ[k]`, a bijection `e : A(M) ≃ B(M)` is a `Γ_M[k]`-morphism iff there exist
definable restrictions `A(M) ⊆ A' ⊆ A` and `B(M) ⊆ B' ⊆ B` and a `Γ[k]`-morphism `F : A' ⟶ B'`
restricting to `e`. -/
theorem traceGammaHom_iff_exists_restriction (M : HenselianSubstructure P) {k : ℕ}
    (A B : GammaGroundGammaObject P.hc P.B_Γ k)
    (e : (M.gammaTraceObj A).Carrier ≃ (M.gammaTraceObj B).Carrier) :
    (∃ f : M.gammaTraceObj A ⟶ M.gammaTraceObj B, f.toEquiv = e) ↔
      ∃ (X : Fin A.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
        (Y : Fin B.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
        (_ : ∀ i, (X i).carrier ⊆ (A.piece i).carrier)
        (_ : ∀ j, (Y j).carrier ⊆ (B.piece j).carrier)
        (hX_tr : ∀ i, M.gammaTrace (A.piece i).carrier ⊆ (X i).carrier)
        (_ : ∀ j, M.gammaTrace (B.piece j).carrier ⊆ (Y j).carrier)
        (F : A.restrict X ⟶ B.restrict Y),
        ∀ a : (M.gammaTraceObj A).Carrier,
          let fa := F.bijection.equiv ⟨a.1, ⟨a.2.val, hX_tr a.1 a.2.property⟩⟩
          fa.1 = (e a).1 ∧ fa.2.val = (e a).2.val := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨D₁, D₂, hD₁, hD₂, F, hF⟩ := f.exists_witness
    let Y₁ : Fin B.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)) :=
      fun j => (D₂ j).inter (B.piece j)
    let F₁ := Trace.gammaHom_restrictTarget F Y₁ (fun j _ h => h.1)
    let X₁ := Trace.gammaGroundFamilyBijection_preimage F.bijection Y₁
    let X : Fin A.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)) :=
      fun i => (X₁ i).inter (A.piece i)
    let F₂inv := Trace.gammaHom_restrictTarget F₁.symm X (fun i _ h => h.1)
    let Y := Trace.gammaGroundFamilyBijection_preimage F₁.symm.bijection X
    have hX_sub : ∀ i, (X i).carrier ⊆ (A.piece i).carrier := fun _ _ h => h.2
    have hY_sub : ∀ j, (Y j).carrier ⊆ (B.piece j).carrier := fun _ _ h => h.1.2
    have hX_tr : ∀ i, M.gammaTrace (A.piece i).carrier ⊆ (X i).carrier := by
      intro i x hx
      have hxD₁ : x ∈ (D₁ i).carrier := (Trace.mem_of_eq (hD₁ i).symm hx).1
      let b := F.bijection.equiv ⟨i, ⟨x, hxD₁⟩⟩
      have hbm : b.2.val ∈ M.gammaPoints k := M.gammaHom_mem_trace F ⟨i, ⟨x, hxD₁⟩⟩ hx.2
      have hbB : b.2.val ∈ (B.piece b.1).carrier := (Trace.mem_of_eq (hD₂ b.1) ⟨b.2.property, hbm⟩).1
      exact ⟨⟨hxD₁, b.2.property, hbB⟩, hx.1⟩
    have hY_tr : ∀ j, M.gammaTrace (B.piece j).carrier ⊆ (Y j).carrier := by
      intro j y hy
      have hyD₂ : y ∈ (D₂ j).carrier := (Trace.mem_of_eq (hD₂ j).symm hy).1
      have hyY₁ : y ∈ (Y₁ j).carrier := ⟨hyD₂, hy.1⟩
      refine ⟨hyY₁, ?_⟩
      let a := F₁.symm.bijection.equiv ⟨j, ⟨y, hyY₁⟩⟩
      have ham : a.2.val ∈ M.gammaPoints k := M.gammaHom_mem_trace F₁.symm ⟨j, ⟨y, hyY₁⟩⟩ hy.2
      have haA : a.2.val ∈ (A.piece a.1).carrier :=
        (Trace.mem_of_eq (hD₁ a.1) ⟨a.2.property.1, ham⟩).1
      exact ⟨a.2.property, haA⟩
    refine ⟨X, Y, hX_sub, hY_sub, hX_tr, hY_tr, F₂inv.symm, fun a => ?_⟩
    have hfa := hF a
    let y_val : (B.restrict Y).Carrier :=
      ⟨(f.toEquiv a).1, ⟨(f.toEquiv a).2.val, hY_tr _ (f.toEquiv a).2.property⟩⟩
    have hF₁_eq : F₁.bijection.equiv ⟨a.1, ⟨a.2.val, (hX_tr a.1 a.2.property).1⟩⟩ =
        ⟨y_val.1, ⟨y_val.2.val, y_val.2.property.1⟩⟩ :=
      Trace.sigma_subtype_ext hfa.1 hfa.2
    have hF₁symm := congrArg F₁.bijection.equiv.symm hF₁_eq
    rw [Equiv.symm_apply_apply] at hF₁symm
    have hF₂inv_y : F₂inv.bijection.equiv y_val = ⟨a.1, ⟨a.2.val, hX_tr a.1 a.2.property⟩⟩ :=
      Trace.sigma_subtype_ext
        (congrArg (Sigma.fst : (⟨A.tags, X₁⟩ : GammaGroundGammaObject P.hc P.B_Γ k).Carrier → Fin A.tags) hF₁symm.symm)
        (congrArg (fun x : (⟨A.tags, X₁⟩ : GammaGroundGammaObject P.hc P.B_Γ k).Carrier => x.2.val) hF₁symm.symm)
    have hres : F₂inv.symm.bijection.equiv ⟨a.1, ⟨a.2.val, hX_tr a.1 a.2.property⟩⟩ = y_val := by
      change F₂inv.bijection.equiv.symm ⟨a.1, ⟨a.2.val, hX_tr a.1 a.2.property⟩⟩ = y_val
      rw [← hF₂inv_y, Equiv.symm_apply_apply]
    exact ⟨congrArg (Sigma.fst : (B.restrict Y).Carrier → Fin B.tags) hres,
      congrArg (fun x : (B.restrict Y).Carrier => x.2.val) hres⟩
  · rintro ⟨X, Y, hX_sub, hY_sub, hX_tr, hY_tr, F, hF⟩
    have hX : ∀ i, M.gammaTrace (X i).carrier = M.gammaTrace (A.piece i).carrier := fun i =>
      Set.Subset.antisymm (fun _ h => ⟨hX_sub i h.1, h.2⟩) (fun _ h => ⟨hX_tr i h, h.2⟩)
    have hY : ∀ j, M.gammaTrace (Y j).carrier = M.gammaTrace (B.piece j).carrier := fun j =>
      Set.Subset.antisymm (fun _ h => ⟨hY_sub j h.1, h.2⟩) (fun _ h => ⟨hY_tr j h, h.2⟩)
    exact ⟨⟨e, X, Y, hX, hY, F, hF⟩, rfl⟩

/-! #### Counterexample: `U(M) ≅ V(M)` in `RV_M[1]` / `VF_M` need not lift to `U ≅ V` -/

/-- **Counterexample (`RV_M[1]`-isomorphism need not lift to an `RV[1]`-morphism)**.

In `closedRealLaurentKummerGround` with `M = puR = closedRealPuiseuxHenselianSubstructure`,
take `U = {rv(1)}` (cardinality 1) and `V = {rv(1)} ∪ {t ∈ RV | t^2 = rv(-1)}` (cardinality 3,
since `rv(±i) ∉ puR`). Then `U(puR) = V(puR)` (hence `U(puR) ≅ V(puR)` in `RV_{puR}[1]`),
while `U` and `V` are not isomorphic in `RV[1]`. -/
theorem exists_iso_traceRV_not_iso_RV :
    let P := closedRealLaurentKummerGround.toPaperGround
    let M := closedRealPuiseuxHenselianSubstructure
    ∃ U V : GammaGroundRVObject P.hc P.B_Γ 1,
      Nonempty (M.rvTraceObj U ≅ M.rvTraceObj V) ∧ IsEmpty (U ≅ V) := by
  let A := DiamondIntegral.Section8.Closed.ambient
  let P := closedRealLaurentKummerGround.toPaperGround
  let M := closedRealPuiseuxHenselianSubstructure
  -- `negOneRV = rv(-1)` lies in `P.S` (since `-1 ∈ ℝ((t))`).
  let negOneVF : VF A.N := (-1 : VF A.N)
  have h1_memS : (1 : VF A.N).val ∈ (P.S : Set A.N) :=
    P.S.fun_mem Fn.vfOne Fin.elim0 (fun i => i.elim0)
  have hnegOne_mem : negOneVF.val ∈ (P.S : Set A.N) :=
    P.S.fun_mem Fn.vfNeg ![(1 : VF A.N).val] (fun i => by fin_cases i; exact h1_memS)
  have hnegOneRV_mem : iRv negOneVF.val ∈ (P.S : Set A.N) :=
    P.S.fun_mem Fn.rvMap ![negOneVF.val] (fun i => by fin_cases i; exact hnegOne_mem)
  let negOneRV : CanonicalRV.RVSort A.N := CanonicalRV.encodedRv negOneVF
  -- Definable helpers for `{t | t 0 = 1}` and `{t | t 0 = 1 ∨ t 0 * t 0 = rv(-1)}`.
  have hdomRV := (rawRVSpace (M := A.N) 1).definable_domain (P.S : Set A.N)
  have h1fun : (P.S : Set A.N).DefinableFun LRV (fun _ : Fin 1 → A.N => iRVOne (M := A.N)) :=
    (Set.DefinableFun.of_empty (M := A.N) (A := (P.S : Set A.N))
      (Set.DefinableFun.fun_symbol (M := A.N) (L := LRV) Fn.rvOne)).comp (fun i : Fin 0 => i.elim0)
  have hsqfun : (P.S : Set A.N).DefinableFun LRV (fun z : Fin 1 → A.N => iRVMul (z 0) (z 0)) :=
    (Set.DefinableFun.of_empty (M := A.N) (A := (P.S : Set A.N))
      (Set.DefinableFun.fun_symbol (M := A.N) (L := LRV) Fn.rvMul)).comp
      (fun i => by fin_cases i <;> exact Set.DefinableFun.proj LRV)
  have hnegfun : (P.S : Set A.N).DefinableFun LRV (fun _ : Fin 1 → A.N => iRv negOneVF.val) :=
    LRV.definableFun_const (Fin 1) hnegOneRV_mem
  have heq1 : (P.S : Set A.N).Definable LRV {z : Fin 1 → A.N | z 0 = iRVOne} :=
    (Set.DefinableFun.proj LRV (i := (0 : Fin 1))).ofPred_eq h1fun
  have heq2 : (P.S : Set A.N).Definable LRV {z : Fin 1 → A.N | iRVMul (z 0) (z 0) = iRv negOneVF.val} :=
    hsqfun.ofPred_eq hnegfun
  have hUdef : (P.S : Set A.N).Definable LRV
      ((rawRVSpace (M := A.N) 1).preimage {t : Fin 1 → CanonicalRV.RVSort A.N | t 0 = 1}) := by
    have hEq : (rawRVSpace (M := A.N) 1).preimage {t : Fin 1 → CanonicalRV.RVSort A.N | t 0 = 1} =
        (rawRVSpace (M := A.N) 1).domain ∩ {z : Fin 1 → A.N | z 0 = iRVOne} := by
      ext z
      simp only [Space.preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hmem⟩
        refine ⟨hz, ?_⟩
        have hdec : ((rawRVSpace (M := A.N) 1).decode ⟨z, hz⟩ 0).val = z (0 : Fin 1) :=
          congrFun (rvValues_decode (M := A.N) ⟨z, hz⟩) (0 : Fin 1)
        change z (0 : Fin 1) = iRVOne
        rw [← hdec, hmem, RVOperations.one_val]
      · rintro ⟨hz, hz1⟩
        refine ⟨hz, ?_⟩
        have hdec : ((rawRVSpace (M := A.N) 1).decode ⟨z, hz⟩ 0).val = z (0 : Fin 1) :=
          congrFun (rvValues_decode (M := A.N) ⟨z, hz⟩) (0 : Fin 1)
        exact Subtype.ext (hdec.trans (hz1.trans RVOperations.one_val.symm))
    change (P.S : Set A.N).Definable LRV _
    rw [hEq]
    exact hdomRV.inter heq1
  have hVdef : (P.S : Set A.N).Definable LRV
      ((rawRVSpace (M := A.N) 1).preimage
        {t : Fin 1 → CanonicalRV.RVSort A.N | t 0 = 1 ∨ t 0 * t 0 = negOneRV}) := by
    have hEq : (rawRVSpace (M := A.N) 1).preimage
        {t : Fin 1 → CanonicalRV.RVSort A.N | t 0 = 1 ∨ t 0 * t 0 = negOneRV} =
        (rawRVSpace (M := A.N) 1).domain ∩
          ({z : Fin 1 → A.N | z 0 = iRVOne} ∪
            {z : Fin 1 → A.N | iRVMul (z 0) (z 0) = iRv negOneVF.val}) := by
      ext z
      simp only [Space.preimage, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hmem⟩
        refine ⟨hz, ?_⟩
        have hdec : ((rawRVSpace (M := A.N) 1).decode ⟨z, hz⟩ 0).val = z (0 : Fin 1) :=
          congrFun (rvValues_decode (M := A.N) ⟨z, hz⟩) (0 : Fin 1)
        rcases hmem with h1' | h2'
        · left
          change z (0 : Fin 1) = iRVOne
          rw [← hdec, h1', RVOperations.one_val]
        · right
          have hv := congrArg Subtype.val h2'
          rw [RVOperations.mul_val, hdec] at hv
          exact hv
      · rintro ⟨hz, h1' | h2'⟩
        · refine ⟨hz, Or.inl ?_⟩
          have hdec : ((rawRVSpace (M := A.N) 1).decode ⟨z, hz⟩ 0).val = z (0 : Fin 1) :=
            congrFun (rvValues_decode (M := A.N) ⟨z, hz⟩) (0 : Fin 1)
          exact Subtype.ext (hdec.trans (h1'.trans RVOperations.one_val.symm))
        · refine ⟨hz, Or.inr ?_⟩
          have hdec : ((rawRVSpace (M := A.N) 1).decode ⟨z, hz⟩ 0).val = z (0 : Fin 1) :=
            congrFun (rvValues_decode (M := A.N) ⟨z, hz⟩) (0 : Fin 1)
          apply Subtype.ext
          rw [RVOperations.mul_val, hdec]
          exact h2'
    change (P.S : Set A.N).Definable LRV _
    rw [hEq]
    exact hdomRV.inter (heq1.union heq2)
  let Udom : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := A.N) 1) :=
    ⟨{t | t 0 = 1}, GammaGroundDefinable.of_real (B := P.B_Γ) hUdef⟩
  let Vdom : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := A.N) 1) :=
    ⟨{t | t 0 = 1 ∨ t 0 * t 0 = negOneRV}, GammaGroundDefinable.of_real (B := P.B_Γ) hVdef⟩
  -- Pick `iVF ∈ VF A.N` with `iVF^2 = -1` (since `VF A.N` is algebraically closed).
  letI : IsAlgClosed (VF A.N) := VFAlgClosed.isAlgClosed_vfType
  have hex_i : ∃ iVF : VF A.N, iVF * iVF = negOneVF := by
    let poly : Polynomial (VF A.N) := Polynomial.X ^ 2 + 1
    have hdeg : poly.degree ≠ 0 := by
      dsimp only [poly]
      have h2 : (Polynomial.X ^ 2 : Polynomial (VF A.N)).degree = 2 := Polynomial.degree_X_pow 2
      have h1 : (1 : Polynomial (VF A.N)).degree < (Polynomial.X ^ 2 : Polynomial (VF A.N)).degree :=
        lt_of_le_of_lt Polynomial.degree_one_le (by rw [h2]; decide)
      rw [Polynomial.degree_add_eq_left_of_degree_lt h1, h2]
      decide
    obtain ⟨iVF, hi⟩ := IsAlgClosed.exists_root poly hdeg
    have hi' : iVF * iVF + 1 = 0 := by
      have : poly.eval iVF = 0 := hi
      simpa [poly, sq] using this
    exact ⟨iVF, eq_neg_of_add_eq_zero_left hi'⟩
  obtain ⟨iVF, hiVF⟩ := hex_i
  have hvi : P.v iVF = 1 := by
    have h1 : P.v iVF * P.v iVF = 1 := by
      rw [← map_mul, hiVF]
      change P.v (-1 : VF A.N) = 1
      rw [Valuation.map_neg, map_one]
    rcases lt_trichotomy (P.v iVF) 1 with hlt | heq | hgt
    · have : P.v iVF * P.v iVF < 1 := by
        calc P.v iVF * P.v iVF ≤ P.v iVF * 1 := mul_le_mul' le_rfl hlt.le
          _ = P.v iVF := mul_one _
          _ < 1 := hlt
      exact absurd h1 (ne_of_lt this)
    · exact heq
    · have : (1 : P.G) < P.v iVF * P.v iVF := by
        calc (1 : P.G) < P.v iVF := hgt
          _ = P.v iVF * 1 := (mul_one _).symm
          _ ≤ P.v iVF * P.v iVF := mul_le_mul' le_rfl hgt.le
      exact absurd h1 (ne_of_gt this)
  -- Every `t ∈ RV` with `t * t = rv(-1)` equals `rv(iVF)` or `rv(-iVF)`.
  have hsq_eq : ∀ t : CanonicalRV.RVSort A.N, t * t = negOneRV →
      t = CanonicalRV.encodedRv iVF ∨ t = CanonicalRV.encodedRv (-iVF) := by
    intro t ht
    obtain ⟨x, hx⟩ := CanonicalRV.encodedRv_surjective t
    subst hx
    have hsq_rv : CanonicalRV.encodedRv (x * x) = CanonicalRV.encodedRv negOneVF :=
      (RVOperations.rv_mul x x).trans ht
    have hvneg : P.v negOneVF = 1 := by
      change P.v (-1 : VF A.N) = 1
      rw [Valuation.map_neg, map_one]
    have hlt : P.v (x * x - negOneVF) < 1 := by
      have hdiv_rv : CanonicalRV.encodedRv (-(x * x)) = 1 := by
        have h1 : CanonicalRV.encodedRv (negOneVF * (x * x)) =
            CanonicalRV.encodedRv (negOneVF * negOneVF) := by
          calc CanonicalRV.encodedRv (negOneVF * (x * x))
              = CanonicalRV.encodedRv negOneVF * CanonicalRV.encodedRv (x * x) := RVOperations.rv_mul _ _
            _ = CanonicalRV.encodedRv negOneVF * CanonicalRV.encodedRv negOneVF := by rw [hsq_rv]
            _ = CanonicalRV.encodedRv (negOneVF * negOneVF) := (RVOperations.rv_mul _ _).symm
        have h2 : negOneVF * negOneVF = (1 : VF A.N) := by change (-1 : VF A.N) * (-1) = 1; ring
        have h3 : negOneVF * (x * x) = -(x * x) := by change (-1 : VF A.N) * (x * x) = -(x * x); ring
        rw [h2, h3, RVOperations.rv_one] at h1
        exact h1
      have hsub1 : P.v (-(x * x) - 1) < 1 :=
        (Integral.iRv_eq_iRVOne_iff P (-(x * x))).mp
          ((congrArg Subtype.val hdiv_rv).trans RVOperations.one_val)
      have heq : x * x - negOneVF = -(-(x * x) - 1) := by change x * x - (-1 : VF A.N) = _; ring
      rwa [heq, Valuation.map_neg]
    have hprod : P.v ((x - iVF) * (x + iVF)) < 1 := by
      have hfac : (x - iVF) * (x + iVF) = x * x - negOneVF := by
        calc (x - iVF) * (x + iVF) = x * x - iVF * iVF := by ring
          _ = x * x - negOneVF := by rw [hiVF]
      rwa [hfac]
    rw [map_mul] at hprod
    have hi0 : iVF ≠ 0 := fun h0 => by rw [h0, map_zero] at hvi; exact zero_ne_one hvi
    by_cases h1 : P.v (x - iVF) < 1
    · left
      have hdiv : P.v (x * iVF⁻¹ - 1) < 1 := by
        have heq : x * iVF⁻¹ - 1 = (x - iVF) * iVF⁻¹ := by field_simp
        rw [heq, map_mul, map_inv₀, hvi, inv_one, mul_one]
        exact h1
      have hrv1 : CanonicalRV.encodedRv (x * iVF⁻¹) = 1 :=
        Subtype.ext (((Integral.iRv_eq_iRVOne_iff P (x * iVF⁻¹)).mpr hdiv).trans RVOperations.one_val.symm)
      have hmul : x = (x * iVF⁻¹) * iVF := by field_simp
      conv_lhs => rw [hmul]
      rw [RVOperations.rv_mul, hrv1, one_mul]
    · right
      have h2 : P.v (x + iVF) < 1 := by
        have hge : (1 : P.G) ≤ P.v (x - iVF) := not_lt.mp h1
        by_contra hnot
        have hge2 : (1 : P.G) ≤ P.v (x + iVF) := not_lt.mp hnot
        have hmul1 : (1 : P.G) ≤ P.v (x - iVF) * P.v (x + iVF) := by
          simpa only [one_mul] using mul_le_mul' hge hge2
        exact not_lt_of_ge hmul1 hprod
      have hdiv : P.v (x * (-iVF)⁻¹ - 1) < 1 := by
        have heq : x * (-iVF)⁻¹ - 1 = (x + iVF) * (-iVF)⁻¹ := by field_simp; ring
        rw [heq, map_mul, map_inv₀, Valuation.map_neg, hvi, inv_one, mul_one]
        exact h2
      have hrv1 : CanonicalRV.encodedRv (x * (-iVF)⁻¹) = 1 :=
        Subtype.ext (((Integral.iRv_eq_iRVOne_iff P (x * (-iVF)⁻¹)).mpr hdiv).trans RVOperations.one_val.symm)
      have hmul : x = (x * (-iVF)⁻¹) * (-iVF) := by field_simp
      conv_lhs => rw [hmul]
      rw [RVOperations.rv_mul, hrv1, one_mul]
  have hVfin : Vdom.carrier.Finite := by
    refine ((Set.finite_singleton (fun _ : Fin 1 => (1 : CanonicalRV.RVSort A.N))).union
      ((Set.finite_singleton (fun _ : Fin 1 => CanonicalRV.encodedRv iVF)).union
        (Set.finite_singleton (fun _ : Fin 1 => CanonicalRV.encodedRv (-iVF))))).subset ?_
    intro t ht
    have hfun (c : CanonicalRV.RVSort A.N) (h : t 0 = c) : t = fun _ => c := by
      funext i; rw [Fin.fin_one_eq_zero i]; exact h
    rcases ht with h1 | h2
    · exact Or.inl (hfun 1 h1)
    · rcases hsq_eq (t 0) h2 with hi | hni
      · exact Or.inr (Or.inl (hfun _ hi))
      · exact Or.inr (Or.inr (hfun _ hni))
  -- Constant volume `1` on `Vdom` (and restricted to `Udom`).
  let Fcode : (Fin 1 → A.N) → Fin 1 → A.N := fun _ _ => iRVOne
  have hFcode : P.B_Γ.real.DefinableMap LRV Fcode := fun _ =>
    (Set.DefinableFun.of_empty (M := A.N) (A := P.B_Γ.real)
      (Set.DefinableFun.fun_symbol (M := A.N) (L := LRV) Fn.rvOne)).comp (fun i : Fin 0 => i.elim0)
  have hFdom : ∀ c : (rawRVSpace (M := A.N) 1).domain, Fcode c.val ∈ (rawRVSpace (M := A.N) 1).domain :=
    fun _ => ⟨fun _ => 1, funext fun _ => RVOperations.one_val⟩
  let Mmap : Map (DefSet.univ (rawRVSpace (M := A.N) 1) P.B_Γ.real)
      (DefSet.univ (rawRVSpace (M := A.N) 1) P.B_Γ.real) :=
    Map.ofCodes (DefSet.univ (rawRVSpace (M := A.N) 1) P.B_Γ.real)
      (fun _ _ => 1) Fcode hFcode hFdom (fun c => by
        apply rvValues_injective
        funext i
        rw [rvValues_decode]
        exact RVOperations.one_val.symm)
  let hconst_vol : GammaGroundMap Vdom (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace (M := A.N) 1)) :=
    GammaGroundMap.ofGlobal Vdom _ Mmap (fun _ => Set.mem_univ _)
  have hVfin_sub : Finite Vdom := Set.finite_coe_iff.mpr hVfin
  let Vobj : GammaGroundRVObject P.hc P.B_Γ 1 :=
    ⟨1, Vdom, hconst_vol, fun _ => Set.toFinite _,
      fun _ _ => by
        change (1 : CanonicalRV.RVSort A.N).val ≠ iRVZero
        rw [RVOperations.one_val]
        exact RVCalc.rv_one_ne_zero inferInstance⟩
  let Uobj : GammaGroundRVObject P.hc P.B_Γ 1 :=
    Vobj.restrict Udom (fun _ h => Or.inl h)
  -- Neither `rv(iVF)` nor `rv(-iVF)` lies in `M = puR`.
  have hnot_puR : ∀ t : CanonicalRV.RVSort A.N, t * t = negOneRV → t.val ∉ M.sub := by
    intro t ht htM
    obtain ⟨x, hx⟩ := M.rv_surjective_field t htM
    have hsq_rv : CanonicalRV.encodedRv (x.val * x.val) = CanonicalRV.encodedRv negOneVF := by
      rw [RVOperations.rv_mul]
      change rv A.N x.val * rv A.N x.val = negOneRV
      rw [hx, ht]
    have hdiv_rv : CanonicalRV.encodedRv (-(x.val * x.val)) = 1 := by
      have h1 : CanonicalRV.encodedRv (negOneVF * (x.val * x.val)) =
          CanonicalRV.encodedRv (negOneVF * negOneVF) := by
        calc CanonicalRV.encodedRv (negOneVF * (x.val * x.val))
            = CanonicalRV.encodedRv negOneVF * CanonicalRV.encodedRv (x.val * x.val) := RVOperations.rv_mul _ _
          _ = CanonicalRV.encodedRv negOneVF * CanonicalRV.encodedRv negOneVF := by rw [hsq_rv]
          _ = CanonicalRV.encodedRv (negOneVF * negOneVF) := (RVOperations.rv_mul _ _).symm
      have h2 : negOneVF * negOneVF = (1 : VF A.N) := by change (-1 : VF A.N) * (-1) = 1; ring
      have h3 : negOneVF * (x.val * x.val) = -(x.val * x.val) := by
        change (-1 : VF A.N) * (x.val * x.val) = -(x.val * x.val); ring
      rw [h2, h3, RVOperations.rv_one] at h1
      exact h1
    have hlt1 : P.v (x.val * x.val + 1) < 1 := by
      have hsub1 : P.v (-(x.val * x.val) - 1) < 1 :=
        (Integral.iRv_eq_iRVOne_iff P (-(x.val * x.val))).mp
          ((congrArg Subtype.val hdiv_rv).trans RVOperations.one_val)
      have heq : x.val * x.val + 1 = -(-(x.val * x.val) - 1) := by ring
      rwa [heq, Valuation.map_neg]
    have hvx : P.v x.val ≤ 1 := by
      by_contra hgt
      have h1lt : (1 : P.G) < P.v x.val := not_le.mp hgt
      have hsq_gt : (1 : P.G) < P.v (x.val * x.val) := by
        rw [map_mul]
        calc (1 : P.G) < P.v x.val := h1lt
          _ = P.v x.val * 1 := (mul_one _).symm
          _ ≤ P.v x.val * P.v x.val := mul_le_mul' le_rfl h1lt.le
      have hadd : P.v (x.val * x.val + 1) = P.v (x.val * x.val) :=
        P.v.map_add_eq_of_lt_left (by rwa [map_one])
      exact not_lt_of_ge hsq_gt.le (hadd ▸ hlt1)
    obtain ⟨r, hr⟩ := x.property
    obtain ⟨N, hN, hNmem⟩ := Trace.realPuiseux_finset_common_level (Finset.univ : Finset (Fin 1)) (fun _ => r)
    let xR : (P.v.comap (ambientRealPuiseuxSubfield A).subtype).valuationSubring := ⟨x, hvx⟩
    obtain ⟨F, hF⟩ := Trace.exists_realPowerSeriesLevelHom_of_mem_level A P.v P.hv hN xR r hr
      (hNmem (0 : Fin 1) (Finset.mem_univ _))
    have hmem_max : Trace.realPowerSeriesLevelHom A P.v P.hv hN (F * F + 1) ∈
        IsLocalRing.maximalIdeal (P.v.comap (ambientRealPuiseuxSubfield A).subtype).valuationSubring := by
      rw [map_add, map_mul, map_one, hF, Valuation.mem_maximalIdeal_iff]
      exact hlt1
    have hFmax : F * F + 1 ∈ IsLocalRing.maximalIdeal (PowerSeries ℝ) :=
      (Trace.realPowerSeriesLevelHom_mem_maximalIdeal_iff A P.v P.hv hN (F * F + 1)).mp hmem_max
    rw [Trace.powerSeries_mem_maximalIdeal_iff, map_add, map_mul, map_one] at hFmax
    nlinarith
  have htrace_eq : M.rvTrace Uobj.domain.carrier = M.rvTrace Vobj.domain.carrier := by
    ext t
    constructor
    · rintro ⟨htU, htM⟩
      exact ⟨Or.inl htU, htM⟩
    · rintro ⟨htV, htM⟩
      refine ⟨?_, htM⟩
      rcases htV with h1 | h2
      · exact h1
      · exact False.elim (hnot_puR (t (0 : Fin 1)) h2 (htM (0 : Fin 1)))
  have hhom : M.rvTraceObj Uobj ⟶ M.rvTraceObj Vobj :=
    { toEquiv :=
        { toFun := fun a => ⟨a.val, Trace.mem_of_eq htrace_eq a.property⟩
          invFun := fun b => ⟨b.val, Trace.mem_of_eq htrace_eq.symm b.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exists_witness := ⟨Udom, Udom, rfl, htrace_eq, GammaGroundBijection.id Udom, fun _ => rfl⟩ }
  refine ⟨Uobj, Vobj, ⟨asIso hhom⟩, ⟨fun e => ?_⟩⟩
  let F : GammaGroundBijection Uobj.domain Vobj.domain := e.hom
  let p₁ : Vobj.domain := ⟨fun _ => 1, Or.inl rfl⟩
  let p₂ : Vobj.domain := ⟨fun _ => CanonicalRV.encodedRv iVF,
    Or.inr ((RVOperations.rv_mul iVF iVF).symm.trans (by rw [hiVF]))⟩
  obtain ⟨u₁, hu₁⟩ := F.bijective.2 p₁
  obtain ⟨u₂, hu₂⟩ := F.bijective.2 p₂
  have hu_eq : u₁ = u₂ := by
    apply Subtype.ext
    funext i
    change Fin 1 at i
    rw [Fin.fin_one_eq_zero i]
    exact u₁.property.trans u₂.property.symm
  have hp_eq : p₁ = p₂ := hu₁.symm.trans (hu_eq ▸ hu₂)
  have h1i : (1 : CanonicalRV.RVSort A.N) = CanonicalRV.encodedRv iVF :=
    congrFun (congrArg Subtype.val hp_eq) 0
  have hsq1 : (1 : CanonicalRV.RVSort A.N) = negOneRV := by
    calc (1 : CanonicalRV.RVSort A.N) = 1 * 1 := (one_mul 1).symm
      _ = CanonicalRV.encodedRv iVF * CanonicalRV.encodedRv iVF := by rw [h1i]
      _ = CanonicalRV.encodedRv (iVF * iVF) := (RVOperations.rv_mul iVF iVF).symm
      _ = negOneRV := by rw [hiVF]
  have hlt2 : P.v (-1 - 1 : VF A.N) < 1 :=
    (Integral.iRv_eq_iRVOne_iff P (-1 : VF A.N)).mp
      ((congrArg Subtype.val hsq1.symm).trans RVOperations.one_val)
  have h2_mem : Trace.realPowerSeriesLevelHom A P.v P.hv (N := 1) (by omega) (-2 : PowerSeries ℝ) ∈
      IsLocalRing.maximalIdeal (P.v.comap (ambientRealPuiseuxSubfield A).subtype).valuationSubring := by
    rw [Valuation.mem_maximalIdeal_iff]
    change P.v ((Trace.realPowerSeriesLevelHom A P.v P.hv (N := 1) (by omega) (-2 : PowerSeries ℝ)).val.val) < 1
    have hval : (Trace.realPowerSeriesLevelHom A P.v P.hv (N := 1) (by omega) (-2 : PowerSeries ℝ)).val.val =
        (-1 - 1 : VF A.N) := by
      have h2 : (-2 : PowerSeries ℝ) = -1 - 1 := by ring
      rw [h2, map_sub, map_neg, map_one]
      rfl
    rwa [hval]
  have h2max := (Trace.realPowerSeriesLevelHom_mem_maximalIdeal_iff A P.v P.hv (N := 1) (by omega) (-2 : PowerSeries ℝ)).mp h2_mem
  rw [Trace.powerSeries_mem_maximalIdeal_iff, map_neg, map_ofNat] at h2max
  norm_num at h2max

/-- **Counterexample (`VF_M`-isomorphism need not lift to a `VF_*`-morphism)**.

In `closedRealLaurentKummerGround` with `M = puR = closedRealPuiseuxHenselianSubstructure`,
take `A = {(1, ·)} ⊆ VF^1 × RV^0` (cardinality 1) and
`B = {(x, ·) ∈ VF^1 × RV^0 | x = 1 ∨ x^2 = -1}` (cardinality 3, since `±i ∉ puR`).
Then `A(puR) = B(puR)` (hence `A(puR) ≅ B(puR)` in `VF_{puR}`), while `IsEmpty (A ≅ B)` in `VF_*`. -/
theorem exists_iso_traceVF_not_iso_VF :
    let P := closedRealLaurentKummerGround.toPaperGround
    let M := closedRealPuiseuxHenselianSubstructure
    ∃ A B : GammaGroundFiniteVFObject P.hc P.B_Γ,
      Nonempty (M.vfTraceObj A ≅ M.vfTraceObj B) ∧ IsEmpty (A ≅ B) := by
  let Amb := DiamondIntegral.Section8.Closed.ambient
  let P := closedRealLaurentKummerGround.toPaperGround
  let M := closedRealPuiseuxHenselianSubstructure
  have h1_mem : (1 : VF Amb.N).val ∈ (P.S : Set Amb.N) :=
    P.S.fun_mem Fn.vfOne Fin.elim0 (fun i => i.elim0)
  have hm1_mem : (-1 : VF Amb.N).val ∈ (P.S : Set Amb.N) :=
    P.S.fun_mem Fn.vfNeg ![(1 : VF Amb.N).val] (fun i => by fin_cases i; exact h1_mem)
  have hAdef : (P.S : Set Amb.N).Definable LRV
      ((rawVFSpace (M := Amb.N) 1).preimage {x : Fin 1 → VF Amb.N | x 0 = 1}) := by
    have hdom := (rawVFSpace (M := Amb.N) 1).definable_domain (P.S : Set Amb.N)
    have h1 := LRV.definableFun_const (Fin 1) h1_mem
    have heq := (Set.DefinableFun.proj LRV (i := (0 : Fin 1))).ofPred_eq h1
    have hEq : (rawVFSpace (M := Amb.N) 1).preimage {x : Fin 1 → VF Amb.N | x 0 = 1} =
        (rawVFSpace (M := Amb.N) 1).domain ∩ {z : Fin 1 → Amb.N | z 0 = (1 : VF Amb.N).val} := by
      ext z
      simp only [Space.preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hx⟩
        refine ⟨hz, ?_⟩
        change z (0 : Fin 1) = (1 : VF Amb.N).val
        rw [← Integral.rawVFSpace1_decode_zero z hz, hx]
      · rintro ⟨hz, hz1⟩
        refine ⟨hz, Subtype.ext ?_⟩
        rw [Integral.rawVFSpace1_decode_zero z hz]
        exact hz1
    change (P.S : Set Amb.N).Definable LRV _
    rw [hEq]
    exact hdom.inter heq
  have hBdef : (P.S : Set Amb.N).Definable LRV
      ((rawVFSpace (M := Amb.N) 1).preimage {x : Fin 1 → VF Amb.N | x 0 = 1 ∨ x 0 * x 0 = -1}) := by
    have hdom := (rawVFSpace (M := Amb.N) 1).definable_domain (P.S : Set Amb.N)
    have h1 := LRV.definableFun_const (Fin 1) h1_mem
    have hm1 := LRV.definableFun_const (Fin 1) hm1_mem
    have hsq : (P.S : Set Amb.N).DefinableFun LRV (fun z : Fin 1 → Amb.N => iVFMul (z 0) (z 0)) :=
      (Set.DefinableFun.of_empty (M := Amb.N) (A := (P.S : Set Amb.N))
        (Set.DefinableFun.fun_symbol (M := Amb.N) (L := LRV) Fn.vfMul)).comp
        (fun i => by fin_cases i <;> exact Set.DefinableFun.proj LRV)
    have heq1 := (Set.DefinableFun.proj LRV (i := (0 : Fin 1))).ofPred_eq h1
    have heq2 := hsq.ofPred_eq hm1
    have hEq : (rawVFSpace (M := Amb.N) 1).preimage {x : Fin 1 → VF Amb.N | x 0 = 1 ∨ x 0 * x 0 = -1} =
        (rawVFSpace (M := Amb.N) 1).domain ∩
          ({z : Fin 1 → Amb.N | z 0 = (1 : VF Amb.N).val} ∪
            {z : Fin 1 → Amb.N | iVFMul (z 0) (z 0) = (-1 : VF Amb.N).val}) := by
      ext z
      simp only [Space.preimage, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hx | hsqx⟩
        · refine ⟨hz, Or.inl ?_⟩
          change z (0 : Fin 1) = (1 : VF Amb.N).val
          rw [← Integral.rawVFSpace1_decode_zero z hz, hx]
        · refine ⟨hz, Or.inr ?_⟩
          have hd := Integral.rawVFSpace1_decode_zero z hz
          have hmul : iVFMul (z (0 : Fin 1)) (z (0 : Fin 1)) =
              ((((rawVFSpace (M := Amb.N) 1).decode ⟨z, hz⟩ : Fin 1 → VF Amb.N) 0) *
                (((rawVFSpace (M := Amb.N) 1).decode ⟨z, hz⟩ : Fin 1 → VF Amb.N) 0)).val := by
            change iVFMul (z (0 : Fin 1)) (z (0 : Fin 1)) = iVFMul _ _
            rw [hd]
          change iVFMul (z (0 : Fin 1)) (z (0 : Fin 1)) = (-1 : VF Amb.N).val
          rw [hmul, hsqx]
      · rintro ⟨hz, hz1 | hz2⟩
        · refine ⟨hz, Or.inl (Subtype.ext ?_)⟩
          rw [Integral.rawVFSpace1_decode_zero z hz]
          exact hz1
        · refine ⟨hz, Or.inr (Subtype.ext ?_)⟩
          change iVFMul (((rawVFSpace (M := Amb.N) 1).decode ⟨z, hz⟩ : Fin 1 → VF Amb.N) 0).val
            (((rawVFSpace (M := Amb.N) 1).decode ⟨z, hz⟩ : Fin 1 → VF Amb.N) 0).val = (-1 : VF Amb.N).val
          rw [Integral.rawVFSpace1_decode_zero z hz]
          exact hz2
    change (P.S : Set Amb.N).Definable LRV _
    rw [hEq]
    exact hdom.inter (heq1.union heq2)
  let Avf : GammaGroundDefSet P.hc P.B_Γ (rawVFSpace (M := Amb.N) 1) :=
    ⟨{x | x 0 = 1}, GammaGroundDefinable.of_real (B := P.B_Γ) hAdef⟩
  let Bvf : GammaGroundDefSet P.hc P.B_Γ (rawVFSpace (M := Amb.N) 1) :=
    ⟨{x | x 0 = 1 ∨ x 0 * x 0 = -1}, GammaGroundDefinable.of_real (B := P.B_Γ) hBdef⟩
  let Aobj : GammaGroundFiniteVFObject P.hc P.B_Γ :=
    ⟨1, 0, Avf.prod (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace (M := Amb.N) 0)),
      fun _ => Set.Subsingleton.finite (fun t₁ _ t₂ _ => funext fun i => i.elim0)⟩
  let Bobj : GammaGroundFiniteVFObject P.hc P.B_Γ :=
    ⟨1, 0, Bvf.prod (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace (M := Amb.N) 0)),
      fun _ => Set.Subsingleton.finite (fun t₁ _ t₂ _ => funext fun i => i.elim0)⟩
  have htrace_eq : M.trace Aobj.domain.carrier = M.trace Bobj.domain.carrier := by
    ext q
    constructor
    · rintro ⟨⟨hq1, hq2⟩, hqM⟩
      exact ⟨⟨Or.inl hq1, hq2⟩, hqM⟩
    · rintro ⟨⟨hq1 | hqsq, hq2⟩, hqM⟩
      · exact ⟨⟨hq1, hq2⟩, hqM⟩
      · exfalso
        have hxM : q.1 0 ∈ M.field := (M.fieldBase.mem_iff (q.1 0)).mpr (hqM.1 0)
        have hsq : ((⟨q.1 0, hxM⟩ : ambientRealPuiseuxSubfield Amb).val ^ 2 : VF Amb.N) =
            ambientRealPuiseuxHom Amb (-1 : RealPuiseux) := by
          rw [sq, map_neg, map_one]
          exact hqsq
        have hnn : Trace.realPuiseuxNonneg (-1 : RealPuiseux) :=
          (realPuiseux_sq_image_eq_nonneg Amb (-1)).mp ⟨⟨q.1 0, hxM⟩, hsq⟩
        rcases hnn with h0 | hpos
        · exact neg_ne_zero.mpr (one_ne_zero : (1 : RealPuiseux) ≠ 0) h0
        · have hlead : ((-1 : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff = -1 := by
            have h1 : ((-1 : RealPuiseux) : HahnSeries ℚ ℝ) = HahnSeries.single (0 : ℚ) (-1 : ℝ) := by
              change -(HahnSeries.single (0 : ℚ) (1 : ℝ)) = HahnSeries.single (0 : ℚ) (-1 : ℝ)
              exact (HahnSeries.single_neg 0 1).symm
            rw [h1, HahnSeries.leadingCoeff_eq, HahnSeries.order_single (by norm_num : (-1 : ℝ) ≠ 0),
              HahnSeries.coeff_single_same]
          linarith
  have hobj_eq : M.vfTraceObj Aobj = M.vfTraceObj Bobj := by
    change TraceVFObj.mk 1 0 (M.trace Aobj.domain.carrier) _ = TraceVFObj.mk 1 0 (M.trace Bobj.domain.carrier) _
    congr 1
  refine ⟨Aobj, Bobj, ⟨hobj_eq ▸ Iso.refl (M.vfTraceObj Aobj)⟩, ⟨fun e => ?_⟩⟩
  letI : IsAlgClosed (VF Amb.N) := VFAlgClosed.isAlgClosed_vfType
  have hex_i : ∃ iVF : VF Amb.N, iVF * iVF = -1 := by
    let poly : Polynomial (VF Amb.N) := Polynomial.X ^ 2 + 1
    have hdeg : poly.degree ≠ 0 := by
      dsimp only [poly]
      have h2 : (Polynomial.X ^ 2 : Polynomial (VF Amb.N)).degree = 2 := Polynomial.degree_X_pow 2
      have h1 : (1 : Polynomial (VF Amb.N)).degree < (Polynomial.X ^ 2 : Polynomial (VF Amb.N)).degree :=
        lt_of_le_of_lt Polynomial.degree_one_le (by rw [h2]; decide)
      rw [Polynomial.degree_add_eq_left_of_degree_lt h1, h2]
      decide
    obtain ⟨iVF, hi⟩ := IsAlgClosed.exists_root poly hdeg
    exact ⟨iVF, eq_neg_of_add_eq_zero_left (by simpa [poly, sq] using (hi : poly.eval iVF = 0))⟩
  obtain ⟨iVF, hiVF⟩ := hex_i
  let F : GammaGroundBijection Aobj.domain Bobj.domain := e.hom
  let p₁ : Bobj.domain := ⟨(fun _ => 1, Fin.elim0), Or.inl rfl, Set.mem_univ _⟩
  let p₂ : Bobj.domain := ⟨(fun _ => iVF, Fin.elim0), Or.inr hiVF, Set.mem_univ _⟩
  obtain ⟨a₁, ha₁⟩ := F.bijective.2 p₁
  obtain ⟨a₂, ha₂⟩ := F.bijective.2 p₂
  have ha_eq : a₁ = a₂ := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      rw [Fin.fin_one_eq_zero i]
      exact a₁.property.1.trans a₂.property.1.symm
    · funext j; exact j.elim0
  have hp_eq : p₁ = p₂ := ha₁.symm.trans (ha_eq ▸ ha₂)
  have h1i : (1 : VF Amb.N) = iVF := congrFun (congrArg (fun x : Bobj.domain => x.val.1) hp_eq) 0
  have h1m1 : (1 : VF Amb.N) = -1 := by
    calc (1 : VF Amb.N) = 1 * 1 := (one_mul 1).symm
      _ = iVF * iVF := by rw [h1i]
      _ = -1 := hiVF
  haveI : CharZero (VF Amb.N) := P.charZero
  have h20 : (2 : VF Amb.N) = 0 := by
    calc (2 : VF Amb.N) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := by conv_lhs => rhs; rw [h1m1]
      _ = 0 := add_neg_cancel 1
  exact two_ne_zero h20

end ConstructibleCategories

/-! ### Part 5 (Item 4): `M`-constructible Grothendieck semirings and congruences
`F_M`, `R_M`, `G_M`, and `RES` -/

namespace Trace

section BijectionGluingAndTags

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- Extensionality for `TraceRVObj` with the same arity. -/
theorem traceRVObj_mk_eq {M : HenselianSubstructure P} {k n : ℕ}
    {c₁ c₂ : Set (Fin n → CanonicalRV.RVSort U)}
    {v₁ : c₁ → Fin k → CanonicalRV.RVSort U} {v₂ : c₂ → Fin k → CanonicalRV.RVSort U}
    {i₁ i₂} (hc : c₁ = c₂) (hv : ∀ t (ht : t ∈ c₁), v₁ ⟨t, ht⟩ = v₂ ⟨t, hc ▸ ht⟩) :
    (TraceRVObj.mk n c₁ v₁ i₁ : TraceRVObj M k) = TraceRVObj.mk n c₂ v₂ i₂ := by
  subst hc
  have hveq : v₁ = v₂ := funext fun t => hv t.val t.property
  subst hveq
  rfl

/-- Glue two definable bijections `f : A₁ ≃ B₁` and `g : A₂ ≃ B₂` on disjoint domains and
disjoint codomains into a definable bijection `A₁ ∪ A₂ ≃ B₁ ∪ B₂`. -/
def gammaGroundBijection_union {Sp₁ Sp₂ : Space LRV U}
    {A₁ A₂ : GammaGroundDefSet P.hc P.B_Γ Sp₁}
    {B₁ B₂ : GammaGroundDefSet P.hc P.B_Γ Sp₂}
    (f : GammaGroundBijection A₁ B₁) (g : GammaGroundBijection A₂ B₂)
    (hA : Disjoint A₁.carrier A₂.carrier) (hB : Disjoint B₁.carrier B₂.carrier) :
    GammaGroundBijection (A₁.union A₂) (B₁.union B₂) where
  map :=
    ((GammaGroundMap.inclusion (A := B₁) (B := B₁.union B₂) (fun _ h => Or.inl h)).comp f.map).union
      ((GammaGroundMap.inclusion (A := B₂) (B := B₁.union B₂) (fun _ h => Or.inr h)).comp g.map)
  bijective := by
    let F1 := (GammaGroundMap.inclusion (A := B₁) (B := B₁.union B₂) (fun _ h => Or.inl h)).comp f.map
    let G1 := (GammaGroundMap.inclusion (A := B₂) (B := B₁.union B₂) (fun _ h => Or.inr h)).comp g.map
    constructor
    · intro x y hxy
      by_cases hx : x.val ∈ A₁.carrier
      · by_cases hy : y.val ∈ A₁.carrier
        · have hx' : (F1.union G1) x = F1 ⟨x.val, hx⟩ := GammaGroundMap.union_on_left F1 G1 ⟨x.val, hx⟩
          have hy' : (F1.union G1) y = F1 ⟨y.val, hy⟩ := GammaGroundMap.union_on_left F1 G1 ⟨y.val, hy⟩
          have h1 : (f.map ⟨x.val, hx⟩).val = (f.map ⟨y.val, hy⟩).val :=
            congrArg (Subtype.val : B₁.union B₂ → _) (hx'.symm.trans (hxy.trans hy'))
          exact Subtype.ext (congrArg (Subtype.val : A₁ → _) (f.bijective.1 (Subtype.ext h1)))
        · exfalso
          have hx' : (F1.union G1) x = F1 ⟨x.val, hx⟩ := GammaGroundMap.union_on_left F1 G1 ⟨x.val, hx⟩
          have hy2 : y.val ∈ A₂.carrier := y.property.resolve_left hy
          have hy' : (F1.union G1) y = G1 ⟨y.val, hy2⟩ := GammaGroundMap.union_on_right F1 G1 hA ⟨y.val, hy2⟩
          have h1 : (f.map ⟨x.val, hx⟩).val = (g.map ⟨y.val, hy2⟩).val :=
            congrArg (Subtype.val : B₁.union B₂ → _) (hx'.symm.trans (hxy.trans hy'))
          exact Set.disjoint_left.mp hB (f.map ⟨x.val, hx⟩).property (h1 ▸ (g.map ⟨y.val, hy2⟩).property)
      · have hx2 : x.val ∈ A₂.carrier := x.property.resolve_left hx
        by_cases hy : y.val ∈ A₁.carrier
        · exfalso
          have hx' : (F1.union G1) x = G1 ⟨x.val, hx2⟩ := GammaGroundMap.union_on_right F1 G1 hA ⟨x.val, hx2⟩
          have hy' : (F1.union G1) y = F1 ⟨y.val, hy⟩ := GammaGroundMap.union_on_left F1 G1 ⟨y.val, hy⟩
          have h1 : (g.map ⟨x.val, hx2⟩).val = (f.map ⟨y.val, hy⟩).val :=
            congrArg (Subtype.val : B₁.union B₂ → _) (hx'.symm.trans (hxy.trans hy'))
          exact Set.disjoint_left.mp hB (f.map ⟨y.val, hy⟩).property (h1.symm ▸ (g.map ⟨x.val, hx2⟩).property)
        · have hy2 : y.val ∈ A₂.carrier := y.property.resolve_left hy
          have hx' : (F1.union G1) x = G1 ⟨x.val, hx2⟩ := GammaGroundMap.union_on_right F1 G1 hA ⟨x.val, hx2⟩
          have hy' : (F1.union G1) y = G1 ⟨y.val, hy2⟩ := GammaGroundMap.union_on_right F1 G1 hA ⟨y.val, hy2⟩
          have h1 : (g.map ⟨x.val, hx2⟩).val = (g.map ⟨y.val, hy2⟩).val :=
            congrArg (Subtype.val : B₁.union B₂ → _) (hx'.symm.trans (hxy.trans hy'))
          exact Subtype.ext (congrArg (Subtype.val : A₂ → _) (g.bijective.1 (Subtype.ext h1)))
    · intro z
      rcases z.property with hz1 | hz2
      · obtain ⟨a, ha⟩ := f.bijective.2 ⟨z.val, hz1⟩
        refine ⟨⟨a.val, Or.inl a.property⟩, ?_⟩
        rw [GammaGroundMap.union_on_left F1 G1 a]
        exact Subtype.ext (congrArg (Subtype.val : B₁ → _) ha)
      · obtain ⟨b, hb⟩ := g.bijective.2 ⟨z.val, hz2⟩
        refine ⟨⟨b.val, Or.inr b.property⟩, ?_⟩
        rw [GammaGroundMap.union_on_right F1 G1 hA b]
        exact Subtype.ext (congrArg (Subtype.val : B₂ → _) hb)

/-- Transport a `GammaGroundBijection` along equalities of domain and codomain carriers. -/
def gammaGroundBijection_castCarrier {Sp₁ Sp₂ : Space LRV U}
    {A A' : GammaGroundDefSet P.hc P.B_Γ Sp₁} {B B' : GammaGroundDefSet P.hc P.B_Γ Sp₂}
    (hA : A.carrier = A'.carrier) (hB : B.carrier = B'.carrier)
    (F : GammaGroundBijection A B) : GammaGroundBijection A' B' := by
  have h1 : A = A' := by cases A; cases A'; cases hA; rfl
  have h2 : B = B' := by cases B; cases B'; cases hB; rfl
  subst h1; subst h2
  exact F

theorem mem_sub_vfZero (M : TraceSubstructure P) : (0 : VF U).val ∈ M.sub :=
  M.sub.fun_mem Fn.vfZero Fin.elim0 (fun i => i.elim0)

theorem mem_sub_rvZero (M : TraceSubstructure P) : (iRVZero (M := U)) ∈ M.sub :=
  M.sub.fun_mem Fn.rvZero Fin.elim0 (fun i => i.elim0)

theorem mem_sub_rvOne (M : TraceSubstructure P) : (iRVOne (M := U)) ∈ M.sub :=
  M.sub.fun_mem Fn.rvOne Fin.elim0 (fun i => i.elim0)

theorem rvLeftTag_mem_rvPoints_iff (M : TraceSubstructure P) {n m : ℕ}
    (t : Fin n → CanonicalRV.RVSort U) :
    rvLeftTag m t ∈ M.rvPoints (1 + (n + m)) ↔ t ∈ M.rvPoints n := by
  constructor
  · intro h i
    simpa only [rvLeftTag, rvAppend, Fin.append_right, Fin.append_left] using
      h (Fin.natAdd 1 (Fin.castAdd m i))
  · intro h i
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simpa only [rvLeftTag, Fin.append_left] using mem_sub_rvZero M
    · refine Fin.addCases (fun k => ?_) (fun _ => ?_) j
      · simpa only [rvLeftTag, rvAppend, Fin.append_right, Fin.append_left] using h k
      · simpa only [rvLeftTag, rvAppend, rvZeroTuple, Fin.append_right] using mem_sub_rvZero M

theorem rvRightTag_mem_rvPoints_iff (M : TraceSubstructure P) {n m : ℕ}
    (t : Fin m → CanonicalRV.RVSort U) :
    rvRightTag n t ∈ M.rvPoints (1 + (n + m)) ↔ t ∈ M.rvPoints m := by
  constructor
  · intro h i
    simpa only [rvRightTag, rvAppend, Fin.append_right] using
      h (Fin.natAdd 1 (Fin.natAdd n i))
  · intro h i
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simpa only [rvRightTag, Fin.append_left] using mem_sub_rvOne M
    · refine Fin.addCases (fun _ => ?_) (fun k => ?_) j
      · simpa only [rvRightTag, rvAppend, rvZeroTuple, Fin.append_right, Fin.append_left] using
          mem_sub_rvZero M
      · simpa only [rvRightTag, rvAppend, Fin.append_right] using h k

theorem mixedLeftTag_mem_mixedPoints_iff (M : TraceSubstructure P) {n r m s : ℕ}
    (a : DiamondIntegral.Section2.Mixed U n r) :
    mixedLeftTag m s a ∈ M.mixedPoints (n + m) (1 + (r + s)) ↔ a ∈ M.mixedPoints n r := by
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨fun i => ?_, (rvLeftTag_mem_rvPoints_iff M a.2).mp ht⟩
    simpa only [mixedLeftTag, vfAppend, Fin.append_left] using hx (Fin.castAdd m i)
  · rintro ⟨hx, ht⟩
    refine ⟨fun i => ?_, (rvLeftTag_mem_rvPoints_iff M a.2).mpr ht⟩
    refine Fin.addCases (fun j => ?_) (fun _ => ?_) i
    · simpa only [mixedLeftTag, vfAppend, Fin.append_left] using hx j
    · simpa only [mixedLeftTag, vfAppend, Fin.append_right] using mem_sub_vfZero M

theorem mixedRightTag_mem_mixedPoints_iff (M : TraceSubstructure P) {n r m s : ℕ}
    (b : DiamondIntegral.Section2.Mixed U m s) :
    mixedRightTag n r b ∈ M.mixedPoints (n + m) (1 + (r + s)) ↔ b ∈ M.mixedPoints m s := by
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨fun i => ?_, (rvRightTag_mem_rvPoints_iff M b.2).mp ht⟩
    simpa only [mixedRightTag, vfAppend, Fin.append_right] using hx (Fin.natAdd n i)
  · rintro ⟨hx, ht⟩
    refine ⟨fun i => ?_, (rvRightTag_mem_rvPoints_iff M b.2).mpr ht⟩
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simpa only [mixedRightTag, vfAppend, Fin.append_left] using mem_sub_vfZero M
    · simpa only [mixedRightTag, vfAppend, Fin.append_right] using hx j

theorem mem_gammaGroundRVProductDomain {n m : ℕ}
    (A : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) n))
    (B : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) m))
    (t : Fin (n + m) → CanonicalRV.RVSort U) :
    t ∈ (gammaGroundRVProductDomain A B).carrier ↔
      t ∘ Fin.castAdd m ∈ A.carrier ∧ t ∘ Fin.natAdd n ∈ B.carrier := by
  constructor
  · rintro ⟨a, ha⟩
    change rvAppend a.val.1 a.val.2 = t at ha
    rw [← ha]
    have hAB : a.val.1 ∈ A.carrier ∧ a.val.2 ∈ B.carrier := a.property
    simpa only [rvAppend, Function.comp_def, Fin.append_left, Fin.append_right] using hAB
  · rintro ⟨ha, hb⟩
    exact ⟨⟨(t ∘ Fin.castAdd m, t ∘ Fin.natAdd n), ha, hb⟩, Fin.append_castAdd_natAdd⟩

theorem gammaGroundRVUnpack_apply {n m : ℕ}
    (A : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) n))
    (B : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) m))
    (t : gammaGroundRVProductDomain A B) :
    (gammaGroundRVUnpack A B t).val = (t.val ∘ Fin.castAdd m, t.val ∘ Fin.natAdd n) := by
  have h1 := (gammaGroundRVPack A B).toImage.apply_inverse
    ((gammaGroundRVPack A B).toImage_bijective (gammaGroundRVPack_injective A B)) t
  have h2 : rvAppend (gammaGroundRVUnpack A B t).val.1 (gammaGroundRVUnpack A B t).val.2 = t.val :=
    congrArg (Subtype.val : gammaGroundRVProductDomain A B → _) h1
  apply Prod.ext
  · funext i
    simpa only [rvAppend, Fin.append_left, Function.comp_apply] using congrFun h2 (Fin.castAdd m i)
  · funext j
    simpa only [rvAppend, Fin.append_right, Function.comp_apply] using congrFun h2 (Fin.natAdd n j)

theorem mem_mixedPoints_product_iff (M : TraceSubstructure P) {n r m s : ℕ}
    (p : DiamondIntegral.Section2.Mixed U (n + m) (r + s)) :
    p ∈ M.mixedPoints (n + m) (r + s) ↔
      (p.1 ∘ Fin.castAdd m, p.2 ∘ Fin.castAdd s) ∈ M.mixedPoints n r ∧
      (p.1 ∘ Fin.natAdd n, p.2 ∘ Fin.natAdd r) ∈ M.mixedPoints m s := by
  constructor
  · rintro ⟨hx, ht⟩
    exact ⟨⟨fun i => hx (Fin.castAdd m i), fun j => ht (Fin.castAdd s j)⟩,
      ⟨fun i => hx (Fin.natAdd n i), fun j => ht (Fin.natAdd r j)⟩⟩
  · rintro ⟨⟨hx1, ht1⟩, ⟨hx2, ht2⟩⟩
    exact ⟨Fin.addCases hx1 hx2, Fin.addCases ht1 ht2⟩

theorem mem_rvPoints_product_iff (M : TraceSubstructure P) {n m : ℕ}
    (t : Fin (n + m) → CanonicalRV.RVSort U) :
    t ∈ M.rvPoints (n + m) ↔ t ∘ Fin.castAdd m ∈ M.rvPoints n ∧ t ∘ Fin.natAdd n ∈ M.rvPoints m := by
  constructor
  · intro h
    exact ⟨fun i => h (Fin.castAdd m i), fun j => h (Fin.natAdd n j)⟩
  · rintro ⟨h1, h2⟩
    exact Fin.addCases h1 h2

theorem mem_gammaPoints_product_iff (M : TraceSubstructure P) {k l : ℕ}
    (g : Fin (k + l) → Values.Gamma (M := U)) :
    g ∈ M.gammaPoints (k + l) ↔ g ∘ Fin.castAdd l ∈ M.gammaPoints k ∧ g ∘ Fin.natAdd k ∈ M.gammaPoints l := by
  constructor
  · intro h
    exact ⟨fun i => h (Fin.castAdd l i), fun j => h (Fin.natAdd k j)⟩
  · rintro ⟨h1, h2⟩
    exact Fin.addCases h1 h2

/-! #### Definable semiring laws on `GammaGroundFiniteVFObject` (used for `TraceVFIsoClasses`) -/

def gammaGroundMixedPackBijection {n r m s : ℕ}
    (A : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) n r))
    (B : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) m s)) :
    GammaGroundBijection (A.prod B) (gammaGroundMixedProductDomain A B) :=
  ⟨(gammaGroundMixedPack A B).toImage,
    (gammaGroundMixedPack A B).toImage_bijective (gammaGroundMixedPack_injective A B)⟩

def gammaGroundFiniteVF_coprod_bijection
    {A₁ B₁ A₂ B₂ : GammaGroundFiniteVFObject P.hc P.B_Γ}
    (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂) : A₁.coprod A₂ ⟶ B₁.coprod B₂ :=
  let lA : GammaGroundBijection A₁.domain (gammaGroundMixedLeftTag A₁.domain A₂.vfArity A₂.rvArity).image :=
    ⟨(gammaGroundMixedLeftTag A₁.domain A₂.vfArity A₂.rvArity).toImage,
      (gammaGroundMixedLeftTag A₁.domain _ _).toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let rA : GammaGroundBijection A₂.domain (gammaGroundMixedRightTag A₂.domain A₁.vfArity A₁.rvArity).image :=
    ⟨(gammaGroundMixedRightTag A₂.domain A₁.vfArity A₁.rvArity).toImage,
      (gammaGroundMixedRightTag A₂.domain _ _).toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  let lB : GammaGroundBijection B₁.domain (gammaGroundMixedLeftTag B₁.domain B₂.vfArity B₂.rvArity).image :=
    ⟨(gammaGroundMixedLeftTag B₁.domain B₂.vfArity B₂.rvArity).toImage,
      (gammaGroundMixedLeftTag B₁.domain _ _).toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let rB : GammaGroundBijection B₂.domain (gammaGroundMixedRightTag B₂.domain B₁.vfArity B₁.rvArity).image :=
    ⟨(gammaGroundMixedRightTag B₂.domain B₁.vfArity B₁.rvArity).toImage,
      (gammaGroundMixedRightTag B₂.domain _ _).toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  gammaGroundBijection_union
    ((lB.comp F).comp lA.symm) ((rB.comp G).comp rA.symm)
    (gammaGroundMixedTaggedImages_disjoint A₁.domain A₂.domain)
    (gammaGroundMixedTaggedImages_disjoint B₁.domain B₂.domain)

def gammaGroundFiniteVF_zero_coprod_bijection (A : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    (GammaGroundFiniteVFObject.empty P.hc P.B_Γ).coprod A ⟶ A := by
  let E := GammaGroundFiniteVFObject.empty P.hc P.B_Γ
  let rA : GammaGroundBijection A.domain (gammaGroundMixedRightTag A.domain E.vfArity E.rvArity).image :=
    ⟨(gammaGroundMixedRightTag A.domain E.vfArity E.rvArity).toImage,
      (gammaGroundMixedRightTag A.domain _ _).toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  have hcar : (gammaGroundMixedRightTag A.domain E.vfArity E.rvArity).image.carrier = (E.coprod A).domain.carrier := by
    ext q
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨a, _⟩ | h)
      · exact False.elim a.property
      · exact h
  exact (gammaGroundBijection_castCarrier hcar rfl rA.symm)

def gammaGroundFiniteVF_coprod_comm_bijection (A B : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    A.coprod B ⟶ B.coprod A :=
  let lA : GammaGroundBijection A.domain (gammaGroundMixedLeftTag A.domain B.vfArity B.rvArity).image :=
    ⟨(gammaGroundMixedLeftTag A.domain B.vfArity B.rvArity).toImage,
      (gammaGroundMixedLeftTag A.domain _ _).toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let rB : GammaGroundBijection B.domain (gammaGroundMixedRightTag B.domain A.vfArity A.rvArity).image :=
    ⟨(gammaGroundMixedRightTag B.domain A.vfArity A.rvArity).toImage,
      (gammaGroundMixedRightTag B.domain _ _).toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  let lB : GammaGroundBijection B.domain (gammaGroundMixedLeftTag B.domain A.vfArity A.rvArity).image :=
    ⟨(gammaGroundMixedLeftTag B.domain A.vfArity A.rvArity).toImage,
      (gammaGroundMixedLeftTag B.domain _ _).toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let rA : GammaGroundBijection A.domain (gammaGroundMixedRightTag A.domain B.vfArity B.rvArity).image :=
    ⟨(gammaGroundMixedRightTag A.domain B.vfArity B.rvArity).toImage,
      (gammaGroundMixedRightTag A.domain _ _).toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  gammaGroundBijection_castCarrier rfl (Set.union_comm _ _)
    (gammaGroundBijection_union (rA.comp lA.symm) (lB.comp rB.symm)
      (gammaGroundMixedTaggedImages_disjoint A.domain B.domain)
      (gammaGroundMixedTaggedImages_disjoint B.domain A.domain).symm)

def gammaGroundFiniteVF_coprod_assoc_bijection (A B C : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    (A.coprod B).coprod C ⟶ A.coprod (B.coprod C) := by
  let L₁ := gammaGroundMixedLeftTag A.domain B.vfArity B.rvArity
  let R₁ := gammaGroundMixedRightTag B.domain A.vfArity A.rvArity
  let L₂ := gammaGroundMixedLeftTag (A.coprod B).domain C.vfArity C.rvArity
  let R₂ := gammaGroundMixedRightTag C.domain (A.coprod B).vfArity (A.coprod B).rvArity
  let L₃ := gammaGroundMixedLeftTag B.domain C.vfArity C.rvArity
  let R₃ := gammaGroundMixedRightTag C.domain B.vfArity B.rvArity
  let L₄ := gammaGroundMixedLeftTag A.domain (B.coprod C).vfArity (B.coprod C).rvArity
  let R₄ := gammaGroundMixedRightTag (B.coprod C).domain A.vfArity A.rvArity
  let bL₁ : GammaGroundBijection A.domain L₁.image :=
    ⟨L₁.toImage, L₁.toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let bR₁ : GammaGroundBijection B.domain R₁.image :=
    ⟨R₁.toImage, R₁.toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  let bL₂ : GammaGroundBijection (A.coprod B).domain L₂.image :=
    ⟨L₂.toImage, L₂.toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let bR₂ : GammaGroundBijection C.domain R₂.image :=
    ⟨R₂.toImage, R₂.toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  let bL₃ : GammaGroundBijection B.domain L₃.image :=
    ⟨L₃.toImage, L₃.toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let bR₃ : GammaGroundBijection C.domain R₃.image :=
    ⟨R₃.toImage, R₃.toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  let bL₄ : GammaGroundBijection A.domain L₄.image :=
    ⟨L₄.toImage, L₄.toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let bR₄ : GammaGroundBijection (B.coprod C).domain R₄.image :=
    ⟨R₄.toImage, R₄.toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  -- Split `L₂.image` into images of `L₁.image` and `R₁.image`; split `R₄.image` into images of `L₃.image` and `R₃.image`.
  let eLA := gammaGroundBijection_restrictDomain bL₂ L₁.image (fun _ h => Or.inl h)
  let eLB := gammaGroundBijection_restrictDomain bL₂ R₁.image (fun _ h => Or.inr h)
  let eRB := gammaGroundBijection_restrictDomain bR₄ L₃.image (fun _ h => Or.inl h)
  let eRC := gammaGroundBijection_restrictDomain bR₄ R₃.image (fun _ h => Or.inr h)
  have hL₂_car : ((bL₂.symm.inverseImage L₁.image).union (bL₂.symm.inverseImage R₁.image)).carrier = L₂.image.carrier := by
    ext z
    constructor
    · rintro (h | h) <;> exact bL₂.symm.inverseImage_subset _ h
    · intro hz
      rcases (bL₂.symm.map ⟨z, hz⟩).property with h1 | h2
      · exact Or.inl ⟨⟨z, hz⟩, rfl, h1⟩
      · exact Or.inr ⟨⟨z, hz⟩, rfl, h2⟩
  have hL₂_disj : Disjoint (bL₂.symm.inverseImage L₁.image).carrier (bL₂.symm.inverseImage R₁.image).carrier := by
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact Set.disjoint_left.mp (gammaGroundMixedTaggedImages_disjoint A.domain B.domain) h1 h2
  have hR₄_car : ((bR₄.symm.inverseImage L₃.image).union (bR₄.symm.inverseImage R₃.image)).carrier = R₄.image.carrier := by
    ext z
    constructor
    · rintro (h | h) <;> exact bR₄.symm.inverseImage_subset _ h
    · intro hz
      rcases (bR₄.symm.map ⟨z, hz⟩).property with h1 | h2
      · exact Or.inl ⟨⟨z, hz⟩, rfl, h1⟩
      · exact Or.inr ⟨⟨z, hz⟩, rfl, h2⟩
  have hR₄_disj : Disjoint (bR₄.symm.inverseImage L₃.image).carrier (bR₄.symm.inverseImage R₃.image).carrier := by
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact Set.disjoint_left.mp (gammaGroundMixedTaggedImages_disjoint B.domain C.domain) h1 h2
  have hdisj_BC : Disjoint (bL₂.symm.inverseImage R₁.image).carrier R₂.image.carrier :=
    Set.disjoint_of_subset_left (bL₂.symm.inverseImage_subset R₁.image)
      (gammaGroundMixedTaggedImages_disjoint (A.coprod B).domain C.domain)
  have hdisj_A_BC : Disjoint (bL₂.symm.inverseImage L₁.image).carrier
      ((bL₂.symm.inverseImage R₁.image).union R₂.image).carrier := by
    apply Set.disjoint_union_right.mpr
    exact ⟨hL₂_disj, Set.disjoint_of_subset_left (bL₂.symm.inverseImage_subset L₁.image)
      (gammaGroundMixedTaggedImages_disjoint (A.coprod B).domain C.domain)⟩
  let gA : GammaGroundBijection (bL₂.symm.inverseImage L₁.image) L₄.image :=
    bL₄.comp (bL₁.symm.comp eLA.symm)
  let gB : GammaGroundBijection (bL₂.symm.inverseImage R₁.image) (bR₄.symm.inverseImage L₃.image) :=
    eRB.comp (bL₃.comp (bR₁.symm.comp eLB.symm))
  let gC : GammaGroundBijection R₂.image (bR₄.symm.inverseImage R₃.image) :=
    eRC.comp (bR₃.comp bR₂.symm)
  let gBC : GammaGroundBijection ((bL₂.symm.inverseImage R₁.image).union R₂.image) R₄.image :=
    gammaGroundBijection_castCarrier rfl hR₄_car
      (gammaGroundBijection_union gB gC hdisj_BC hR₄_disj)
  have hdom_car : ((bL₂.symm.inverseImage L₁.image).union
      ((bL₂.symm.inverseImage R₁.image).union R₂.image)).carrier = ((A.coprod B).coprod C).domain.carrier :=
    (Set.union_assoc _ _ _).symm.trans (congrArg (· ∪ R₂.image.carrier) hL₂_car)
  exact gammaGroundBijection_castCarrier hdom_car rfl
    (gammaGroundBijection_union gA gBC hdisj_A_BC
      (gammaGroundMixedTaggedImages_disjoint A.domain (B.coprod C).domain))

def gammaGroundFiniteVF_product_bijection
    {A₁ B₁ A₂ B₂ : GammaGroundFiniteVFObject P.hc P.B_Γ}
    (F : A₁ ⟶ B₁) (G : A₂ ⟶ B₂) : A₁.product A₂ ⟶ B₁.product B₂ :=
  (gammaGroundMixedPackBijection B₁.domain B₂.domain).comp
    ((F.prodMap G).comp (gammaGroundMixedPackBijection A₁.domain A₂.domain).symm)

def gammaGroundFiniteVF_one_product_bijection (A : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    (GammaGroundFiniteVFObject.unit P.hc P.B_Γ).product A ⟶ A :=
  let U := GammaGroundFiniteVFObject.unit P.hc P.B_Γ
  let proj : GammaGroundBijection (U.domain.prod A.domain) A.domain :=
    { map := GammaGroundMap.prodSnd U.domain A.domain
      bijective := by
        constructor
        · intro x y hxy
          have h2 : x.val.2 = y.val.2 := congrArg (Subtype.val : A.domain → _) hxy
          apply Subtype.ext
          apply Prod.ext _ h2
          exact Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
        · intro a
          exact ⟨⟨((Fin.elim0, Fin.elim0), a.val), ⟨Set.mem_univ _, a.property⟩⟩, rfl⟩ }
  proj.comp (gammaGroundMixedPackBijection U.domain A.domain).symm

def gammaGroundFiniteVF_product_comm_bijection (A B : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    A.product B ⟶ B.product A :=
  (gammaGroundMixedPackBijection B.domain A.domain).comp
    ((GammaGroundBijection.prodSwap A.domain B.domain).comp
      (gammaGroundMixedPackBijection A.domain B.domain).symm)

def gammaGroundFiniteVF_product_assoc_bijection (A B C : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    (A.product B).product C ⟶ A.product (B.product C) :=
  (gammaGroundMixedPackBijection A.domain (B.product C).domain).comp
    (((GammaGroundBijection.id A.domain).prodMap (gammaGroundMixedPackBijection B.domain C.domain)).comp
      ((GammaGroundBijection.prodAssoc A.domain B.domain C.domain).comp
        (((gammaGroundMixedPackBijection A.domain B.domain).symm.prodMap (GammaGroundBijection.id C.domain)).comp
          (gammaGroundMixedPackBijection (A.product B).domain C.domain).symm)))

def gammaGroundFiniteVF_zero_product_bijection (A : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    (GammaGroundFiniteVFObject.empty P.hc P.B_Γ).product A ⟶ GammaGroundFiniteVFObject.empty P.hc P.B_Γ :=
  GammaGroundBijection.ofEmpty
    (Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, _⟩ => a.property.1) rfl

def gammaGroundFiniteVF_left_distrib_bijection (A B C : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    A.product (B.coprod C) ⟶ (A.product B).coprod (A.product C) := by
  let L₁ := gammaGroundMixedLeftTag B.domain C.vfArity C.rvArity
  let R₁ := gammaGroundMixedRightTag C.domain B.vfArity B.rvArity
  let bL₁ : GammaGroundBijection B.domain L₁.image :=
    ⟨L₁.toImage, L₁.toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let bR₁ : GammaGroundBijection C.domain R₁.image :=
    ⟨R₁.toImage, R₁.toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  let L₂ := gammaGroundMixedLeftTag (A.product B).domain (A.product C).vfArity (A.product C).rvArity
  let R₂ := gammaGroundMixedRightTag (A.product C).domain (A.product B).vfArity (A.product B).rvArity
  let bL₂ : GammaGroundBijection (A.product B).domain L₂.image :=
    ⟨L₂.toImage, L₂.toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let bR₂ : GammaGroundBijection (A.product C).domain R₂.image :=
    ⟨R₂.toImage, R₂.toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  have hprod_car : ((A.domain.prod L₁.image).union (A.domain.prod R₁.image)).carrier =
      (A.domain.prod (B.coprod C).domain).carrier := by
    ext p
    change (p.1 ∈ A.domain.carrier ∧ p.2 ∈ L₁.image.carrier) ∨ (p.1 ∈ A.domain.carrier ∧ p.2 ∈ R₁.image.carrier) ↔
      p.1 ∈ A.domain.carrier ∧ (p.2 ∈ L₁.image.carrier ∨ p.2 ∈ R₁.image.carrier)
    exact and_or_left.symm
  have hprod_disj : Disjoint (A.domain.prod L₁.image).carrier (A.domain.prod R₁.image).carrier := by
    apply Set.disjoint_left.mpr
    rintro p ⟨_, h1⟩ ⟨_, h2⟩
    exact Set.disjoint_left.mp (gammaGroundMixedTaggedImages_disjoint B.domain C.domain) h1 h2
  let gL : GammaGroundBijection (A.domain.prod L₁.image) L₂.image :=
    bL₂.comp ((gammaGroundMixedPackBijection A.domain B.domain).comp
      ((GammaGroundBijection.id A.domain).prodMap bL₁.symm))
  let gR : GammaGroundBijection (A.domain.prod R₁.image) R₂.image :=
    bR₂.comp ((gammaGroundMixedPackBijection A.domain C.domain).comp
      ((GammaGroundBijection.id A.domain).prodMap bR₁.symm))
  let gunion : GammaGroundBijection (A.domain.prod (B.coprod C).domain) ((A.product B).coprod (A.product C)).domain :=
    gammaGroundBijection_castCarrier hprod_car rfl
      (gammaGroundBijection_union gL gR hprod_disj
        (gammaGroundMixedTaggedImages_disjoint (A.product B).domain (A.product C).domain))
  exact gunion.comp (gammaGroundMixedPackBijection A.domain (B.coprod C).domain).symm

def gammaGroundFiniteVF_scissor_bijection (A : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) A.vfArity A.rvArity))
    (hX : X.carrier ⊆ A.domain.carrier) :
    (A.restrict X hX).coprod (A.restrict (A.domain.sdiff X) (fun _ h => h.1)) ⟶ A := by
  let B := A.domain.sdiff X
  let lX : GammaGroundBijection X (gammaGroundMixedLeftTag X A.vfArity A.rvArity).image :=
    ⟨(gammaGroundMixedLeftTag X A.vfArity A.rvArity).toImage,
      (gammaGroundMixedLeftTag X _ _).toImage_bijective (gammaGroundMixedLeftTag_injective _ _ _)⟩
  let rB : GammaGroundBijection B (gammaGroundMixedRightTag B A.vfArity A.rvArity).image :=
    ⟨(gammaGroundMixedRightTag B A.vfArity A.rvArity).toImage,
      (gammaGroundMixedRightTag B _ _).toImage_bijective (gammaGroundMixedRightTag_injective _ _ _)⟩
  have hXB : Disjoint X.carrier B.carrier := Set.disjoint_left.mpr fun _ hx h => h.2 hx
  have hcar : (X.union B).carrier = A.domain.carrier := by
    ext q
    constructor
    · rintro (hq | hq)
      · exact hX hq
      · exact hq.1
    · intro hq
      by_cases hx : q ∈ X.carrier
      · exact Or.inl hx
      · exact Or.inr ⟨hq, hx⟩
  exact gammaGroundBijection_castCarrier rfl hcar
    (gammaGroundBijection_union lX.symm rB.symm
      (gammaGroundMixedTaggedImages_disjoint X B) hXB)

end BijectionGluingAndTags

end Trace

section GrothendieckSemiringsAndCongruences

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-! #### `K₊VF_M`, `K VF_M`, and the congruence `F_M` -/

/-- Empty object in `VF_M`. -/
def TraceVFObj.empty (M : HenselianSubstructure P) : TraceVFObj M :=
  M.vfTraceObj (GammaGroundFiniteVFObject.empty P.hc P.B_Γ)

/-- Unit object in `VF_M`. -/
def TraceVFObj.unit (M : HenselianSubstructure P) : TraceVFObj M :=
  M.vfTraceObj (GammaGroundFiniteVFObject.unit P.hc P.B_Γ)

/-- Cartesian product of objects in `VF_M`. -/
def TraceVFObj.product {M : HenselianSubstructure P} (T₁ T₂ : TraceVFObj M) : TraceVFObj M where
  vfArity := T₁.vfArity + T₂.vfArity
  rvArity := T₁.rvArity + T₂.rvArity
  carrier := {p | (p.1 ∘ Fin.castAdd T₂.vfArity, p.2 ∘ Fin.castAdd T₂.rvArity) ∈ T₁.carrier ∧
    (p.1 ∘ Fin.natAdd T₁.vfArity, p.2 ∘ Fin.natAdd T₁.rvArity) ∈ T₂.carrier}
  isTrace := by
    obtain ⟨A₁, hA₁⟩ := T₁.exists_lift
    obtain ⟨A₂, hA₂⟩ := T₂.exists_lift
    subst hA₁; subst hA₂
    refine ⟨(A₁.product A₂).domain, (A₁.product A₂).finite, ?_⟩
    ext p
    dsimp only [HenselianSubstructure.vfTraceObj, TraceSubstructure.trace, GammaGroundFiniteVFObject.product]
    change ((p.1 ∘ Fin.castAdd A₂.vfArity, p.2 ∘ Fin.castAdd A₂.rvArity) ∈ A₁.domain.carrier ∩ M.mixedPoints _ _ ∧
        (p.1 ∘ Fin.natAdd A₁.vfArity, p.2 ∘ Fin.natAdd A₁.rvArity) ∈ A₂.domain.carrier ∩ M.mixedPoints _ _) ↔
      p ∈ (gammaGroundMixedProductDomain A₁.domain A₂.domain).carrier ∧ p ∈ M.mixedPoints (A₁.vfArity + A₂.vfArity) (A₁.rvArity + A₂.rvArity)
    rw [mem_gammaGroundMixedProductDomain, Trace.mem_mixedPoints_product_iff]
    simp only [Set.mem_inter_iff]
    tauto

/-- Disjoint union (coproduct) of objects in `VF_M`. -/
def TraceVFObj.coprod {M : HenselianSubstructure P} (T₁ T₂ : TraceVFObj M) : TraceVFObj M where
  vfArity := T₁.vfArity + T₂.vfArity
  rvArity := 1 + (T₁.rvArity + T₂.rvArity)
  carrier := (mixedLeftTag T₂.vfArity T₂.rvArity '' T₁.carrier) ∪
    (mixedRightTag T₁.vfArity T₁.rvArity '' T₂.carrier)
  isTrace := by
    obtain ⟨A₁, hA₁⟩ := T₁.exists_lift
    obtain ⟨A₂, hA₂⟩ := T₂.exists_lift
    subst hA₁; subst hA₂
    refine ⟨(A₁.coprod A₂).domain, (A₁.coprod A₂).finite, ?_⟩
    ext q
    constructor
    · rintro (⟨a, ⟨haD, haM⟩, rfl⟩ | ⟨b, ⟨hbD, hbM⟩, rfl⟩)
      · exact ⟨Or.inl ⟨⟨a, haD⟩, rfl⟩, (Trace.mixedLeftTag_mem_mixedPoints_iff M.toTraceSubstructure a).mpr haM⟩
      · exact ⟨Or.inr ⟨⟨b, hbD⟩, rfl⟩, (Trace.mixedRightTag_mem_mixedPoints_iff M.toTraceSubstructure b).mpr hbM⟩
    · rintro ⟨(⟨a, rfl⟩ | ⟨b, rfl⟩), hqM⟩
      · exact Or.inl ⟨a.val, ⟨a.property, (Trace.mixedLeftTag_mem_mixedPoints_iff M.toTraceSubstructure a.val).mp hqM⟩, rfl⟩
      · exact Or.inr ⟨b.val, ⟨b.property, (Trace.mixedRightTag_mem_mixedPoints_iff M.toTraceSubstructure b.val).mp hqM⟩, rfl⟩

theorem vfTraceObj_product (M : HenselianSubstructure P) (A B : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    M.vfTraceObj (A.product B) = (M.vfTraceObj A).product (M.vfTraceObj B) := by
  change TraceVFObj.mk (A.vfArity + B.vfArity) (A.rvArity + B.rvArity) _ _ =
    TraceVFObj.mk (A.vfArity + B.vfArity) (A.rvArity + B.rvArity) _ _
  congr 1
  ext p
  change p ∈ (gammaGroundMixedProductDomain A.domain B.domain).carrier ∧
      p ∈ M.mixedPoints (A.vfArity + B.vfArity) (A.rvArity + B.rvArity) ↔
    ((p.1 ∘ Fin.castAdd B.vfArity, p.2 ∘ Fin.castAdd B.rvArity) ∈ A.domain.carrier ∩ M.mixedPoints A.vfArity A.rvArity ∧
      (p.1 ∘ Fin.natAdd A.vfArity, p.2 ∘ Fin.natAdd A.rvArity) ∈ B.domain.carrier ∩ M.mixedPoints B.vfArity B.rvArity)
  rw [mem_gammaGroundMixedProductDomain, Trace.mem_mixedPoints_product_iff]
  simp only [Set.mem_inter_iff]
  tauto

theorem vfTraceObj_coprod (M : HenselianSubstructure P) (A B : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    M.vfTraceObj (A.coprod B) = (M.vfTraceObj A).coprod (M.vfTraceObj B) := by
  change TraceVFObj.mk (A.vfArity + B.vfArity) (1 + (A.rvArity + B.rvArity)) _ _ =
    TraceVFObj.mk (A.vfArity + B.vfArity) (1 + (A.rvArity + B.rvArity)) _ _
  congr 1
  ext q
  constructor
  · rintro ⟨(⟨a, rfl⟩ | ⟨b, rfl⟩), hqM⟩
    · exact Or.inl ⟨a.val, ⟨a.property, (Trace.mixedLeftTag_mem_mixedPoints_iff M.toTraceSubstructure a.val).mp hqM⟩, rfl⟩
    · exact Or.inr ⟨b.val, ⟨b.property, (Trace.mixedRightTag_mem_mixedPoints_iff M.toTraceSubstructure b.val).mp hqM⟩, rfl⟩
  · rintro (⟨a, ⟨haD, haM⟩, rfl⟩ | ⟨b, ⟨hbD, hbM⟩, rfl⟩)
    · exact ⟨Or.inl ⟨⟨a, haD⟩, rfl⟩, (Trace.mixedLeftTag_mem_mixedPoints_iff M.toTraceSubstructure a).mpr haM⟩
    · exact ⟨Or.inr ⟨⟨b, hbD⟩, rfl⟩, (Trace.mixedRightTag_mem_mixedPoints_iff M.toTraceSubstructure b).mpr hbM⟩

/-- Scissor relation in `VF_M`: splitting `U(M)` into `(U ∩ X)(M)` and `(U \ X)(M)`. -/
def traceVFScissor {M : HenselianSubstructure P} (A B D E : TraceVFObj M) : Prop :=
  ∃ (V : GammaGroundFiniteVFObject P.hc P.B_Γ)
    (X : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) V.vfArity V.rvArity))
    (hX : X.carrier ⊆ V.domain.carrier),
    A = M.vfTraceObj (V.restrict X hX) ∧
    B = M.vfTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)) ∧
    D = M.vfTraceObj V ∧ E = TraceVFObj.empty M

/-- Positive Grothendieck semiring presentation of `VF_M`. -/
def traceVFSemiringPresentation (M : HenselianSubstructure P) :
    PositiveGrothendieck.Presentation (TraceVFObj M) where
  iso A B := Nonempty (A ≅ B)
  empty := TraceVFObj.empty M
  unit := TraceVFObj.unit M
  product := TraceVFObj.product
  scissor := traceVFScissor

/-- **The `M`-constructible Grothendieck semiring `K₊VF_M`**.

Defined as `PositiveGrothendieck.KPlus (traceVFSemiringPresentation M)`. -/
abbrev TraceVFPositiveSemiring (M : HenselianSubstructure P) :=
  PositiveGrothendieck.KPlus (traceVFSemiringPresentation M)

/-- The `M`-constructible Grothendieck ring `K VF_M`. -/
abbrev TraceVFGrothendieckRing (M : HenselianSubstructure P) :=
  Algebra.GrothendieckAddGroup (TraceVFPositiveSemiring M)

/-- Class `[T]` of an object `T ∈ VF_M` in `K₊VF_M`. -/
def traceVFSemiringClass {M : HenselianSubstructure P} (T : TraceVFObj M) :
    TraceVFPositiveSemiring M :=
  PositiveGrothendieck.of (traceVFSemiringPresentation M) T

theorem traceVFSemiringClass_iso {M : HenselianSubstructure P} {T₁ T₂ : TraceVFObj M}
    (e : T₁ ≅ T₂) : traceVFSemiringClass T₁ = traceVFSemiringClass T₂ :=
  PositiveGrothendieck.of_iso (traceVFSemiringPresentation M) ⟨e⟩

@[simp] theorem traceVFSemiringClass_empty (M : HenselianSubstructure P) :
    traceVFSemiringClass (TraceVFObj.empty M) = 0 :=
  PositiveGrothendieck.of_empty (traceVFSemiringPresentation M)

@[simp] theorem traceVFSemiringClass_unit (M : HenselianSubstructure P) :
    traceVFSemiringClass (TraceVFObj.unit M) = 1 :=
  PositiveGrothendieck.of_unit (traceVFSemiringPresentation M)

theorem traceVFSemiringClass_product {M : HenselianSubstructure P} (T₁ T₂ : TraceVFObj M) :
    traceVFSemiringClass (T₁.product T₂) = traceVFSemiringClass T₁ * traceVFSemiringClass T₂ :=
  PositiveGrothendieck.of_product (traceVFSemiringPresentation M) T₁ T₂

theorem traceVFSemiringClass_scissor {M : HenselianSubstructure P} {A B D E : TraceVFObj M}
    (h : traceVFScissor A B D E) :
    traceVFSemiringClass A + traceVFSemiringClass B =
      traceVFSemiringClass D + traceVFSemiringClass E :=
  PositiveGrothendieck.of_scissor (traceVFSemiringPresentation M) h

/-- Invariant lifting `VF_*` objects to `K₊VF_M`. -/
def Trace.vfTraceHomInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (gammaGroundVFSemiringPresentation P.hc P.B_Γ)
      (R := TraceVFPositiveSemiring M) where
  toFun := fun A => traceVFSemiringClass (M.vfTraceObj A)
  iso := fun ⟨e⟩ => traceVFSemiringClass_iso (M.vfTraceFunctor.mapIso e)
  empty := traceVFSemiringClass_empty M
  unit := traceVFSemiringClass_unit M
  product := fun A B => by
    change traceVFSemiringClass (M.vfTraceObj (A.product B)) = _
    rw [vfTraceObj_product, traceVFSemiringClass_product]
  scissor := fun {A B D E} ⟨V, X, hX, hA, hB, hD, hE⟩ => by
    rw [hA, hB, hD, hE]
    exact traceVFSemiringClass_scissor ⟨V, X, hX, rfl, rfl, rfl, rfl⟩

/-- **Trace semiring homomorphism `K₊VF_* →+* K₊VF_M`** sending `[A] ↦ [A(M)]`, well-defined
because `M` is functionally closed. -/
def vfTraceHom (M : HenselianSubstructure P) :
    GammaGroundVFPositiveSemiring P.hc P.B_Γ →+* TraceVFPositiveSemiring M :=
  PositiveGrothendieck.lift (gammaGroundVFSemiringPresentation P.hc P.B_Γ)
    (Trace.vfTraceHomInvariant M)

@[simp] theorem vfTraceHom_class (M : HenselianSubstructure P)
    (A : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    vfTraceHom M (gammaGroundVFSemiringClass A) = traceVFSemiringClass (M.vfTraceObj A) :=
  PositiveGrothendieck.lift_of (gammaGroundVFSemiringPresentation P.hc P.B_Γ)
    (Trace.vfTraceHomInvariant M) A

theorem vfTraceHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (vfTraceHom M) := by
  apply positivePresentation_surjective_of_generators (traceVFSemiringPresentation M)
  intro T
  obtain ⟨A, rfl⟩ := T.exists_lift
  exact ⟨gammaGroundVFSemiringClass A, vfTraceHom_class M A⟩

/-- **The semiring congruence `F_M ⊆ (K₊VF_*)^2`**.

Defined as the kernel congruence `RingCon.ker (vfTraceHom M)` on
`GammaGroundVFPositiveSemiring P.hc P.B_Γ`. -/
def vfTraceCongruence (M : HenselianSubstructure P) :
    RingCon (GammaGroundVFPositiveSemiring P.hc P.B_Γ) :=
  RingCon.ker (vfTraceHom M)

theorem vfTraceCongruence_iff (M : HenselianSubstructure P)
    (x y : GammaGroundVFPositiveSemiring P.hc P.B_Γ) :
    vfTraceCongruence M x y ↔ vfTraceHom M x = vfTraceHom M y := Iff.rfl

theorem vfTraceCongruence_class_iff (M : HenselianSubstructure P)
    (A B : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    vfTraceCongruence M (gammaGroundVFSemiringClass A) (gammaGroundVFSemiringClass B) ↔
      traceVFSemiringClass (M.vfTraceObj A) = traceVFSemiringClass (M.vfTraceObj B) := by
  simp only [vfTraceCongruence_iff, vfTraceHom_class]

/-- **Quotient isomorphism `K₊VF_M ≃+* K₊VF_* / F_M`**.

Semiring isomorphism between `TraceVFPositiveSemiring M` and `(vfTraceCongruence M).Quotient`,
induced by the surjection `vfTraceHom M`. -/
def vfTraceQuotientEquiv (M : HenselianSubstructure P) :
    TraceVFPositiveSemiring M ≃+* (vfTraceCongruence M).Quotient :=
  (RingCon.quotientKerEquivOfSurjective (vfTraceHom M) (vfTraceHom_surjective M)).symm

/-- Groupified trace ring homomorphism `K VF_* →+* K VF_M`. -/
def vfTraceRingHom (M : HenselianSubstructure P) :
    GammaGroundVFGrothendieckRing P.hc P.B_Γ →+* TraceVFGrothendieckRing M :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (Algebra.GrothendieckAddGroup.ofRingHom.comp (vfTraceHom M))

@[simp] theorem vfTraceRingHom_of (M : HenselianSubstructure P)
    (x : GammaGroundVFPositiveSemiring P.hc P.B_Γ) :
    vfTraceRingHom M (Algebra.GrothendieckAddGroup.of x) =
      Algebra.GrothendieckAddGroup.of (vfTraceHom M x) :=
  Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ _

theorem vfTraceRingHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (vfTraceRingHom M) := by
  intro z
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  obtain ⟨a₀, rfl⟩ := vfTraceHom_surjective M a
  obtain ⟨b₀, rfl⟩ := vfTraceHom_surjective M b
  refine ⟨Algebra.GrothendieckAddGroup.of a₀ - Algebra.GrothendieckAddGroup.of b₀, ?_⟩
  rw [map_sub, vfTraceRingHom_of, vfTraceRingHom_of]

/-- Ring-level quotient isomorphism `K VF_M ≃+* K VF_* ⧸ F_M`. -/
def vfTraceRingQuotientEquiv (M : HenselianSubstructure P) :
    TraceVFGrothendieckRing M ≃+*
      GammaGroundVFGrothendieckRing P.hc P.B_Γ ⧸
        relationIdeal (fun x y => vfTraceCongruence M x y) :=
  let hgen : ringConGen (fun x y => vfTraceCongruence M x y) = vfTraceCongruence M :=
    le_antisymm (RingCon.ringConGen_le.mpr fun _ _ h => h) (fun _ _ h => RingCon.le_ringConGen _ _ h)
  let e1 : TraceVFGrothendieckRing M ≃+* RingCompletion (vfTraceCongruence M).Quotient :=
    ringCompletionCongr (vfTraceQuotientEquiv M)
  let e2 : RingCompletion (vfTraceCongruence M).Quotient ≃+*
      RingCompletion (ringConGen (fun x y => vfTraceCongruence M x y)).Quotient := by
    rw [hgen]
  (e1.trans e2).trans (completedCongruenceEquiv (fun x y => vfTraceCongruence M x y))

/-! #### Isomorphism-class semiring for `VF_M` (`[T₁] = [T₂]` in `K₊VF_M` ↔ `T₁ ≅ T₂`) -/

namespace Trace

/-- Isomorphism setoid on `TraceVFObj M`. -/
def traceVFIsoSetoid (M : HenselianSubstructure P) : Setoid (TraceVFObj M) where
  r T₁ T₂ := Nonempty (T₁ ≅ T₂)
  iseqv := ⟨fun T => ⟨Iso.refl T⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of objects in `VF_M`. -/
abbrev TraceVFIsoClasses (M : HenselianSubstructure P) := Quotient (traceVFIsoSetoid M)

theorem traceVF_coprod_iso {M : HenselianSubstructure P} {T₁ S₁ T₂ S₂ : TraceVFObj M}
    (e₁ : T₁ ≅ S₁) (e₂ : T₂ ≅ S₂) : Nonempty (T₁.coprod T₂ ≅ S₁.coprod S₂) := by
  obtain ⟨A₁, hA₁⟩ := T₁.exists_lift
  obtain ⟨B₁, hB₁⟩ := S₁.exists_lift
  obtain ⟨A₂, hA₂⟩ := T₂.exists_lift
  obtain ⟨B₂, hB₂⟩ := S₂.exists_lift
  subst hA₁; subst hB₁; subst hA₂; subst hB₂
  obtain ⟨U₁, V₁, hU₁s, hV₁s, hU₁t, hV₁t, F, _⟩ :=
    (traceVFHom_iff_exists_restriction M A₁ B₁ e₁.hom.toEquiv).mp ⟨e₁.hom, rfl⟩
  obtain ⟨U₂, V₂, hU₂s, hV₂s, hU₂t, hV₂t, G, _⟩ :=
    (traceVFHom_iff_exists_restriction M A₂ B₂ e₂.hom.toEquiv).mp ⟨e₂.hom, rfl⟩
  have h1 : M.vfTraceObj (A₁.restrict U₁ hU₁s) = M.vfTraceObj A₁ := by
    change TraceVFObj.mk _ _ (M.trace U₁.carrier) _ = TraceVFObj.mk _ _ (M.trace A₁.domain.carrier) _
    congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hU₁s h.1, h.2⟩) (fun _ h => ⟨hU₁t h, h.2⟩)
  have h2 : M.vfTraceObj (B₁.restrict V₁ hV₁s) = M.vfTraceObj B₁ := by
    change TraceVFObj.mk _ _ (M.trace V₁.carrier) _ = TraceVFObj.mk _ _ (M.trace B₁.domain.carrier) _
    congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hV₁s h.1, h.2⟩) (fun _ h => ⟨hV₁t h, h.2⟩)
  have h3 : M.vfTraceObj (A₂.restrict U₂ hU₂s) = M.vfTraceObj A₂ := by
    change TraceVFObj.mk _ _ (M.trace U₂.carrier) _ = TraceVFObj.mk _ _ (M.trace A₂.domain.carrier) _
    congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hU₂s h.1, h.2⟩) (fun _ h => ⟨hU₂t h, h.2⟩)
  have h4 : M.vfTraceObj (B₂.restrict V₂ hV₂s) = M.vfTraceObj B₂ := by
    change TraceVFObj.mk _ _ (M.trace V₂.carrier) _ = TraceVFObj.mk _ _ (M.trace B₂.domain.carrier) _
    congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hV₂s h.1, h.2⟩) (fun _ h => ⟨hV₂t h, h.2⟩)
  have hL : M.vfTraceObj ((A₁.restrict U₁ hU₁s).coprod (A₂.restrict U₂ hU₂s)) =
      (M.vfTraceObj A₁).coprod (M.vfTraceObj A₂) := by
    rw [vfTraceObj_coprod, h1, h3]
  have hR : M.vfTraceObj ((B₁.restrict V₁ hV₁s).coprod (B₂.restrict V₂ hV₂s)) =
      (M.vfTraceObj B₁).coprod (M.vfTraceObj B₂) := by
    rw [vfTraceObj_coprod, h2, h4]
  rw [← hL, ← hR]
  exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_coprod_bijection F G))⟩

theorem traceVF_product_iso {M : HenselianSubstructure P} {T₁ S₁ T₂ S₂ : TraceVFObj M}
    (e₁ : T₁ ≅ S₁) (e₂ : T₂ ≅ S₂) : Nonempty (T₁.product T₂ ≅ S₁.product S₂) := by
  obtain ⟨A₁, hA₁⟩ := T₁.exists_lift
  obtain ⟨B₁, hB₁⟩ := S₁.exists_lift
  obtain ⟨A₂, hA₂⟩ := T₂.exists_lift
  obtain ⟨B₂, hB₂⟩ := S₂.exists_lift
  subst hA₁; subst hB₁; subst hA₂; subst hB₂
  obtain ⟨U₁, V₁, hU₁s, hV₁s, hU₁t, hV₁t, F, _⟩ :=
    (traceVFHom_iff_exists_restriction M A₁ B₁ e₁.hom.toEquiv).mp ⟨e₁.hom, rfl⟩
  obtain ⟨U₂, V₂, hU₂s, hV₂s, hU₂t, hV₂t, G, _⟩ :=
    (traceVFHom_iff_exists_restriction M A₂ B₂ e₂.hom.toEquiv).mp ⟨e₂.hom, rfl⟩
  have h1 : M.vfTraceObj (A₁.restrict U₁ hU₁s) = M.vfTraceObj A₁ := by
    change TraceVFObj.mk _ _ (M.trace U₁.carrier) _ = TraceVFObj.mk _ _ (M.trace A₁.domain.carrier) _
    congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hU₁s h.1, h.2⟩) (fun _ h => ⟨hU₁t h, h.2⟩)
  have h2 : M.vfTraceObj (B₁.restrict V₁ hV₁s) = M.vfTraceObj B₁ := by
    change TraceVFObj.mk _ _ (M.trace V₁.carrier) _ = TraceVFObj.mk _ _ (M.trace B₁.domain.carrier) _
    congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hV₁s h.1, h.2⟩) (fun _ h => ⟨hV₁t h, h.2⟩)
  have h3 : M.vfTraceObj (A₂.restrict U₂ hU₂s) = M.vfTraceObj A₂ := by
    change TraceVFObj.mk _ _ (M.trace U₂.carrier) _ = TraceVFObj.mk _ _ (M.trace A₂.domain.carrier) _
    congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hU₂s h.1, h.2⟩) (fun _ h => ⟨hU₂t h, h.2⟩)
  have h4 : M.vfTraceObj (B₂.restrict V₂ hV₂s) = M.vfTraceObj B₂ := by
    change TraceVFObj.mk _ _ (M.trace V₂.carrier) _ = TraceVFObj.mk _ _ (M.trace B₂.domain.carrier) _
    congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hV₂s h.1, h.2⟩) (fun _ h => ⟨hV₂t h, h.2⟩)
  have hL : M.vfTraceObj ((A₁.restrict U₁ hU₁s).product (A₂.restrict U₂ hU₂s)) =
      (M.vfTraceObj A₁).product (M.vfTraceObj A₂) := by
    rw [vfTraceObj_product, h1, h3]
  have hR : M.vfTraceObj ((B₁.restrict V₁ hV₁s).product (B₂.restrict V₂ hV₂s)) =
      (M.vfTraceObj B₁).product (M.vfTraceObj B₂) := by
    rw [vfTraceObj_product, h2, h4]
  rw [← hL, ← hR]
  exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_product_bijection F G))⟩

instance traceVFIsoClassesZero (M : HenselianSubstructure P) :
    Zero (TraceVFIsoClasses M) :=
  ⟨Quotient.mk (traceVFIsoSetoid M) (TraceVFObj.empty M)⟩

instance traceVFIsoClassesAdd (M : HenselianSubstructure P) :
    Add (TraceVFIsoClasses M) :=
  ⟨Quotient.lift₂
    (fun T₁ T₂ => Quotient.mk (traceVFIsoSetoid M) (T₁.coprod T₂))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ => Quotient.sound (traceVF_coprod_iso e₁ e₂))⟩

/-- `AddCommMonoid` structure on `TraceVFIsoClasses M` (addition = coproduct). -/
instance traceVFIsoClassesAddCommMonoid (M : HenselianSubstructure P) :
    AddCommMonoid (TraceVFIsoClasses M) where
  zero := 0
  add := (· + ·)
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun T₁ T₂ T₃ => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T₁.exists_lift
    obtain ⟨B, rfl⟩ := T₂.exists_lift
    obtain ⟨C, rfl⟩ := T₃.exists_lift
    rw [← vfTraceObj_coprod, ← vfTraceObj_coprod, ← vfTraceObj_coprod, ← vfTraceObj_coprod]
    exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_coprod_assoc_bijection A B C))⟩
  zero_add a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T.exists_lift
    change Nonempty ((M.vfTraceObj (GammaGroundFiniteVFObject.empty P.hc P.B_Γ)).coprod (M.vfTraceObj A) ≅ M.vfTraceObj A)
    rw [← vfTraceObj_coprod]
    exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_zero_coprod_bijection A))⟩
  add_zero a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T.exists_lift
    change Nonempty ((M.vfTraceObj A).coprod (M.vfTraceObj (GammaGroundFiniteVFObject.empty P.hc P.B_Γ)) ≅ M.vfTraceObj A)
    rw [← vfTraceObj_coprod]
    exact ⟨M.vfTraceFunctor.mapIso (asIso ((gammaGroundFiniteVF_zero_coprod_bijection A).comp
      (gammaGroundFiniteVF_coprod_comm_bijection A _)))⟩
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun T₁ T₂ => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T₁.exists_lift
    obtain ⟨B, rfl⟩ := T₂.exists_lift
    rw [← vfTraceObj_coprod, ← vfTraceObj_coprod]
    exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_coprod_comm_bijection A B))⟩
  nsmul := nsmulRec

/-- `CommSemiring` structure on `TraceVFIsoClasses M` (addition = coproduct, multiplication = product). -/
instance traceVFIsoClassesCommSemiring (M : HenselianSubstructure P) :
    CommSemiring (TraceVFIsoClasses M) where
  toAddCommMonoid := inferInstance
  one := Quotient.mk (traceVFIsoSetoid M) (TraceVFObj.unit M)
  mul := Quotient.lift₂
    (fun T₁ T₂ => Quotient.mk (traceVFIsoSetoid M) (T₁.product T₂))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ => Quotient.sound (traceVF_product_iso e₁ e₂))
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun T₁ T₂ T₃ => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T₁.exists_lift
    obtain ⟨B, rfl⟩ := T₂.exists_lift
    obtain ⟨C, rfl⟩ := T₃.exists_lift
    rw [← vfTraceObj_product, ← vfTraceObj_product, ← vfTraceObj_product, ← vfTraceObj_product]
    exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_product_assoc_bijection A B C))⟩
  one_mul a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T.exists_lift
    change Nonempty ((M.vfTraceObj (GammaGroundFiniteVFObject.unit P.hc P.B_Γ)).product (M.vfTraceObj A) ≅ M.vfTraceObj A)
    rw [← vfTraceObj_product]
    exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_one_product_bijection A))⟩
  mul_one a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T.exists_lift
    change Nonempty ((M.vfTraceObj A).product (M.vfTraceObj (GammaGroundFiniteVFObject.unit P.hc P.B_Γ)) ≅ M.vfTraceObj A)
    rw [← vfTraceObj_product]
    exact ⟨M.vfTraceFunctor.mapIso (asIso ((gammaGroundFiniteVF_one_product_bijection A).comp
      (gammaGroundFiniteVF_product_comm_bijection A _)))⟩
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b fun T₁ T₂ => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T₁.exists_lift
    obtain ⟨B, rfl⟩ := T₂.exists_lift
    rw [← vfTraceObj_product, ← vfTraceObj_product]
    exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_product_comm_bijection A B))⟩
  zero_mul a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T.exists_lift
    change Nonempty ((M.vfTraceObj (GammaGroundFiniteVFObject.empty P.hc P.B_Γ)).product (M.vfTraceObj A) ≅
      M.vfTraceObj (GammaGroundFiniteVFObject.empty P.hc P.B_Γ))
    rw [← vfTraceObj_product]
    exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_zero_product_bijection A))⟩
  mul_zero a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T.exists_lift
    change Nonempty ((M.vfTraceObj A).product (M.vfTraceObj (GammaGroundFiniteVFObject.empty P.hc P.B_Γ)) ≅
      M.vfTraceObj (GammaGroundFiniteVFObject.empty P.hc P.B_Γ))
    rw [← vfTraceObj_product]
    exact ⟨M.vfTraceFunctor.mapIso (asIso ((gammaGroundFiniteVF_zero_product_bijection A).comp
      (gammaGroundFiniteVF_product_comm_bijection A _)))⟩
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun T₁ T₂ T₃ => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T₁.exists_lift
    obtain ⟨B, rfl⟩ := T₂.exists_lift
    obtain ⟨C, rfl⟩ := T₃.exists_lift
    rw [← vfTraceObj_coprod, ← vfTraceObj_product, ← vfTraceObj_product, ← vfTraceObj_product,
      ← vfTraceObj_coprod]
    exact ⟨M.vfTraceFunctor.mapIso (asIso (gammaGroundFiniteVF_left_distrib_bijection A B C))⟩
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun T₁ T₂ T₃ => Quotient.sound ?_
    obtain ⟨A, rfl⟩ := T₁.exists_lift
    obtain ⟨B, rfl⟩ := T₂.exists_lift
    obtain ⟨C, rfl⟩ := T₃.exists_lift
    rw [← vfTraceObj_coprod, ← vfTraceObj_product, ← vfTraceObj_product, ← vfTraceObj_product,
      ← vfTraceObj_coprod]
    have h1 := asIso (gammaGroundFiniteVF_product_comm_bijection (A.coprod B) C)
    have h2 := asIso (gammaGroundFiniteVF_left_distrib_bijection C A B)
    have h3 := asIso (gammaGroundFiniteVF_coprod_bijection
      (gammaGroundFiniteVF_product_comm_bijection C A)
      (gammaGroundFiniteVF_product_comm_bijection C B))
    exact ⟨M.vfTraceFunctor.mapIso ((h1.trans h2).trans h3)⟩
  natCast n := n • (Quotient.mk (traceVFIsoSetoid M) (TraceVFObj.unit M))
  natCast_zero := zero_nsmul _
  natCast_succ n := by simp only [succ_nsmul]; rfl

/-- Canonical semiring homomorphism `K₊VF_M →+* TraceVFIsoClasses M`. -/
def traceVFSemiringToIsoClasses (M : HenselianSubstructure P) :
    TraceVFPositiveSemiring M →+* TraceVFIsoClasses M :=
  PositiveGrothendieck.lift (traceVFSemiringPresentation M)
    { toFun := fun T => Quotient.mk (traceVFIsoSetoid M) T
      iso := fun h => Quotient.sound h
      empty := rfl
      unit := rfl
      product := fun _ _ => rfl
      scissor := fun ⟨V, X, hX, hA, hB, hD, hE⟩ => by
        subst hA; subst hB; subst hD; subst hE
        change Quotient.mk (traceVFIsoSetoid M)
            ((M.vfTraceObj (V.restrict X hX)).coprod
              (M.vfTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))) =
          Quotient.mk (traceVFIsoSetoid M) (M.vfTraceObj V) + 0
        rw [add_zero, ← vfTraceObj_coprod]
        exact Quotient.sound ⟨M.vfTraceFunctor.mapIso
          (asIso (gammaGroundFiniteVF_scissor_bijection V X hX))⟩ }

@[simp] theorem traceVFSemiringToIsoClasses_class (M : HenselianSubstructure P) (T : TraceVFObj M) :
    traceVFSemiringToIsoClasses M (traceVFSemiringClass T) = Quotient.mk (traceVFIsoSetoid M) T :=
  PositiveGrothendieck.lift_of _ _ T

end Trace

/-- Two object classes `[T₁], [T₂]` in `K₊VF_M` are equal if and only if `T₁ ≅ T₂` in `VF_M`. -/
theorem traceVFSemiringClass_eq_iff_iso (M : HenselianSubstructure P) {T₁ T₂ : TraceVFObj M} :
    traceVFSemiringClass T₁ = traceVFSemiringClass T₂ ↔ Nonempty (T₁ ≅ T₂) := by
  constructor
  · intro h
    have hq := congrArg (Trace.traceVFSemiringToIsoClasses M) h
    rw [Trace.traceVFSemiringToIsoClasses_class, Trace.traceVFSemiringToIsoClasses_class] at hq
    exact Quotient.exact hq
  · rintro ⟨e⟩
    exact traceVFSemiringClass_iso e

/-- Two object classes `([A], [B])` belong to `F_M` iff `A(M) ≅ B(M)` in `VF_M`. -/
theorem vfTraceCongruence_class_iff_iso (M : HenselianSubstructure P)
    (A B : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    vfTraceCongruence M (gammaGroundVFSemiringClass A) (gammaGroundVFSemiringClass B) ↔
      Nonempty (M.vfTraceObj A ≅ M.vfTraceObj B) :=
  (vfTraceCongruence_class_iff M A B).trans (traceVFSemiringClass_eq_iff_iso M)

/-- **Witnessing `([A], [B]) ∈ F_M` by a `VF_*`-morphism between definable restrictions**.

Two classes `[A], [B]` are related by `vfTraceCongruence M` iff there exist definable subsets
`A' ⊆ A.domain` and `B' ⊆ B.domain` containing the respective `M`-traces together with an
isomorphism `A.restrict A' _ ≅ B.restrict B' _` in `VF_*`. -/
theorem vfTraceCongruence_class_iff_exists_restriction (M : HenselianSubstructure P)
    (A B : GammaGroundFiniteVFObject P.hc P.B_Γ) :
    vfTraceCongruence M (gammaGroundVFSemiringClass A) (gammaGroundVFSemiringClass B) ↔
      ∃ (A' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) A.vfArity A.rvArity))
        (B' : GammaGroundDefSet P.hc P.B_Γ (rawMixedSpace (M := U) B.vfArity B.rvArity))
        (hA'_sub : A'.carrier ⊆ A.domain.carrier) (hB'_sub : B'.carrier ⊆ B.domain.carrier),
        M.trace A.domain.carrier ⊆ A'.carrier ∧ M.trace B.domain.carrier ⊆ B'.carrier ∧
        Nonempty (A.restrict A' hA'_sub ≅ B.restrict B' hB'_sub) := by
  rw [vfTraceCongruence_class_iff_iso]
  constructor
  · rintro ⟨e⟩
    obtain ⟨A', B', hA'_sub, hB'_sub, hA'_tr, hB'_tr, F, _⟩ :=
      (traceVFHom_iff_exists_restriction M A B e.hom.toEquiv).mp ⟨e.hom, rfl⟩
    exact ⟨A', B', hA'_sub, hB'_sub, hA'_tr, hB'_tr, ⟨asIso F⟩⟩
  · rintro ⟨A', B', hA'_sub, hB'_sub, hA'_tr, hB'_tr, ⟨e⟩⟩
    have hA : M.vfTraceObj (A.restrict A' hA'_sub) = M.vfTraceObj A := by
      change TraceVFObj.mk _ _ (M.trace A'.carrier) _ = TraceVFObj.mk _ _ (M.trace A.domain.carrier) _
      congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hA'_sub h.1, h.2⟩) (fun _ h => ⟨hA'_tr h, h.2⟩)
    have hB : M.vfTraceObj (B.restrict B' hB'_sub) = M.vfTraceObj B := by
      change TraceVFObj.mk _ _ (M.trace B'.carrier) _ = TraceVFObj.mk _ _ (M.trace B.domain.carrier) _
      congr 1; exact Set.Subset.antisymm (fun _ h => ⟨hB'_sub h.1, h.2⟩) (fun _ h => ⟨hB'_tr h, h.2⟩)
    rw [← hA, ← hB]
    exact ⟨M.vfTraceFunctor.mapIso e⟩

/-- Every element of `K₊VF_*` is the class `[A]` of a single object `A ∈ VF_*`. -/
theorem gammaGroundVFSemiringClass_surjective :
    Function.Surjective (gammaGroundVFSemiringClass (hc := P.hc) (ground := P.B_Γ)) := by
  have hcop : ∀ A B : GammaGroundFiniteVFObject P.hc P.B_Γ,
      gammaGroundVFSemiringClass (A.coprod B) =
        gammaGroundVFSemiringClass A + gammaGroundVFSemiringClass B := fun A B => by
    have h := congrArg gammaGroundFiniteVFKPlusToSemiring (gammaGroundFiniteVFClass_coprod A B)
    simpa only [map_add, gammaGroundFiniteVFKPlusToSemiring_class] using h
  have hpoly : ∀ p : MvPolynomial (GammaGroundFiniteVFObject P.hc P.B_Γ) ℕ,
      ∃ A : GammaGroundFiniteVFObject P.hc P.B_Γ,
        gammaGroundVFSemiringClass A =
          PositiveGrothendieck.quotientHom (gammaGroundVFSemiringPresentation P.hc P.B_Γ) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n =>
      induction n with
      | zero =>
        refine ⟨GammaGroundFiniteVFObject.empty P.hc P.B_Γ, ?_⟩
        rw [gammaGroundVFSemiringClass_empty, map_zero, map_zero]
      | succ n ih =>
        obtain ⟨A, hA⟩ := ih
        refine ⟨A.coprod (GammaGroundFiniteVFObject.unit P.hc P.B_Γ), ?_⟩
        have hC : (MvPolynomial.C (n + 1 : ℕ) : MvPolynomial (GammaGroundFiniteVFObject P.hc P.B_Γ) ℕ) =
            MvPolynomial.C n + 1 :=
          (MvPolynomial.C_add (a := n) (a' := 1)).trans (by rw [MvPolynomial.C_1])
        rw [hC, RingHom.map_add, RingHom.map_one, hcop, hA, gammaGroundVFSemiringClass_unit]
    | add p q hp hq =>
      obtain ⟨A, hA⟩ := hp
      obtain ⟨B, hB⟩ := hq
      exact ⟨A.coprod B, by rw [hcop, hA, hB, RingHom.map_add]⟩
    | mul_X p B hp =>
      obtain ⟨A, hA⟩ := hp
      refine ⟨A.product B, ?_⟩
      rw [gammaGroundVFSemiringClass_product, hA]
      exact (RingHom.map_mul (PositiveGrothendieck.quotientHom _) p (MvPolynomial.X B)).symm
  intro z
  obtain ⟨p, rfl⟩ := (PositiveGrothendieck.congruence (gammaGroundVFSemiringPresentation P.hc P.B_Γ)).mk'_surjective z
  exact hpoly p

/-! #### `K₊RV_M[*]`, `K RV_M[*]`, and the congruence `R_M` -/

/-- Graded objects of `RV_M[*] = ⨆_k RV_M[k]`. -/
abbrev GradedTraceRVObj (M : HenselianSubstructure P) := Σ k : ℕ, TraceRVObj M k

/-- Empty object in `RV_M[k]`. -/
def TraceRVObj.empty (M : HenselianSubstructure P) (k : ℕ) : TraceRVObj M k :=
  M.rvTraceObj (GammaGroundRVObject.empty P.hc P.B_Γ k)

/-- Unit object in `RV_M[0]`. -/
def TraceRVObj.unit (M : HenselianSubstructure P) : TraceRVObj M 0 :=
  M.rvTraceObj (GammaGroundRVObject.unit P.hc P.B_Γ)

/-- Cartesian product of objects in `RV_M[k]` and `RV_M[l]` landing in `RV_M[k + l]`. -/
def TraceRVObj.product {M : HenselianSubstructure P} {k l : ℕ}
    (T₁ : TraceRVObj M k) (T₂ : TraceRVObj M l) : TraceRVObj M (k + l) where
  arity := T₁.arity + T₂.arity
  carrier := {t | t ∘ Fin.castAdd T₂.arity ∈ T₁.carrier ∧ t ∘ Fin.natAdd T₁.arity ∈ T₂.carrier}
  volume t := rvAppend (T₁.volume ⟨t.val ∘ Fin.castAdd T₂.arity, t.property.1⟩)
    (T₂.volume ⟨t.val ∘ Fin.natAdd T₁.arity, t.property.2⟩)
  isTrace := by
    obtain ⟨U₁, hU₁⟩ := T₁.exists_lift
    obtain ⟨U₂, hU₂⟩ := T₂.exists_lift
    subst hU₁; subst hU₂
    refine ⟨(U₁.product U₂).domain, (U₁.product U₂).volume, (U₁.product U₂).finite, (U₁.product U₂).nonzero, ?_, ?_⟩
    · ext t
      dsimp only [HenselianSubstructure.rvTraceObj, TraceSubstructure.rvTrace, GammaGroundRVObject.product]
      change (t ∘ Fin.castAdd U₂.arity ∈ U₁.domain.carrier ∩ M.rvPoints U₁.arity ∧
          t ∘ Fin.natAdd U₁.arity ∈ U₂.domain.carrier ∩ M.rvPoints U₂.arity) ↔
        t ∈ (gammaGroundRVProductDomain U₁.domain U₂.domain).carrier ∧ t ∈ M.rvPoints (U₁.arity + U₂.arity)
      rw [Trace.mem_gammaGroundRVProductDomain, Trace.mem_rvPoints_product_iff]
      simp only [Set.mem_inter_iff]
      tauto
    · intro t
      have hdom : t.val ∈ (gammaGroundRVProductDomain U₁.domain U₂.domain).carrier :=
        (Trace.mem_gammaGroundRVProductDomain U₁.domain U₂.domain t.val).mpr
          ⟨t.property.1.1, t.property.2.1⟩
      have hun := Trace.gammaGroundRVUnpack_apply U₁.domain U₂.domain ⟨t.val, hdom⟩
      change rvAppend (U₁.volume ⟨t.val ∘ Fin.castAdd U₂.arity, t.property.1.1⟩).val
          (U₂.volume ⟨t.val ∘ Fin.natAdd U₁.arity, t.property.2.1⟩).val =
        rvAppend (U₁.volume ⟨(gammaGroundRVUnpack U₁.domain U₂.domain ⟨t.val, hdom⟩).val.1, _⟩).val
          (U₂.volume ⟨(gammaGroundRVUnpack U₁.domain U₂.domain ⟨t.val, hdom⟩).val.2, _⟩).val
      have h1 : (⟨(gammaGroundRVUnpack U₁.domain U₂.domain ⟨t.val, hdom⟩).val.1,
          (gammaGroundRVUnpack U₁.domain U₂.domain ⟨t.val, hdom⟩).property.1⟩ : U₁.domain) =
          ⟨t.val ∘ Fin.castAdd U₂.arity, t.property.1.1⟩ := Subtype.ext (congrArg Prod.fst hun)
      have h2 : (⟨(gammaGroundRVUnpack U₁.domain U₂.domain ⟨t.val, hdom⟩).val.2,
          (gammaGroundRVUnpack U₁.domain U₂.domain ⟨t.val, hdom⟩).property.2⟩ : U₂.domain) =
          ⟨t.val ∘ Fin.natAdd U₁.arity, t.property.2.1⟩ := Subtype.ext (congrArg Prod.snd hun)
      rw [h1, h2]

theorem rvTraceObj_product (M : HenselianSubstructure P) {k l : ℕ}
    (U₁ : GammaGroundRVObject P.hc P.B_Γ k) (U₂ : GammaGroundRVObject P.hc P.B_Γ l) :
    M.rvTraceObj (U₁.product U₂) = (M.rvTraceObj U₁).product (M.rvTraceObj U₂) := by
  have hC : M.rvTrace (U₁.product U₂).domain.carrier =
      {t | t ∘ Fin.castAdd U₂.arity ∈ M.rvTrace U₁.domain.carrier ∧
        t ∘ Fin.natAdd U₁.arity ∈ M.rvTrace U₂.domain.carrier} := by
    ext t
    change (t ∈ (gammaGroundRVProductDomain U₁.domain U₂.domain).carrier ∧ t ∈ M.rvPoints (U₁.arity + U₂.arity)) ↔
      (t ∘ Fin.castAdd U₂.arity ∈ U₁.domain.carrier ∩ M.rvPoints U₁.arity ∧
        t ∘ Fin.natAdd U₁.arity ∈ U₂.domain.carrier ∩ M.rvPoints U₂.arity)
    rw [Trace.mem_gammaGroundRVProductDomain, Trace.mem_rvPoints_product_iff]
    simp only [Set.mem_inter_iff]
    tauto
  refine Trace.traceRVObj_mk_eq hC fun t ht => ?_
  have hun := Trace.gammaGroundRVUnpack_apply U₁.domain U₂.domain ⟨t, ht.1⟩
  have ht2 := Trace.mem_of_eq hC ht
  have h1 : (GammaGroundMap.prodFst U₁.domain U₂.domain)
      (gammaGroundRVUnpack U₁.domain U₂.domain ⟨t, ht.1⟩) =
      ⟨t ∘ Fin.castAdd U₂.arity, ht2.1.1⟩ := Subtype.ext (congrArg Prod.fst hun)
  have h2 : (GammaGroundMap.prodSnd U₁.domain U₂.domain)
      (gammaGroundRVUnpack U₁.domain U₂.domain ⟨t, ht.1⟩) =
      ⟨t ∘ Fin.natAdd U₁.arity, ht2.2.1⟩ := Subtype.ext (congrArg Prod.snd hun)
  exact congrArg₂ rvAppend
    (congrArg (fun x : U₁.domain => (U₁.volume x).val) h1)
    (congrArg (fun x : U₂.domain => (U₂.volume x).val) h2)

/-- Disjoint union (coproduct) of objects in `RV_M[k]`. -/
def TraceRVObj.coprod {M : HenselianSubstructure P} {k : ℕ}
    (T₁ T₂ : TraceRVObj M k) : TraceRVObj M k where
  arity := 1 + (T₁.arity + T₂.arity)
  carrier := (rvLeftTag T₂.arity '' T₁.carrier) ∪ (rvRightTag T₁.arity '' T₂.carrier)
  volume t :=
    if h : ∃ a : T₁.carrier, rvLeftTag T₂.arity a.val = t.val
    then T₁.volume (Classical.choose h)
    else T₂.volume (Classical.choose (show ∃ b : T₂.carrier, rvRightTag T₁.arity b.val = t.val by
      rcases t.property with ⟨a, ha, hat⟩ | ⟨b, hb, hbt⟩
      · exact False.elim (h ⟨⟨a, ha⟩, hat⟩)
      · exact ⟨⟨b, hb⟩, hbt⟩))
  isTrace := by
    obtain ⟨U₁, hU₁⟩ := T₁.exists_lift
    obtain ⟨U₂, hU₂⟩ := T₂.exists_lift
    subst hU₁; subst hU₂
    refine ⟨(U₁.coprod U₂).domain, (U₁.coprod U₂).volume, (U₁.coprod U₂).finite, (U₁.coprod U₂).nonzero, ?_, ?_⟩
    · ext t
      constructor
      · rintro (⟨a, ⟨haD, haM⟩, rfl⟩ | ⟨b, ⟨hbD, hbM⟩, rfl⟩)
        · exact ⟨Or.inl ⟨⟨a, haD⟩, rfl⟩, (Trace.rvLeftTag_mem_rvPoints_iff M.toTraceSubstructure a).mpr haM⟩
        · exact ⟨Or.inr ⟨⟨b, hbD⟩, rfl⟩, (Trace.rvRightTag_mem_rvPoints_iff M.toTraceSubstructure b).mpr hbM⟩
      · rintro ⟨(⟨a, rfl⟩ | ⟨b, rfl⟩), htM⟩
        · exact Or.inl ⟨a.val, ⟨a.property, (Trace.rvLeftTag_mem_rvPoints_iff M.toTraceSubstructure a.val).mp htM⟩, rfl⟩
        · exact Or.inr ⟨b.val, ⟨b.property, (Trace.rvRightTag_mem_rvPoints_iff M.toTraceSubstructure b.val).mp htM⟩, rfl⟩
    · intro t
      rcases t.property with ⟨a, ha, hat⟩ | ⟨b, hb, hbt⟩
      · split_ifs with hex
        · have ha_eq : (Classical.choose hex).val = a :=
            rvLeftTag_injective U₂.arity ((Classical.choose_spec hex).trans hat.symm)
          have hLmem : t.val ∈ (gammaGroundRVLeftTag U₁.domain U₂.arity).image.carrier := ⟨⟨a, ha.1⟩, hat⟩
          have hun := GammaGroundMap.union_on_left
            (U₁.volume.comp (gammaGroundRVUntagLeft U₁.domain U₂.arity))
            (U₂.volume.comp (gammaGroundRVUntagRight U₂.domain U₁.arity))
            ⟨t.val, hLmem⟩
          have hunt : (gammaGroundRVUntagLeft U₁.domain U₂.arity ⟨t.val, hLmem⟩).val = a := by
            have h1 := (gammaGroundRVLeftTag U₁.domain U₂.arity).toImage.apply_inverse
              ((gammaGroundRVLeftTag U₁.domain U₂.arity).toImage_bijective
                (gammaGroundRVLeftTag_injective U₁.domain U₂.arity)) ⟨t.val, hLmem⟩
            exact rvLeftTag_injective U₂.arity
              ((congrArg (Subtype.val : (gammaGroundRVLeftTag U₁.domain U₂.arity).image → _) h1).trans hat.symm)
          have hsub : (⟨(Classical.choose hex).val, (Classical.choose hex).property.1⟩ : U₁.domain) =
              gammaGroundRVUntagLeft U₁.domain U₂.arity ⟨t.val, hLmem⟩ := Subtype.ext (ha_eq.trans hunt.symm)
          change (U₁.volume ⟨(Classical.choose hex).val, (Classical.choose hex).property.1⟩).val =
            ((U₁.coprod U₂).volume ⟨t.val, Or.inl hLmem⟩).val
          rw [hsub]
          exact (congrArg Subtype.val hun).symm
        · exact False.elim (hex ⟨⟨a, ha⟩, hat⟩)
      · split_ifs with hex
        · obtain ⟨a', ha'⟩ := hex
          exact False.elim (rvTag_disjoint a'.val b (ha'.trans hbt.symm))
        · have hexR : ∃ b' : (M.rvTraceObj U₂).carrier, rvRightTag (M.rvTraceObj U₁).arity b'.val = t.val :=
            ⟨⟨b, hb⟩, hbt⟩
          have hb_eq : (Classical.choose hexR).val = b :=
            rvRightTag_injective U₁.arity ((Classical.choose_spec hexR).trans hbt.symm)
          have hRmem : t.val ∈ (gammaGroundRVRightTag U₂.domain U₁.arity).image.carrier := ⟨⟨b, hb.1⟩, hbt⟩
          have hun := GammaGroundMap.union_on_right
            (U₁.volume.comp (gammaGroundRVUntagLeft U₁.domain U₂.arity))
            (U₂.volume.comp (gammaGroundRVUntagRight U₂.domain U₁.arity))
            (gammaGroundRVTaggedImages_disjoint U₁.domain U₂.domain)
            ⟨t.val, hRmem⟩
          have hunt : (gammaGroundRVUntagRight U₂.domain U₁.arity ⟨t.val, hRmem⟩).val = b := by
            have h1 := (gammaGroundRVRightTag U₂.domain U₁.arity).toImage.apply_inverse
              ((gammaGroundRVRightTag U₂.domain U₁.arity).toImage_bijective
                (gammaGroundRVRightTag_injective U₂.domain U₁.arity)) ⟨t.val, hRmem⟩
            exact rvRightTag_injective U₁.arity
              ((congrArg (Subtype.val : (gammaGroundRVRightTag U₂.domain U₁.arity).image → _) h1).trans hbt.symm)
          have hsub : (⟨(Classical.choose hexR).val, (Classical.choose hexR).property.1⟩ : U₂.domain) =
              gammaGroundRVUntagRight U₂.domain U₁.arity ⟨t.val, hRmem⟩ := Subtype.ext (hb_eq.trans hunt.symm)
          change (U₂.volume ⟨(Classical.choose hexR).val, (Classical.choose hexR).property.1⟩).val =
            ((U₁.coprod U₂).volume ⟨t.val, Or.inr hRmem⟩).val
          rw [hsub]
          exact (congrArg Subtype.val hun).symm

theorem rvTraceObj_coprod (M : HenselianSubstructure P) {k : ℕ}
    (U₁ U₂ : GammaGroundRVObject P.hc P.B_Γ k) :
    M.rvTraceObj (U₁.coprod U₂) = (M.rvTraceObj U₁).coprod (M.rvTraceObj U₂) := by
  have hC : M.rvTrace (U₁.coprod U₂).domain.carrier =
      (rvLeftTag U₂.arity '' M.rvTrace U₁.domain.carrier) ∪
        (rvRightTag U₁.arity '' M.rvTrace U₂.domain.carrier) := by
    ext t
    constructor
    · rintro ⟨(⟨a, rfl⟩ | ⟨b, rfl⟩), htM⟩
      · exact Or.inl ⟨a.val, ⟨a.property, (Trace.rvLeftTag_mem_rvPoints_iff M.toTraceSubstructure a.val).mp htM⟩, rfl⟩
      · exact Or.inr ⟨b.val, ⟨b.property, (Trace.rvRightTag_mem_rvPoints_iff M.toTraceSubstructure b.val).mp htM⟩, rfl⟩
    · rintro (⟨a, ⟨haD, haM⟩, rfl⟩ | ⟨b, ⟨hbD, hbM⟩, rfl⟩)
      · exact ⟨Or.inl ⟨⟨a, haD⟩, rfl⟩, (Trace.rvLeftTag_mem_rvPoints_iff M.toTraceSubstructure a).mpr haM⟩
      · exact ⟨Or.inr ⟨⟨b, hbD⟩, rfl⟩, (Trace.rvRightTag_mem_rvPoints_iff M.toTraceSubstructure b).mpr hbM⟩
  refine Trace.traceRVObj_mk_eq hC fun t ht => ?_
  have ht2 := Trace.mem_of_eq hC ht
  rcases ht2 with ⟨a, ha, hat⟩ | ⟨b, hb, hbt⟩
  · change ((U₁.coprod U₂).volume ⟨t, ht.1⟩).val = _
    dsimp only [TraceRVObj.coprod]
    split_ifs with hex
    · have ha_eq : (Classical.choose hex).val = a :=
        rvLeftTag_injective U₂.arity ((Classical.choose_spec hex).trans hat.symm)
      have hLmem : t ∈ (gammaGroundRVLeftTag U₁.domain U₂.arity).image.carrier := ⟨⟨a, ha.1⟩, hat⟩
      have hun := GammaGroundMap.union_on_left
        (U₁.volume.comp (gammaGroundRVUntagLeft U₁.domain U₂.arity))
        (U₂.volume.comp (gammaGroundRVUntagRight U₂.domain U₁.arity))
        ⟨t, hLmem⟩
      have hunt : (gammaGroundRVUntagLeft U₁.domain U₂.arity ⟨t, hLmem⟩).val = a := by
        have h1 := (gammaGroundRVLeftTag U₁.domain U₂.arity).toImage.apply_inverse
          ((gammaGroundRVLeftTag U₁.domain U₂.arity).toImage_bijective
            (gammaGroundRVLeftTag_injective U₁.domain U₂.arity)) ⟨t, hLmem⟩
        exact rvLeftTag_injective U₂.arity
          ((congrArg (Subtype.val : (gammaGroundRVLeftTag U₁.domain U₂.arity).image → _) h1).trans hat.symm)
      have hsub : gammaGroundRVUntagLeft U₁.domain U₂.arity ⟨t, hLmem⟩ =
          ⟨(Classical.choose hex).val, (Classical.choose hex).property.1⟩ := Subtype.ext (hunt.trans ha_eq.symm)
      exact (congrArg Subtype.val hun).trans (congrArg (fun x : U₁.domain => (U₁.volume x).val) hsub)
    · exact False.elim (hex ⟨⟨a, ha⟩, hat⟩)
  · change ((U₁.coprod U₂).volume ⟨t, ht.1⟩).val = _
    dsimp only [TraceRVObj.coprod]
    split_ifs with hex
    · obtain ⟨a', ha'⟩ := hex
      exact False.elim (rvTag_disjoint a'.val b (ha'.trans hbt.symm))
    · have hexR : ∃ b' : (M.rvTraceObj U₂).carrier, rvRightTag (M.rvTraceObj U₁).arity b'.val = t :=
        ⟨⟨b, hb⟩, hbt⟩
      have hb_eq : (Classical.choose hexR).val = b :=
        rvRightTag_injective U₁.arity ((Classical.choose_spec hexR).trans hbt.symm)
      have hRmem : t ∈ (gammaGroundRVRightTag U₂.domain U₁.arity).image.carrier := ⟨⟨b, hb.1⟩, hbt⟩
      have hun := GammaGroundMap.union_on_right
        (U₁.volume.comp (gammaGroundRVUntagLeft U₁.domain U₂.arity))
        (U₂.volume.comp (gammaGroundRVUntagRight U₂.domain U₁.arity))
        (gammaGroundRVTaggedImages_disjoint U₁.domain U₂.domain)
        ⟨t, hRmem⟩
      have hunt : (gammaGroundRVUntagRight U₂.domain U₁.arity ⟨t, hRmem⟩).val = b := by
        have h1 := (gammaGroundRVRightTag U₂.domain U₁.arity).toImage.apply_inverse
          ((gammaGroundRVRightTag U₂.domain U₁.arity).toImage_bijective
            (gammaGroundRVRightTag_injective U₂.domain U₁.arity)) ⟨t, hRmem⟩
        exact rvRightTag_injective U₁.arity
          ((congrArg (Subtype.val : (gammaGroundRVRightTag U₂.domain U₁.arity).image → _) h1).trans hbt.symm)
      have hsub : gammaGroundRVUntagRight U₂.domain U₁.arity ⟨t, hRmem⟩ =
          ⟨(Classical.choose hexR).val, (Classical.choose hexR).property.1⟩ := Subtype.ext (hunt.trans hb_eq.symm)
      exact (congrArg Subtype.val hun).trans (congrArg (fun x : U₂.domain => (U₂.volume x).val) hsub)

/-- Fixed-degree scissor relation in `RV_M[k]`. -/
def traceRVScissor {M : HenselianSubstructure P} {k : ℕ} (A B D E : TraceRVObj M k) : Prop :=
  ∃ (V : GammaGroundRVObject P.hc P.B_Γ k)
    (X : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V.arity))
    (hX : X.carrier ⊆ V.domain.carrier),
    A = M.rvTraceObj (V.restrict X hX) ∧
    B = M.rvTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)) ∧
    D = M.rvTraceObj V ∧ E = TraceRVObj.empty M k

/-- Graded scissor relation on `GradedTraceRVObj M`. -/
def gradedTraceRVScissor {M : HenselianSubstructure P} (A B D E : GradedTraceRVObj M) : Prop :=
  (∃ k, ∃ a b d e : TraceRVObj M k,
    traceRVScissor a b d e ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩ ∧ D = ⟨k, d⟩ ∧ E = ⟨k, e⟩) ∨
  (∃ k, A = ⟨k, TraceRVObj.empty M k⟩ ∧ B = ⟨0, TraceRVObj.empty M 0⟩ ∧
    D = ⟨0, TraceRVObj.empty M 0⟩ ∧ E = ⟨0, TraceRVObj.empty M 0⟩)

/-- Positive Grothendieck semiring presentation of `RV_M[*]`. -/
def traceRVSemiringPresentation (M : HenselianSubstructure P) :
    PositiveGrothendieck.Presentation (GradedTraceRVObj M) where
  iso A B := ∃ k, ∃ a b : TraceRVObj M k, Nonempty (a ≅ b) ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩
  empty := ⟨0, TraceRVObj.empty M 0⟩
  unit := ⟨0, TraceRVObj.unit M⟩
  product A B := ⟨A.1 + B.1, A.2.product B.2⟩
  scissor := gradedTraceRVScissor

/-- **The `M`-constructible Grothendieck semiring `K₊RV_M[*]`**.

Defined as `PositiveGrothendieck.KPlus (traceRVSemiringPresentation M)`. -/
abbrev TraceRVPositiveSemiring (M : HenselianSubstructure P) :=
  PositiveGrothendieck.KPlus (traceRVSemiringPresentation M)

/-- The `M`-constructible Grothendieck ring `K RV_M[*]`. -/
abbrev TraceRVGrothendieckRing (M : HenselianSubstructure P) :=
  Algebra.GrothendieckAddGroup (TraceRVPositiveSemiring M)

/-- Class `[T]` of `T ∈ RV_M[k]` in `K₊RV_M[*]`. -/
def traceRVSemiringClass {M : HenselianSubstructure P} {k : ℕ} (T : TraceRVObj M k) :
    TraceRVPositiveSemiring M :=
  PositiveGrothendieck.of (traceRVSemiringPresentation M) ⟨k, T⟩

theorem traceRVSemiringClass_iso {M : HenselianSubstructure P} {k : ℕ} {T₁ T₂ : TraceRVObj M k}
    (e : T₁ ≅ T₂) : traceRVSemiringClass T₁ = traceRVSemiringClass T₂ :=
  PositiveGrothendieck.of_iso (traceRVSemiringPresentation M) ⟨k, T₁, T₂, ⟨e⟩, rfl, rfl⟩

@[simp] theorem traceRVSemiringClass_empty (M : HenselianSubstructure P) (k : ℕ) :
    traceRVSemiringClass (TraceRVObj.empty M k) = 0 := by
  have h := PositiveGrothendieck.of_scissor (traceRVSemiringPresentation M)
    (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩)
  have he : PositiveGrothendieck.of (traceRVSemiringPresentation M) ⟨0, TraceRVObj.empty M 0⟩ = 0 :=
    PositiveGrothendieck.of_empty _
  rw [he, add_zero, add_zero] at h
  exact h

@[simp] theorem traceRVSemiringClass_unit (M : HenselianSubstructure P) :
    traceRVSemiringClass (TraceRVObj.unit M) = 1 :=
  PositiveGrothendieck.of_unit (traceRVSemiringPresentation M)

theorem traceRVSemiringClass_product {M : HenselianSubstructure P} {k l : ℕ}
    (T₁ : TraceRVObj M k) (T₂ : TraceRVObj M l) :
    traceRVSemiringClass (T₁.product T₂) = traceRVSemiringClass T₁ * traceRVSemiringClass T₂ :=
  PositiveGrothendieck.of_product (traceRVSemiringPresentation M) ⟨k, T₁⟩ ⟨l, T₂⟩

theorem traceRVSemiringClass_scissor {M : HenselianSubstructure P} {k : ℕ}
    {A B D E : TraceRVObj M k} (h : traceRVScissor A B D E) :
    traceRVSemiringClass A + traceRVSemiringClass B =
      traceRVSemiringClass D + traceRVSemiringClass E :=
  PositiveGrothendieck.of_scissor (traceRVSemiringPresentation M)
    (Or.inl ⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩)

/-- Invariant lifting `RV[*]` objects to `K₊RV_M[*]`. -/
def Trace.rvTraceHomInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (gammaGroundRVSemiringPresentation P.hc P.B_Γ)
      (R := TraceRVPositiveSemiring M) where
  toFun := fun A => traceRVSemiringClass (M.rvTraceObj A.2)
  iso := by
    rintro ⟨k, A⟩ ⟨l, B⟩ ⟨hkl, ⟨f⟩⟩
    change k = l at hkl
    subst hkl
    exact traceRVSemiringClass_iso (M.rvTraceFunctor.mapIso (asIso (show A ⟶ B from f)))
  empty := traceRVSemiringClass_empty M 0
  unit := traceRVSemiringClass_unit M
  product := fun A B => by
    change traceRVSemiringClass (M.rvTraceObj (A.2.product B.2)) = _
    rw [rvTraceObj_product, traceRVSemiringClass_product]
  scissor := fun {A B D E} h => by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE, ha, hb, hd, he]
      exact traceRVSemiringClass_scissor ⟨V, X, hX, rfl, rfl, rfl, rfl⟩
    · rw [hA, hB, hD, hE]
      change traceRVSemiringClass (TraceRVObj.empty M k) +
          traceRVSemiringClass (TraceRVObj.empty M 0) =
        traceRVSemiringClass (TraceRVObj.empty M 0) +
          traceRVSemiringClass (TraceRVObj.empty M 0)
      simp only [traceRVSemiringClass_empty, add_zero]

/-- **Trace semiring homomorphism `K₊RV[*] →+* K₊RV_M[*]`** sending `[U] ↦ [U(M)]`, well-defined
because `M` is functionally closed. -/
def rvTraceHom (M : HenselianSubstructure P) :
    GammaGroundRVPositiveSemiring P.hc P.B_Γ →+* TraceRVPositiveSemiring M :=
  PositiveGrothendieck.lift (gammaGroundRVSemiringPresentation P.hc P.B_Γ)
    (Trace.rvTraceHomInvariant M)

@[simp] theorem rvTraceHom_class (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k) :
    rvTraceHom M (gammaGroundRVSemiringClass V) = traceRVSemiringClass (M.rvTraceObj V) :=
  PositiveGrothendieck.lift_of (gammaGroundRVSemiringPresentation P.hc P.B_Γ)
    (Trace.rvTraceHomInvariant M) ⟨k, V⟩

theorem rvTraceHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (rvTraceHom M) := by
  apply positivePresentation_surjective_of_generators (traceRVSemiringPresentation M)
  rintro ⟨k, T⟩
  obtain ⟨V, rfl⟩ := T.exists_lift
  exact ⟨gammaGroundRVSemiringClass V, rvTraceHom_class M V⟩

/-- **The semiring congruence `R_M ⊆ (K₊RV[*])^2`**.

Defined as the kernel congruence `RingCon.ker (rvTraceHom M)` on
`GammaGroundRVPositiveSemiring P.hc P.B_Γ`. -/
def rvTraceCongruence (M : HenselianSubstructure P) :
    RingCon (GammaGroundRVPositiveSemiring P.hc P.B_Γ) :=
  RingCon.ker (rvTraceHom M)

theorem rvTraceCongruence_iff (M : HenselianSubstructure P)
    (x y : GammaGroundRVPositiveSemiring P.hc P.B_Γ) :
    rvTraceCongruence M x y ↔ rvTraceHom M x = rvTraceHom M y := Iff.rfl

/-- **Quotient isomorphism `K₊RV_M[*] ≃+* K₊RV[*] / R_M`**.

Semiring isomorphism between `TraceRVPositiveSemiring M` and `(rvTraceCongruence M).Quotient`,
induced by the surjection `rvTraceHom M`. -/
def rvTraceQuotientEquiv (M : HenselianSubstructure P) :
    TraceRVPositiveSemiring M ≃+* (rvTraceCongruence M).Quotient :=
  (RingCon.quotientKerEquivOfSurjective (rvTraceHom M) (rvTraceHom_surjective M)).symm

/-- Groupified trace ring homomorphism `K RV[*] →+* K RV_M[*]`. -/
def rvTraceRingHom (M : HenselianSubstructure P) :
    GammaGroundRVGrothendieckRing P.hc P.B_Γ →+* TraceRVGrothendieckRing M :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (Algebra.GrothendieckAddGroup.ofRingHom.comp (rvTraceHom M))

@[simp] theorem rvTraceRingHom_of (M : HenselianSubstructure P)
    (x : GammaGroundRVPositiveSemiring P.hc P.B_Γ) :
    rvTraceRingHom M (Algebra.GrothendieckAddGroup.of x) =
      Algebra.GrothendieckAddGroup.of (rvTraceHom M x) :=
  Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ _

theorem rvTraceRingHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (rvTraceRingHom M) := by
  intro z
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  obtain ⟨a₀, rfl⟩ := rvTraceHom_surjective M a
  obtain ⟨b₀, rfl⟩ := rvTraceHom_surjective M b
  refine ⟨Algebra.GrothendieckAddGroup.of a₀ - Algebra.GrothendieckAddGroup.of b₀, ?_⟩
  rw [map_sub, rvTraceRingHom_of, rvTraceRingHom_of]

/-- Ring-level quotient isomorphism `K RV_M[*] ≃+* K RV[*] ⧸ R_M`. -/
def rvTraceRingQuotientEquiv (M : HenselianSubstructure P) :
    TraceRVGrothendieckRing M ≃+*
      GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸
        relationIdeal (fun x y => rvTraceCongruence M x y) :=
  let hgen : ringConGen (fun x y => rvTraceCongruence M x y) = rvTraceCongruence M :=
    le_antisymm (RingCon.ringConGen_le.mpr fun _ _ h => h) (fun _ _ h => RingCon.le_ringConGen _ _ h)
  let e1 : TraceRVGrothendieckRing M ≃+* RingCompletion (rvTraceCongruence M).Quotient :=
    ringCompletionCongr (rvTraceQuotientEquiv M)
  let e2 : RingCompletion (rvTraceCongruence M).Quotient ≃+*
      RingCompletion (ringConGen (fun x y => rvTraceCongruence M x y)).Quotient := by
    rw [hgen]
  (e1.trans e2).trans (completedCongruenceEquiv (fun x y => rvTraceCongruence M x y))

/-! #### Graded isomorphism-class semiring for `RV_M[*]` (`[U] = [V]` in `K₊RV_M[*]` ↔ `U ≅ V`) -/

namespace Trace

/-- Isomorphism setoid on `TraceRVObj M k`. -/
def traceRVIsoSetoid (M : HenselianSubstructure P) (k : ℕ) : Setoid (TraceRVObj M k) where
  r T₁ T₂ := Nonempty (T₁ ≅ T₂)
  iseqv := ⟨fun T => ⟨Iso.refl T⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Degree-`k` isomorphism classes in `RV_M[k]`. -/
abbrev TraceRVIsoClasses (M : HenselianSubstructure P) (k : ℕ) := Quotient (traceRVIsoSetoid M k)

theorem traceRV_coprod_iso {M : HenselianSubstructure P} {k : ℕ}
    {T₁ S₁ T₂ S₂ : TraceRVObj M k} (e₁ : T₁ ≅ S₁) (e₂ : T₂ ≅ S₂) :
    Nonempty (T₁.coprod T₂ ≅ S₁.coprod S₂) := by
  obtain ⟨U₁, hU₁⟩ := T₁.exists_lift
  obtain ⟨V₁, hV₁⟩ := S₁.exists_lift
  obtain ⟨U₂, hU₂⟩ := T₂.exists_lift
  obtain ⟨V₂, hV₂⟩ := S₂.exists_lift
  subst hU₁; subst hV₁; subst hU₂; subst hV₂
  obtain ⟨X₁, Y₁, hX₁s, hY₁s, hX₁t, hY₁t, F, _⟩ :=
    (traceRVHom_iff_exists_restriction M U₁ V₁ e₁.hom.toEquiv).mp ⟨e₁.hom, rfl⟩
  obtain ⟨X₂, Y₂, hX₂s, hY₂s, hX₂t, hY₂t, G, _⟩ :=
    (traceRVHom_iff_exists_restriction M U₂ V₂ e₂.hom.toEquiv).mp ⟨e₂.hom, rfl⟩
  have hres (W : GammaGroundRVObject P.hc P.B_Γ k) (X : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) W.arity))
      (hXs : X.carrier ⊆ W.domain.carrier) (hXt : M.rvTrace W.domain.carrier ⊆ X.carrier) :
      M.rvTraceObj (W.restrict X hXs) = M.rvTraceObj W :=
    traceRVObj_mk_eq
      (Set.Subset.antisymm (fun _ h => ⟨hXs h.1, h.2⟩) (fun _ h => ⟨hXt h, h.2⟩))
      (fun _ _ => rfl)
  have hL : M.rvTraceObj ((U₁.restrict X₁ hX₁s).coprod (U₂.restrict X₂ hX₂s)) =
      (M.rvTraceObj U₁).coprod (M.rvTraceObj U₂) := by
    rw [rvTraceObj_coprod, hres U₁ X₁ hX₁s hX₁t, hres U₂ X₂ hX₂s hX₂t]
  have hR : M.rvTraceObj ((V₁.restrict Y₁ hY₁s).coprod (V₂.restrict Y₂ hY₂s)) =
      (M.rvTraceObj V₁).coprod (M.rvTraceObj V₂) := by
    rw [rvTraceObj_coprod, hres V₁ Y₁ hY₁s hY₁t, hres V₂ Y₂ hY₂s hY₂t]
  rw [← hL, ← hR]
  have he : Nonempty ((U₁.restrict X₁ hX₁s).coprod (U₂.restrict X₂ hX₂s) ≅
      (V₁.restrict Y₁ hY₁s).coprod (V₂.restrict Y₂ hY₂s)) := by
    apply gammaGroundRVClass_eq_iff_iso.mp
    rw [gammaGroundRVClass_coprod, gammaGroundRVClass_coprod,
      gammaGroundRVClass_iso (asIso F), gammaGroundRVClass_iso (asIso G)]
  obtain ⟨e⟩ := he
  exact ⟨M.rvTraceFunctor.mapIso e⟩

theorem traceRV_product_iso {M : HenselianSubstructure P} {k l : ℕ}
    {T₁ S₁ : TraceRVObj M k} {T₂ S₂ : TraceRVObj M l} (e₁ : T₁ ≅ S₁) (e₂ : T₂ ≅ S₂) :
    Nonempty (T₁.product T₂ ≅ S₁.product S₂) := by
  obtain ⟨U₁, hU₁⟩ := T₁.exists_lift
  obtain ⟨V₁, hV₁⟩ := S₁.exists_lift
  obtain ⟨U₂, hU₂⟩ := T₂.exists_lift
  obtain ⟨V₂, hV₂⟩ := S₂.exists_lift
  subst hU₁; subst hV₁; subst hU₂; subst hV₂
  obtain ⟨X₁, Y₁, hX₁s, hY₁s, hX₁t, hY₁t, F, _⟩ :=
    (traceRVHom_iff_exists_restriction M U₁ V₁ e₁.hom.toEquiv).mp ⟨e₁.hom, rfl⟩
  obtain ⟨X₂, Y₂, hX₂s, hY₂s, hX₂t, hY₂t, G, _⟩ :=
    (traceRVHom_iff_exists_restriction M U₂ V₂ e₂.hom.toEquiv).mp ⟨e₂.hom, rfl⟩
  have hres {n : ℕ} (W : GammaGroundRVObject P.hc P.B_Γ n)
      (X : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) W.arity))
      (hXs : X.carrier ⊆ W.domain.carrier) (hXt : M.rvTrace W.domain.carrier ⊆ X.carrier) :
      M.rvTraceObj (W.restrict X hXs) = M.rvTraceObj W :=
    traceRVObj_mk_eq
      (Set.Subset.antisymm (fun _ h => ⟨hXs h.1, h.2⟩) (fun _ h => ⟨hXt h, h.2⟩))
      (fun _ _ => rfl)
  have hL : M.rvTraceObj ((U₁.restrict X₁ hX₁s).product (U₂.restrict X₂ hX₂s)) =
      (M.rvTraceObj U₁).product (M.rvTraceObj U₂) := by
    rw [rvTraceObj_product, hres U₁ X₁ hX₁s hX₁t, hres U₂ X₂ hX₂s hX₂t]
  have hR : M.rvTraceObj ((V₁.restrict Y₁ hY₁s).product (V₂.restrict Y₂ hY₂s)) =
      (M.rvTraceObj V₁).product (M.rvTraceObj V₂) := by
    rw [rvTraceObj_product, hres V₁ Y₁ hY₁s hY₁t, hres V₂ Y₂ hY₂s hY₂t]
  rw [← hL, ← hR]
  exact ⟨M.rvTraceFunctor.mapIso (gammaGroundRVProductIso (asIso F) (asIso G))⟩

instance traceRVIsoClassesZero (M : HenselianSubstructure P) (k : ℕ) :
    Zero (TraceRVIsoClasses M k) :=
  ⟨Quotient.mk (traceRVIsoSetoid M k) (TraceRVObj.empty M k)⟩

instance traceRVIsoClassesAdd (M : HenselianSubstructure P) (k : ℕ) :
    Add (TraceRVIsoClasses M k) :=
  ⟨Quotient.lift₂
    (fun T₁ T₂ => Quotient.mk (traceRVIsoSetoid M k) (T₁.coprod T₂))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ => Quotient.sound (traceRV_coprod_iso e₁ e₂))⟩

instance traceRVIsoClassesAddCommMonoid (M : HenselianSubstructure P) (k : ℕ) :
    AddCommMonoid (TraceRVIsoClasses M k) where
  zero := 0
  add := (· + ·)
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun T₁ T₂ T₃ => Quotient.sound ?_
    obtain ⟨U₁, rfl⟩ := T₁.exists_lift; obtain ⟨U₂, rfl⟩ := T₂.exists_lift; obtain ⟨U₃, rfl⟩ := T₃.exists_lift
    rw [← rvTraceObj_coprod, ← rvTraceObj_coprod, ← rvTraceObj_coprod, ← rvTraceObj_coprod]
    have he : Nonempty ((U₁.coprod U₂).coprod U₃ ≅ U₁.coprod (U₂.coprod U₃)) :=
      gammaGroundRVClass_eq_iff_iso.mp (by
        rw [gammaGroundRVClass_coprod, gammaGroundRVClass_coprod, gammaGroundRVClass_coprod,
          gammaGroundRVClass_coprod, add_assoc])
    obtain ⟨e⟩ := he
    exact ⟨M.rvTraceFunctor.mapIso e⟩
  zero_add a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨U₁, rfl⟩ := T.exists_lift
    change Nonempty ((M.rvTraceObj (GammaGroundRVObject.empty P.hc P.B_Γ k)).coprod (M.rvTraceObj U₁) ≅ M.rvTraceObj U₁)
    rw [← rvTraceObj_coprod]
    have he : Nonempty ((GammaGroundRVObject.empty P.hc P.B_Γ k).coprod U₁ ≅ U₁) :=
      gammaGroundRVClass_eq_iff_iso.mp (by
        rw [gammaGroundRVClass_coprod, gammaGroundRVClass_empty, zero_add])
    obtain ⟨e⟩ := he
    exact ⟨M.rvTraceFunctor.mapIso e⟩
  add_zero a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨U₁, rfl⟩ := T.exists_lift
    change Nonempty ((M.rvTraceObj U₁).coprod (M.rvTraceObj (GammaGroundRVObject.empty P.hc P.B_Γ k)) ≅ M.rvTraceObj U₁)
    rw [← rvTraceObj_coprod]
    have he : Nonempty (U₁.coprod (GammaGroundRVObject.empty P.hc P.B_Γ k) ≅ U₁) :=
      gammaGroundRVClass_eq_iff_iso.mp (by
        rw [gammaGroundRVClass_coprod, gammaGroundRVClass_empty, add_zero])
    obtain ⟨e⟩ := he
    exact ⟨M.rvTraceFunctor.mapIso e⟩
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun T₁ T₂ => Quotient.sound ?_
    obtain ⟨U₁, rfl⟩ := T₁.exists_lift; obtain ⟨U₂, rfl⟩ := T₂.exists_lift
    rw [← rvTraceObj_coprod, ← rvTraceObj_coprod]
    have he : Nonempty (U₁.coprod U₂ ≅ U₂.coprod U₁) :=
      gammaGroundRVClass_eq_iff_iso.mp (by
        rw [gammaGroundRVClass_coprod, gammaGroundRVClass_coprod, add_comm])
    obtain ⟨e⟩ := he
    exact ⟨M.rvTraceFunctor.mapIso e⟩
  nsmul := nsmulRec

def traceRVIsoMul {M : HenselianSubstructure P} {k l : ℕ} :
    TraceRVIsoClasses M k → TraceRVIsoClasses M l → TraceRVIsoClasses M (k + l) :=
  Quotient.lift₂
    (fun T₁ T₂ => Quotient.mk (traceRVIsoSetoid M (k + l)) (T₁.product T₂))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ => Quotient.sound (traceRV_product_iso e₁ e₂))

instance traceRVIsoGMul (M : HenselianSubstructure P) :
    GradedMonoid.GMul (TraceRVIsoClasses M) := ⟨traceRVIsoMul⟩

instance traceRVIsoGOne (M : HenselianSubstructure P) :
    GradedMonoid.GOne (TraceRVIsoClasses M) :=
  ⟨Quotient.mk (traceRVIsoSetoid M 0) (TraceRVObj.unit M)⟩

theorem traceRVIso_heq_of_reindexedIso {M : HenselianSubstructure P} {k l : ℕ} (h : k = l)
    (U₁ : GammaGroundRVObject P.hc P.B_Γ k) (U₂ : GammaGroundRVObject P.hc P.B_Γ l)
    (e : Fin k ≃ Fin l) (hi : U₁ ≅ U₂.reindexVolume e) :
    HEq (Quotient.mk (traceRVIsoSetoid M k) (M.rvTraceObj U₁))
      (Quotient.mk (traceRVIsoSetoid M l) (M.rvTraceObj U₂)) := by
  subst h
  apply heq_of_eq
  apply Quotient.sound
  have hbi : U₁ ≅ U₂ := asIso (show U₁ ⟶ U₂ from hi.hom)
  exact ⟨M.rvTraceFunctor.mapIso hbi⟩

instance traceRVIsoGCommMonoid (M : HenselianSubstructure P) :
    GradedMonoid.GCommMonoid (TraceRVIsoClasses M) where
  one_mul a := by
    obtain ⟨k, a⟩ := a
    refine Quotient.inductionOn a fun T => ?_
    obtain ⟨U₁, rfl⟩ := T.exists_lift
    change (⟨0 + k, Quotient.mk (traceRVIsoSetoid M (0 + k))
        ((M.rvTraceObj (GammaGroundRVObject.unit P.hc P.B_Γ)).product (M.rvTraceObj U₁))⟩ :
      GradedMonoid (TraceRVIsoClasses M)) = ⟨k, Quotient.mk (traceRVIsoSetoid M k) (M.rvTraceObj U₁)⟩
    rw [← rvTraceObj_product]
    have hbi := (gammaGroundRVProductRightUnitBijection U₁).comp
      (gammaGroundRVProductCommBijection (GammaGroundRVObject.unit P.hc P.B_Γ) U₁)
    exact Sigma.ext (Nat.zero_add k)
      (traceRVIso_heq_of_reindexedIso (Nat.zero_add k) _ U₁ (Equiv.cast (by rw [Nat.zero_add]))
        (asIso (show _ ⟶ _ from hbi)))
  mul_one a := by
    obtain ⟨k, a⟩ := a
    refine Quotient.inductionOn a fun T => ?_
    obtain ⟨U₁, rfl⟩ := T.exists_lift
    change (⟨k + 0, Quotient.mk (traceRVIsoSetoid M (k + 0))
        ((M.rvTraceObj U₁).product (M.rvTraceObj (GammaGroundRVObject.unit P.hc P.B_Γ)))⟩ :
      GradedMonoid (TraceRVIsoClasses M)) = ⟨k, Quotient.mk (traceRVIsoSetoid M k) (M.rvTraceObj U₁)⟩
    rw [← rvTraceObj_product]
    exact Sigma.ext (Nat.add_zero k)
      (heq_of_eq (Quotient.sound ⟨M.rvTraceFunctor.mapIso
        (asIso (show _ ⟶ _ from gammaGroundRVProductRightUnitBijection U₁))⟩))
  mul_assoc a b c := by
    obtain ⟨k, a⟩ := a; obtain ⟨l, b⟩ := b; obtain ⟨j, c⟩ := c
    refine Quotient.inductionOn₃ a b c fun T₁ T₂ T₃ => ?_
    obtain ⟨U₁, rfl⟩ := T₁.exists_lift; obtain ⟨U₂, rfl⟩ := T₂.exists_lift; obtain ⟨U₃, rfl⟩ := T₃.exists_lift
    change (⟨k + l + j, Quotient.mk (traceRVIsoSetoid M (k + l + j))
        (((M.rvTraceObj U₁).product (M.rvTraceObj U₂)).product (M.rvTraceObj U₃))⟩ :
      GradedMonoid (TraceRVIsoClasses M)) =
      ⟨k + (l + j), Quotient.mk (traceRVIsoSetoid M (k + (l + j)))
        ((M.rvTraceObj U₁).product ((M.rvTraceObj U₂).product (M.rvTraceObj U₃)))⟩
    rw [← rvTraceObj_product, ← rvTraceObj_product, ← rvTraceObj_product, ← rvTraceObj_product]
    exact Sigma.ext (Nat.add_assoc k l j)
      (traceRVIso_heq_of_reindexedIso (Nat.add_assoc k l j) _ _ (Equiv.cast (by rw [Nat.add_assoc]))
        (asIso (show _ ⟶ _ from gammaGroundRVProductAssocBijection U₁ U₂ U₃)))
  mul_comm a b := by
    obtain ⟨k, a⟩ := a; obtain ⟨l, b⟩ := b
    refine Quotient.inductionOn₂ a b fun T₁ T₂ => ?_
    obtain ⟨U₁, rfl⟩ := T₁.exists_lift; obtain ⟨U₂, rfl⟩ := T₂.exists_lift
    change (⟨k + l, Quotient.mk (traceRVIsoSetoid M (k + l))
        ((M.rvTraceObj U₁).product (M.rvTraceObj U₂))⟩ :
      GradedMonoid (TraceRVIsoClasses M)) =
      ⟨l + k, Quotient.mk (traceRVIsoSetoid M (l + k))
        ((M.rvTraceObj U₂).product (M.rvTraceObj U₁))⟩
    rw [← rvTraceObj_product, ← rvTraceObj_product]
    exact Sigma.ext (Nat.add_comm k l)
      (traceRVIso_heq_of_reindexedIso (Nat.add_comm k l) _ _ finAddFlip
        (asIso (show _ ⟶ _ from gammaGroundRVProductCommBijection U₁ U₂)))

instance traceRVIsoGNonUnitalNonAssocSemiring (M : HenselianSubstructure P) :
    DirectSum.GNonUnitalNonAssocSemiring (TraceRVIsoClasses M) where
  mul_zero {i j} a := by
    refine Quotient.inductionOn a fun T => Quotient.sound ?_
    obtain ⟨U₁, rfl⟩ := T.exists_lift
    change Nonempty ((M.rvTraceObj U₁).product (M.rvTraceObj (GammaGroundRVObject.empty P.hc P.B_Γ j)) ≅
      M.rvTraceObj (GammaGroundRVObject.empty P.hc P.B_Γ (i + j)))
    rw [← rvTraceObj_product]
    have he : (U₁.product (GammaGroundRVObject.empty P.hc P.B_Γ j)).domain.carrier = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, _⟩ => a.property.2
    exact ⟨M.rvTraceFunctor.mapIso (asIso (show _ ⟶ _ from GammaGroundBijection.ofEmpty he rfl))⟩
  zero_mul {i j} b := by
    refine Quotient.inductionOn b fun T => Quotient.sound ?_
    obtain ⟨U₁, rfl⟩ := T.exists_lift
    change Nonempty ((M.rvTraceObj (GammaGroundRVObject.empty P.hc P.B_Γ i)).product (M.rvTraceObj U₁) ≅
      M.rvTraceObj (GammaGroundRVObject.empty P.hc P.B_Γ (i + j)))
    rw [← rvTraceObj_product]
    have he : ((GammaGroundRVObject.empty P.hc P.B_Γ i).product U₁).domain.carrier = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, _⟩ => a.property.1
    exact ⟨M.rvTraceFunctor.mapIso (asIso (show _ ⟶ _ from GammaGroundBijection.ofEmpty he rfl))⟩
  mul_add a b c := by
    refine Quotient.inductionOn₃ a b c fun T₁ T₂ T₃ => Quotient.sound ?_
    obtain ⟨U₁, rfl⟩ := T₁.exists_lift; obtain ⟨U₂, rfl⟩ := T₂.exists_lift; obtain ⟨U₃, rfl⟩ := T₃.exists_lift
    change Nonempty ((M.rvTraceObj U₁).product ((M.rvTraceObj U₂).coprod (M.rvTraceObj U₃)) ≅
      ((M.rvTraceObj U₁).product (M.rvTraceObj U₂)).coprod ((M.rvTraceObj U₁).product (M.rvTraceObj U₃)))
    rw [← rvTraceObj_coprod, ← rvTraceObj_product, ← rvTraceObj_product, ← rvTraceObj_product, ← rvTraceObj_coprod]
    have he : Nonempty (U₁.product (U₂.coprod U₃) ≅ (U₁.product U₂).coprod (U₁.product U₃)) :=
      gammaGroundRVClass_eq_iff_iso.mp (by
        rw [gammaGroundRVClass_product_coprod, gammaGroundRVClass_coprod])
    obtain ⟨e⟩ := he
    exact ⟨M.rvTraceFunctor.mapIso e⟩
  add_mul a b c := by
    refine Quotient.inductionOn₃ a b c fun T₁ T₂ T₃ => Quotient.sound ?_
    obtain ⟨U₁, rfl⟩ := T₁.exists_lift; obtain ⟨U₂, rfl⟩ := T₂.exists_lift; obtain ⟨U₃, rfl⟩ := T₃.exists_lift
    change Nonempty (((M.rvTraceObj U₁).coprod (M.rvTraceObj U₂)).product (M.rvTraceObj U₃) ≅
      ((M.rvTraceObj U₁).product (M.rvTraceObj U₃)).coprod ((M.rvTraceObj U₂).product (M.rvTraceObj U₃)))
    rw [← rvTraceObj_coprod, ← rvTraceObj_product, ← rvTraceObj_product, ← rvTraceObj_product, ← rvTraceObj_coprod]
    have he : Nonempty ((U₁.coprod U₂).product U₃ ≅ (U₁.product U₃).coprod (U₂.product U₃)) :=
      gammaGroundRVClass_eq_iff_iso.mp (by
        rw [← gammaGroundRVClassMul_class, gammaGroundRVClass_coprod, gammaGroundRVClassMul_add_left,
          gammaGroundRVClassMul_class, gammaGroundRVClassMul_class, gammaGroundRVClass_coprod])
    obtain ⟨e⟩ := he
    exact ⟨M.rvTraceFunctor.mapIso e⟩

instance traceRVIsoGSemiring (M : HenselianSubstructure P) :
    DirectSum.GSemiring (TraceRVIsoClasses M) where
  natCast n := n • (Quotient.mk (traceRVIsoSetoid M 0) (TraceRVObj.unit M))
  natCast_zero := zero_nsmul _
  natCast_succ n := by simp only [succ_nsmul]; rfl

instance traceRVIsoGCommSemiring (M : HenselianSubstructure P) :
    DirectSum.GCommSemiring (TraceRVIsoClasses M) where

/-- Invariant lifting `RV_M[*]` objects to `⊕_k TraceRVIsoClasses M k`. -/
def traceRVSemiringToIsoDirectSumInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (traceRVSemiringPresentation M)
      (R := DirectSum ℕ (TraceRVIsoClasses M)) where
  toFun := fun A => DirectSum.of (TraceRVIsoClasses M) A.1 (Quotient.mk (traceRVIsoSetoid M A.1) A.2)
  iso := by
    rintro _ _ ⟨k, a, b, h, rfl, rfl⟩
    exact congrArg (DirectSum.of (TraceRVIsoClasses M) k) (Quotient.sound h)
  empty := by
    change DirectSum.of (TraceRVIsoClasses M) 0 0 = 0
    exact map_zero _
  unit := rfl
  product := fun A B => by
    change DirectSum.of (TraceRVIsoClasses M) (A.1 + B.1)
        (GradedMonoid.GMul.mul (Quotient.mk (traceRVIsoSetoid M A.1) A.2)
          (Quotient.mk (traceRVIsoSetoid M B.1) B.2)) = _
    exact (DirectSum.of_mul_of _ _).symm
  scissor := fun {A B D E} h => by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE, ha, hb, hd, he]
      change DirectSum.of (TraceRVIsoClasses M) k _ + DirectSum.of (TraceRVIsoClasses M) k _ =
        DirectSum.of (TraceRVIsoClasses M) k _ + DirectSum.of (TraceRVIsoClasses M) k 0
      rw [map_zero, add_zero, ← map_add]
      apply congrArg (DirectSum.of (TraceRVIsoClasses M) k)
      change Quotient.mk (traceRVIsoSetoid M k)
          ((M.rvTraceObj (V.restrict X hX)).coprod
            (M.rvTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))) =
        Quotient.mk (traceRVIsoSetoid M k) (M.rvTraceObj V)
      rw [← rvTraceObj_coprod]
      have hsc : gammaGroundRVClass ((V.restrict X hX).coprod
          (V.restrict (V.domain.sdiff X) (fun _ h => h.1))) = gammaGroundRVClass V := by
        rw [gammaGroundRVClass_coprod, gammaGroundRVClass_scissor]
      obtain ⟨iso⟩ := gammaGroundRVClass_eq_iff_iso.mp hsc
      exact Quotient.sound ⟨M.rvTraceFunctor.mapIso iso⟩
    · rw [hA, hB, hD, hE]
      change DirectSum.of (TraceRVIsoClasses M) k 0 + DirectSum.of (TraceRVIsoClasses M) 0 0 =
        DirectSum.of (TraceRVIsoClasses M) 0 0 + DirectSum.of (TraceRVIsoClasses M) 0 0
      simp only [map_zero, add_zero]

/-- Canonical graded semiring homomorphism `K₊RV_M[*] →+* ⊕_k TraceRVIsoClasses M k`. -/
def traceRVSemiringToIsoDirectSum (M : HenselianSubstructure P) :
    TraceRVPositiveSemiring M →+* DirectSum ℕ (TraceRVIsoClasses M) :=
  PositiveGrothendieck.lift (traceRVSemiringPresentation M)
    (traceRVSemiringToIsoDirectSumInvariant M)

@[simp] theorem traceRVSemiringToIsoDirectSum_class (M : HenselianSubstructure P) {k : ℕ}
    (T : TraceRVObj M k) :
    traceRVSemiringToIsoDirectSum M (traceRVSemiringClass T) =
      DirectSum.of (TraceRVIsoClasses M) k (Quotient.mk (traceRVIsoSetoid M k) T) :=
  PositiveGrothendieck.lift_of (traceRVSemiringPresentation M)
    (traceRVSemiringToIsoDirectSumInvariant M) ⟨k, T⟩

end Trace

/-- Two same-degree classes `[T₁], [T₂]` in `K₊RV_M[*]` are equal if and only if `T₁ ≅ T₂` in `RV_M[k]`. -/
theorem traceRVSemiringClass_eq_iff_iso (M : HenselianSubstructure P) {k : ℕ}
    {T₁ T₂ : TraceRVObj M k} :
    traceRVSemiringClass T₁ = traceRVSemiringClass T₂ ↔ Nonempty (T₁ ≅ T₂) := by
  constructor
  · intro h
    have hq := congrArg (fun z => (Trace.traceRVSemiringToIsoDirectSum M z) k) h
    rw [Trace.traceRVSemiringToIsoDirectSum_class, Trace.traceRVSemiringToIsoDirectSum_class,
      DirectSum.of_eq_same, DirectSum.of_eq_same] at hq
    exact Quotient.exact hq
  · rintro ⟨e⟩
    exact traceRVSemiringClass_iso e

/-- Two same-degree classes `([U], [V])` belong to `R_M` iff `U(M) ≅ V(M)` in `RV_M[k]`. -/
theorem rvTraceCongruence_class_iff_iso (M : HenselianSubstructure P) {k : ℕ}
    (U₁ U₂ : GammaGroundRVObject P.hc P.B_Γ k) :
    rvTraceCongruence M (gammaGroundRVSemiringClass U₁) (gammaGroundRVSemiringClass U₂) ↔
      Nonempty (M.rvTraceObj U₁ ≅ M.rvTraceObj U₂) := by
  rw [rvTraceCongruence_iff, rvTraceHom_class, rvTraceHom_class, traceRVSemiringClass_eq_iff_iso]

/-! #### `K₊Γ_M[*]`, `K Γ_M[*]`, and the congruence `G_M` -/

/-- Graded objects of `Γ_M[*] = ⨆_k Γ_M[k]`. -/
abbrev GradedTraceGammaObj (M : HenselianSubstructure P) := Σ k : ℕ, TraceGammaObj M k

/-- Empty object in `Γ_M[k]`. -/
def TraceGammaObj.empty (M : HenselianSubstructure P) (k : ℕ) : TraceGammaObj M k :=
  M.gammaTraceObj (GammaGroundGammaObject.empty P.hc P.B_Γ k)

/-- Unit object in `Γ_M[0]`. -/
def TraceGammaObj.unit (M : HenselianSubstructure P) : TraceGammaObj M 0 :=
  M.gammaTraceObj (GammaGroundGammaObject.unit P.hc P.B_Γ)

/-- Cartesian product of objects in `Γ_M[k]` and `Γ_M[l]` landing in `Γ_M[k + l]`. -/
def TraceGammaObj.product {M : HenselianSubstructure P} {k l : ℕ}
    (T₁ : TraceGammaObj M k) (T₂ : TraceGammaObj M l) : TraceGammaObj M (k + l) where
  tags := T₁.tags * T₂.tags
  piece i := {g | g ∘ Fin.castAdd l ∈ T₁.piece (finProdFinEquiv.symm i).1 ∧
    g ∘ Fin.natAdd k ∈ T₂.piece (finProdFinEquiv.symm i).2}
  isTrace := by
    obtain ⟨A₁, hA₁⟩ := T₁.exists_lift
    obtain ⟨A₂, hA₂⟩ := T₂.exists_lift
    subst hA₁; subst hA₂
    refine ⟨(A₁.product A₂).piece, fun i => ?_⟩
    ext g
    change (g ∘ Fin.castAdd l ∈ M.gammaTrace (A₁.piece (finProdFinEquiv.symm i).1).carrier ∧
        g ∘ Fin.natAdd k ∈ M.gammaTrace (A₂.piece (finProdFinEquiv.symm i).2).carrier) ↔
      g ∈ ((gammaGroundGammaAppendMap (A₁.piece (finProdFinEquiv.symm i).1)
        (A₂.piece (finProdFinEquiv.symm i).2)).image).carrier ∧ g ∈ M.gammaPoints (k + l)
    rw [Trace.mem_gammaPoints_product_iff]
    constructor
    · rintro ⟨⟨hg1, hm1⟩, ⟨hg2, hm2⟩⟩
      refine ⟨⟨⟨(g ∘ Fin.castAdd l, g ∘ Fin.natAdd k), hg1, hg2⟩, Fin.append_castAdd_natAdd⟩, hm1, hm2⟩
    · rintro ⟨⟨a, ha⟩, hm1, hm2⟩
      change Fin.append a.val.1 a.val.2 = g at ha
      subst ha
      have h1 : Fin.append a.val.1 a.val.2 ∘ Fin.castAdd l = a.val.1 := funext fun j => Fin.append_left _ _ j
      have h2 : Fin.append a.val.1 a.val.2 ∘ Fin.natAdd k = a.val.2 := funext fun j => Fin.append_right _ _ j
      exact ⟨⟨h1.symm ▸ a.property.1, hm1⟩, ⟨h2.symm ▸ a.property.2, hm2⟩⟩

theorem gammaTraceObj_product (M : HenselianSubstructure P) {k l : ℕ}
    (A₁ : GammaGroundGammaObject P.hc P.B_Γ k) (A₂ : GammaGroundGammaObject P.hc P.B_Γ l) :
    M.gammaTraceObj (A₁.product A₂) = (M.gammaTraceObj A₁).product (M.gammaTraceObj A₂) := by
  change TraceGammaObj.mk (A₁.tags * A₂.tags) _ _ = TraceGammaObj.mk (A₁.tags * A₂.tags) _ _
  congr 1
  funext i
  ext g
  change (g ∈ ((gammaGroundGammaAppendMap (A₁.piece (finProdFinEquiv.symm i).1)
        (A₂.piece (finProdFinEquiv.symm i).2)).image).carrier ∧ g ∈ M.gammaPoints (k + l)) ↔
    (g ∘ Fin.castAdd l ∈ M.gammaTrace (A₁.piece (finProdFinEquiv.symm i).1).carrier ∧
      g ∘ Fin.natAdd k ∈ M.gammaTrace (A₂.piece (finProdFinEquiv.symm i).2).carrier)
  rw [Trace.mem_gammaPoints_product_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, hm1, hm2⟩
    change Fin.append a.val.1 a.val.2 = g at ha
    subst ha
    have h1 : Fin.append a.val.1 a.val.2 ∘ Fin.castAdd l = a.val.1 := funext fun j => Fin.append_left _ _ j
    have h2 : Fin.append a.val.1 a.val.2 ∘ Fin.natAdd k = a.val.2 := funext fun j => Fin.append_right _ _ j
    exact ⟨⟨h1.symm ▸ a.property.1, hm1⟩, ⟨h2.symm ▸ a.property.2, hm2⟩⟩
  · rintro ⟨⟨hg1, hm1⟩, ⟨hg2, hm2⟩⟩
    exact ⟨⟨⟨(g ∘ Fin.castAdd l, g ∘ Fin.natAdd k), hg1, hg2⟩, Fin.append_castAdd_natAdd⟩, hm1, hm2⟩

/-- Fixed-degree scissor relation in `Γ_M[k]`. -/
def traceGammaScissor {M : HenselianSubstructure P} {k : ℕ} (A B D E : TraceGammaObj M k) : Prop :=
  ∃ (V : GammaGroundGammaObject P.hc P.B_Γ k)
    (X : Fin V.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k))),
    (∀ i, (X i).carrier ⊆ (V.piece i).carrier) ∧
    A = M.gammaTraceObj (V.restrict X) ∧
    B = M.gammaTraceObj (V.restrict (V.difference X)) ∧
    D = M.gammaTraceObj V ∧ E = TraceGammaObj.empty M k

/-- Graded scissor relation on `GradedTraceGammaObj M`. -/
def gradedTraceGammaScissor {M : HenselianSubstructure P} (A B D E : GradedTraceGammaObj M) : Prop :=
  (∃ k, ∃ a b d e : TraceGammaObj M k,
    traceGammaScissor a b d e ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩ ∧ D = ⟨k, d⟩ ∧ E = ⟨k, e⟩) ∨
  (∃ k, A = ⟨k, TraceGammaObj.empty M k⟩ ∧ B = ⟨0, TraceGammaObj.empty M 0⟩ ∧
    D = ⟨0, TraceGammaObj.empty M 0⟩ ∧ E = ⟨0, TraceGammaObj.empty M 0⟩)

/-- Positive Grothendieck semiring presentation of `Γ_M[*]`. -/
def traceGammaSemiringPresentation (M : HenselianSubstructure P) :
    PositiveGrothendieck.Presentation (GradedTraceGammaObj M) where
  iso A B := ∃ k, ∃ a b : TraceGammaObj M k, Nonempty (a ≅ b) ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩
  empty := ⟨0, TraceGammaObj.empty M 0⟩
  unit := ⟨0, TraceGammaObj.unit M⟩
  product A B := ⟨A.1 + B.1, A.2.product B.2⟩
  scissor := gradedTraceGammaScissor

/-- **The `M`-constructible Grothendieck semiring `K₊Γ_M[*]`**.

Defined as `PositiveGrothendieck.KPlus (traceGammaSemiringPresentation M)`. -/
abbrev TraceGammaPositiveSemiring (M : HenselianSubstructure P) :=
  PositiveGrothendieck.KPlus (traceGammaSemiringPresentation M)

/-- The `M`-constructible Grothendieck ring `K Γ_M[*]`. -/
abbrev TraceGammaGrothendieckRing (M : HenselianSubstructure P) :=
  Algebra.GrothendieckAddGroup (TraceGammaPositiveSemiring M)

/-- Class `[T]` of `T ∈ Γ_M[k]` in `K₊Γ_M[*]`. -/
def traceGammaSemiringClass {M : HenselianSubstructure P} {k : ℕ} (T : TraceGammaObj M k) :
    TraceGammaPositiveSemiring M :=
  PositiveGrothendieck.of (traceGammaSemiringPresentation M) ⟨k, T⟩

theorem traceGammaSemiringClass_iso {M : HenselianSubstructure P} {k : ℕ}
    {T₁ T₂ : TraceGammaObj M k} (e : T₁ ≅ T₂) :
    traceGammaSemiringClass T₁ = traceGammaSemiringClass T₂ :=
  PositiveGrothendieck.of_iso (traceGammaSemiringPresentation M) ⟨k, T₁, T₂, ⟨e⟩, rfl, rfl⟩

@[simp] theorem traceGammaSemiringClass_empty (M : HenselianSubstructure P) (k : ℕ) :
    traceGammaSemiringClass (TraceGammaObj.empty M k) = 0 := by
  have h := PositiveGrothendieck.of_scissor (traceGammaSemiringPresentation M)
    (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩)
  have he : PositiveGrothendieck.of (traceGammaSemiringPresentation M) ⟨0, TraceGammaObj.empty M 0⟩ = 0 :=
    PositiveGrothendieck.of_empty _
  rw [he, add_zero, add_zero] at h
  exact h

@[simp] theorem traceGammaSemiringClass_unit (M : HenselianSubstructure P) :
    traceGammaSemiringClass (TraceGammaObj.unit M) = 1 :=
  PositiveGrothendieck.of_unit (traceGammaSemiringPresentation M)

theorem traceGammaSemiringClass_product {M : HenselianSubstructure P} {k l : ℕ}
    (T₁ : TraceGammaObj M k) (T₂ : TraceGammaObj M l) :
    traceGammaSemiringClass (T₁.product T₂) =
      traceGammaSemiringClass T₁ * traceGammaSemiringClass T₂ :=
  PositiveGrothendieck.of_product (traceGammaSemiringPresentation M) ⟨k, T₁⟩ ⟨l, T₂⟩

theorem traceGammaSemiringClass_scissor {M : HenselianSubstructure P} {k : ℕ}
    {A B D E : TraceGammaObj M k} (h : traceGammaScissor A B D E) :
    traceGammaSemiringClass A + traceGammaSemiringClass B =
      traceGammaSemiringClass D + traceGammaSemiringClass E :=
  PositiveGrothendieck.of_scissor (traceGammaSemiringPresentation M)
    (Or.inl ⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩)

/-- Invariant lifting `Γ[*]` objects to `K₊Γ_M[*]`. -/
def Trace.gammaTraceHomInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (gammaGroundGammaSemiringPresentation P.hc P.B_Γ)
      (R := TraceGammaPositiveSemiring M) where
  toFun := fun A => traceGammaSemiringClass (M.gammaTraceObj A.2)
  iso := by
    rintro _ _ ⟨k, a, b, ⟨e⟩, rfl, rfl⟩
    exact traceGammaSemiringClass_iso (M.gammaTraceFunctor.mapIso e)
  empty := traceGammaSemiringClass_empty M 0
  unit := traceGammaSemiringClass_unit M
  product := fun A B => by
    change traceGammaSemiringClass (M.gammaTraceObj (A.2.product B.2)) = _
    rw [gammaTraceObj_product, traceGammaSemiringClass_product]
  scissor := fun {A B D E} h => by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE, ha, hb, hd, he]
      exact traceGammaSemiringClass_scissor ⟨V, X, hX, rfl, rfl, rfl, rfl⟩
    · rw [hA, hB, hD, hE]
      change traceGammaSemiringClass (TraceGammaObj.empty M k) +
          traceGammaSemiringClass (TraceGammaObj.empty M 0) =
        traceGammaSemiringClass (TraceGammaObj.empty M 0) +
          traceGammaSemiringClass (TraceGammaObj.empty M 0)
      simp only [traceGammaSemiringClass_empty, add_zero]

/-- **Trace semiring homomorphism `K₊Γ[*] →+* K₊Γ_M[*]`** sending `[A] ↦ [A(M)]`, well-defined
because every `Γ[k]`-morphism restricts to a bijection of `M`-traces (`gammaHom_mem_trace`). -/
def gammaTraceHom (M : HenselianSubstructure P) :
    GammaGroundGammaPositiveSemiring P.hc P.B_Γ →+* TraceGammaPositiveSemiring M :=
  PositiveGrothendieck.lift (gammaGroundGammaSemiringPresentation P.hc P.B_Γ)
    (Trace.gammaTraceHomInvariant M)

@[simp] theorem gammaTraceHom_class (M : HenselianSubstructure P) {k : ℕ}
    (A : GammaGroundGammaObject P.hc P.B_Γ k) :
    gammaTraceHom M (gammaGroundGammaSemiringClass A) = traceGammaSemiringClass (M.gammaTraceObj A) :=
  PositiveGrothendieck.lift_of (gammaGroundGammaSemiringPresentation P.hc P.B_Γ)
    (Trace.gammaTraceHomInvariant M) ⟨k, A⟩

theorem gammaTraceHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (gammaTraceHom M) := by
  apply positivePresentation_surjective_of_generators (traceGammaSemiringPresentation M)
  rintro ⟨k, T⟩
  obtain ⟨A, rfl⟩ := T.exists_lift
  exact ⟨gammaGroundGammaSemiringClass A, gammaTraceHom_class M A⟩

/-- **The semiring congruence `G_M ⊆ (K₊Γ[*])^2`**.

Defined as the kernel congruence `RingCon.ker (gammaTraceHom M)` on
`GammaGroundGammaPositiveSemiring P.hc P.B_Γ`. -/
def gammaTraceCongruence (M : HenselianSubstructure P) :
    RingCon (GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :=
  RingCon.ker (gammaTraceHom M)

theorem gammaTraceCongruence_iff (M : HenselianSubstructure P)
    (x y : GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :
    gammaTraceCongruence M x y ↔ gammaTraceHom M x = gammaTraceHom M y := Iff.rfl

/-- **Quotient isomorphism `K₊Γ_M[*] ≃+* K₊Γ[*] / G_M`**.

Semiring isomorphism between `TraceGammaPositiveSemiring M` and `(gammaTraceCongruence M).Quotient`,
induced by the surjection `gammaTraceHom M`. -/
def gammaTraceQuotientEquiv (M : HenselianSubstructure P) :
    TraceGammaPositiveSemiring M ≃+* (gammaTraceCongruence M).Quotient :=
  (RingCon.quotientKerEquivOfSurjective (gammaTraceHom M) (gammaTraceHom_surjective M)).symm

/-- Groupified trace ring homomorphism `K Γ[*] →+* K Γ_M[*]`. -/
def gammaTraceRingHom (M : HenselianSubstructure P) :
    GammaGroundGammaGrothendieckRing P.hc P.B_Γ →+* TraceGammaGrothendieckRing M :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (Algebra.GrothendieckAddGroup.ofRingHom.comp (gammaTraceHom M))

/-- Ring-level quotient isomorphism `K Γ_M[*] ≃+* K Γ[*] ⧸ G_M`. -/
def gammaTraceRingQuotientEquiv (M : HenselianSubstructure P) :
    TraceGammaGrothendieckRing M ≃+*
      GammaGroundGammaGrothendieckRing P.hc P.B_Γ ⧸
        relationIdeal (fun x y => gammaTraceCongruence M x y) :=
  let hgen : ringConGen (fun x y => gammaTraceCongruence M x y) = gammaTraceCongruence M :=
    le_antisymm (RingCon.ringConGen_le.mpr fun _ _ h => h) (fun _ _ h => RingCon.le_ringConGen _ _ h)
  let e1 : TraceGammaGrothendieckRing M ≃+* RingCompletion (gammaTraceCongruence M).Quotient :=
    ringCompletionCongr (gammaTraceQuotientEquiv M)
  let e2 : RingCompletion (gammaTraceCongruence M).Quotient ≃+*
      RingCompletion (ringConGen (fun x y => gammaTraceCongruence M x y)).Quotient := by
    rw [hgen]
  (e1.trans e2).trans (completedCongruenceEquiv (fun x y => gammaTraceCongruence M x y))

/-! #### `K₊RES_M[*]`, restriction of `R_M` to `(K₊RES[*])^2`, and the ideal of `!K RES` -/

/-- Graded objects of `RES_M[*] = ⨆_k RES_M[k]`. -/
abbrev GradedTraceRESObj (M : HenselianSubstructure P) := Σ k : ℕ, TraceRESObj M k

/-- Empty object in `RES_M[k]`. -/
def TraceRESObj.empty (M : HenselianSubstructure P) (k : ℕ) : TraceRESObj M k :=
  M.resTraceObj (GammaGroundRESObject.empty P.hc P.B_Γ k)

/-- Unit object in `RES_M[0]`. -/
def TraceRESObj.unit (M : HenselianSubstructure P) : TraceRESObj M 0 :=
  M.resTraceObj (GammaGroundRESObject.unit P.hc P.B_Γ)

/-- Cartesian product of objects in `RES_M[k]` and `RES_M[l]` landing in `RES_M[k + l]`. -/
def TraceRESObj.product {M : HenselianSubstructure P} {k l : ℕ}
    (T₁ : TraceRESObj M k) (T₂ : TraceRESObj M l) : TraceRESObj M (k + l) :=
  ⟨T₁.obj.product T₂.obj, by
    obtain ⟨U₁, hU₁⟩ := T₁.property
    obtain ⟨U₂, hU₂⟩ := T₂.property
    exact ⟨U₁.product U₂, by rw [← hU₁, ← hU₂, ← rvTraceObj_product]; rfl⟩⟩

/-- Disjoint union (coproduct) of objects in `RES_M[k]`. -/
def TraceRESObj.coprod {M : HenselianSubstructure P} {k : ℕ}
    (T₁ T₂ : TraceRESObj M k) : TraceRESObj M k :=
  ⟨T₁.obj.coprod T₂.obj, by
    obtain ⟨U₁, hU₁⟩ := T₁.property
    obtain ⟨U₂, hU₂⟩ := T₂.property
    exact ⟨U₁.coprod U₂, by rw [← hU₁, ← hU₂, ← rvTraceObj_coprod]; rfl⟩⟩

/-- Fixed-degree scissor relation in `RES_M[k]`. -/
def traceRESScissor {M : HenselianSubstructure P} {k : ℕ} (A B D E : TraceRESObj M k) : Prop :=
  ∃ (V : GammaGroundRESObject P.hc P.B_Γ k)
    (X : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := U) V.obj.arity))
    (hX : X.carrier ⊆ V.obj.domain.carrier),
    A = M.resTraceObj (V.restrict X hX) ∧
    B = M.resTraceObj (V.restrict (V.obj.domain.sdiff X) (fun _ h => h.1)) ∧
    D = M.resTraceObj V ∧ E = TraceRESObj.empty M k

/-- Graded scissor relation on `GradedTraceRESObj M`. -/
def gradedTraceRESScissor {M : HenselianSubstructure P} (A B D E : GradedTraceRESObj M) : Prop :=
  (∃ k, ∃ a b d e : TraceRESObj M k,
    traceRESScissor a b d e ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩ ∧ D = ⟨k, d⟩ ∧ E = ⟨k, e⟩) ∨
  (∃ k, A = ⟨k, TraceRESObj.empty M k⟩ ∧ B = ⟨0, TraceRESObj.empty M 0⟩ ∧
    D = ⟨0, TraceRESObj.empty M 0⟩ ∧ E = ⟨0, TraceRESObj.empty M 0⟩)

/-- Positive Grothendieck semiring presentation of `RES_M[*]`. -/
def traceRESSemiringPresentation (M : HenselianSubstructure P) :
    PositiveGrothendieck.Presentation (GradedTraceRESObj M) where
  iso A B := ∃ k, ∃ a b : TraceRESObj M k, Nonempty (a ≅ b) ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩
  empty := ⟨0, TraceRESObj.empty M 0⟩
  unit := ⟨0, TraceRESObj.unit M⟩
  product A B := ⟨A.1 + B.1, A.2.product B.2⟩
  scissor := gradedTraceRESScissor

/-- **The `M`-constructible Grothendieck semiring `K₊RES_M[*]`**.

Defined as `PositiveGrothendieck.KPlus (traceRESSemiringPresentation M)`. -/
abbrev TraceRESPositiveSemiring (M : HenselianSubstructure P) :=
  PositiveGrothendieck.KPlus (traceRESSemiringPresentation M)

/-- The `M`-constructible Grothendieck ring `K RES_M[*]`. -/
abbrev TraceRESGrothendieckRing (M : HenselianSubstructure P) :=
  Algebra.GrothendieckAddGroup (TraceRESPositiveSemiring M)

/-- Class `[T]` of `T ∈ RES_M[k]` in `K₊RES_M[*]`. -/
def traceRESSemiringClass {M : HenselianSubstructure P} {k : ℕ} (T : TraceRESObj M k) :
    TraceRESPositiveSemiring M :=
  PositiveGrothendieck.of (traceRESSemiringPresentation M) ⟨k, T⟩

theorem traceRESSemiringClass_iso {M : HenselianSubstructure P} {k : ℕ}
    {T₁ T₂ : TraceRESObj M k} (e : T₁ ≅ T₂) :
    traceRESSemiringClass T₁ = traceRESSemiringClass T₂ :=
  PositiveGrothendieck.of_iso (traceRESSemiringPresentation M) ⟨k, T₁, T₂, ⟨e⟩, rfl, rfl⟩

@[simp] theorem traceRESSemiringClass_empty (M : HenselianSubstructure P) (k : ℕ) :
    traceRESSemiringClass (TraceRESObj.empty M k) = 0 := by
  have h := PositiveGrothendieck.of_scissor (traceRESSemiringPresentation M)
    (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩)
  have he : PositiveGrothendieck.of (traceRESSemiringPresentation M) ⟨0, TraceRESObj.empty M 0⟩ = 0 :=
    PositiveGrothendieck.of_empty _
  rw [he, add_zero, add_zero] at h
  exact h

@[simp] theorem traceRESSemiringClass_unit (M : HenselianSubstructure P) :
    traceRESSemiringClass (TraceRESObj.unit M) = 1 :=
  PositiveGrothendieck.of_unit (traceRESSemiringPresentation M)

theorem traceRESSemiringClass_product {M : HenselianSubstructure P} {k l : ℕ}
    (T₁ : TraceRESObj M k) (T₂ : TraceRESObj M l) :
    traceRESSemiringClass (T₁.product T₂) =
      traceRESSemiringClass T₁ * traceRESSemiringClass T₂ :=
  PositiveGrothendieck.of_product (traceRESSemiringPresentation M) ⟨k, T₁⟩ ⟨l, T₂⟩

theorem traceRESSemiringClass_scissor {M : HenselianSubstructure P} {k : ℕ}
    {A B D E : TraceRESObj M k} (h : traceRESScissor A B D E) :
    traceRESSemiringClass A + traceRESSemiringClass B =
      traceRESSemiringClass D + traceRESSemiringClass E :=
  PositiveGrothendieck.of_scissor (traceRESSemiringPresentation M)
    (Or.inl ⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩)

theorem traceRESSemiringClass_coprod {M : HenselianSubstructure P} {k : ℕ}
    (T₁ T₂ : TraceRESObj M k) :
    traceRESSemiringClass (T₁.coprod T₂) =
      traceRESSemiringClass T₁ + traceRESSemiringClass T₂ := by
  obtain ⟨U₁, hU₁⟩ := T₁.property
  obtain ⟨U₂, hU₂⟩ := T₂.property
  have h1 : T₁ = M.resTraceObj U₁ := ObjectProperty.FullSubcategory.ext hU₁.symm
  have h2 : T₂ = M.resTraceObj U₂ := ObjectProperty.FullSubcategory.ext hU₂.symm
  subst h1; subst h2
  have hcop : (M.resTraceObj U₁).coprod (M.resTraceObj U₂) = M.resTraceObj (U₁.coprod U₂) :=
    ObjectProperty.FullSubcategory.ext (rvTraceObj_coprod M U₁.obj U₂.obj).symm
  rw [hcop]
  let W := U₁.coprod U₂
  let X := (gammaGroundRVLeftTag U₁.obj.domain U₂.obj.arity).image
  have hX : X.carrier ⊆ W.obj.domain.carrier := fun _ h => Or.inl h
  have hsc := traceRESSemiringClass_scissor (M := M) ⟨W, X, hX, rfl, rfl, rfl, rfl⟩
  rw [traceRESSemiringClass_empty, add_zero] at hsc
  have hL : U₁ ≅ W.restrict X hX :=
    (gammaGroundResProperty (hc := P.hc) (ground := P.B_Γ) (k := k)).isoMk
      (gammaGroundRVCoprodLeftRestrictionIso U₁.obj U₂.obj)
  have hdiff : (W.obj.domain.sdiff X).carrier = (gammaGroundRVRightTag U₂.obj.domain U₁.obj.arity).image.carrier := by
    ext t
    constructor
    · rintro ⟨ht, hn⟩; exact ht.resolve_left hn
    · intro ht
      exact ⟨Or.inr ht, fun hx => Set.disjoint_left.mp (gammaGroundRVTaggedImages_disjoint U₁.obj.domain U₂.obj.domain) hx ht⟩
  have hR : U₂ ≅ W.restrict (W.obj.domain.sdiff X) (fun _ h => h.1) :=
    (gammaGroundResProperty (hc := P.hc) (ground := P.B_Γ) (k := k)).isoMk
      (asIso (show U₂.obj ⟶ W.obj.restrict (W.obj.domain.sdiff X) (fun _ h => h.1) from
        Trace.gammaGroundBijection_castCarrier rfl hdiff.symm
          (gammaGroundRVCoprodRightRestrictionIso U₁.obj U₂.obj).hom))
  have hL' : traceRESSemiringClass (M.resTraceObj U₁) =
      traceRESSemiringClass (M.resTraceObj (W.restrict X hX)) :=
    traceRESSemiringClass_iso (M.resTraceFunctor.mapIso hL)
  have hR' : traceRESSemiringClass (M.resTraceObj U₂) =
      traceRESSemiringClass (M.resTraceObj (W.restrict (W.obj.domain.sdiff X) (fun _ h => h.1))) :=
    traceRESSemiringClass_iso (M.resTraceFunctor.mapIso hR)
  rw [← hL', ← hR'] at hsc
  exact hsc.symm

/-- Canonical inclusion semiring homomorphism `K₊RES[*] →+* K₊RV[*]` (`GammaGroundRESDirectSum`
into `GammaGroundRVPositiveSemiring`). -/
def resToRVSemiring (P : PaperGround U) :
    GammaGroundRESDirectSum P.hc P.B_Γ →+* GammaGroundRVPositiveSemiring P.hc P.B_Γ :=
  (gammaGroundRVSemiringEquivDirectSum (hc := P.hc) (ground := P.B_Γ)).symm.toRingHom.comp
    (gammaGroundRESGradedInclusion (hc := P.hc) (ground := P.B_Γ))

@[simp] theorem resToRVSemiring_class (P : PaperGround U) {k : ℕ}
    (V : GammaGroundRESObject P.hc P.B_Γ k) :
    resToRVSemiring P (gammaGroundRESDirectSumClass V) = gammaGroundRVSemiringClass V.obj := by
  change gammaGroundRVDirectSumToPresentation
    (gammaGroundRESGradedInclusion (gammaGroundRESDirectSumClass V)) = _
  have h1 : gammaGroundRESGradedInclusion (gammaGroundRESDirectSumClass V) = gammaGroundRVDirectSumClass V.obj := by
    change gammaGroundRESDirectSumToRV (DirectSum.of (GammaGroundRESKPlus P.hc P.B_Γ) k (gammaGroundRESClass V)) = _
    rw [gammaGroundRESDirectSumToRV, DirectSum.map_of, gammaGroundRESToRVKPlus_class]
    rfl
  rw [h1, gammaGroundRVDirectSumToPresentation_class]

theorem resToRVSemiring_injective (P : PaperGround U) :
    Function.Injective (resToRVSemiring P) :=
  (gammaGroundRVSemiringEquivDirectSum (hc := P.hc) (ground := P.B_Γ)).symm.injective.comp
    gammaGroundRESGradedInclusion_injective

/-- Invariant lifting `RES_M[*]` objects to `K₊RV_M[*]`. -/
def Trace.resTraceToRVInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (traceRESSemiringPresentation M)
      (R := TraceRVPositiveSemiring M) where
  toFun := fun A => traceRVSemiringClass A.2.obj
  iso := by
    rintro _ _ ⟨k, a, b, ⟨e⟩, rfl, rfl⟩
    exact traceRVSemiringClass_iso ((traceResProperty M k).ι.mapIso e)
  empty := traceRVSemiringClass_empty M 0
  unit := traceRVSemiringClass_unit M
  product := fun A B => traceRVSemiringClass_product A.2.obj B.2.obj
  scissor := fun {A B D E} h => by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE, ha, hb, hd, he]
      exact traceRVSemiringClass_scissor ⟨V.obj, X, hX, rfl, rfl, rfl, rfl⟩
    · rw [hA, hB, hD, hE]
      change traceRVSemiringClass (TraceRVObj.empty M k) +
          traceRVSemiringClass (TraceRVObj.empty M 0) =
        traceRVSemiringClass (TraceRVObj.empty M 0) +
          traceRVSemiringClass (TraceRVObj.empty M 0)
      simp only [traceRVSemiringClass_empty, add_zero]

/-- Canonical inclusion semiring homomorphism `K₊RES_M[*] →+* K₊RV_M[*]`. -/
def resTraceToRV (M : HenselianSubstructure P) :
    TraceRESPositiveSemiring M →+* TraceRVPositiveSemiring M :=
  PositiveGrothendieck.lift (traceRESSemiringPresentation M)
    (Trace.resTraceToRVInvariant M)

@[simp] theorem resTraceToRV_class (M : HenselianSubstructure P) {k : ℕ} (T : TraceRESObj M k) :
    resTraceToRV M (traceRESSemiringClass T) = traceRVSemiringClass T.obj :=
  PositiveGrothendieck.lift_of (traceRESSemiringPresentation M)
    (Trace.resTraceToRVInvariant M) ⟨k, T⟩

/-- Degree-`k` additive invariant lifting `RES[k]` objects to `K₊RES_M[*]`. -/
def Trace.resTraceDegInvariant (M : HenselianSubstructure P) (k : ℕ) :
    PositiveAdditiveGrothendieck.Invariant (gammaGroundRESPresentation P.hc P.B_Γ k)
      (A := TraceRESPositiveSemiring M) where
  toFun := fun V => traceRESSemiringClass (M.resTraceObj V)
  iso := fun ⟨e⟩ => traceRESSemiringClass_iso (M.resTraceFunctor.mapIso e)
  empty := traceRESSemiringClass_empty M k
  scissor := fun {A B D E} ⟨V, X, hX, hA, hB, hD, hE⟩ => by
    cases D with | mk Dobj Dprop =>
    dsimp only at hD
    subst hD
    let D' : GammaGroundRESObject P.hc P.B_Γ k := ⟨Dobj, Dprop⟩
    have h1 : A = D'.restrict X hX := ObjectProperty.FullSubcategory.ext hA
    have h2 : B = D'.restrict (Dobj.domain.sdiff X) (fun _ h => h.1) :=
      ObjectProperty.FullSubcategory.ext hB
    have h4 : E = GammaGroundRESObject.empty P.hc P.B_Γ k := ObjectProperty.FullSubcategory.ext hE
    rw [h1, h2, h4]
    exact traceRESSemiringClass_scissor (M := M) ⟨D', X, hX, rfl, rfl, rfl, rfl⟩

/-- Degree-`k` additive trace map `K₊RES[k] →+ K₊RES_M[*]`. -/
def Trace.resTraceDegHom (M : HenselianSubstructure P) (k : ℕ) :
    GammaGroundRESKPlus P.hc P.B_Γ k →+ TraceRESPositiveSemiring M :=
  PositiveAdditiveGrothendieck.lift (gammaGroundRESPresentation P.hc P.B_Γ k)
    (Trace.resTraceDegInvariant M k)

/-- Additive underlying map of `resTraceHom M`. -/
def Trace.resTraceAddHom (M : HenselianSubstructure P) :
    GammaGroundRESDirectSum P.hc P.B_Γ →+ TraceRESPositiveSemiring M :=
  DirectSum.toAddMonoid (Trace.resTraceDegHom M)

theorem Trace.resTraceAddHom_one (M : HenselianSubstructure P) :
    Trace.resTraceAddHom M 1 = 1 := by
  change DirectSum.toAddMonoid (Trace.resTraceDegHom M)
    (DirectSum.of (GammaGroundRESKPlus P.hc P.B_Γ) 0
      (gammaGroundRESClass (GammaGroundRESObject.unit P.hc P.B_Γ))) = 1
  rw [DirectSum.toAddMonoid_of]
  exact (PositiveAdditiveGrothendieck.lift_of (gammaGroundRESPresentation P.hc P.B_Γ 0)
    (Trace.resTraceDegInvariant M 0) _).trans (traceRESSemiringClass_unit M)

theorem Trace.resTraceAddHom_mul (M : HenselianSubstructure P)
    (a b : GammaGroundRESDirectSum P.hc P.B_Γ) :
    Trace.resTraceAddHom M (a * b) = Trace.resTraceAddHom M a * Trace.resTraceAddHom M b := by
  induction a using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | of i a =>
    induction b using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | of j b =>
      obtain ⟨V₁, rfl⟩ := gammaGroundRESClass_surjective a
      obtain ⟨V₂, rfl⟩ := gammaGroundRESClass_surjective b
      rw [DirectSum.of_mul_of]
      change DirectSum.toAddMonoid (Trace.resTraceDegHom M)
        (DirectSum.of (GammaGroundRESKPlus P.hc P.B_Γ) (i + j)
          (gammaGroundRESClassMul (gammaGroundRESClass V₁) (gammaGroundRESClass V₂))) =
        DirectSum.toAddMonoid (Trace.resTraceDegHom M)
          (DirectSum.of (GammaGroundRESKPlus P.hc P.B_Γ) i (gammaGroundRESClass V₁)) *
        DirectSum.toAddMonoid (Trace.resTraceDegHom M)
          (DirectSum.of (GammaGroundRESKPlus P.hc P.B_Γ) j (gammaGroundRESClass V₂))
      rw [gammaGroundRESClassMul_class, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of,
        DirectSum.toAddMonoid_of]
      have h1 : Trace.resTraceDegHom M (i + j) (gammaGroundRESClass (V₁.product V₂)) =
          traceRESSemiringClass (M.resTraceObj (V₁.product V₂)) :=
        PositiveAdditiveGrothendieck.lift_of (gammaGroundRESPresentation P.hc P.B_Γ (i + j))
          (Trace.resTraceDegInvariant M (i + j)) (V₁.product V₂)
      have h2 : Trace.resTraceDegHom M i (gammaGroundRESClass V₁) =
          traceRESSemiringClass (M.resTraceObj V₁) :=
        PositiveAdditiveGrothendieck.lift_of (gammaGroundRESPresentation P.hc P.B_Γ i)
          (Trace.resTraceDegInvariant M i) V₁
      have h3 : Trace.resTraceDegHom M j (gammaGroundRESClass V₂) =
          traceRESSemiringClass (M.resTraceObj V₂) :=
        PositiveAdditiveGrothendieck.lift_of (gammaGroundRESPresentation P.hc P.B_Γ j)
          (Trace.resTraceDegInvariant M j) V₂
      rw [h1, h2, h3]
      have hp : M.resTraceObj (V₁.product V₂) = (M.resTraceObj V₁).product (M.resTraceObj V₂) :=
        ObjectProperty.FullSubcategory.ext (rvTraceObj_product M V₁.obj V₂.obj)
      rw [hp, traceRESSemiringClass_product]
    | add b c hb hc => rw [mul_add, map_add, map_add, mul_add, hb, hc]
  | add a c ha hc => rw [add_mul, map_add, map_add, add_mul, ha, hc]

/-- **Trace semiring homomorphism `K₊RES[*] →+* K₊RES_M[*]`** sending `[U] ↦ [U(M)]`. -/
def resTraceHom (M : HenselianSubstructure P) :
    GammaGroundRESDirectSum P.hc P.B_Γ →+* TraceRESPositiveSemiring M where
  __ := Trace.resTraceAddHom M
  map_one' := Trace.resTraceAddHom_one M
  map_mul' := Trace.resTraceAddHom_mul M

@[simp] theorem resTraceHom_class (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRESObject P.hc P.B_Γ k) :
    resTraceHom M (gammaGroundRESDirectSumClass V) = traceRESSemiringClass (M.resTraceObj V) := by
  change DirectSum.toAddMonoid (Trace.resTraceDegHom M)
    (DirectSum.of (GammaGroundRESKPlus P.hc P.B_Γ) k (gammaGroundRESClass V)) = _
  rw [DirectSum.toAddMonoid_of]
  exact PositiveAdditiveGrothendieck.lift_of (gammaGroundRESPresentation P.hc P.B_Γ k)
    (Trace.resTraceDegInvariant M k) V

theorem resTraceHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (resTraceHom M) := by
  apply positivePresentation_surjective_of_generators (traceRESSemiringPresentation M)
  rintro ⟨k, T⟩
  obtain ⟨V, hV⟩ := T.property
  have hT : M.resTraceObj V = T := ObjectProperty.FullSubcategory.ext hV
  exact ⟨gammaGroundRESDirectSumClass V, (resTraceHom_class M V).trans (congrArg traceRESSemiringClass hT)⟩

theorem resTraceToRV_comp_resTraceHom (M : HenselianSubstructure P) :
    (resTraceToRV M).comp (resTraceHom M) = (rvTraceHom M).comp (resToRVSemiring P) := by
  apply RingHom.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => simp only [RingHom.map_zero]
  | of k a =>
    obtain ⟨V, rfl⟩ := gammaGroundRESClass_surjective a
    change resTraceToRV M (resTraceHom M (gammaGroundRESDirectSumClass V)) =
      rvTraceHom M (resToRVSemiring P (gammaGroundRESDirectSumClass V))
    rw [resTraceHom_class, resTraceToRV_class, resToRVSemiring_class, rvTraceHom_class]
    rfl
  | add x y hx hy =>
    simp only [RingHom.comp_apply] at hx hy ⊢
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add, hx, hy]

theorem Trace.ringHom_map_sum {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {ι : Type*} (s : Finset ι) (g : ι → R) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, RingHom.map_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, RingHom.map_add, ih]

/-- Every element of `K₊RES_M[*]` is a finite sum of degreewise classes `[T_k]` (`T_k ∈ RES_M[k]`). -/
theorem exists_finset_sum_traceRES (M : HenselianSubstructure P) (z : TraceRESPositiveSemiring M) :
    ∃ (s : Finset ℕ) (T : ∀ k : ℕ, TraceRESObj M k),
      z = ∑ k ∈ s, traceRESSemiringClass (T k) := by
  obtain ⟨x, rfl⟩ := resTraceHom_surjective M z
  refine ⟨x.support, fun k => M.resTraceObj (gammaGroundRESRepresentative (x k)), ?_⟩
  have hx : x = ∑ k ∈ x.support, DirectSum.of (GammaGroundRESKPlus P.hc P.B_Γ) k (x k) :=
    (DirectSum.sum_support_of x).symm
  conv_lhs => rw [hx]
  rw [Trace.ringHom_map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrep : gammaGroundRESClass (gammaGroundRESRepresentative (x k)) = x k :=
    gammaGroundRESRepresentative_class (x k)
  rw [← hrep]
  exact resTraceHom_class M _

/-- The canonical map `K₊RES_M[*] →+* K₊RV_M[*]` is injective (just as `K₊RES[*] ↪ K₊RV[*]`). -/
theorem resTraceToRV_injective (M : HenselianSubstructure P) :
    Function.Injective (resTraceToRV M) := by
  intro a b hab
  obtain ⟨s₁, T₁, rfl⟩ := exists_finset_sum_traceRES M a
  obtain ⟨s₂, T₂, rfl⟩ := exists_finset_sum_traceRES M b
  let s := s₁ ∪ s₂
  let S₁ (k : ℕ) : TraceRESObj M k := if k ∈ s₁ then T₁ k else TraceRESObj.empty M k
  let S₂ (k : ℕ) : TraceRESObj M k := if k ∈ s₂ then T₂ k else TraceRESObj.empty M k
  have ha_eq : ∑ k ∈ s₁, traceRESSemiringClass (T₁ k) = ∑ k ∈ s, traceRESSemiringClass (S₁ k) := by
    have h1 : ∑ k ∈ s₁, traceRESSemiringClass (T₁ k) = ∑ k ∈ s₁, traceRESSemiringClass (S₁ k) :=
      Finset.sum_congr rfl fun k hk => by simp only [S₁, hk, ↓reduceIte]
    rw [h1]
    exact Finset.sum_subset Finset.subset_union_left fun k _ hk => by
      simp only [S₁, hk, ↓reduceIte, traceRESSemiringClass_empty]
  have hb_eq : ∑ k ∈ s₂, traceRESSemiringClass (T₂ k) = ∑ k ∈ s, traceRESSemiringClass (S₂ k) := by
    have h1 : ∑ k ∈ s₂, traceRESSemiringClass (T₂ k) = ∑ k ∈ s₂, traceRESSemiringClass (S₂ k) :=
      Finset.sum_congr rfl fun k hk => by simp only [S₂, hk, ↓reduceIte]
    rw [h1]
    exact Finset.sum_subset Finset.subset_union_right fun k _ hk => by
      simp only [S₂, hk, ↓reduceIte, traceRESSemiringClass_empty]
  rw [ha_eq, hb_eq] at hab ⊢
  have hds : (∑ k ∈ s, DirectSum.of (Trace.TraceRVIsoClasses M) k
      (Quotient.mk (Trace.traceRVIsoSetoid M k) (S₁ k).obj)) =
    ∑ k ∈ s, DirectSum.of (Trace.TraceRVIsoClasses M) k
      (Quotient.mk (Trace.traceRVIsoSetoid M k) (S₂ k).obj) := by
    have h := congrArg (Trace.traceRVSemiringToIsoDirectSum M) hab
    rw [Trace.ringHom_map_sum, Trace.ringHom_map_sum,
      Trace.ringHom_map_sum, Trace.ringHom_map_sum] at h
    simpa only [resTraceToRV_class, Trace.traceRVSemiringToIsoDirectSum_class] using h
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdeg := congrArg (fun f : DirectSum ℕ (Trace.TraceRVIsoClasses M) => f k) hds
  have hsum (S : ∀ j, TraceRESObj M j) :
      (∑ x ∈ s, DirectSum.of (Trace.TraceRVIsoClasses M) x
        (Quotient.mk (Trace.traceRVIsoSetoid M x) (S x).obj)) k =
      Quotient.mk (Trace.traceRVIsoSetoid M k) (S k).obj := by
    rw [DirectSum.sum_apply, Finset.sum_eq_single k]
    · exact DirectSum.of_eq_same _ _
    · intro x _ hxk; exact DirectSum.of_eq_of_ne _ _ _ hxk.symm
    · intro hnk; exact False.elim (hnk hk)
  rw [hsum S₁, hsum S₂] at hdeg
  obtain ⟨e⟩ := Quotient.exact hdeg
  exact traceRESSemiringClass_iso ((traceResProperty M k).isoMk e)

/-- **The restriction of `R_M` to `(K₊RES[*])^2`**.

Defined as the kernel congruence `RingCon.ker (resTraceHom M)` on
`GammaGroundRESDirectSum P.hc P.B_Γ`. -/
def resTraceCongruence (M : HenselianSubstructure P) :
    RingCon (GammaGroundRESDirectSum P.hc P.B_Γ) :=
  RingCon.ker (resTraceHom M)

/-- The congruence `resTraceCongruence M` on `K₊RES[*]` is literally the pullback (restriction)
of `R_M` along the injective embedding `K₊RES[*] ↪ K₊RV[*]`. -/
theorem resTraceCongruence_eq_comap_rvTraceCongruence (M : HenselianSubstructure P)
    (x y : GammaGroundRESDirectSum P.hc P.B_Γ) :
    resTraceCongruence M x y ↔
      rvTraceCongruence M (resToRVSemiring P x) (resToRVSemiring P y) := by
  change resTraceHom M x = resTraceHom M y ↔
    rvTraceHom M (resToRVSemiring P x) = rvTraceHom M (resToRVSemiring P y)
  have hx := RingHom.congr_fun (resTraceToRV_comp_resTraceHom M) x
  have hy := RingHom.congr_fun (resTraceToRV_comp_resTraceHom M) y
  change resTraceToRV M (resTraceHom M x) = rvTraceHom M (resToRVSemiring P x) at hx
  change resTraceToRV M (resTraceHom M y) = rvTraceHom M (resToRVSemiring P y) at hy
  rw [← hx, ← hy]
  exact (resTraceToRV_injective M).eq_iff.symm

/-- **Quotient isomorphism `K₊RES_M[*] ≃+* K₊RES[*] / R_M`**.

Semiring isomorphism between `TraceRESPositiveSemiring M` and `(resTraceCongruence M).Quotient`,
induced by the surjection `resTraceHom M`. -/
def resTraceQuotientEquiv (M : HenselianSubstructure P) :
    TraceRESPositiveSemiring M ≃+* (resTraceCongruence M).Quotient :=
  (RingCon.quotientKerEquivOfSurjective (resTraceHom M) (resTraceHom_surjective M)).symm

/-- **The ideal `R_M` of `!K RES` corresponding to the congruence `R_M` on `K₊RES[*]`**.

Defined as the image under `Retraction.resToReducedRES P` of the relation ideal generated by
`resTraceCongruence M` in `K₊RES[*]`. -/
def reducedRESTraceIdeal (M : HenselianSubstructure P) : Ideal (ReducedRESRing P) :=
  Ideal.map (Retraction.resToReducedRES P) (relationIdeal (fun x y => resTraceCongruence M x y))

/-- The `M`-constructible reduced residue ring `!K RES_M = !K RES / R_M` appearing in the right
column of diagram (3.1). -/
abbrev ReducedRESTraceRing (M : HenselianSubstructure P) :=
  ReducedRESRing P ⧸ reducedRESTraceIdeal M

end GrothendieckSemiringsAndCongruences

/-! ### Part 6 · Descent of `∫` to `∫_M : K VF_M ≃+* K RV_M[*]/(P − 1)` (Item 5) -/

namespace Trace

section IntegralDescentHelpers

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- If `U(M) = ∅`, then the lifted VF-object `𝕃 U` also has empty trace `(𝕃 U)(M) = ∅`. -/
theorem trace_lift_empty_of_rvTrace_empty (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k)
    (hV : M.rvTrace V.domain.carrier = ∅) :
    M.trace (gammaGroundObjectLift V).carrier = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨u, hu, _⟩, ⟨_, hqM⟩⟩
  have hmem : q.2 ∈ M.rvTrace V.domain.carrier := ⟨hu ▸ u.property, hqM⟩
  rw [hV] at hmem
  exact hmem

/-- **Empty trace implies isomorphism to the empty object in `VF_M`**. -/
theorem vfTraceObj_iso_empty_of_carrier_empty (M : HenselianSubstructure P)
    (T : TraceVFObj M) (hT : T.carrier = ∅) :
    Nonempty (T ≅ TraceVFObj.empty M) := by
  obtain ⟨A, rfl⟩ := T.exists_lift
  let X := A.domain.sdiff A.domain
  have hXs : X.carrier ⊆ A.domain.carrier := fun _ h => h.1
  have hXt : M.trace A.domain.carrier ⊆ X.carrier := fun _ h => by
    change _ ∈ (M.vfTraceObj A).carrier at h
    rw [hT] at h
    exact False.elim h
  have hXemp : X.carrier = ∅ := Set.sdiff_self
  let F : A.restrict X hXs ⟶ GammaGroundFiniteVFObject.empty P.hc P.B_Γ :=
    GammaGroundBijection.ofEmpty hXemp rfl
  have hEq : M.vfTraceObj (A.restrict X hXs) = M.vfTraceObj A := by
    change TraceVFObj.mk _ _ (M.trace X.carrier) _ = TraceVFObj.mk _ _ (M.trace A.domain.carrier) _
    congr 1
    exact Set.Subset.antisymm (fun _ h => ⟨hXs h.1, h.2⟩) (fun _ h => ⟨hXt h, h.2⟩)
  rw [← hEq]
  exact ⟨M.vfTraceFunctor.mapIso (asIso F)⟩

/-- **Empty trace implies isomorphism to the empty object in `RV_M[k]`**. -/
theorem rvTraceObj_iso_empty_of_carrier_empty (M : HenselianSubstructure P) {k : ℕ}
    (T : TraceRVObj M k) (hT : T.carrier = ∅) :
    Nonempty (T ≅ TraceRVObj.empty M k) := by
  obtain ⟨V, rfl⟩ := T.exists_lift
  let X := V.domain.sdiff V.domain
  have hXs : X.carrier ⊆ V.domain.carrier := fun _ h => h.1
  have hXt : M.rvTrace V.domain.carrier ⊆ X.carrier := fun _ h => by
    change _ ∈ (M.rvTraceObj V).carrier at h
    rw [hT] at h
    exact False.elim h
  have hXemp : X.carrier = ∅ := Set.sdiff_self
  let F : V.restrict X hXs ⟶ GammaGroundRVObject.empty P.hc P.B_Γ k :=
    GammaGroundBijection.ofEmpty hXemp rfl
  have hEq : M.rvTraceObj (V.restrict X hXs) = M.rvTraceObj V :=
    traceRVObj_mk_eq
      (Set.Subset.antisymm (fun _ h => ⟨hXs h.1, h.2⟩) (fun _ h => ⟨hXt h, h.2⟩))
      (fun _ _ => rfl)
  rw [← hEq]
  exact ⟨M.rvTraceFunctor.mapIso (asIso F)⟩

/-- If `U(M) = ∅`, then `[𝕃 U(M)] = 0` in `K₊VF_M`. -/
theorem vfTraceHom_lift_eq_zero_of_rvTrace_empty (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k)
    (hV : M.rvTrace V.domain.carrier = ∅) :
    vfTraceHom M (liftMap P (gammaGroundRVSemiringClass V)) = 0 := by
  rw [liftMap_class, vfTraceHom_class]
  obtain ⟨e⟩ := vfTraceObj_iso_empty_of_carrier_empty M
    (M.vfTraceObj (gammaGroundObjectLiftFinite V))
    (trace_lift_empty_of_rvTrace_empty M V hV)
  exact (traceVFSemiringClass_iso e).trans (traceVFSemiringClass_empty M)

/-- If `U₁(M) ≅ U₂(M)` in `RV_M[k]`, then `[𝕃 U₁(M)] = [𝕃 U₂(M)]` in `K₊VF_M`. -/
theorem vfTraceHom_lift_eq_of_rvTrace_iso (M : HenselianSubstructure P) {k : ℕ}
    (U₁ U₂ : GammaGroundRVObject P.hc P.B_Γ k)
    (h : Nonempty (M.rvTraceObj U₁ ≅ M.rvTraceObj U₂)) :
    vfTraceHom M (liftMap P (gammaGroundRVSemiringClass U₁)) =
      vfTraceHom M (liftMap P (gammaGroundRVSemiringClass U₂)) := by
  obtain ⟨e⟩ := h
  obtain ⟨X₁, X₂, hX₁s, hX₂s, hX₁t, hX₂t, F, _⟩ :=
    (traceRVHom_iff_exists_restriction M U₁ U₂ e.hom.toEquiv).mp ⟨e.hom, rfl⟩
  let U₁' := U₁.restrict X₁ hX₁s
  let U₁'' := U₁.restrict (U₁.domain.sdiff X₁) (fun _ h => h.1)
  let U₂' := U₂.restrict X₂ hX₂s
  let U₂'' := U₂.restrict (U₂.domain.sdiff X₂) (fun _ h => h.1)
  have hsc₁ : gammaGroundRVSemiringClass U₁ =
      gammaGroundRVSemiringClass U₁' + gammaGroundRVSemiringClass U₁'' := by
    have hs := gammaGroundRVSemiringClass_scissor (hc := P.hc) (ground := P.B_Γ)
      (⟨U₁, X₁, hX₁s, rfl, rfl, rfl, rfl⟩ : gammaGroundRVScissor U₁' U₁'' U₁ _)
    rw [gammaGroundRVSemiringClass_empty, add_zero] at hs
    exact hs.symm
  have hsc₂ : gammaGroundRVSemiringClass U₂ =
      gammaGroundRVSemiringClass U₂' + gammaGroundRVSemiringClass U₂'' := by
    have hs := gammaGroundRVSemiringClass_scissor (hc := P.hc) (ground := P.B_Γ)
      (⟨U₂, X₂, hX₂s, rfl, rfl, rfl, rfl⟩ : gammaGroundRVScissor U₂' U₂'' U₂ _)
    rw [gammaGroundRVSemiringClass_empty, add_zero] at hs
    exact hs.symm
  have hE₁ : M.rvTrace U₁''.domain.carrier = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨htD, htX⟩, htM⟩
    exact htX (hX₁t ⟨htD, htM⟩)
  have hE₂ : M.rvTrace U₂''.domain.carrier = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨htD, htX⟩, htM⟩
    exact htX (hX₂t ⟨htD, htM⟩)
  have h0₁ := vfTraceHom_lift_eq_zero_of_rvTrace_empty M U₁'' hE₁
  have h0₂ := vfTraceHom_lift_eq_zero_of_rvTrace_empty M U₂'' hE₂
  have hIso : gammaGroundRVSemiringClass U₁' = gammaGroundRVSemiringClass U₂' :=
    gammaGroundRVSemiringClass_iso (asIso F)
  rw [hsc₁, hsc₂, RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add,
    h0₁, h0₂, add_zero, add_zero, hIso]

/-- Invariant descending `𝕃 : K₊RV[*] →+* K₊VF_*` to `𝕃_M : K₊RV_M[*] →+* K₊VF_M`. -/
def liftMapMInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (traceRVSemiringPresentation M)
      (R := TraceVFPositiveSemiring M) where
  toFun := fun A => vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose A.2.exists_lift)))
  iso := by
    rintro _ _ ⟨k, T₁, T₂, ⟨e⟩, rfl, rfl⟩
    let U₁ := Classical.choose T₁.exists_lift
    let U₂ := Classical.choose T₂.exists_lift
    have h₁ : M.rvTraceObj U₁ = T₁ := Classical.choose_spec T₁.exists_lift
    have h₂ : M.rvTraceObj U₂ = T₂ := Classical.choose_spec T₂.exists_lift
    exact vfTraceHom_lift_eq_of_rvTrace_iso M U₁ U₂ ⟨(eqToIso h₁).trans (e.trans (eqToIso h₂).symm)⟩
  empty := by
    let U₀ := Classical.choose (TraceRVObj.empty M 0).exists_lift
    have h₀ : M.rvTraceObj U₀ = M.rvTraceObj (GammaGroundRVObject.empty P.hc P.B_Γ 0) :=
      Classical.choose_spec (TraceRVObj.empty M 0).exists_lift
    have h := vfTraceHom_lift_eq_of_rvTrace_iso M U₀ (GammaGroundRVObject.empty P.hc P.B_Γ 0) ⟨eqToIso h₀⟩
    simpa only [gammaGroundRVSemiringClass_empty, RingHom.map_zero] using h
  unit := by
    let U₀ := Classical.choose (TraceRVObj.unit M).exists_lift
    have h₀ : M.rvTraceObj U₀ = M.rvTraceObj (GammaGroundRVObject.unit P.hc P.B_Γ) :=
      Classical.choose_spec (TraceRVObj.unit M).exists_lift
    have h := vfTraceHom_lift_eq_of_rvTrace_iso M U₀ (GammaGroundRVObject.unit P.hc P.B_Γ) ⟨eqToIso h₀⟩
    simpa only [gammaGroundRVSemiringClass_unit, RingHom.map_one] using h
  product := fun A B => by
    let U₁ := Classical.choose A.2.exists_lift
    let U₂ := Classical.choose B.2.exists_lift
    let U₁₂ := Classical.choose (A.2.product B.2).exists_lift
    have h₁ : M.rvTraceObj U₁ = A.2 := Classical.choose_spec A.2.exists_lift
    have h₂ : M.rvTraceObj U₂ = B.2 := Classical.choose_spec B.2.exists_lift
    have h₁₂ : M.rvTraceObj U₁₂ = A.2.product B.2 := Classical.choose_spec (A.2.product B.2).exists_lift
    have hprod : M.rvTraceObj U₁₂ = M.rvTraceObj (U₁.product U₂) := by
      rw [rvTraceObj_product, h₁, h₂, h₁₂]
    have h := vfTraceHom_lift_eq_of_rvTrace_iso M U₁₂ (U₁.product U₂) ⟨eqToIso hprod⟩
    simpa only [gammaGroundRVSemiringClass_product, RingHom.map_mul] using h
  scissor := fun {A B D E} h => by
    have hval {k : ℕ} (T : TraceRVObj M k) (V : GammaGroundRVObject P.hc P.B_Γ k)
        (hTV : T = M.rvTraceObj V) :
        vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose T.exists_lift))) =
          vfTraceHom M (liftMap P (gammaGroundRVSemiringClass V)) :=
      vfTraceHom_lift_eq_of_rvTrace_iso M _ V
        ⟨eqToIso ((Classical.choose_spec T.exists_lift).trans hTV)⟩
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE]
      change vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose a.exists_lift))) +
          vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose b.exists_lift))) =
        vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose d.exists_lift))) +
          vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose e.exists_lift)))
      rw [hval a _ ha, hval b _ hb, hval d _ hd, hval e _ he]
      have hsc := gammaGroundRVSemiringClass_scissor (hc := P.hc) (ground := P.B_Γ)
        (⟨V, X, hX, rfl, rfl, rfl, rfl⟩ :
          gammaGroundRVScissor (V.restrict X hX) (V.restrict (V.domain.sdiff X) (fun _ h => h.1)) V _)
      rw [← RingHom.map_add, ← RingHom.map_add, ← RingHom.map_add, ← RingHom.map_add, hsc]
    · rw [hA, hB, hD, hE]
      change vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose (TraceRVObj.empty M k).exists_lift))) +
          vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose (TraceRVObj.empty M 0).exists_lift))) =
        vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose (TraceRVObj.empty M 0).exists_lift))) +
          vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose (TraceRVObj.empty M 0).exists_lift)))
      rw [hval (TraceRVObj.empty M k) _ rfl, hval (TraceRVObj.empty M 0) _ rfl]
      simp only [gammaGroundRVSemiringClass_empty, RingHom.map_zero, add_zero]

/-- Every element of `K₊RV[*]` is a finite sum of homogeneous object classes `[U_k]`. -/
theorem exists_finset_sum_gammaGroundRV (u : GammaGroundRVPositiveSemiring P.hc P.B_Γ) :
    ∃ (s : Finset ℕ) (V : ∀ k : ℕ, GammaGroundRVObject P.hc P.B_Γ k),
      u = ∑ k ∈ s, gammaGroundRVSemiringClass (V k) := by
  let e := gammaGroundRVSemiringEquivDirectSum (hc := P.hc) (ground := P.B_Γ)
  let x := e u
  refine ⟨x.support, fun k => Classical.choose (gammaGroundRVClass_surjective (x k)), ?_⟩
  have hx : x = ∑ k ∈ x.support, DirectSum.of (GammaGroundRVKPlus P.hc P.B_Γ) k (x k) :=
    (DirectSum.sum_support_of x).symm
  have hu : u = e.symm x := (e.symm_apply_apply u).symm
  conv_lhs => rw [hu, hx]
  change e.symm.toRingHom (∑ k ∈ x.support, DirectSum.of (GammaGroundRVKPlus P.hc P.B_Γ) k (x k)) = _
  rw [ringHom_map_sum e.symm.toRingHom]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrep := Classical.choose_spec (gammaGroundRVClass_surjective (x k))
  rw [← hrep]
  exact gammaGroundRVDirectSumToPresentation_class _

/-- If `T₁ ⊔ T₂ ≅ ∅` in `VF_M`, then both `T₁` and `T₂` have empty carrier. -/
theorem traceVF_coprod_empty_of_iso_empty (M : HenselianSubstructure P)
    {T₁ T₂ : TraceVFObj M} (h : Nonempty (T₁.coprod T₂ ≅ TraceVFObj.empty M)) :
    T₁.carrier = ∅ ∧ T₂.carrier = ∅ := by
  obtain ⟨e⟩ := h
  constructor
  · ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hmem : mixedLeftTag T₂.vfArity T₂.rvArity a ∈ (T₁.coprod T₂).carrier :=
      Or.inl ⟨a, ha, rfl⟩
    exact (e.hom.toEquiv ⟨mixedLeftTag T₂.vfArity T₂.rvArity a, hmem⟩).property.1
  · ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    have hmem : mixedRightTag T₁.vfArity T₁.rvArity b ∈ (T₁.coprod T₂).carrier :=
      Or.inr ⟨b, hb, rfl⟩
    exact (e.hom.toEquiv ⟨mixedRightTag T₁.vfArity T₁.rvArity b, hmem⟩).property.1

/-- If a finite sum `∑ i ∈ s, [T_i]` vanishes in `K₊VF_M`, then every summand `T_i` has empty
carrier. -/
theorem traceVF_finset_sum_eq_zero_imp_empty (M : HenselianSubstructure P) {ι : Type*}
    (s : Finset ι) (T : ι → TraceVFObj M)
    (hsum : (∑ i ∈ s, traceVFSemiringClass (T i)) = 0) :
    ∀ i ∈ s, (T i).carrier = ∅ := by
  induction s using Finset.induction_on with
  | empty => intro i hi; exact False.elim (Finset.notMem_empty i hi)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    obtain ⟨S, hS⟩ := Quotient.exists_rep
      (traceVFSemiringToIsoClasses M (∑ i ∈ s, traceVFSemiringClass (T i)))
    have hq := congrArg (traceVFSemiringToIsoClasses M) hsum
    rw [RingHom.map_add, RingHom.map_zero, traceVFSemiringToIsoClasses_class, ← hS] at hq
    have hcop : Nonempty ((T a).coprod S ≅ TraceVFObj.empty M) := Quotient.exact hq
    have ha_emp : (T a).carrier = ∅ := (traceVF_coprod_empty_of_iso_empty M hcop).1
    obtain ⟨ea⟩ := vfTraceObj_iso_empty_of_carrier_empty M (T a) ha_emp
    have hTa0 : traceVFSemiringClass (T a) = 0 :=
      (traceVFSemiringClass_iso ea).trans (traceVFSemiringClass_empty M)
    rw [hTa0, zero_add] at hsum
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ha_emp
    · exact ih hsum i his

end IntegralDescentHelpers

end Trace

section IntegralDescent

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- **Functional closedness for `𝕃 U`**.

If `M.rvTrace V.domain.carrier` is nonempty for `V ∈ RV[k]`, then
`M.trace (gammaGroundObjectLift V).carrier` is nonempty as well. -/
theorem trace_lift_nonempty_of_rvTrace_nonempty (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k)
    (hV : (M.rvTrace V.domain.carrier).Nonempty) :
    (M.trace (gammaGroundObjectLift V).carrier).Nonempty := by
  obtain ⟨t, htD, htM⟩ := hV
  have hvol : (V.volume ⟨t, htD⟩).val ∈ M.rvPoints k := M.map_rv_mem_trace V.volume ⟨t, htD⟩ htM
  have hex : ∀ i : Fin k, ∃ a : VF U, a.val ∈ M.sub ∧ rv U a = (V.volume ⟨t, htD⟩).val i :=
    fun i => M.rv_surjective ((V.volume ⟨t, htD⟩).val i) (hvol i)
  let a : Fin k → VF U := fun i => Classical.choose (hex i)
  refine ⟨(a, t), ⟨⟨t, htD⟩, rfl, funext fun i => (Classical.choose_spec (hex i)).2.symm⟩, ?_⟩
  exact ⟨fun i => (Classical.choose_spec (hex i)).1, htM⟩

/-- **The descended lifting homomorphism `𝕃_M : K₊RV_M[*] →+* K₊VF_M`** sending `[U(M)] ↦ [𝕃U(M)]`. -/
def liftMapM (M : HenselianSubstructure P) :
    TraceRVPositiveSemiring M →+* TraceVFPositiveSemiring M :=
  PositiveGrothendieck.lift (traceRVSemiringPresentation M) (Trace.liftMapMInvariant M)

@[simp] theorem liftMapM_class (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k) :
    liftMapM M (traceRVSemiringClass (M.rvTraceObj V)) =
      traceVFSemiringClass (M.vfTraceObj (gammaGroundObjectLiftFinite V)) := by
  have h1 := PositiveGrothendieck.lift_of (traceRVSemiringPresentation M)
    (Trace.liftMapMInvariant M) ⟨k, M.rvTraceObj V⟩
  change liftMapM M (traceRVSemiringClass (M.rvTraceObj V)) =
    vfTraceHom M (liftMap P (gammaGroundRVSemiringClass (Classical.choose (M.rvTraceObj V).exists_lift))) at h1
  have h2 := Trace.vfTraceHom_lift_eq_of_rvTrace_iso M
    (Classical.choose (M.rvTraceObj V).exists_lift) V
    ⟨eqToIso (Classical.choose_spec (M.rvTraceObj V).exists_lift)⟩
  rw [h1, h2, liftMap_class, vfTraceHom_class]

/-- Compatibility `𝕃_M ∘ trace_{RV} = trace_{VF} ∘ 𝕃`. -/
theorem liftMapM_comp_rvTraceHom (M : HenselianSubstructure P) :
    (liftMapM M).comp (rvTraceHom M) = (vfTraceHom M).comp (liftMap P) := by
  apply positivePresentationHom_ext (gammaGroundRVSemiringPresentation P.hc P.B_Γ)
  rintro ⟨k, V⟩
  change liftMapM M (rvTraceHom M (gammaGroundRVSemiringClass V)) =
    vfTraceHom M (liftMap P (gammaGroundRVSemiringClass V))
  rw [rvTraceHom_class, liftMapM_class, liftMap_class, vfTraceHom_class]

theorem liftMapM_surjective (M : HenselianSubstructure P) :
    Function.Surjective (liftMapM M) := by
  intro y
  obtain ⟨a, rfl⟩ := vfTraceHom_surjective M y
  obtain ⟨u, rfl⟩ := (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc).surjective a
  refine ⟨rvTraceHom M u, ?_⟩
  exact RingHom.congr_fun (liftMapM_comp_rvTraceHom M) u

/-- **Reverse direction (`R_M` maps into `F_M` under `𝕃`)**.

If `u, v ∈ K₊RV[*]` satisfy `rvTraceCongruence M u v`, then `liftMap P u` and `liftMap P v` are
related by `vfTraceCongruence M`. -/
theorem rvTraceCongruence_implies_lift_vfTraceCongruence (M : HenselianSubstructure P)
    {u v : GammaGroundRVPositiveSemiring P.hc P.B_Γ}
    (h : rvTraceCongruence M u v) :
    vfTraceCongruence M (liftMap P u) (liftMap P v) := by
  change vfTraceHom M (liftMap P u) = vfTraceHom M (liftMap P v)
  have hu := RingHom.congr_fun (liftMapM_comp_rvTraceHom M) u
  have hv := RingHom.congr_fun (liftMapM_comp_rvTraceHom M) v
  change liftMapM M (rvTraceHom M u) = vfTraceHom M (liftMap P u) at hu
  change liftMapM M (rvTraceHom M v) = vfTraceHom M (liftMap P v) at hv
  rw [← hu, ← hv, h]

/-- Object-level statement of the reverse direction: `([U], [V]) ∈ R_M` implies `𝕃U(M) ≅ 𝕃V(M)`
in `VF_M`. -/
theorem rvTraceCongruence_class_implies_lift_iso (M : HenselianSubstructure P) {k l : ℕ}
    (U₁ : GammaGroundRVObject P.hc P.B_Γ k) (U₂ : GammaGroundRVObject P.hc P.B_Γ l)
    (h : rvTraceCongruence M (gammaGroundRVSemiringClass U₁) (gammaGroundRVSemiringClass U₂)) :
    Nonempty (M.vfTraceObj (gammaGroundObjectLiftFinite U₁) ≅
      M.vfTraceObj (gammaGroundObjectLiftFinite U₂)) := by
  have hF := rvTraceCongruence_implies_lift_vfTraceCongruence M h
  rw [liftMap_class, liftMap_class] at hF
  exact (vfTraceCongruence_class_iff_iso M _ _).mp hF

/-- **Empty lifted trace forces empty `RV_M`-class**.

If `u ∈ K₊RV[*]` satisfies `vfTraceHom M (liftMap P u) = 0`, then `rvTraceHom M u = 0`. -/
theorem rvTraceHom_eq_zero_of_lift_vfTraceHom_eq_zero (M : HenselianSubstructure P)
    {u : GammaGroundRVPositiveSemiring P.hc P.B_Γ}
    (h : vfTraceHom M (liftMap P u) = 0) :
    rvTraceHom M u = 0 := by
  obtain ⟨s, V, rfl⟩ := Trace.exists_finset_sum_gammaGroundRV u
  rw [Trace.ringHom_map_sum (liftMap P), Trace.ringHom_map_sum (vfTraceHom M)] at h
  have hsum : (∑ k ∈ s, traceVFSemiringClass (M.vfTraceObj (gammaGroundObjectLiftFinite (V k)))) = 0 := by
    simpa only [liftMap_class, vfTraceHom_class] using h
  have hemp := Trace.traceVF_finset_sum_eq_zero_imp_empty M s
    (fun k => M.vfTraceObj (gammaGroundObjectLiftFinite (V k))) hsum
  rw [Trace.ringHom_map_sum (rvTraceHom M)]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [rvTraceHom_class]
  have hVemp : M.rvTrace (V k).domain.carrier = ∅ := by
    by_contra hne
    obtain ⟨q, hq⟩ := trace_lift_nonempty_of_rvTrace_nonempty M (V k)
      (Set.nonempty_iff_ne_empty.mpr hne)
    have h0 := hemp k hk
    change M.trace (gammaGroundObjectLift (V k)).carrier = ∅ at h0
    rw [h0] at hq
    exact hq
  obtain ⟨e⟩ := Trace.rvTraceObj_iso_empty_of_carrier_empty M (M.rvTraceObj (V k)) hVemp
  exact (traceRVSemiringClass_iso e).trans (traceRVSemiringClass_empty M k)

/-! #### The `M`-constructible special congruence `isp_M`, ideal `(P − 1)`, and `∫_M` -/

/-- The `M`-trace of the singleton `{1} ∈ RV[1]`. -/
abbrev rvOneObjM (M : HenselianSubstructure P) : TraceRVObj M 1 :=
  M.rvTraceObj (rvOneObj P)

/-- The `M`-trace of `RV°° ∈ RV[1]`. -/
abbrev rvPositiveObjM (M : HenselianSubstructure P) : TraceRVObj M 1 :=
  M.rvTraceObj (rvPositiveObj P)

/-- The class `[1(M)] ∈ K₊RV_M[*]`. -/
abbrev rvOneClassM (M : HenselianSubstructure P) : TraceRVPositiveSemiring M :=
  traceRVSemiringClass (rvOneObjM M)

/-- The class `[RV°°(M)] ∈ K₊RV_M[*]`. -/
abbrev rvPositiveClassM (M : HenselianSubstructure P) : TraceRVPositiveSemiring M :=
  traceRVSemiringClass (rvPositiveObjM M)

/-- The class `[RV°°_∞(M)] = [RV°°(M)] + 1 ∈ K₊RV_M[*]`. -/
abbrev rvPositiveInftyClassM (M : HenselianSubstructure P) : TraceRVPositiveSemiring M :=
  rvPositiveClassM M + 1

/-- The special semiring congruence `isp_M` on `K₊RV_M[*]` generated by `([1(M)], [RV°°_∞(M)])`. -/
abbrev ispM (M : HenselianSubstructure P) : RingCon (TraceRVPositiveSemiring M) :=
  ringConGen (fun x y => x = rvOneClassM M ∧ y = rvPositiveClassM M + 1)

/-- The element `P = [1(M)] − [RV°°(M)] ∈ K RV_M[*]`. -/
abbrev rvPrincipalPM (M : HenselianSubstructure P) : TraceRVGrothendieckRing M :=
  Algebra.GrothendieckAddGroup.of (rvOneClassM M) -
    Algebra.GrothendieckAddGroup.of (rvPositiveClassM M)

/-- The principal ideal `(P − 1)` of `K RV_M[*]`. -/
abbrev ispIdealM (M : HenselianSubstructure P) : Ideal (TraceRVGrothendieckRing M) :=
  Ideal.span ({rvPrincipalPM M - 1} : Set (TraceRVGrothendieckRing M))

namespace Trace

/-- The trace homomorphism `K₊RV[*] →+* K₊RV_M[*]` sends `isp` into `isp_M`. -/
theorem isp_map_le_ispM (M : HenselianSubstructure P)
    {u v : GammaGroundRVPositiveSemiring P.hc P.B_Γ} (h : isp P u v) :
    ispM M (rvTraceHom M u) (rvTraceHom M v) := by
  have hle : isp P ≤ RingCon.ker ((ispM M).mk'.comp (rvTraceHom M)) := by
    refine (isp_le_iff P _).mpr ?_
    change (ispM M).mk' (rvTraceHom M (rvOneClass P)) =
      (ispM M).mk' (rvTraceHom M (rvPositiveClass P + 1))
    rw [RingHom.map_add, RingHom.map_one, rvTraceHom_class, rvTraceHom_class]
    exact (ispM M).eq.mpr (RingCon.le_ringConGen _ _ ⟨rfl, rfl⟩)
  exact (ispM M).eq.mp (hle h)

/-- **Exact kernel characterization `ker(𝕃_M) = isp_M`**: formalizes the entire proof of the final
paragraph of §3.1 of the revised text. -/
theorem ker_liftMapM_eq_ispM (M : HenselianSubstructure P) :
    ispM M = RingCon.ker (liftMapM M) := by
  let H := DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc
  apply le_antisymm
  · apply RingCon.ringConGen_le.mpr
    rintro x y ⟨rfl, rfl⟩
    change liftMapM M (rvOneClassM M) = liftMapM M (rvPositiveClassM M + 1)
    have h1 : rvOneClassM M = rvTraceHom M (rvOneClass P) := (rvTraceHom_class M _).symm
    have h2 : rvPositiveClassM M + 1 = rvTraceHom M (rvPositiveInftyClass P) := by
      change rvPositiveClassM M + 1 = rvTraceHom M (rvPositiveClass P + 1)
      rw [RingHom.map_add, RingHom.map_one, rvTraceHom_class]
    rw [h1, h2]
    have hL1 := RingHom.congr_fun (liftMapM_comp_rvTraceHom M) (rvOneClass P)
    have hL2 := RingHom.congr_fun (liftMapM_comp_rvTraceHom M) (rvPositiveInftyClass P)
    change liftMapM M (rvTraceHom M (rvOneClass P)) = vfTraceHom M (liftMap P (rvOneClass P)) at hL1
    change liftMapM M (rvTraceHom M (rvPositiveInftyClass P)) = vfTraceHom M (liftMap P (rvPositiveInftyClass P)) at hL2
    rw [hL1, hL2]
    have hisp : isp P (rvOneClass P) (rvPositiveInftyClass P) :=
      (isp_eq_ringConGen P).symm ▸ RingCon.le_ringConGen _ _ ⟨rfl, rfl⟩
    have hker : liftMap P (rvOneClass P) = liftMap P (rvPositiveInftyClass P) := by
      have hk := H.kernel
      change RingCon.ker H.lift (rvOneClass P) (rvPositiveInftyClass P)
      rw [← hk]
      exact hisp
    exact congrArg (vfTraceHom M) hker
  · intro x y hxy
    change liftMapM M x = liftMapM M y at hxy
    obtain ⟨u, rfl⟩ := rvTraceHom_surjective M x
    obtain ⟨v, rfl⟩ := rvTraceHom_surjective M y
    have hvf : vfTraceHom M (liftMap P u) = vfTraceHom M (liftMap P v) := by
      have hu := RingHom.congr_fun (liftMapM_comp_rvTraceHom M) u
      have hv := RingHom.congr_fun (liftMapM_comp_rvTraceHom M) v
      change liftMapM M (rvTraceHom M u) = vfTraceHom M (liftMap P u) at hu
      change liftMapM M (rvTraceHom M v) = vfTraceHom M (liftMap P v) at hv
      rw [← hu, ← hv, hxy]
    obtain ⟨A, hA⟩ := gammaGroundVFSemiringClass_surjective (P := P) (liftMap P u)
    obtain ⟨B, hB⟩ := gammaGroundVFSemiringClass_surjective (P := P) (liftMap P v)
    have hF : vfTraceCongruence M (gammaGroundVFSemiringClass A) (gammaGroundVFSemiringClass B) := by
      rw [hA, hB]
      exact hvf
    obtain ⟨A', B', hA'_sub, hB'_sub, hA'_tr, hB'_tr, ⟨eAB⟩⟩ :=
      (vfTraceCongruence_class_iff_exists_restriction M A B).mp hF
    let A1 := A.restrict A' hA'_sub
    let A2 := A.restrict (A.domain.sdiff A') (fun _ h => h.1)
    let B1 := B.restrict B' hB'_sub
    let B2 := B.restrict (B.domain.sdiff B') (fun _ h => h.1)
    have hscA : gammaGroundVFSemiringClass A =
        gammaGroundVFSemiringClass A1 + gammaGroundVFSemiringClass A2 := by
      have hs := gammaGroundVFSemiringClass_scissor (hc := P.hc) (ground := P.B_Γ)
        (⟨A, A', hA'_sub, rfl, rfl, rfl, rfl⟩ : gammaGroundFiniteVFScissor A1 A2 A _)
      rw [gammaGroundVFSemiringClass_empty, add_zero] at hs
      exact hs.symm
    have hscB : gammaGroundVFSemiringClass B =
        gammaGroundVFSemiringClass B1 + gammaGroundVFSemiringClass B2 := by
      have hs := gammaGroundVFSemiringClass_scissor (hc := P.hc) (ground := P.B_Γ)
        (⟨B, B', hB'_sub, rfl, rfl, rfl, rfl⟩ : gammaGroundFiniteVFScissor B1 B2 B _)
      rw [gammaGroundVFSemiringClass_empty, add_zero] at hs
      exact hs.symm
    obtain ⟨u1, hu1⟩ := H.surjective (gammaGroundVFSemiringClass A1)
    obtain ⟨u2, hu2⟩ := H.surjective (gammaGroundVFSemiringClass A2)
    obtain ⟨v2, hv2⟩ := H.surjective (gammaGroundVFSemiringClass B2)
    have hA2_emp : M.trace A2.domain.carrier = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hpD, hpA'⟩, hpM⟩
      exact hpA' (hA'_tr ⟨hpD, hpM⟩)
    have hB2_emp : M.trace B2.domain.carrier = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hpD, hpB'⟩, hpM⟩
      exact hpB' (hB'_tr ⟨hpD, hpM⟩)
    have hu2_zero : rvTraceHom M u2 = 0 := by
      apply rvTraceHom_eq_zero_of_lift_vfTraceHom_eq_zero M
      change vfTraceHom M (H.lift u2) = 0
      rw [hu2, vfTraceHom_class]
      obtain ⟨ea⟩ := vfTraceObj_iso_empty_of_carrier_empty M (M.vfTraceObj A2) hA2_emp
      exact (traceVFSemiringClass_iso ea).trans (traceVFSemiringClass_empty M)
    have hv2_zero : rvTraceHom M v2 = 0 := by
      apply rvTraceHom_eq_zero_of_lift_vfTraceHom_eq_zero M
      change vfTraceHom M (H.lift v2) = 0
      rw [hv2, vfTraceHom_class]
      obtain ⟨eb⟩ := vfTraceObj_iso_empty_of_carrier_empty M (M.vfTraceObj B2) hB2_emp
      exact (traceVFSemiringClass_iso eb).trans (traceVFSemiringClass_empty M)
    have hisp_u : isp P u (u1 + u2) := by
      have hk := H.kernel
      change gammaGroundRVSpecialCongruence P.hc P.B_Γ u (u1 + u2)
      rw [hk]
      change H.lift u = H.lift (u1 + u2)
      rw [RingHom.map_add, hu1, hu2, ← hscA]
      exact hA.symm
    have hisp_v : isp P v (u1 + v2) := by
      have hk := H.kernel
      change gammaGroundRVSpecialCongruence P.hc P.B_Γ v (u1 + v2)
      rw [hk]
      change H.lift v = H.lift (u1 + v2)
      rw [RingHom.map_add, hu1, hv2, gammaGroundVFSemiringClass_iso eAB, ← hscB]
      exact hB.symm
    have hmu := isp_map_le_ispM M hisp_u
    have hmv := isp_map_le_ispM M hisp_v
    rw [RingHom.map_add, hu2_zero, add_zero] at hmu
    rw [RingHom.map_add, hv2_zero, add_zero] at hmv
    exact (ispM M).trans hmu ((ispM M).symm hmv)

end Trace

/-- The quotient semiring trace map `K₊RV[*]/isp →+* K₊RV_M[*]/isp_M`. -/
def rvQuotientPositiveTraceHom (M : HenselianSubstructure P) :
    (isp P).Quotient →+* (ispM M).Quotient :=
  (isp P).lift ((ispM M).mk'.comp (rvTraceHom M)) (fun _ _ h =>
    (ispM M).eq.mpr (Trace.isp_map_le_ispM M h))

@[simp] theorem rvQuotientPositiveTraceHom_mk (M : HenselianSubstructure P)
    (u : GammaGroundRVPositiveSemiring P.hc P.B_Γ) :
    rvQuotientPositiveTraceHom M ((isp P).mk' u) = (ispM M).mk' (rvTraceHom M u) := rfl

/-- **The `M`-constructible positive motivic integral `∫₊_M : K₊VF_M ≃+* K₊RV_M[*]/isp_M`**. -/
def traceVFPositiveIntegral (M : HenselianSubstructure P) :
    TraceVFPositiveSemiring M ≃+* (ispM M).Quotient :=
  semiringIntegralFromKernel (liftMapM M) (liftMapM_surjective M) (ispM M)
    (Trace.ker_liftMapM_eq_ispM M)

theorem traceVFPositiveIntegral_characterization (M : HenselianSubstructure P) {k : ℕ}
    (T : TraceVFObj M) (W : TraceRVObj M k) :
    traceVFPositiveIntegral M (traceVFSemiringClass T) =
      (ispM M).mk' (traceRVSemiringClass W) ↔
      traceVFSemiringClass T = liftMapM M (traceRVSemiringClass W) :=
  semiringIntegralFromKernel_characterization (liftMapM M) (liftMapM_surjective M) (ispM M)
    (Trace.ker_liftMapM_eq_ispM M) (traceVFSemiringClass T) (traceRVSemiringClass W)

@[simp] theorem traceVFPositiveIntegral_lift_class (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k) :
    traceVFPositiveIntegral M (traceVFSemiringClass (M.vfTraceObj (gammaGroundObjectLiftFinite V))) =
      (ispM M).mk' (traceRVSemiringClass (M.rvTraceObj V)) := by
  rw [traceVFPositiveIntegral_characterization, liftMapM_class]

/-- **Compatibility of `∫₊` with `F_M` and `R_M`**.

Composing `traceVFPositiveIntegral M` with `vfTraceHom M` equals composing
`rvQuotientPositiveTraceHom M` with `gammaGroundUnmeasuredPositiveIntegral`. -/
theorem traceVFPositiveIntegral_commutes (M : HenselianSubstructure P) :
    (traceVFPositiveIntegral M).toRingHom.comp (vfTraceHom M) =
      (rvQuotientPositiveTraceHom M).comp
        (gammaGroundUnmeasuredPositiveIntegral
          (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc)).toRingHom := by
  let H := DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc
  apply RingHom.ext
  intro a
  obtain ⟨u, rfl⟩ := H.surjective a
  change traceVFPositiveIntegral M (vfTraceHom M (liftMap P u)) =
    rvQuotientPositiveTraceHom M (gammaGroundUnmeasuredPositiveIntegral H (H.lift u))
  have h1 : vfTraceHom M (liftMap P u) = liftMapM M (rvTraceHom M u) :=
    (RingHom.congr_fun (liftMapM_comp_rvTraceHom M) u).symm
  have h2 : traceVFPositiveIntegral M (liftMapM M (rvTraceHom M u)) =
      (ispM M).mk' (rvTraceHom M u) :=
    (semiringIntegralFromKernel_characterization (liftMapM M) (liftMapM_surjective M) (ispM M)
      (Trace.ker_liftMapM_eq_ispM M) _ _).mpr rfl
  have h3 : gammaGroundUnmeasuredPositiveIntegral H (H.lift u) = (isp P).mk' u :=
    (semiringIntegralFromKernel_characterization H.lift H.surjective _ H.kernel _ _).mpr rfl
  rw [h1, h2, h3, rvQuotientPositiveTraceHom_mk]

/-- Forward implication from the paper's displayed calculation:
`([A], [B]) ∈ F_M` implies `∫₊[A] =_{R_M} ∫₊[B]` (equality in `K₊RV_M[*]/isp_M`). -/
theorem vfTraceCongruence_implies_positiveIntegral_eq_mod_R_M (M : HenselianSubstructure P)
    {x y : GammaGroundVFPositiveSemiring P.hc P.B_Γ}
    (h : vfTraceCongruence M x y) :
    rvQuotientPositiveTraceHom M
      (gammaGroundUnmeasuredPositiveIntegral
        (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc) x) =
    rvQuotientPositiveTraceHom M
      (gammaGroundUnmeasuredPositiveIntegral
        (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc) y) := by
  have hx := RingHom.congr_fun (traceVFPositiveIntegral_commutes M) x
  have hy := RingHom.congr_fun (traceVFPositiveIntegral_commutes M) y
  change traceVFPositiveIntegral M (vfTraceHom M x) =
    rvQuotientPositiveTraceHom M
      (gammaGroundUnmeasuredPositiveIntegral
        (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc) x) at hx
  change traceVFPositiveIntegral M (vfTraceHom M y) =
    rvQuotientPositiveTraceHom M
      (gammaGroundUnmeasuredPositiveIntegral
        (DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc) y) at hy
  rw [← hx, ← hy, h]

/-- The vertical quotient projection `K RV[*]/(P − 1) →+* K RV_M[*]/(P − 1)` (middle vertical
arrow `· / R_M` of diagram (3.1)). -/
def rvQuotientTraceRingHom (M : HenselianSubstructure P) :
    GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ ispIdeal P →+*
      TraceRVGrothendieckRing M ⧸ ispIdealM M :=
  Ideal.Quotient.lift (ispIdeal P)
    ((Ideal.Quotient.mk (ispIdealM M)).comp (rvTraceRingHom M))
    (by
      intro z hz
      change Ideal.Quotient.mk (ispIdealM M) (rvTraceRingHom M z) = 0
      have hle : ispIdeal P ≤ RingHom.ker ((Ideal.Quotient.mk (ispIdealM M)).comp (rvTraceRingHom M)) := by
        apply Ideal.span_le.mpr
        rintro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        change Ideal.Quotient.mk (ispIdealM M) (rvTraceRingHom M (rvPrincipalP P - 1)) = 0
        rw [rvPrincipalP_eq, RingHom.map_sub (rvTraceRingHom M),
          RingHom.map_sub (rvTraceRingHom M), RingHom.map_one (rvTraceRingHom M),
          rvTraceRingHom_of, rvTraceRingHom_of, rvTraceHom_class, rvTraceHom_class]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      exact hle hz)

@[simp] theorem rvQuotientTraceRingHom_mk (M : HenselianSubstructure P)
    (z : GammaGroundRVGrothendieckRing P.hc P.B_Γ) :
    rvQuotientTraceRingHom M (Ideal.Quotient.mk (ispIdeal P) z) =
      Ideal.Quotient.mk (ispIdealM M) (rvTraceRingHom M z) := rfl

theorem rvQuotientTraceRingHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (rvQuotientTraceRingHom M) := by
  intro q
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨w, rfl⟩ := rvTraceRingHom_surjective M z
  exact ⟨Ideal.Quotient.mk (ispIdeal P) w, rfl⟩

/-- **The `M`-constructible motivic integral `∫_M : K VF_M ≃+* K RV_M[*]/(P − 1)`**.

Defined by groupifying `traceVFPositiveIntegral M` and composing with the unmeasured relation
quotient equivalence `groupifiedUnmeasuredRelation (rvOneClassM M) (rvPositiveClassM M)`. -/
def traceVFIntegral (M : HenselianSubstructure P) :
    TraceVFGrothendieckRing M ≃+* TraceRVGrothendieckRing M ⧸ ispIdealM M :=
  (ringCompletionCongr (traceVFPositiveIntegral M)).trans
    (groupifiedUnmeasuredRelation (rvOneClassM M) (rvPositiveClassM M))

/-- Action of `∫_M` on lifted classes: `∫_M([𝕃U(M)]) = [U(M)] mod (P − 1)`. -/
@[simp] theorem traceVFIntegral_lift_class (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k) :
    traceVFIntegral M
        (Algebra.GrothendieckAddGroup.of
          (traceVFSemiringClass (M.vfTraceObj (gammaGroundObjectLiftFinite V)))) =
      Ideal.Quotient.mk (ispIdealM M)
        (Algebra.GrothendieckAddGroup.of (traceRVSemiringClass (M.rvTraceObj V))) := by
  change groupifiedUnmeasuredRelation (rvOneClassM M) (rvPositiveClassM M)
      (ringCompletionCongr (traceVFPositiveIntegral M)
        (Algebra.GrothendieckAddGroup.of
          (traceVFSemiringClass (M.vfTraceObj (gammaGroundObjectLiftFinite V))))) = _
  rw [ringCompletionCongr_of, traceVFPositiveIntegral_lift_class]
  exact Integral.groupifiedUnmeasuredRelation_generator (rvOneClassM M) (rvPositiveClassM M)
    (traceRVSemiringClass (M.rvTraceObj V))

/-- Action of `∫_M` on general lifted positive classes: `∫_M(of (𝕃_M x)) = of x mod (P − 1)`. -/
theorem traceVFIntegral_liftMapM (M : HenselianSubstructure P)
    (x : TraceRVPositiveSemiring M) :
    traceVFIntegral M (Algebra.GrothendieckAddGroup.of (liftMapM M x)) =
      Ideal.Quotient.mk (ispIdealM M) (Algebra.GrothendieckAddGroup.of x) := by
  change groupifiedUnmeasuredRelation (rvOneClassM M) (rvPositiveClassM M)
      (ringCompletionCongr (traceVFPositiveIntegral M)
        (Algebra.GrothendieckAddGroup.of (liftMapM M x))) = _
  have hpos : traceVFPositiveIntegral M (liftMapM M x) = (ispM M).mk' x :=
    (semiringIntegralFromKernel_characterization (liftMapM M) (liftMapM_surjective M) (ispM M)
      (Trace.ker_liftMapM_eq_ispM M) (liftMapM M x) x).mpr rfl
  rw [ringCompletionCongr_of, hpos]
  exact Integral.groupifiedUnmeasuredRelation_generator (rvOneClassM M) (rvPositiveClassM M) x

/-- **Left square of diagram (3.1)**: `∫_M ∘ (· / F_M) = (· / R_M) ∘ ∫`, showing that `∫` induces
`∫_M`.

Composing `traceVFIntegral M` with `vfTraceRingHom M` equals composing `rvQuotientTraceRingHom M`
with `theorem_2_4_vfIntegral P`. -/
theorem traceVFIntegral_commutes_with_vfIntegral (M : HenselianSubstructure P) :
    (traceVFIntegral M).toRingHom.comp (vfTraceRingHom M) =
      (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom := by
  let H := DiamondIntegral.Section5.completed18GroundLiftInput P.context P.hc
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro a
  obtain ⟨u, rfl⟩ := H.surjective a
  change traceVFIntegral M (vfTraceRingHom M (Algebra.GrothendieckAddGroup.of (liftMap P u))) =
    rvQuotientTraceRingHom M
      (theorem_2_4_vfIntegral P (Algebra.GrothendieckAddGroup.of (liftMap P u)))
  rw [vfTraceRingHom_of]
  have h1 : vfTraceHom M (liftMap P u) = liftMapM M (rvTraceHom M u) :=
    (RingHom.congr_fun (liftMapM_comp_rvTraceHom M) u).symm
  rw [h1, traceVFIntegral_liftMapM]
  have h2 : theorem_2_4_vfIntegral P (Algebra.GrothendieckAddGroup.of (liftMap P u)) =
      Ideal.Quotient.mk (ispIdeal P) (Algebra.GrothendieckAddGroup.of u) := by
    rw [← liftMapGroup_of P u]
    exact RingHom.congr_fun (theorem_2_4_vfIntegral_comp_liftMapGroup P)
      (Algebra.GrothendieckAddGroup.of u)
  rw [h2, rvQuotientTraceRingHom_mk, rvTraceRingHom_of]

/-- Uniqueness of the induced ring homomorphism `∫_M`: it is the unique ring homomorphism
making the left square of diagram (3.1) commute. -/
theorem traceVFIntegral_unique (M : HenselianSubstructure P)
    (f : TraceVFGrothendieckRing M →+* TraceRVGrothendieckRing M ⧸ ispIdealM M)
    (hf : f.comp (vfTraceRingHom M) =
      (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom) :
    f = (traceVFIntegral M).toRingHom := by
  apply RingHom.ext
  intro y
  obtain ⟨x, rfl⟩ := vfTraceRingHom_surjective M y
  exact (RingHom.congr_fun hf x).trans
    (RingHom.congr_fun (traceVFIntegral_commutes_with_vfIntegral M) x).symm

end IntegralDescent

/-! ### Part 7 · Why `S` cannot be taken to be `puR`: `t^{1/2} ∈ puR` is definable in `puR`
over `ℝ((t))` (via the ordering) but not in `U` and not QF-definable in `puR` -/

namespace Trace

section HalfMonodromy

local instance : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret

/-- Sign character `q ↦ (-1)^{(2q).num}` on `ℚ`, which is a multiplicative character on `½ℤ`,
trivial on `ℤ`, and takes value `-1` at `1/2`. -/
def halfSignQ (q : ℚ) : ℂ := (-1 : ℂ) ^ (2 * q).num

theorem halfSignQ_ne_zero (q : ℚ) : halfSignQ q ≠ 0 :=
  zpow_ne_zero _ (by norm_num)

theorem halfSignQ_mul_self (q : ℚ) : halfSignQ q * halfSignQ q = 1 := by
  rw [halfSignQ, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

theorem halfSignQ_div_two (k : ℤ) : halfSignQ ((k : ℚ) / 2) = (-1 : ℂ) ^ k := by
  have h : (2 : ℚ) * ((k : ℚ) / 2) = (k : ℚ) := by ring
  rw [halfSignQ, h, Rat.num_intCast]

theorem halfSignQ_int (z : ℤ) : halfSignQ (z : ℚ) = 1 := by
  have h : (z : ℚ) = ((2 * z : ℤ) : ℚ) / 2 := by push_cast; ring
  rw [h, halfSignQ_div_two, zpow_mul]
  norm_num

theorem halfSignQ_zero : halfSignQ 0 = 1 := by
  simpa only [Int.cast_zero] using halfSignQ_int 0

theorem halfSignQ_half : halfSignQ ((1 : ℚ) / 2) = -1 := by
  simpa only [Int.cast_one, zpow_one] using halfSignQ_div_two 1

theorem halfSignQ_add_of_half {q₁ q₂ : ℚ} (h₁ : ∃ k : ℤ, q₁ = (k : ℚ) / 2)
    (h₂ : ∃ k : ℤ, q₂ = (k : ℚ) / 2) :
    halfSignQ (q₁ + q₂) = halfSignQ q₁ * halfSignQ q₂ := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  have hsum : (k₁ : ℚ) / 2 + (k₂ : ℚ) / 2 = ((k₁ + k₂ : ℤ) : ℚ) / 2 := by push_cast; ring
  rw [hsum, halfSignQ_div_two, halfSignQ_div_two, halfSignQ_div_two,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

theorem halfSignQ_neg_of_half {q : ℚ} (hq : ∃ k : ℤ, q = (k : ℚ) / 2) :
    halfSignQ (-q) = (halfSignQ q)⁻¹ := by
  rcases hq with ⟨k, rfl⟩
  have hn : -((k : ℚ) / 2) = ((-k : ℤ) : ℚ) / 2 := by push_cast; ring
  rw [hn, halfSignQ_div_two, halfSignQ_div_two, zpow_neg]

/-- The intermediate subfield `ℂ((t^{1/2})) ⊆ ℂ⟨⟨t⟩⟩`. -/
def halfPuiseuxSubfield : Subfield ComplexPuiseux :=
  (laurentToPuiseux (k := ℂ) (n := 2) (by omega)).fieldRange

theorem mem_halfPuiseuxSubfield_iff (f : ComplexPuiseux) :
    f ∈ halfPuiseuxSubfield ↔ ∀ q : ℚ, f.val.coeff q ≠ 0 → ∃ k : ℤ, q = (k : ℚ) / 2 := by
  constructor
  · rintro ⟨g, rfl⟩ q hq
    have hmem := (laurentToRational_range_iff (k := ℂ) (n := 2) (by omega)
      (laurentToRational (k := ℂ) (n := 2) (by omega) g)).mp ⟨g, rfl⟩ hq
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, by simpa [rationalExponentMap] using hk.symm⟩
  · intro h
    have hmem : f.val ∈ (laurentToRational (k := ℂ) (n := 2) (by omega)).fieldRange := by
      rw [laurentToRational_range_iff]
      intro q hq
      obtain ⟨k, rfl⟩ := h q hq
      exact ⟨k, by simp [rationalExponentMap]⟩
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, Subtype.ext hg⟩

theorem complexLaurentInPuiseux_le_halfPuiseuxSubfield :
    complexLaurentInPuiseux ≤ halfPuiseuxSubfield := by
  rintro f ⟨g, rfl⟩
  rw [mem_halfPuiseuxSubfield_iff]
  intro q hq
  have hmem := (laurentToRational_range_iff (k := ℂ) (n := 1) (by omega)
    (laurentToRational (k := ℂ) (n := 1) (by omega) g)).mp ⟨g, rfl⟩ hq
  obtain ⟨z, hz⟩ := hmem
  refine ⟨2 * z, ?_⟩
  change (z : ℚ) / (1 : ℕ) = q at hz
  push_cast
  linarith

theorem puiseuxHalf_mem_halfPuiseuxSubfield :
    puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1 ∈ halfPuiseuxSubfield := by
  rw [mem_halfPuiseuxSubfield_iff]
  intro q hq
  rw [puiseuxMonomial_coe, HahnSeries.coeff_single] at hq
  split_ifs at hq with h
  · exact ⟨1, by linarith⟩
  · exact False.elim (hq rfl)

/-- Sign-twisting `HahnSeries ℚ ℂ` by `halfSignQ` on each exponent. -/
def halfTwistSeries (f : HahnSeries ℚ ℂ) : HahnSeries ℚ ℂ where
  coeff q := halfSignQ q * f.coeff q
  isPWO_support' := f.isPWO_support.mono fun q hq => by
    simp only [Function.mem_support, ne_eq, mul_eq_zero] at hq ⊢
    intro hf0
    exact hq (Or.inr hf0)

theorem halfTwistSeries_coeff (f : HahnSeries ℚ ℂ) (q : ℚ) :
    (halfTwistSeries f).coeff q = halfSignQ q * f.coeff q := rfl

theorem halfTwistSeries_zero : halfTwistSeries 0 = 0 := by
  ext q; simp only [halfTwistSeries_coeff, HahnSeries.coeff_zero, mul_zero]

theorem halfTwistSeries_support (f : HahnSeries ℚ ℂ) :
    (halfTwistSeries f).support = f.support := by
  ext q
  simp only [HahnSeries.mem_support, halfTwistSeries_coeff, ne_eq, mul_eq_zero,
    halfSignQ_ne_zero, false_or]

theorem halfTwistSeries_ne_zero {f : HahnSeries ℚ ℂ} (hf : f ≠ 0) :
    halfTwistSeries f ≠ 0 := by
  intro h0
  apply hf
  ext q
  have hq := congrArg (fun s : HahnSeries ℚ ℂ => s.coeff q) h0
  simp only [halfTwistSeries_coeff, HahnSeries.coeff_zero, mul_eq_zero,
    halfSignQ_ne_zero, false_or] at hq
  exact hq

theorem halfTwistSeries_orderTop (f : HahnSeries ℚ ℂ) :
    (halfTwistSeries f).orderTop = f.orderTop := by
  by_cases hf : f = 0
  · subst hf; rw [halfTwistSeries_zero]
  · have ht := halfTwistSeries_ne_zero hf
    have hsup := halfTwistSeries_support f
    have hne : f.support.Nonempty := HahnSeries.support_nonempty_iff.mpr hf
    have hne' : (halfTwistSeries f).support.Nonempty := HahnSeries.support_nonempty_iff.mpr ht
    rw [HahnSeries.orderTop_of_ne_zero ht, HahnSeries.orderTop_of_ne_zero hf]
    congr 1
    apply le_antisymm
    · exact (halfTwistSeries f).isPWO_support.isWF.min_le hne'
        (by rw [hsup]; exact f.isPWO_support.isWF.min_mem hne)
    · exact f.isPWO_support.isWF.min_le hne
        (by rw [← hsup]; exact (halfTwistSeries f).isPWO_support.isWF.min_mem hne')

theorem halfTwistSeries_order (f : HahnSeries ℚ ℂ) :
    (halfTwistSeries f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; rw [halfTwistSeries_zero]
  · have ht := halfTwistSeries_ne_zero hf
    have htop := halfTwistSeries_orderTop f
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht, ← HahnSeries.order_eq_orderTop_of_ne_zero hf] at htop
    exact WithTop.coe_injective htop

theorem halfTwistSeries_leadingCoeff (f : HahnSeries ℚ ℂ) :
    (halfTwistSeries f).leadingCoeff = halfSignQ f.order * f.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, halfTwistSeries_order,
    halfTwistSeries_coeff]

theorem halfTwistSeries_involutive (f : HahnSeries ℚ ℂ) :
    halfTwistSeries (halfTwistSeries f) = f := by
  ext q
  rw [halfTwistSeries_coeff, halfTwistSeries_coeff, ← mul_assoc, halfSignQ_mul_self, one_mul]

theorem halfTwistSeries_mem_halfPuiseuxSubfield {f : ComplexPuiseux} (hf : f ∈ halfPuiseuxSubfield) :
    ∃ g : ComplexPuiseux, g.val = halfTwistSeries f.val ∧ g ∈ halfPuiseuxSubfield := by
  have hmem : ∀ q : ℚ, (halfTwistSeries f.val).coeff q ≠ 0 → ∃ k : ℤ, q = (k : ℚ) / 2 := by
    intro q hq
    rw [halfTwistSeries_coeff] at hq
    exact (mem_halfPuiseuxSubfield_iff f).mp hf q (fun h0 => hq (by rw [h0, mul_zero]))
  have hrat : halfTwistSeries f.val ∈ (laurentToRational (k := ℂ) (n := 2) (by omega)).fieldRange := by
    rw [laurentToRational_range_iff]
    intro q hq
    obtain ⟨k, rfl⟩ := hmem q hq
    exact ⟨k, by simp [rationalExponentMap]⟩
  obtain ⟨s, hs⟩ := hrat
  exact ⟨laurentToPuiseux (k := ℂ) (n := 2) (by omega) s, hs, ⟨s, rfl⟩⟩

/-- Sign-twisting automorphism of the subfield `ℂ((t^{1/2}))`. -/
def halfTwistEquiv : halfPuiseuxSubfield ≃+* halfPuiseuxSubfield where
  toFun f :=
    ⟨Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield f.property),
      (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).2⟩
  invFun f :=
    ⟨Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield f.property),
      (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).2⟩
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext
    have h1 := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).1
    have h2 := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield
      (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).2)).1
    rw [h2, h1, halfTwistSeries_involutive]
  right_inv f := by
    apply Subtype.ext; apply Subtype.ext
    have h1 := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).1
    have h2 := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield
      (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).2)).1
    rw [h2, h1, halfTwistSeries_involutive]
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext
    have hfg := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield (f + g).property)).1
    have hf := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).1
    have hg := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield g.property)).1
    ext q
    change (Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield (f + g).property)).val.coeff q =
      (Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).val.coeff q +
        (Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield g.property)).val.coeff q
    rw [hfg, hf, hg, halfTwistSeries_coeff, halfTwistSeries_coeff, halfTwistSeries_coeff]
    change halfSignQ q * (f.val.val.coeff q + g.val.val.coeff q) = _
    ring
  map_mul' f g := by
    apply Subtype.ext; apply Subtype.ext
    have hfg := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield (f * g).property)).1
    have hf := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).1
    have hg := (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield g.property)).1
    ext q
    change (Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield (f * g).property)).val.coeff q =
      ((Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).val *
        (Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield g.property)).val).coeff q
    rw [hfg, halfTwistSeries_coeff]
    change halfSignQ q * (f.val.val * g.val.val).coeff q =
      ((Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).val *
        (Classical.choose (halfTwistSeries_mem_halfPuiseuxSubfield g.property)).val).coeff q
    rw [hf, hg, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun x hx => ?_
    · simp only [Finset.mem_antidiagonal, halfTwistSeries_support]
    · rw [Finset.mem_antidiagonal] at hx
      rcases hx with ⟨hx1, hx2, hsum⟩
      rw [halfTwistSeries_support] at hx1 hx2
      have h1 := (mem_halfPuiseuxSubfield_iff f.val).mp f.property x.1 hx1
      have h2 := (mem_halfPuiseuxSubfield_iff g.val).mp g.property x.2 hx2
      rw [← hsum, halfSignQ_add_of_half h1 h2, halfTwistSeries_coeff, halfTwistSeries_coeff]
      ring

theorem halfTwistEquiv_val (f : halfPuiseuxSubfield) :
    (halfTwistEquiv f).val.val = halfTwistSeries f.val.val :=
  (Classical.choose_spec (halfTwistSeries_mem_halfPuiseuxSubfield f.property)).1

theorem halfTwistEquiv_fixes_complexLaurent (f : ComplexPuiseux) (hf : f ∈ complexLaurentInPuiseux) :
    (halfTwistEquiv ⟨f, complexLaurentInPuiseux_le_halfPuiseuxSubfield hf⟩).val = f := by
  apply Subtype.ext
  rw [halfTwistEquiv_val]
  ext q
  rw [halfTwistSeries_coeff]
  by_cases hq : f.val.coeff q = 0
  · rw [hq, mul_zero]
  · obtain ⟨g, rfl⟩ := hf
    have hmem := (laurentToRational_range_iff (k := ℂ) (n := 1) (by omega)
      (laurentToRational (k := ℂ) (n := 1) (by omega) g)).mp ⟨g, rfl⟩ hq
    obtain ⟨z, hz⟩ := hmem
    have hqz : q = (z : ℚ) := by
      change (z : ℚ) / (1 : ℕ) = q at hz
      simpa using hz.symm
    rw [hqz, halfSignQ_int, one_mul]

theorem halfTwistEquiv_puiseuxHalf :
    (halfTwistEquiv ⟨puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1, puiseuxHalf_mem_halfPuiseuxSubfield⟩).val =
      -(puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1) := by
  apply Subtype.ext
  rw [halfTwistEquiv_val]
  ext q
  rw [halfTwistSeries_coeff]
  change halfSignQ q * (puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1 : HahnSeries ℚ ℂ).coeff q =
    -((puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1 : HahnSeries ℚ ℂ).coeff q)
  rw [puiseuxMonomial_coe, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h, halfSignQ_half]; ring
  · ring

/-- Carrier predicate for `halfCarrierSub`: `VF` elements lie in `ℂ((t^{1/2}))` and nonzero `RV`
elements have valuation in `½ℤ`. -/
def halfCarrierPred : PuiseuxOriginal.Carrier → Prop
  | Sum.inl f => f ∈ halfPuiseuxSubfield
  | Sum.inr none => True
  | Sum.inr (some u) => ∃ k : ℤ, u.1.toAdd = (k : ℚ) / 2

theorem halfCarrierPred_vfPart {x : PuiseuxOriginal.Carrier} (hx : halfCarrierPred x) :
    PuiseuxOriginal.vfPart x ∈ halfPuiseuxSubfield := by
  cases x with
  | inl f => exact hx
  | inr r => exact halfPuiseuxSubfield.zero_mem

theorem halfCarrierPred_rvPart {x : PuiseuxOriginal.Carrier} (hx : halfCarrierPred x) :
    halfCarrierPred (Sum.inr (PuiseuxOriginal.rvPart x)) := by
  cases x with
  | inl f => trivial
  | inr r => exact hx

/-- The `LRV`-substructure of `PuiseuxOriginal.Carrier` corresponding to `ℂ((t^{1/2}))` and
leading terms of half-integer valuation. -/
def halfCarrierSub : FirstOrder.Language.Substructure LRV PuiseuxOriginal.Carrier where
  carrier := {x | halfCarrierPred x}
  fun_mem := by
    intro n fn x hx
    change halfCarrierPred (if ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.argSort fn i) (x i) then
        PuiseuxOriginal.function fn x
      else @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.resSort fn))
    by_cases hs : ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.argSort fn i) (x i)
    · rw [ite_eq_left hs]
      cases fn with
      | vfZero => exact halfPuiseuxSubfield.zero_mem
      | vfOne => exact halfPuiseuxSubfield.one_mem
      | vfAdd =>
        exact halfPuiseuxSubfield.add_mem (halfCarrierPred_vfPart (hx 0)) (halfCarrierPred_vfPart (hx 1))
      | vfNeg =>
        exact halfPuiseuxSubfield.neg_mem (halfCarrierPred_vfPart (hx 0))
      | vfMul =>
        exact halfPuiseuxSubfield.mul_mem (halfCarrierPred_vfPart (hx 0)) (halfCarrierPred_vfPart (hx 1))
      | rvZero => trivial
      | rvOne => exact ⟨0, by simp⟩
      | rvMul =>
        have h0 := halfCarrierPred_rvPart (hx 0)
        have h1 := halfCarrierPred_rvPart (hx 1)
        change halfCarrierPred (Sum.inr (PuiseuxOriginal.rvMul (PuiseuxOriginal.rvPart (x 0)) (PuiseuxOriginal.rvPart (x 1))))
        cases hr0 : PuiseuxOriginal.rvPart (x 0) with
        | none => simp [PuiseuxOriginal.rvMul, halfCarrierPred]
        | some u0 =>
          cases hr1 : PuiseuxOriginal.rvPart (x 1) with
          | none => simp [PuiseuxOriginal.rvMul, halfCarrierPred]
          | some u1 =>
            rw [hr0] at h0; rw [hr1] at h1
            rcases h0 with ⟨k0, hk0⟩; rcases h1 with ⟨k1, hk1⟩
            refine ⟨k0 + k1, ?_⟩
            simp only [Prod.fst_mul, toAdd_mul, hk0, hk1]
            push_cast; ring
      | rvInv =>
        have h0 := halfCarrierPred_rvPart (hx 0)
        change halfCarrierPred (Sum.inr (PuiseuxOriginal.rvInv (PuiseuxOriginal.rvPart (x 0))))
        cases hr0 : PuiseuxOriginal.rvPart (x 0) with
        | none => simp [PuiseuxOriginal.rvInv, halfCarrierPred]
        | some u0 =>
          rw [hr0] at h0
          rcases h0 with ⟨k0, hk0⟩
          refine ⟨-k0, ?_⟩
          simp only [Prod.fst_inv, toAdd_inv, hk0]
          push_cast; ring
      | kAdd =>
        change halfCarrierPred (Sum.inr (PuiseuxOriginal.kAdd _ _))
        simp only [PuiseuxOriginal.kAdd]
        split_ifs
        · simp only [PuiseuxOriginal.residueLift]
          split_ifs
          · trivial
          · exact ⟨0, by simp⟩
        · trivial
      | kNeg =>
        change halfCarrierPred (Sum.inr (PuiseuxOriginal.kNeg _))
        simp only [PuiseuxOriginal.kNeg]
        split_ifs
        · simp only [PuiseuxOriginal.residueLift]
          split_ifs
          · trivial
          · exact ⟨0, by simp⟩
        · trivial
      | rvMap =>
        have h0 := halfCarrierPred_vfPart (hx 0)
        change halfCarrierPred (Sum.inr (PuiseuxOriginal.rvOfField (PuiseuxOriginal.vfPart (x 0))))
        by_cases hf0 : PuiseuxOriginal.vfPart (x 0) = 0
        · rw [hf0, PuiseuxOriginal.rvOfField_zero]; trivial
        · rw [PuiseuxOriginal.rvOfField, RVCalc.rv_of_ne hf0]
          have hcoeff : (PuiseuxOriginal.vfPart (x 0)).val.coeff (PuiseuxOriginal.vfPart (x 0)).val.order ≠ 0 := by
            rw [← HahnSeries.leadingCoeff_eq]
            exact HahnSeries.leadingCoeff_ne_zero.mpr (fun h => hf0 (Subtype.ext h))
          exact (mem_halfPuiseuxSubfield_iff _).mp h0 _ hcoeff
    · rw [ite_eq_right hs]
      cases Fn.resSort fn
      · exact halfPuiseuxSubfield.zero_mem
      · trivial

/-- Twisted action on `PuiseuxOriginal.RV`. -/
def halfTwistNormalRV (r : PuiseuxOriginal.RV) : PuiseuxOriginal.RV :=
  match r with
  | none => none
  | some u => some (u.1, u.2 * Units.mk0 (halfSignQ u.1.toAdd) (halfSignQ_ne_zero _))

theorem halfTwistNormalRV_involutive (r : PuiseuxOriginal.RV) :
    halfTwistNormalRV (halfTwistNormalRV r) = r := by
  cases r with
  | none => rfl
  | some u =>
    simp only [halfTwistNormalRV]
    congr 1
    apply Prod.ext
    · rfl
    · apply Units.ext
      simp only [Units.val_mul, Units.val_mk0, mul_assoc, halfSignQ_mul_self, mul_one]

theorem halfTwistNormalRV_value (r : PuiseuxOriginal.RV) :
    PuiseuxOriginal.value (halfTwistNormalRV r) = PuiseuxOriginal.value r := by
  cases r <;> rfl

theorem halfTwistNormalRV_inResidue (r : PuiseuxOriginal.RV) :
    PuiseuxOriginal.inResidue (halfTwistNormalRV r) ↔ PuiseuxOriginal.inResidue r := by
  cases r <;> rfl

theorem halfTwistNormalRV_residue (r : PuiseuxOriginal.RV) :
    PuiseuxOriginal.residue (halfTwistNormalRV r) = PuiseuxOriginal.residue r := by
  cases r with
  | none => rfl
  | some u =>
    change (if u.1 = 1 then (u.2 : ℂ) * halfSignQ u.1.toAdd else 0) =
      if u.1 = 1 then (u.2 : ℂ) else 0
    split_ifs with h
    · rw [h, toAdd_one, halfSignQ_zero, mul_one]
    · rfl

theorem halfTwistNormalRV_residueLift (c : ℂ) :
    halfTwistNormalRV (PuiseuxOriginal.residueLift c) = PuiseuxOriginal.residueLift c := by
  simp only [PuiseuxOriginal.residueLift]
  split_ifs
  · rfl
  · simp only [halfTwistNormalRV]
    congr 1
    apply Prod.ext
    · rfl
    · apply Units.ext
      simp only [Units.val_mul, Units.val_mk0, toAdd_one, halfSignQ_zero, mul_one]

theorem halfTwistNormalRV_rvOfField (f : halfPuiseuxSubfield) :
    halfTwistNormalRV (PuiseuxOriginal.rvOfField f.val) =
      PuiseuxOriginal.rvOfField (halfTwistEquiv f).val := by
  by_cases hf : f.val = 0
  · have ht : (halfTwistEquiv f).val = 0 := by
      have h0 : f = 0 := Subtype.ext hf
      rw [h0, map_zero]; rfl
    rw [hf, ht, PuiseuxOriginal.rvOfField_zero]; rfl
  · have ht : (halfTwistEquiv f).val ≠ 0 := by
      intro h0
      have hf0 : halfTwistEquiv f = 0 := Subtype.ext h0
      exact hf (congrArg Subtype.val ((map_eq_zero_iff halfTwistEquiv (EquivLike.injective _)).mp hf0))
    rw [PuiseuxOriginal.rvOfField, PuiseuxOriginal.rvOfField, RVCalc.rv_of_ne hf, RVCalc.rv_of_ne ht]
    change some _ = some _
    congr 1
    apply Prod.ext
    · change Multiplicative.ofAdd f.val.val.order = Multiplicative.ofAdd (halfTwistEquiv f).val.val.order
      rw [halfTwistEquiv_val, halfTwistSeries_order]
    · apply Units.ext
      change (f.val.val.leadingCoeff : ℂ) * halfSignQ f.val.val.order =
        (halfTwistEquiv f).val.val.leadingCoeff
      rw [halfTwistEquiv_val, halfTwistSeries_leadingCoeff, mul_comm]

/-- Underlying carrier-level bijection of `halfMonodromyEquiv`. -/
def halfMonodromyFun (x : halfCarrierSub) : halfCarrierSub :=
  match x with
  | ⟨Sum.inl f, hf⟩ => ⟨Sum.inl (halfTwistEquiv ⟨f, hf⟩).val, (halfTwistEquiv ⟨f, hf⟩).property⟩
  | ⟨Sum.inr r, hr⟩ =>
    ⟨Sum.inr (halfTwistNormalRV r), by
      cases r with
      | none => trivial
      | some u => exact hr⟩

theorem halfMonodromyFun_involutive : Function.Involutive halfMonodromyFun := by
  rintro ⟨x, hx⟩
  cases x with
  | inl f =>
    apply Subtype.ext
    exact congrArg Sum.inl (congrArg Subtype.val (halfTwistEquiv.left_inv ⟨f, hx⟩))
  | inr r =>
    apply Subtype.ext
    exact congrArg Sum.inr (halfTwistNormalRV_involutive r)

theorem halfMonodromyFun_vfPart (x : halfCarrierSub) :
    PuiseuxOriginal.vfPart (halfMonodromyFun x).val =
      (halfTwistEquiv ⟨PuiseuxOriginal.vfPart x.val, halfCarrierPred_vfPart x.property⟩).val := by
  rcases x with ⟨x, hx⟩
  cases x with
  | inl f => rfl
  | inr r =>
    change 0 = (halfTwistEquiv 0).val
    rw [map_zero]; rfl

theorem halfMonodromyFun_rvPart (x : halfCarrierSub) :
    PuiseuxOriginal.rvPart (halfMonodromyFun x).val =
      halfTwistNormalRV (PuiseuxOriginal.rvPart x.val) := by
  rcases x with ⟨x, hx⟩
  cases x <;> rfl

theorem halfMonodromyFun_inVF (x : halfCarrierSub) :
    PuiseuxOriginal.inVF (halfMonodromyFun x).val ↔ PuiseuxOriginal.inVF x.val := by
  rcases x with ⟨x, hx⟩
  cases x <;> rfl

theorem halfMonodromyFun_sort (s : SortTag) (x : halfCarrierSub) :
    @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret s (halfMonodromyFun x).val ↔
      @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret s x.val := by
  cases s
  · exact halfMonodromyFun_inVF x
  · exact not_congr (halfMonodromyFun_inVF x)

theorem halfMonodromyFun_rvMul {r₀ r₁ : PuiseuxOriginal.RV}
    (h0 : halfCarrierPred (Sum.inr r₀)) (h1 : halfCarrierPred (Sum.inr r₁)) :
    halfTwistNormalRV (PuiseuxOriginal.rvMul r₀ r₁) =
      PuiseuxOriginal.rvMul (halfTwistNormalRV r₀) (halfTwistNormalRV r₁) := by
  cases r₀ with
  | none => rfl
  | some u0 =>
    cases r₁ with
    | none => rfl
    | some u1 =>
      simp only [PuiseuxOriginal.rvMul, halfTwistNormalRV]
      congr 1
      apply Prod.ext
      · rfl
      · apply Units.ext
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Units.val_mul, Units.val_mk0]
        rw [halfSignQ_add_of_half h0 h1]
        ring

theorem halfMonodromyFun_rvInv {r₀ : PuiseuxOriginal.RV}
    (h0 : halfCarrierPred (Sum.inr r₀)) :
    halfTwistNormalRV (PuiseuxOriginal.rvInv r₀) =
      PuiseuxOriginal.rvInv (halfTwistNormalRV r₀) := by
  cases r₀ with
  | none => rfl
  | some u0 =>
    simp only [PuiseuxOriginal.rvInv, halfTwistNormalRV]
    congr 1
    apply Prod.ext
    · rfl
    · apply Units.ext
      simp only [Prod.fst_inv, Prod.snd_inv, toAdd_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0, mul_inv]
      rw [halfSignQ_neg_of_half h0]

/-- The monodromy `LRV`-automorphism of `halfCarrierSub`, fixing `ℂ((t))` (hence `ℝ((t))`)
pointwise and sending `t^{1/2} ↦ -t^{1/2}`. -/
def halfMonodromyEquiv : halfCarrierSub ≃[LRV] halfCarrierSub := by
  refine FirstOrder.Language.Equiv.mk
    (Equiv.ofBijective halfMonodromyFun halfMonodromyFun_involutive.bijective) ?_ ?_
  · intro n fn x
    apply Subtype.ext
    change (halfMonodromyFun ⟨if ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.argSort fn i) (x i).val then
          PuiseuxOriginal.function fn (fun i => (x i).val)
        else @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.resSort fn), _⟩).val =
      if ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.argSort fn i) (halfMonodromyFun (x i)).val then
        PuiseuxOriginal.function fn (fun i => (halfMonodromyFun (x i)).val)
      else @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.resSort fn)
    by_cases hs : ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.argSort fn i) (x i).val
    · have hs' : ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.argSort fn i) (halfMonodromyFun (x i)).val :=
        fun i => (halfMonodromyFun_sort _ _).mpr (hs i)
      rw [ite_eq_left hs']
      simp only [hs]
      cases fn with
      | vfZero =>
        change Sum.inl (halfTwistEquiv 0).val = Sum.inl 0
        rw [map_zero]; rfl
      | vfOne =>
        change Sum.inl (halfTwistEquiv 1).val = Sum.inl 1
        rw [map_one]; rfl
      | vfAdd =>
        change Sum.inl (halfTwistEquiv (⟨PuiseuxOriginal.vfPart (x 0).val, halfCarrierPred_vfPart (x 0).property⟩ +
            ⟨PuiseuxOriginal.vfPart (x 1).val, halfCarrierPred_vfPart (x 1).property⟩)).val =
          Sum.inl (PuiseuxOriginal.vfPart (halfMonodromyFun (x 0)).val + PuiseuxOriginal.vfPart (halfMonodromyFun (x 1)).val)
        rw [map_add, halfMonodromyFun_vfPart, halfMonodromyFun_vfPart]; rfl
      | vfNeg =>
        change Sum.inl (halfTwistEquiv (-⟨PuiseuxOriginal.vfPart (x 0).val, halfCarrierPred_vfPart (x 0).property⟩)).val =
          Sum.inl (-PuiseuxOriginal.vfPart (halfMonodromyFun (x 0)).val)
        rw [map_neg, halfMonodromyFun_vfPart]; rfl
      | vfMul =>
        change Sum.inl (halfTwistEquiv (⟨PuiseuxOriginal.vfPart (x 0).val, halfCarrierPred_vfPart (x 0).property⟩ *
            ⟨PuiseuxOriginal.vfPart (x 1).val, halfCarrierPred_vfPart (x 1).property⟩)).val =
          Sum.inl (PuiseuxOriginal.vfPart (halfMonodromyFun (x 0)).val * PuiseuxOriginal.vfPart (halfMonodromyFun (x 1)).val)
        rw [map_mul, halfMonodromyFun_vfPart, halfMonodromyFun_vfPart]; rfl
      | rvZero => rfl
      | rvOne =>
        change Sum.inr (halfTwistNormalRV (some 1)) = Sum.inr (some 1)
        simp only [halfTwistNormalRV]
        congr 2; apply Prod.ext; · rfl
        · apply Units.ext
          simp only [Prod.fst_one, toAdd_one, halfSignQ_zero, Units.val_mul, Units.val_mk0, mul_one]
      | rvMul =>
        change Sum.inr (halfTwistNormalRV (PuiseuxOriginal.rvMul (PuiseuxOriginal.rvPart (x 0).val) (PuiseuxOriginal.rvPart (x 1).val))) =
          Sum.inr (PuiseuxOriginal.rvMul (PuiseuxOriginal.rvPart (halfMonodromyFun (x 0)).val) (PuiseuxOriginal.rvPart (halfMonodromyFun (x 1)).val))
        rw [halfMonodromyFun_rvPart, halfMonodromyFun_rvPart]
        exact congrArg Sum.inr (halfMonodromyFun_rvMul (halfCarrierPred_rvPart (x 0).property) (halfCarrierPred_rvPart (x 1).property))
      | rvInv =>
        change Sum.inr (halfTwistNormalRV (PuiseuxOriginal.rvInv (PuiseuxOriginal.rvPart (x 0).val))) =
          Sum.inr (PuiseuxOriginal.rvInv (PuiseuxOriginal.rvPart (halfMonodromyFun (x 0)).val))
        rw [halfMonodromyFun_rvPart]
        exact congrArg Sum.inr (halfMonodromyFun_rvInv (halfCarrierPred_rvPart (x 0).property))
      | kAdd =>
        change Sum.inr (halfTwistNormalRV (PuiseuxOriginal.kAdd (PuiseuxOriginal.rvPart (x 0).val) (PuiseuxOriginal.rvPart (x 1).val))) =
          Sum.inr (PuiseuxOriginal.kAdd (PuiseuxOriginal.rvPart (halfMonodromyFun (x 0)).val) (PuiseuxOriginal.rvPart (halfMonodromyFun (x 1)).val))
        rw [halfMonodromyFun_rvPart, halfMonodromyFun_rvPart]
        simp only [PuiseuxOriginal.kAdd, halfTwistNormalRV_inResidue, halfTwistNormalRV_residue]
        split_ifs
        · exact congrArg Sum.inr (halfTwistNormalRV_residueLift _)
        · rfl
      | kNeg =>
        change Sum.inr (halfTwistNormalRV (PuiseuxOriginal.kNeg (PuiseuxOriginal.rvPart (x 0).val))) =
          Sum.inr (PuiseuxOriginal.kNeg (PuiseuxOriginal.rvPart (halfMonodromyFun (x 0)).val))
        rw [halfMonodromyFun_rvPart]
        simp only [PuiseuxOriginal.kNeg, halfTwistNormalRV_inResidue, halfTwistNormalRV_residue]
        split_ifs
        · exact congrArg Sum.inr (halfTwistNormalRV_residueLift _)
        · rfl
      | rvMap =>
        change Sum.inr (halfTwistNormalRV (PuiseuxOriginal.rvOfField (PuiseuxOriginal.vfPart (x 0).val))) =
          Sum.inr (PuiseuxOriginal.rvOfField (PuiseuxOriginal.vfPart (halfMonodromyFun (x 0)).val))
        rw [halfMonodromyFun_vfPart]
        exact congrArg Sum.inr (halfTwistNormalRV_rvOfField ⟨PuiseuxOriginal.vfPart (x 0).val, halfCarrierPred_vfPart (x 0).property⟩)
    · have hs' : ¬ ∀ i, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret (Fn.argSort fn i) (halfMonodromyFun (x i)).val :=
        fun h => hs (fun i => (halfMonodromyFun_sort _ _).mp (h i))
      rw [ite_eq_right hs']
      simp only [hs, ↓reduceIte]
      have hzero : ∀ (s : SortTag) (hz : @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret s ∈ halfCarrierSub),
          (halfMonodromyFun ⟨@CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret s, hz⟩).val =
            @CanonicalStructure.sortZero PuiseuxOriginal.Carrier PuiseuxOriginal.interpret s := by
        intro s
        cases s
        · intro _
          change Sum.inl (halfTwistEquiv 0).val = Sum.inl 0
          rw [map_zero]; rfl
        · intro _; rfl
      exact hzero (Fn.resSort fn) _
  · intro n rel x
    cases rel with
    | memVF => exact halfMonodromyFun_inVF (x 0)
    | memRV => exact not_congr (halfMonodromyFun_inVF (x 0))
    | memUnits =>
      change PuiseuxOriginal.relation .memUnits (fun i => (halfMonodromyFun (x i)).val) ↔
        PuiseuxOriginal.relation .memUnits (fun i => (x i).val)
      simp only [PuiseuxOriginal.relation, halfMonodromyFun_inVF, halfMonodromyFun_rvPart]
      cases PuiseuxOriginal.rvPart (x 0).val <;> simp [halfTwistNormalRV, PuiseuxOriginal.value]
    | rvLe =>
      change ((∀ i : Fin 2, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .rv (halfMonodromyFun (x i)).val) ∧
          PuiseuxOriginal.relation .rvLe (fun i => (halfMonodromyFun (x i)).val)) ↔
        (∀ i : Fin 2, @sortEval PuiseuxOriginal.Carrier PuiseuxOriginal.interpret .rv (x i).val) ∧
          PuiseuxOriginal.relation .rvLe (fun i => (x i).val)
      refine and_congr (forall_congr' fun i => halfMonodromyFun_sort .rv (x i)) ?_
      simp only [PuiseuxOriginal.relation, halfMonodromyFun_inVF, halfMonodromyFun_rvPart,
        halfTwistNormalRV_value]

theorem halfMonodromyEquiv_fixes_complexLaurent_inl (f : ComplexPuiseux)
    (hf : f ∈ complexLaurentInPuiseux) :
    (halfMonodromyEquiv ⟨Sum.inl f, complexLaurentInPuiseux_le_halfPuiseuxSubfield hf⟩).val = Sum.inl f :=
  congrArg Sum.inl (halfTwistEquiv_fixes_complexLaurent f hf)

theorem halfMonodromyEquiv_fixes_complexLaurent_rv (f : ComplexPuiseux)
    (hf : f ∈ complexLaurentInPuiseux) :
    ∀ hr : Sum.inr (PuiseuxOriginal.rvOfField f) ∈ halfCarrierSub,
      (halfMonodromyEquiv ⟨Sum.inr (PuiseuxOriginal.rvOfField f), hr⟩).val =
        Sum.inr (PuiseuxOriginal.rvOfField f) := by
  intro hr
  change Sum.inr (halfTwistNormalRV (PuiseuxOriginal.rvOfField f)) = Sum.inr (PuiseuxOriginal.rvOfField f)
  rw [halfTwistNormalRV_rvOfField ⟨f, complexLaurentInPuiseux_le_halfPuiseuxSubfield hf⟩,
    halfTwistEquiv_fixes_complexLaurent f hf]

end HalfMonodromy

end Trace

section RealPuiseuxNonQFDefinability

/-- The positive square root `t^{1/2}` inside `VF A.N`, belonging to `puR = ℝ⟨⟨t⟩⟩`. -/
def ambientRealPuiseuxHalf (A : PuiseuxAmbient) : VF A.N :=
  ambientRealPuiseuxHom A (puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1)

theorem ambientRealPuiseuxHalf_mem_realPuiseux (A : PuiseuxAmbient) :
    ambientRealPuiseuxHalf A ∈ ambientRealPuiseuxSubfield A :=
  ⟨puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1, rfl⟩

theorem ambientRealPuiseuxHalf_not_mem_realLaurent (A : PuiseuxAmbient) :
    ambientRealPuiseuxHalf A ∉ ambientRealLaurentSubfield A := by
  rintro ⟨g, hg⟩
  have h1 : realPuiseuxToComplexPuiseux (puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1) =
      realLaurentToComplexPuiseux g :=
    (ambientComplexPuiseuxHom A).injective hg.symm
  rw [realPuiseuxToComplexPuiseux, RealGround.puiseuxMapRingHom_single Complex.ofRealHom,
    map_one] at h1
  have hC : puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1 ∈ complexLaurentInPuiseux :=
    realLaurentInPuiseux_le_complexLaurentInPuiseux ⟨g, h1.symm⟩
  obtain ⟨f, hf⟩ := hC
  have hhalf := congrArg (fun s : ComplexPuiseux => (s : HahnSeries ℚ ℂ).coeff ((1 : ℚ) / 2)) hf
  have hnot : ((1 : ℚ) / 2) ∉ Set.range (rationalExponentMap 1) := by
    rintro ⟨z, hz⟩
    change (z : ℚ) / (1 : ℕ) = (1 : ℚ) / 2 at hz
    simp only [Nat.cast_one, div_one] at hz
    have h2 : (2 * z : ℚ) = 1 := by linarith
    have h2z : (2 * z : ℤ) = 1 := by exact_mod_cast h2
    omega
  have hlhs : ((laurentToPuiseux (k := ℂ) (n := 1) (by omega) f : ComplexPuiseux) :
      HahnSeries ℚ ℂ).coeff ((1 : ℚ) / 2) = 0 :=
    HahnSeries.embDomain_of_notMem_range hnot
  have hrhs : (puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1 : HahnSeries ℚ ℂ).coeff ((1 : ℚ) / 2) = 1 := by
    rw [puiseuxMonomial_coe]; exact HahnSeries.coeff_single_same _ _
  rw [hlhs, hrhs] at hhalf
  exact zero_ne_one hhalf

/-- **Definability of `t^{1/2}` over `ℝ((t))` in `puR` (using squares / the ordering)**.

An element `x ∈ ambientRealPuiseuxSubfield A` equals `ambientRealPuiseuxHalf A` if and only if
`x ^ 2 = (realLaurentKummerGround A).uniformizer.val` and `x` is a square in
`ambientRealPuiseuxSubfield A`. -/
theorem realPuiseux_half_definable_in_realPuiseux (A : PuiseuxAmbient)
    (x : ambientRealPuiseuxSubfield A) :
    (x.val ^ 2 = (realLaurentKummerGround A).uniformizer.val ∧
      ∃ y : ambientRealPuiseuxSubfield A, y.val ^ 2 = x.val) ↔
      x.val = ambientRealPuiseuxHalf A := by
  obtain ⟨r, hr⟩ := x.property
  have ht : (realLaurentKummerGround A).uniformizer.val =
      ambientRealPuiseuxHom A (puiseuxMonomial 1 1) := by
    have h1 : realLaurentToComplexPuiseux (HahnSeries.single (1 : ℤ) (1 : ℝ)) =
        realPuiseuxToComplexPuiseux (puiseuxMonomial 1 1) := by
      apply Subtype.ext
      have hmap : realLaurentToComplexLaurent (HahnSeries.single (1 : ℤ) (1 : ℝ)) =
          HahnSeries.single (1 : ℤ) (1 : ℂ) := by
        ext k
        simp only [realLaurentToComplexLaurent, RealGround.hahnMapRingHom_coeff,
          HahnSeries.coeff_single, Complex.ofRealHom_eq_coe]
        split_ifs <;> simp
      have hmap2 : (realPuiseuxToComplexPuiseux (puiseuxMonomial 1 1)).val =
          HahnSeries.single (1 : ℚ) (1 : ℂ) := by
        ext q
        simp only [realPuiseuxToComplexPuiseux, RealGround.puiseuxMapRingHom_coeff,
          puiseuxMonomial_coe, HahnSeries.coeff_single, Complex.ofRealHom_eq_coe]
        split_ifs <;> simp
      rw [hmap2]
      change (laurentToRational (k := ℂ) (n := 1) (by omega)
        (realLaurentToComplexLaurent (HahnSeries.single (1 : ℤ) (1 : ℝ)))) = _
      rw [hmap]
      unfold laurentToRational
      change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ℂ)) = HahnSeries.single (1 : ℚ) (1 : ℂ)
      rw [HahnSeries.embDomain_single]
      congr 2
      change ((1 : ℤ) : ℚ) / (1 : ℕ) = 1
      norm_num
    change ambientComplexPuiseuxHom A (realLaurentToComplexPuiseux (HahnSeries.single 1 1)) =
      ambientComplexPuiseuxHom A (realPuiseuxToComplexPuiseux (puiseuxMonomial 1 1))
    rw [h1]
  let halfR : RealPuiseux := puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1
  have hroot_sq : halfR ^ 2 = puiseuxMonomial 1 1 := by
    apply Subtype.ext
    rw [sq]
    change (HahnSeries.single ((1 : ℚ) / 2) (1 : ℝ)) * (HahnSeries.single ((1 : ℚ) / 2) (1 : ℝ)) =
      HahnSeries.single 1 1
    rw [HahnSeries.single_mul_single]
    congr 1 <;> norm_num
  have hhalf_lc : (halfR : HahnSeries ℚ ℝ).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, puiseuxMonomial_coe,
      HahnSeries.order_single (by norm_num : (1 : ℝ) ≠ 0), HahnSeries.coeff_single_same]
  have hroot_nonneg : Trace.realPuiseuxNonneg halfR := Or.inr (by rw [hhalf_lc]; norm_num)
  constructor
  · rintro ⟨hsq, ⟨y, hy⟩⟩
    obtain ⟨s, hs⟩ := y.property
    have hr_sq : r ^ 2 = halfR ^ 2 := by
      apply (ambientRealPuiseuxHom A).injective
      rw [map_pow, hr, hsq, ht, ← hroot_sq]
    have hrs : r = halfR ∨ r = -halfR := sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq
    rcases hrs with rfl | rfl
    · exact hr.symm
    · have hysq : s ^ 2 = -halfR := by
        apply (ambientRealPuiseuxHom A).injective
        rw [map_pow, hs, hy, ← hr]
      have hnn : Trace.realPuiseuxNonneg (-halfR) :=
        (Trace.realPuiseux_isSquare_iff_nonneg _).mp ⟨s, hysq⟩
      rcases hnn with h0 | hpos
      · have h0' : (halfR : HahnSeries ℚ ℝ).coeff ((1 : ℚ) / 2) = 0 := by
          have := congrArg (fun f : RealPuiseux => (f : HahnSeries ℚ ℝ).coeff ((1 : ℚ) / 2)) h0
          simpa using this
        rw [puiseuxMonomial_coe, HahnSeries.coeff_single_same] at h0'
        exact False.elim (one_ne_zero h0')
      · have hlc : ((-halfR : RealPuiseux) : HahnSeries ℚ ℝ).leadingCoeff = -1 := by
          change (-((halfR : HahnSeries ℚ ℝ))).leadingCoeff = -1
          rw [HahnSeries.leadingCoeff_neg, hhalf_lc]
        linarith
  · intro hx
    have hreq : r = halfR := (ambientRealPuiseuxHom A).injective (hr.trans hx)
    subst hreq
    refine ⟨?_, ?_⟩
    · rw [hx, ambientRealPuiseuxHalf, ← map_pow, hroot_sq, ht]
    · obtain ⟨s, hs⟩ := (Trace.realPuiseux_isSquare_iff_nonneg _).mpr hroot_nonneg
      refine ⟨⟨ambientRealPuiseuxHom A s, ⟨s, rfl⟩⟩, ?_⟩
      rw [← map_pow, hs, hr]

/-- **`t^{1/2} ∈ puR` is NOT definable over `ℝ((t))` in `U`**.

In any `PuiseuxAmbient` `A`, `ambientRealPuiseuxHalf A` does not belong to the definable closure
of `(realLaurentKummerGround A).S` in `A.N`. -/
theorem realPuiseux_half_not_definable_in_U (A : PuiseuxAmbient) :
    (ambientRealPuiseuxHalf A).val ∉
      definableClosure ((realLaurentKummerGround A).S : Set A.N) := by
  have hS : ((realLaurentKummerGround A).S : Set A.N) =
      (vfFieldSubstructure A.hc (ambientRealLaurentSubfield A) : Set A.N) :=
    congrArg SetLike.coe (realLaurentKummerGround_S A)
  rw [hS, RealGround.ambientRealLaurent_dcl_closed A]
  intro hmem
  exact ambientRealPuiseuxHalf_not_mem_realLaurent A
    (((vfFieldSubstructureBase A.hc (ambientRealLaurentSubfield A)).mem_iff _).mpr hmem)

/-- **`t^{1/2} ∈ puR` is NOT quantifier-free definable over `ℝ((t))` in `puR`**.

For any `PuiseuxAmbient` `A`, no quantifier-free `LRV`-formula `φ` with parameters in
`(realLaurentKummerGround A).S` defines `{ambientRealPuiseuxHalf A}` inside
`realPuiseuxHenselianSubstructure A`. -/
theorem realPuiseux_half_not_qf_definable_in_realPuiseux (A : PuiseuxAmbient)
    (φ : LRV.BoundedFormula ((realLaurentKummerGround A).S : Set A.N) 1) (hQF : φ.IsQF) :
    ¬ (∀ x : (realPuiseuxHenselianSubstructure A).sub,
        φ.Realize (fun p => ⟨p.val, (realPuiseuxHenselianSubstructure A).S_subset p.property⟩) ![x] ↔
          x.val = (ambientRealPuiseuxHalf A).val) := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  intro hdef
  let M := realPuiseuxHenselianSubstructure A
  let embHalf : Trace.halfCarrierSub ↪[LRV] A.N := A.e.toEmbedding.comp Trace.halfCarrierSub.subtype
  have hparam : ∀ p : ((realLaurentKummerGround A).S : Set A.N),
      ∃ c : Trace.halfCarrierSub, embHalf c = p.val ∧ Trace.halfMonodromyEquiv c = c := by
    intro p
    have hSeq : ((realLaurentKummerGround A).S : Set A.N) =
        (vfFieldSubstructure A.hc (ambientRealLaurentSubfield A) : Set A.N) :=
      congrArg SetLike.coe (realLaurentKummerGround_S A)
    have hp : p.val ∈ vfFieldSubstructure A.hc (ambientRealLaurentSubfield A) :=
      Trace.mem_of_eq hSeq p.property
    rcases hp with ⟨a, ha, hae⟩ | ⟨a, ha, hae⟩
    · obtain ⟨g, rfl⟩ := ha
      let f := realLaurentToComplexPuiseux g
      have hf : f ∈ complexLaurentInPuiseux := realLaurentInPuiseux_le_complexLaurentInPuiseux ⟨g, rfl⟩
      refine ⟨⟨Sum.inl f, Trace.complexLaurentInPuiseux_le_halfPuiseuxSubfield hf⟩, ?_, ?_⟩
      · exact hae
      · exact Subtype.ext (Trace.halfMonodromyEquiv_fixes_complexLaurent_inl f hf)
    · rcases ha with ⟨x, ⟨g, rfl⟩, rfl⟩
      let f := realLaurentToComplexPuiseux g
      have hf : f ∈ complexLaurentInPuiseux := realLaurentInPuiseux_le_complexLaurentInPuiseux ⟨g, rfl⟩
      have hrv_mem : Sum.inr (PuiseuxOriginal.rvOfField f) ∈ Trace.halfCarrierSub := by
        by_cases h0 : f = 0
        · rw [h0, PuiseuxOriginal.rvOfField_zero]; trivial
        · rw [PuiseuxOriginal.rvOfField, RVCalc.rv_of_ne h0]
          have hc : f.val.coeff f.val.order ≠ 0 := by
            rw [← HahnSeries.leadingCoeff_eq]
            exact HahnSeries.leadingCoeff_ne_zero.mpr (fun h => h0 (Subtype.ext h))
          exact (Trace.mem_halfPuiseuxSubfield_iff f).mp
            (Trace.complexLaurentInPuiseux_le_halfPuiseuxSubfield hf) f.val.order hc
      refine ⟨⟨Sum.inr (PuiseuxOriginal.rvOfField f), hrv_mem⟩, ?_, ?_⟩
      · change A.e (Sum.inr (PuiseuxOriginal.rvOfField f)) = p.val
        rw [← hae]
        exact (ambientPuiseux_rv_val A.e f).symm
      · exact Subtype.ext (Trace.halfMonodromyEquiv_fixes_complexLaurent_rv f hf hrv_mem)
  let vp : ((realLaurentKummerGround A).S : Set A.N) → Trace.halfCarrierSub :=
    fun p => Classical.choose (hparam p)
  have hvp_emb : embHalf ∘ vp = fun p => p.val :=
    funext fun p => (Classical.choose_spec (hparam p)).1
  have hvp_fix : Trace.halfMonodromyEquiv ∘ vp = vp :=
    funext fun p => (Classical.choose_spec (hparam p)).2
  let cPos : Trace.halfCarrierSub :=
    ⟨Sum.inl (puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1), Trace.puiseuxHalf_mem_halfPuiseuxSubfield⟩
  let cNeg : Trace.halfCarrierSub := Trace.halfMonodromyEquiv cPos
  have hcPos_emb : embHalf cPos = (ambientRealPuiseuxHalf A).val := by
    change A.e (Sum.inl (puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1)) =
      (ambientComplexPuiseuxHom A (realPuiseuxToComplexPuiseux (puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1))).val
    rw [realPuiseuxToComplexPuiseux, RealGround.puiseuxMapRingHom_single Complex.ofRealHom, map_one]
    rfl
  have hcNeg_val : cNeg.val = Sum.inl (-(puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1)) :=
    congrArg Sum.inl Trace.halfTwistEquiv_puiseuxHalf
  have hcNeg_emb : embHalf cNeg = (-(ambientRealPuiseuxHalf A)).val := by
    change A.e cNeg.val = (-(ambientRealPuiseuxHalf A)).val
    rw [hcNeg_val, ambientRealPuiseuxHalf, ← map_neg]
    change A.e (Sum.inl (-(puiseuxMonomial (k := ℂ) ((1 : ℚ) / 2) 1))) =
      (ambientComplexPuiseuxHom A (realPuiseuxToComplexPuiseux (-(puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1)))).val
    rw [map_neg, realPuiseuxToComplexPuiseux,
      RealGround.puiseuxMapRingHom_single Complex.ofRealHom, map_one]
    rfl
  let xPos : M.sub := ⟨(ambientRealPuiseuxHalf A).val,
    (M.fieldBase.mem_iff _).mp (ambientRealPuiseuxHalf_mem_realPuiseux A)⟩
  let xNeg : M.sub := ⟨(-(ambientRealPuiseuxHalf A)).val,
    (M.fieldBase.mem_iff _).mp ((ambientRealPuiseuxSubfield A).neg_mem
      (ambientRealPuiseuxHalf_mem_realPuiseux A))⟩
  have hM_pos : φ.Realize (fun p => ⟨p.val, M.S_subset p.property⟩) ![xPos] :=
    (hdef xPos).mpr rfl
  have hU_pos : φ.Realize (fun p => p.val) ![(ambientRealPuiseuxHalf A).val] := by
    have h := hQF.realize_embedding M.sub.subtype
      (v := fun p => ⟨p.val, M.S_subset p.property⟩) (xs := ![xPos])
    have hxs : (M.sub.subtype ∘ ![xPos]) = ![(ambientRealPuiseuxHalf A).val] := by
      funext i; fin_cases i; rfl
    rw [hxs] at h
    exact h.mpr hM_pos
  have hH_pos : φ.Realize vp ![cPos] := by
    have h := hQF.realize_embedding embHalf (v := vp) (xs := ![cPos])
    have hxs : (embHalf ∘ ![cPos]) = ![(ambientRealPuiseuxHalf A).val] := by
      funext i; fin_cases i; exact hcPos_emb
    rw [hvp_emb, hxs] at h
    exact h.mp hU_pos
  have hH_neg : φ.Realize vp ![cNeg] := by
    have h := hQF.realize_embedding Trace.halfMonodromyEquiv.toEmbedding (v := vp) (xs := ![cPos])
    have hxs : (Trace.halfMonodromyEquiv.toEmbedding ∘ ![cPos]) = ![cNeg] := by
      funext i; fin_cases i; rfl
    change φ.Realize (Trace.halfMonodromyEquiv ∘ vp) (Trace.halfMonodromyEquiv.toEmbedding ∘ ![cPos]) ↔ _ at h
    rw [hvp_fix, hxs] at h
    exact h.mpr hH_pos
  have hU_neg : φ.Realize (fun p => p.val) ![(-(ambientRealPuiseuxHalf A)).val] := by
    have h := hQF.realize_embedding embHalf (v := vp) (xs := ![cNeg])
    have hxs : (embHalf ∘ ![cNeg]) = ![(-(ambientRealPuiseuxHalf A)).val] := by
      funext i; fin_cases i; exact hcNeg_emb
    rw [hvp_emb, hxs] at h
    exact h.mpr hH_neg
  have hM_neg : φ.Realize (fun p => ⟨p.val, M.S_subset p.property⟩) ![xNeg] := by
    have h := hQF.realize_embedding M.sub.subtype
      (v := fun p => ⟨p.val, M.S_subset p.property⟩) (xs := ![xNeg])
    have hxs : (M.sub.subtype ∘ ![xNeg]) = ![(-(ambientRealPuiseuxHalf A)).val] := by
      funext i; fin_cases i; rfl
    rw [hxs] at h
    exact h.mp hU_neg
  have heq : (-(ambientRealPuiseuxHalf A)).val = (ambientRealPuiseuxHalf A).val :=
    (hdef xNeg).mp hM_neg
  have hvf : -(ambientRealPuiseuxHalf A) = ambientRealPuiseuxHalf A := Subtype.ext heq
  have hroot_eq : -(puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1) =
      puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1 :=
    (ambientRealPuiseuxHom A).injective (by rw [map_neg]; exact hvf)
  have hc := congrArg (fun f : RealPuiseux => (f : HahnSeries ℚ ℝ).coeff ((1 : ℚ) / 2)) hroot_eq
  change -((puiseuxMonomial (k := ℝ) ((1 : ℚ) / 2) 1 : HahnSeries ℚ ℝ).coeff ((1 : ℚ) / 2)) = _ at hc
  rw [puiseuxMonomial_coe, HahnSeries.coeff_single_same] at hc
  norm_num at hc

end RealPuiseuxNonQFDefinability

end MotivicMilnor.Section3

