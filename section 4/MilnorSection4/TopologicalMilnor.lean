import MilnorSection4.Trivialization
import MilnorSection4.DefT

/-!
# Section 4.2.1 · The real topological Milnor fibre and `T`-convex Euler characteristics

This module formalizes the first part of Section 4.2.1 (the real case) of G. Fichou and Y. Yin,
*Motivic integration and Milnor fiber*:

1. **Uniqueness of `χ^T_g`, `χ^T_b` and Example 4.8 for all choices of data**:
   * `chiTg_eq_intCast_integralRg`, `chiTb_eq_intCast_integralRb`: for any
     `I : RealPuiseuxIntegrationAndEulerData` and `T : RealPuiseuxTGammaAndPsiData`,
     `chiTg I T` and `chiTb I T` are the integer-cast compositions of `I.integralRg` and
     `I.integralRb`.
   * `chiTg_eq` and `chiTb_eq`: any two choices of data `(I, T)` and `(I', T')` yield the exact
     same ring homomorphisms `chiTg` and `chiTb`.
   * `example_4_8_halfOpenDiff` and `example_4_8_halfOpenDiff_int`: for every choice of `I`, `T`,
     `eK : KTRES ≃+* ℤ`, and real `a > 0`, `chiTg I T [(0, a] \ 𝓜^+] = 1` and
     `chiTb I T [(0, a] \ 𝓜^+] = 0` (and likewise after `eK`).
2. **Notation 4.11 (real and Puiseux Milnor fibres)**:
   * Over `ℝ`: closed and open topological Milnor fibres `closedRealMilnorFiber` (`F̄_{a,r}`) and
     `openRealMilnorFiber` (`F_{a,r}`) for a `GermChart`, with classes in `KDef ℝ`.
   * Over `RealPuiseux`: `closedPuiseuxMilnorFiber` (`𝓕̄_r`), `openPuiseuxMilnorFiber`
     (`𝓕_r`), and `boundaryPuiseuxMilnorFiber` (`∂𝓕̄_r = 𝓕̄_r \ 𝓕_r`), with classes in
     `KDef RealPuiseux` and (via `defTInclusion`) in `KTVFStar`, satisfying
     `[𝓕̄_r] = [𝓕_r] + [∂𝓕̄_r]`.
   * The infinitesimal Milnor fibre `infinitesimalMilnorFiber` (`𝓕`) as a `TVF_*` object, the
     equivalence between coordinatewise membership in `𝓜` and squared norm membership in `𝓜`,
     and the intersection identities
     `𝓕 = ⋂_{r ∈ 𝓤^+} 𝓕̄_r = ⋂_{r ∈ 𝓤^+} 𝓕_r` and
     `𝓕 = ⋂_{r ∈ ℝ^+} 𝓕̄_r = ⋂_{r ∈ ℝ^+} 𝓕_r`.
   * The `TVF_*` objects `(0, r] \ 𝓜^+` and `(0, r) \ 𝓜^+` for arbitrary positive
     `r : RealPuiseux`.
3. **Lemma 4.13 (`lemma_4_13`)**:
   * Using `SemialgebraicTrivialization`, for every `GermChart` there is a positive real threshold
     `s` such that for every positive non-infinitesimal `r < s` in `RealPuiseux`, in `KTVFStar`:
     `[𝓕] = [𝓕̄_r] - [(0, r] \ 𝓜^+] · [∂𝓕̄_r]` and
     `[𝓕] = [𝓕_r] - [(0, r) \ 𝓜^+] · [∂𝓕̄_r]`.
4. **Lemma 4.14 (`lemma_4_14`)**:
   * Using real closed field quantifier elimination, cell decomposition, Euler characteristic
     existence, and trivialization, for every `GermChart` and real `r > 0`, there is `a₀ > 0`
     such that for all real `a ∈ (0, a₀)`, the o-minimal Euler characteristics of `F̄_{a,r}`
     and `F_{a,r}` over `ℝ` agree with those of `𝓕̄_r` and `𝓕_r` over `RealPuiseux`.
5. **Proposition 4.12 (`proposition_4_12`)**:
   * Combining Lemmas 4.13 and 4.14, the agreement of `χ^T_g` and `χ^T_b` with the o-minimal Euler
     characteristic on `Def_T`, Example 4.8 for arbitrary data, and additivity
     `[𝓕̄_r] = [𝓕_r] + [∂𝓕̄_r]`, shows that for sufficiently small `0 < a ≪ r ≪ 1`,
     `eK (chiTb I T [𝓕]) = χ([F̄_{a,r}])` and `eK (chiTg I T [𝓕]) = χ([F_{a,r}])`.
-/

set_option autoImplicit false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open DiamondIntegral.Section5
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section3
open MotivicMilnor.Section3.Variety.RealAlgebraicSets (tupleProdEquiv)
open scoped TensorProduct

namespace MotivicMilnor.Section4

/-! ### Part 1: Uniqueness of `chiTg` and `chiTb`, and Example 4.8 for all choices of data -/

namespace TopologicalMilnor

private abbrev PuiSort := CanonicalSort realPuiseuxValuationRing
private abbrev MOrd := realPuiseuxTCVFStructure

private def vfZero {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.zero) (fun i => i.elim0)

private def vfOne {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.one) (fun i => i.elim0)

private def vfSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.sub) (expandHomogeneousArgs ![u, w])

private def vfNeg {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  vfSub vfZero u

private def vfAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  vfSub u (vfSub vfZero w)

private def vfMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.mul) (expandHomogeneousArgs ![u, w])

private def vfLe {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  .rel (.vf Rel.le) (expandHomogeneousArgs ![u, w])

private def rvOne {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvOne (fun i => i.elim0)

private def rvOf {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rv (expandHomogeneousArgs ![u])

private def fNot {Var : TCsort → Type*}
    (φ : SortedFormula orderedFieldLanguage ℚ Var) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  φ.imp .falsum

private def fAnd {Var : TCsort → Type*}
    (φ ψ : SortedFormula orderedFieldLanguage ℚ Var) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  fNot (φ.imp (fNot ψ))

private def fExVF {Var : TCsort → Type*}
    (φ : SortedFormula orderedFieldLanguage ℚ (AddSortedVar Var .vf)) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  fNot (.all .vf (fNot φ))

private theorem realize_vfZero {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (vfZero (Var := Var)).realize MOrd v = (0 : RealPuiseux) := rfl

private theorem realize_vfOne {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (vfOne (Var := Var)).realize MOrd v = (1 : RealPuiseux) := rfl

private theorem realize_vfSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfSub u w).realize MOrd v = u.realize MOrd v - w.realize MOrd v := rfl

private theorem realize_vfNeg {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfNeg u).realize MOrd v = -(u.realize MOrd v) := by
  rw [vfNeg, realize_vfSub, realize_vfZero, zero_sub]

private theorem realize_vfAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfAdd u w).realize MOrd v = u.realize MOrd v + w.realize MOrd v := by
  rw [vfAdd, realize_vfSub, realize_vfSub, realize_vfZero]
  ring

private theorem realize_vfMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfMul u w).realize MOrd v = u.realize MOrd v * w.realize MOrd v := rfl

private theorem realize_vfLe {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfLe u w).realize MOrd v ↔ u.realize MOrd v ≤ w.realize MOrd v := Iff.rfl

private theorem realize_rvOne {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (rvOne (Var := Var)).realize MOrd v = (1 : RealPuiseuxRV0) := rfl

private theorem realize_rvOf {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (rvOf u).realize MOrd v = rv realPuiseuxValuationRing (u.realize MOrd v) := rfl

private theorem realize_fNot {Var : TCsort → Type*}
    (φ : SortedFormula orderedFieldLanguage ℚ Var) (v : ∀ s, Var s → PuiSort s) :
    (fNot φ).realize MOrd v ↔ ¬ φ.realize MOrd v := Iff.rfl

private theorem realize_fAnd {Var : TCsort → Type*}
    (φ ψ : SortedFormula orderedFieldLanguage ℚ Var) (v : ∀ s, Var s → PuiSort s) :
    (fAnd φ ψ).realize MOrd v ↔ φ.realize MOrd v ∧ ψ.realize MOrd v := by
  simp only [fAnd, realize_fNot, SortedFormula.realize]
  tauto

private theorem realize_fExVF {Var : TCsort → Type*}
    (φ : SortedFormula orderedFieldLanguage ℚ (AddSortedVar Var .vf))
    (v : ∀ s, Var s → PuiSort s) :
    (fExVF φ).realize MOrd v ↔
      ∃ x : RealPuiseux, φ.realize MOrd (extendSortedAssignment v x) := by
  simp only [fExVF, realize_fNot, SortedFormula.realize]
  push Not
  rfl

private def vfLt {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  fAnd (vfLe u w) (fNot (.equal u w))

private theorem realize_vfLt {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfLt u w).realize MOrd v ↔ u.realize MOrd v < w.realize MOrd v := by
  simp only [vfLt, realize_fAnd, realize_fNot, realize_vfLe, SortedFormula.realize,
    ← lt_iff_le_and_ne]

private def vfMemM {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  .equal (rvOf (vfAdd u vfOne)) rvOne

private theorem realize_vfMemM {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfMemM u).realize MOrd v ↔ u.realize MOrd v ∈ realPuiseuxValuationRing.nonunits := by
  simp only [vfMemM, SortedFormula.realize, realize_rvOf, realize_vfAdd, realize_vfOne,
    realize_rvOne, TConvexIntegral.mem_nonunits_iff_rv_add_one]

/-- Positive signed values of the punctured maximal ideal. -/
private def posIdealValues : Set (Fin 1 → RealPuiseuxGamma) :=
  {x | realPuiseuxGammaToUnsigned (x 0) < 1 ∧
    (realPuiseuxGammaEquivSignedValueGroup (x 0)).1 = 1}

/-- Negative signed values of the punctured maximal ideal. -/
private def negIdealValues : Set (Fin 1 → RealPuiseuxGamma) :=
  {x | realPuiseuxGammaToUnsigned (x 0) < 1 ∧
    (realPuiseuxGammaEquivSignedValueGroup (x 0)).1 = -1}

private theorem realPuiseuxVrvLabel_eq_rv {x : RealPuiseux} (hx : x ≠ 0) :
    realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel (rv realPuiseuxValuationRing x)) =
      (Units.mk0 (SignType.sign x) (sign_eq_zero_iff.not.mpr hx),
        Units.mk0 (realPuiseuxValuationRing.valuation x)
          ((map_ne_zero realPuiseuxValuationRing.valuation).mpr hx)) := by
  change realPuiseuxGammaEquivSignedValueGroup
      (realPuiseuxGammaEquivSignedValueGroup.symm
        (signedLabel realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
          (rv realPuiseuxValuationRing x))) = _
  rw [MulEquiv.apply_symm_apply, signedLabel,
    signedValue_rv_of_ne_zero realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex hx]
  rfl

private theorem realPuiseuxVrvLabel_unsigned_rv {x : RealPuiseux} (hx : x ≠ 0) :
    (realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel (rv realPuiseuxValuationRing x)) :
        realPuiseuxValuationRing.ValueGroup) = realPuiseuxValuationRing.valuation x := by
  change ((realPuiseuxGammaEquivSignedValueGroup
      (realPuiseuxVrvLabel (rv realPuiseuxValuationRing x))).2 :
        realPuiseuxValuationRing.ValueGroup) = _
  rw [realPuiseuxVrvLabel_eq_rv hx]
  rfl

private theorem mem_tGammaSharp_posIdealValues_iff (t : Fin 1 → RealPuiseuxRV0) :
    t ∈ tGammaSharp posIdealValues ↔
      ∃ x : RealPuiseux, 0 < x ∧ x ∈ realPuiseuxValuationRing.nonunits ∧
        rv realPuiseuxValuationRing x = t 0 := by
  constructor
  · rintro ⟨hnz, hval, hsign⟩
    obtain ⟨x, hx⟩ := rv_surjective realPuiseuxValuationRing (t 0)
    have hx0 : x ≠ 0 := (rv_eq_zero_iff realPuiseuxValuationRing).not.mp (hx.symm ▸ hnz 0)
    have hlab := realPuiseuxVrvLabel_eq_rv hx0
    have hlt_val : realPuiseuxValuationRing.valuation x < 1 := by
      have h1 : (realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel (t 0)) :
          realPuiseuxValuationRing.ValueGroup) < 1 := Units.val_lt_val.mpr hval
      rwa [← hx, realPuiseuxVrvLabel_unsigned_rv hx0] at h1
    have hx_pos : 0 < x := by
      have hs : (realPuiseuxGammaEquivSignedValueGroup
          (realPuiseuxVrvLabel (rv realPuiseuxValuationRing x))).1 = 1 := by
        simpa [hx] using hsign
      rw [hlab] at hs
      exact sign_eq_one_iff.mp (congrArg Units.val hs)
    exact ⟨x, hx_pos,
      (ValuationSubring.mem_nonunits_iff realPuiseuxValuationRing).mpr hlt_val, hx⟩
  · rintro ⟨x, hx_pos, hxM, hrv⟩
    have hx0 : x ≠ 0 := hx_pos.ne'
    have ht0 : t 0 ≠ 0 := hrv ▸ (rv_eq_zero_iff realPuiseuxValuationRing).not.mpr hx0
    refine ⟨fun i => Subsingleton.elim (0 : Fin 1) i ▸ ht0, ?_, ?_⟩
    · change realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel (t 0)) < 1
      rw [← Units.val_lt_val, Units.val_one, ← hrv, realPuiseuxVrvLabel_unsigned_rv hx0]
      exact (ValuationSubring.mem_nonunits_iff realPuiseuxValuationRing).mp hxM
    · change (realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel (t 0))).1 = 1
      rw [← hrv, realPuiseuxVrvLabel_eq_rv hx0]
      exact Units.ext (sign_eq_one_iff.mpr hx_pos)

private theorem mem_tGammaSharp_negIdealValues_iff (t : Fin 1 → RealPuiseuxRV0) :
    t ∈ tGammaSharp negIdealValues ↔
      ∃ x : RealPuiseux, x < 0 ∧ x ∈ realPuiseuxValuationRing.nonunits ∧
        rv realPuiseuxValuationRing x = t 0 := by
  constructor
  · rintro ⟨hnz, hval, hsign⟩
    obtain ⟨x, hx⟩ := rv_surjective realPuiseuxValuationRing (t 0)
    have hx0 : x ≠ 0 := (rv_eq_zero_iff realPuiseuxValuationRing).not.mp (hx.symm ▸ hnz 0)
    have hlab := realPuiseuxVrvLabel_eq_rv hx0
    have hlt_val : realPuiseuxValuationRing.valuation x < 1 := by
      have h1 : (realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel (t 0)) :
          realPuiseuxValuationRing.ValueGroup) < 1 := Units.val_lt_val.mpr hval
      rwa [← hx, realPuiseuxVrvLabel_unsigned_rv hx0] at h1
    have hx_neg : x < 0 := by
      have hs : (realPuiseuxGammaEquivSignedValueGroup
          (realPuiseuxVrvLabel (rv realPuiseuxValuationRing x))).1 = -1 := by
        simpa [hx] using hsign
      rw [hlab] at hs
      exact sign_eq_neg_one_iff.mp (congrArg Units.val hs)
    exact ⟨x, hx_neg,
      (ValuationSubring.mem_nonunits_iff realPuiseuxValuationRing).mpr hlt_val, hx⟩
  · rintro ⟨x, hx_neg, hxM, hrv⟩
    have hx0 : x ≠ 0 := hx_neg.ne
    have ht0 : t 0 ≠ 0 := hrv ▸ (rv_eq_zero_iff realPuiseuxValuationRing).not.mpr hx0
    refine ⟨fun i => Subsingleton.elim (0 : Fin 1) i ▸ ht0, ?_, ?_⟩
    · change realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel (t 0)) < 1
      rw [← Units.val_lt_val, Units.val_one, ← hrv, realPuiseuxVrvLabel_unsigned_rv hx0]
      exact (ValuationSubring.mem_nonunits_iff realPuiseuxValuationRing).mp hxM
    · change (realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel (t 0))).1 = -1
      rw [← hrv, realPuiseuxVrvLabel_eq_rv hx0]
      exact Units.ext (sign_eq_neg_one_iff.mpr hx_neg)

private theorem tGammaDefinable_posIdealValues : TGammaDefinable posIdealValues := by
  let Base : TCsort → Type := fun s =>
    (realPuiseuxOrdFullBase.carrier s : Type 0) ⊕ RVVariables (Fin 1) s
  let xVar : SortedTerm orderedFieldLanguage ℚ (AddSortedVar Base .vf) .vf :=
    .var (.inr ⟨rfl⟩)
  let tVar : SortedTerm orderedFieldLanguage ℚ (AddSortedVar Base .vf) .rv :=
    .var (.inl (.inr (0 : Fin 1)))
  let φ : SortedFormula orderedFieldLanguage ℚ Base :=
    fExVF (fAnd (vfLt vfZero xVar) (fAnd (vfMemM xVar) (.equal (rvOf xVar) tVar)))
  refine ⟨φ, fun a => ?_⟩
  change a .rv ∈ tGammaSharp posIdealValues ↔ _
  rw [mem_tGammaSharp_posIdealValues_iff]
  simp only [φ, realize_fExVF, realize_fAnd, realize_vfLt, realize_vfMemM, SortedFormula.realize,
    realize_vfZero, realize_rvOf]
  rfl

private theorem tGammaDefinable_negIdealValues : TGammaDefinable negIdealValues := by
  let Base : TCsort → Type := fun s =>
    (realPuiseuxOrdFullBase.carrier s : Type 0) ⊕ RVVariables (Fin 1) s
  let xVar : SortedTerm orderedFieldLanguage ℚ (AddSortedVar Base .vf) .vf :=
    .var (.inr ⟨rfl⟩)
  let tVar : SortedTerm orderedFieldLanguage ℚ (AddSortedVar Base .vf) .rv :=
    .var (.inl (.inr (0 : Fin 1)))
  let φ : SortedFormula orderedFieldLanguage ℚ Base :=
    fExVF (fAnd (vfLt xVar vfZero) (fAnd (vfMemM xVar) (.equal (rvOf xVar) tVar)))
  refine ⟨φ, fun a => ?_⟩
  change a .rv ∈ tGammaSharp negIdealValues ↔ _
  rw [mem_tGammaSharp_negIdealValues_iff]
  simp only [φ, realize_fExVF, realize_fAnd, realize_vfLt, realize_vfMemM, SortedFormula.realize,
    realize_vfZero, realize_rvOf]
  rfl

private theorem realPuiseuxSignedVal_neg_one_sign :
    realPuiseuxGammaEquivSignedValueGroup (realPuiseuxSignedVal (-1)) = (-1, 1) := by
  have h1 : realPuiseuxVrvLabel (rv realPuiseuxValuationRing (-1 : RealPuiseux)) =
      realPuiseuxSignedVal (-1) := by
    apply realPuiseuxGammaEquivSignedValueGroup.injective
    rw [realPuiseuxVrvLabel_eq_rv (by norm_num : (-1 : RealPuiseux) ≠ 0)]
    apply Prod.ext <;> apply Units.ext
    · change SignType.sign (-1 : RealPuiseux) = SignType.sign (-1 : RealPuiseux)
      rfl
    · change realPuiseuxValuationRing.valuation (-1 : RealPuiseux) =
        realPuiseuxValuationRing.valuation (-1 : RealPuiseux)
      rfl
  rw [← h1, realPuiseuxVrvLabel_eq_rv (by norm_num : (-1 : RealPuiseux) ≠ 0)]
  apply Prod.ext <;> apply Units.ext
  · exact sign_eq_neg_one_iff.mpr (by norm_num)
  · simp

private def posToNegIdealHom :
    tGammaSingle posIdealValues tGammaDefinable_posIdealValues ⟶
      tGammaSingle negIdealValues tGammaDefinable_negIdealValues := by
  let s : RealPuiseuxGamma := realPuiseuxSignedVal (-1)
  have hs_sq : s * s = 1 := by
    apply realPuiseuxGammaEquivSignedValueGroup.injective
    rw [map_mul, map_one, realPuiseuxSignedVal_neg_one_sign]
    ext <;> simp
  have hs_map_pos : ∀ g : Fin 1 → RealPuiseuxGamma,
      g ∈ posIdealValues → (fun i => s * g i) ∈ negIdealValues := by
    rintro g ⟨hval, hsign⟩
    refine ⟨?_, ?_⟩
    · change realPuiseuxGammaToUnsigned (s * g 0) < 1
      rw [map_mul]
      have hs_u : realPuiseuxGammaToUnsigned s = 1 := by
        change (realPuiseuxGammaEquivSignedValueGroup s).2 = 1
        rw [realPuiseuxSignedVal_neg_one_sign]
      rw [hs_u, one_mul]
      exact hval
    · change (realPuiseuxGammaEquivSignedValueGroup (s * g 0)).1 = -1
      rw [map_mul, Prod.fst_mul, realPuiseuxSignedVal_neg_one_sign, hsign, mul_one]
  have hs_map_neg : ∀ g : Fin 1 → RealPuiseuxGamma,
      g ∈ negIdealValues → (fun i => s * g i) ∈ posIdealValues := by
    rintro g ⟨hval, hsign⟩
    refine ⟨?_, ?_⟩
    · change realPuiseuxGammaToUnsigned (s * g 0) < 1
      rw [map_mul]
      have hs_u : realPuiseuxGammaToUnsigned s = 1 := by
        change (realPuiseuxGammaEquivSignedValueGroup s).2 = 1
        rw [realPuiseuxSignedVal_neg_one_sign]
      rw [hs_u, one_mul]
      exact hval
    · change (realPuiseuxGammaEquivSignedValueGroup (s * g 0)).1 = 1
      rw [map_mul, Prod.fst_mul, realPuiseuxSignedVal_neg_one_sign, hsign]
      simp
  let eqv : (tGammaSingle posIdealValues tGammaDefinable_posIdealValues).Points ≃
      (tGammaSingle negIdealValues tGammaDefinable_negIdealValues).Points :=
    { toFun := fun ⟨_, g⟩ =>
        ⟨PUnit.unit, ⟨fun i => s * g.val i, hs_map_pos g.val g.property⟩⟩
      invFun := fun ⟨_, g⟩ =>
        ⟨PUnit.unit, ⟨fun i => s * g.val i, hs_map_neg g.val g.property⟩⟩
      left_inv := fun ⟨_, g⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        funext i
        dsimp only
        rw [← mul_assoc, hs_sq, one_mul]
      right_inv := fun ⟨_, g⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        funext i
        dsimp only
        rw [← mul_assoc, hs_sq, one_mul] }
  refine ⟨eqv, fun _ _ => ?_⟩
  let G : Set (Fin 1 ⊕ Fin 1 → RealPuiseuxGamma) :=
    {w | ∃ (x : posIdealValues) (y : negIdealValues),
      x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
        eqv ⟨PUnit.unit, x⟩ = ⟨PUnit.unit, y⟩}
  have hsharp : ∀ t : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0,
      t ∈ tGammaSharp G ↔
        ∃ x u v : RealPuiseux,
          0 < x ∧ x ∈ realPuiseuxValuationRing.nonunits ∧
          0 < u ∧ u * v = 1 ∧
          u ∉ realPuiseuxValuationRing.nonunits ∧
          v ∉ realPuiseuxValuationRing.nonunits ∧
          rv realPuiseuxValuationRing x = t (.inl 0) ∧
          rv realPuiseuxValuationRing (-(u * x)) = t (.inr 0) := by
    intro t
    constructor
    · rintro ⟨hnz, x, y, hx, hy, heqv⟩
      have hx0_mem : (fun i => t (.inl i)) ∈ tGammaSharp posIdealValues := by
        refine ⟨fun i => hnz (.inl i), ?_⟩
        change (realPuiseuxVrvLabel ∘ t) ∘ Sum.inl ∈ posIdealValues
        rw [← hx]
        exact x.property
      obtain ⟨r, hr_pos, hrM, hr_rv⟩ := (mem_tGammaSharp_posIdealValues_iff _).mp hx0_mem
      obtain ⟨q, hq_rv⟩ := rv_surjective realPuiseuxValuationRing (t (.inr 0))
      have hr0 : r ≠ 0 := hr_pos.ne'
      have hq0 : q ≠ 0 :=
        (rv_eq_zero_iff realPuiseuxValuationRing).not.mp (hq_rv.symm ▸ hnz (.inr 0))
      have hy_eq : y.val 0 = s * x.val 0 := by
        have hsub :
            (⟨fun i => s * x.val i, hs_map_pos x.val x.property⟩ : negIdealValues) = y :=
          eq_of_heq (Sigma.ext_iff.mp heqv).2
        exact (congrFun (congrArg Subtype.val hsub) 0).symm
      have hlab_rel : realPuiseuxVrvLabel (rv realPuiseuxValuationRing q) =
          s * realPuiseuxVrvLabel (rv realPuiseuxValuationRing r) := by
        rw [hq_rv, hr_rv]
        change ((realPuiseuxVrvLabel ∘ t) ∘ Sum.inr) 0 =
          s * ((realPuiseuxVrvLabel ∘ t) ∘ Sum.inl) 0
        rw [← hy, ← hx]
        exact hy_eq
      have hpair := congrArg realPuiseuxGammaEquivSignedValueGroup hlab_rel
      rw [map_mul, realPuiseuxSignedVal_neg_one_sign, realPuiseuxVrvLabel_eq_rv hq0,
        realPuiseuxVrvLabel_eq_rv hr0] at hpair
      have hq_sign : SignType.sign q = -1 := by
        have h1 := congrArg (fun p : SignedValueGroup realPuiseuxValuationRing => p.1.val) hpair
        have hr_s : SignType.sign r = 1 := sign_eq_one_iff.mpr hr_pos
        simpa [hr_s] using h1
      have hq_neg : q < 0 := sign_eq_neg_one_iff.mp hq_sign
      have hq_val :
          realPuiseuxValuationRing.valuation q = realPuiseuxValuationRing.valuation r := by
        have h2 := congrArg (fun p : SignedValueGroup realPuiseuxValuationRing => p.2.val) hpair
        simpa using h2
      let u : RealPuiseux := -q / r
      let v : RealPuiseux := -r / q
      have hu_pos : 0 < u := div_pos (neg_pos.mpr hq_neg) hr_pos
      have huv : u * v = 1 := by
        dsimp only [u, v]
        field_simp [hr0, hq0]
      have hu_val : realPuiseuxValuationRing.valuation u = 1 := by
        dsimp only [u]
        rw [map_div₀, Valuation.map_neg, hq_val, div_self ((map_ne_zero _).mpr hr0)]
      have hv_val : realPuiseuxValuationRing.valuation v = 1 := by
        dsimp only [v]
        rw [map_div₀, Valuation.map_neg, hq_val, div_self ((map_ne_zero _).mpr hr0)]
      have hu_notM : u ∉ realPuiseuxValuationRing.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff, hu_val]
        exact lt_irrefl 1
      have hv_notM : v ∉ realPuiseuxValuationRing.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff, hv_val]
        exact lt_irrefl 1
      have hux : -(u * r) = q := by
        dsimp only [u]
        rw [div_mul_cancel₀ _ hr0, neg_neg]
      exact ⟨r, u, v, hr_pos, hrM, hu_pos, huv, hu_notM, hv_notM, hr_rv, hux.symm ▸ hq_rv⟩
    · rintro ⟨r, u, v, hr_pos, hrM, hu_pos, huv, hu_notM, hv_notM, hr_rv, hq_rv⟩
      have hr0 : r ≠ 0 := hr_pos.ne'
      have hu0 : u ≠ 0 := hu_pos.ne'
      have hq_neg : -(u * r) < 0 := neg_lt_zero.mpr (mul_pos hu_pos hr_pos)
      have hq0 : -(u * r) ≠ 0 := hq_neg.ne
      have hu_val : realPuiseuxValuationRing.valuation u = 1 := by
        have h1 : 1 ≤ realPuiseuxValuationRing.valuation u :=
          le_of_not_gt ((ValuationSubring.mem_nonunits_iff _).not.mp hu_notM)
        have h2 : 1 ≤ realPuiseuxValuationRing.valuation v :=
          le_of_not_gt ((ValuationSubring.mem_nonunits_iff _).not.mp hv_notM)
        have hprod :
            realPuiseuxValuationRing.valuation u * realPuiseuxValuationRing.valuation v = 1 := by
          rw [← map_mul, huv, map_one]
        have hle : realPuiseuxValuationRing.valuation u ≤ 1 := by
          calc realPuiseuxValuationRing.valuation u
              = realPuiseuxValuationRing.valuation u * 1 := (mul_one _).symm
            _ ≤ realPuiseuxValuationRing.valuation u * realPuiseuxValuationRing.valuation v :=
                mul_le_mul_of_nonneg_left h2 zero_le
            _ = 1 := hprod
        exact le_antisymm hle h1
      have hnz : ∀ i : Fin 1 ⊕ Fin 1, t i ≠ 0 := by
        intro i
        cases i with
        | inl j =>
          rw [Fin.fin_one_eq_zero j, ← hr_rv]
          exact (rv_eq_zero_iff realPuiseuxValuationRing).not.mpr hr0
        | inr j =>
          rw [Fin.fin_one_eq_zero j, ← hq_rv]
          exact (rv_eq_zero_iff realPuiseuxValuationRing).not.mpr hq0
      have hx_mem : realPuiseuxVrvLabel ∘ t ∘ Sum.inl ∈ posIdealValues := by
        have h : (fun i => t (.inl i)) ∈ tGammaSharp posIdealValues :=
          (mem_tGammaSharp_posIdealValues_iff _).mpr ⟨r, hr_pos, hrM, hr_rv⟩
        exact h.2
      have hqM : -(u * r) ∈ realPuiseuxValuationRing.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff, Valuation.map_neg, map_mul, hu_val, one_mul]
        exact (ValuationSubring.mem_nonunits_iff _).mp hrM
      have hy_mem : realPuiseuxVrvLabel ∘ t ∘ Sum.inr ∈ negIdealValues := by
        have h : (fun i => t (.inr i)) ∈ tGammaSharp negIdealValues :=
          (mem_tGammaSharp_negIdealValues_iff _).mpr ⟨-(u * r), hq_neg, hqM, hq_rv⟩
        exact h.2
      refine ⟨hnz, ⟨_, hx_mem⟩, ⟨_, hy_mem⟩, rfl, rfl,
        Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
      funext j
      rw [Fin.fin_one_eq_zero j]
      apply realPuiseuxGammaEquivSignedValueGroup.injective
      change realPuiseuxGammaEquivSignedValueGroup (s * realPuiseuxVrvLabel (t (.inl 0))) =
        realPuiseuxGammaEquivSignedValueGroup (realPuiseuxVrvLabel (t (.inr 0)))
      rw [map_mul, realPuiseuxSignedVal_neg_one_sign, ← hr_rv, ← hq_rv,
        realPuiseuxVrvLabel_eq_rv hr0, realPuiseuxVrvLabel_eq_rv hq0]
      apply Prod.ext <;> apply Units.ext
      · change (-1 : SignType) * SignType.sign r = SignType.sign (-(u * r))
        rw [sign_eq_one_iff.mpr hr_pos, sign_eq_neg_one_iff.mpr hq_neg, mul_one]
      · change 1 * realPuiseuxValuationRing.valuation r =
          realPuiseuxValuationRing.valuation (-(u * r))
        rw [one_mul, Valuation.map_neg, map_mul, hu_val, one_mul]
  let Base : TCsort → Type := fun s =>
    (realPuiseuxOrdFullBase.carrier s : Type 0) ⊕ RVVariables (Fin 1 ⊕ Fin 1) s
  let V1 := AddSortedVar Base .vf
  let V2 := AddSortedVar V1 .vf
  let V3 := AddSortedVar V2 .vf
  let xVar : SortedTerm orderedFieldLanguage ℚ V3 .vf := .var (.inl (.inl (.inr ⟨rfl⟩)))
  let uVar : SortedTerm orderedFieldLanguage ℚ V3 .vf := .var (.inl (.inr ⟨rfl⟩))
  let vVar : SortedTerm orderedFieldLanguage ℚ V3 .vf := .var (.inr ⟨rfl⟩)
  let tLVar : SortedTerm orderedFieldLanguage ℚ V3 .rv :=
    .var (.inl (.inl (.inl (.inr (.inl (0 : Fin 1))))))
  let tRVar : SortedTerm orderedFieldLanguage ℚ V3 .rv :=
    .var (.inl (.inl (.inl (.inr (.inr (0 : Fin 1))))))
  let body : SortedFormula orderedFieldLanguage ℚ V3 :=
    fAnd (vfLt vfZero xVar)
      (fAnd (vfMemM xVar)
        (fAnd (vfLt vfZero uVar)
          (fAnd (.equal (vfMul uVar vVar) vfOne)
            (fAnd (fNot (vfMemM uVar))
              (fAnd (fNot (vfMemM vVar))
                (fAnd (.equal (rvOf xVar) tLVar)
                  (.equal (rvOf (vfNeg (vfMul uVar xVar))) tRVar)))))))
  refine ⟨fExVF (fExVF (fExVF body)), fun a => ?_⟩
  change a .rv ∈ tGammaSharp G ↔ _
  rw [hsharp]
  simp only [body, realize_fExVF, realize_fAnd, realize_fNot, realize_vfLt, realize_vfMemM,
    SortedFormula.realize, realize_vfZero, realize_vfOne, realize_vfMul, realize_vfNeg,
    realize_rvOf]
  rfl

private theorem tGammaDef_inter {I : Type} [Finite I]
    {D E : Set (I → RealPuiseuxGamma)} (hD : TGammaDefinable D) (hE : TGammaDefinable E) :
    TGammaDefinable (D ∩ E) := by
  have heq : tGammaSharp (D ∩ E) = tGammaSharp D ∩ tGammaSharp E := by
    ext x; simp only [tGammaSharp, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [TGammaDefinable, heq]
  exact hD.inter hE

private theorem tGammaDef_allNonzero {I : Type} [Finite I] :
    isRVSet MOrd realPuiseuxOrdFullBase {x : I → RealPuiseuxRV0 | ∀ j, x j ≠ 0} := by
  let rvZero : SortedTerm orderedFieldLanguage ℚ
      (fun s => (realPuiseuxOrdFullBase.carrier s : Type 0) ⊕ RVVariables I s) .rv :=
    .app .rvZero (fun i => i.elim0)
  have heq : {a : ∀ s, RVVariables I s → PuiSort s |
      a .rv ∈ {x : I → RealPuiseuxRV0 | ∀ j, x j ≠ 0}} =
      ⋂ j : I, ({a : ∀ s, RVVariables I s → PuiSort s | a .rv j = 0}ᶜ) := by
    ext a; simp
  rw [isRVSet, heq]
  exact SortedDefinableOver.iInter fun j =>
    SortedDefinableOver.compl ⟨SortedFormula.equal (.var (.inr j)) rvZero, fun _ => Iff.rfl⟩

private theorem tGammaDef_preimage_comp {I H : Type} [Finite I] [Finite H]
    (f : I → H) {D : Set (I → RealPuiseuxGamma)} (hD : TGammaDefinable D) :
    TGammaDefinable {y : H → RealPuiseuxGamma | y ∘ f ∈ D} := by
  have hpre := isRVSet_precomp (M := MOrd) (S := realPuiseuxOrdFullBase) f hD
  have hset : tGammaSharp {y : H → RealPuiseuxGamma | y ∘ f ∈ D} =
      {y : H → RealPuiseuxRV0 | ∀ j, y j ≠ 0} ∩ {y | y ∘ f ∈ tGammaSharp D} := by
    ext y
    simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨hy, hm⟩ => ⟨hy, fun i => hy (f i), hm⟩,
      fun ⟨hy, _, hm⟩ => ⟨hy, hm⟩⟩
  rw [TGammaDefinable, hset]
  exact tGammaDef_allNonzero.inter hpre

private theorem tGammaDef_coordEq {I : Type} [Finite I] (i j : I) :
    TGammaDefinable {x : I → RealPuiseuxGamma | x i = x j} := by
  let : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let xi : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ RVVariables I s) .rv := .var (.inr i)
  let xj : SortedTerm orderedFieldLanguage ℚ
      (fun s => realPuiseuxOrdFullBase.carrier s ⊕ RVVariables I s) .rv := .var (.inr j)
  have hsame : isRVSet MOrd realPuiseuxOrdFullBase
      {x : I → RealPuiseuxRV0 | realPuiseuxVrvLabel (x i) = realPuiseuxVrvLabel (x j)} := by
    refine ⟨ModelTransfer.rvSameSignedLabelFormula xi xj, fun a => ?_⟩
    change realPuiseuxVrvLabel (a .rv i) = realPuiseuxVrvLabel (a .rv j) ↔
      (ModelTransfer.rvSameSignedLabelFormula xi xj).realize
        (canonicalStructure realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
          realPuiseuxRVPow)
        (fun s => Sum.elim Subtype.val (a s))
    rw [ModelTransfer.realize_rvSameSignedLabelFormula]
    exact realPuiseuxGammaEquivSignedValueGroup.symm.injective.eq_iff
  have hset : tGammaSharp {x : I → RealPuiseuxGamma | x i = x j} =
      {x : I → RealPuiseuxRV0 | ∀ r, x r ≠ 0} ∩
      {x : I → RealPuiseuxRV0 | realPuiseuxVrvLabel (x i) = realPuiseuxVrvLabel (x j)} := by
    ext x; simp [tGammaSharp]
  rw [TGammaDefinable, hset]
  exact tGammaDef_allNonzero.inter hsame

private theorem tGammaClass_ideal_eq_two_pos :
    tGammaPieceClass realPuiseuxIdealValues tGammaDefinable_realPuiseuxIdealValues =
      tGammaPieceClass posIdealValues tGammaDefinable_posIdealValues +
        tGammaPieceClass posIdealValues tGammaDefinable_posIdealValues := by
  have hcut : tGammaPieceClass realPuiseuxIdealValues tGammaDefinable_realPuiseuxIdealValues =
      tGammaPieceClass posIdealValues tGammaDefinable_posIdealValues +
        tGammaPieceClass negIdealValues tGammaDefinable_negIdealValues := by
    let U := tGammaSingle realPuiseuxIdealValues tGammaDefinable_realPuiseuxIdealValues
    let V := tGammaSingle posIdealValues tGammaDefinable_posIdealValues
    let W := tGammaSingle negIdealValues tGammaDefinable_negIdealValues
    have hsplit : ∀ g : RealPuiseuxGamma,
        (realPuiseuxGammaEquivSignedValueGroup g).1 = 1 ∨
          (realPuiseuxGammaEquivSignedValueGroup g).1 = -1 := by
      intro g
      rcases he : ((realPuiseuxGammaEquivSignedValueGroup g).1 : SignType) with _ | _ | _
      · exact ((realPuiseuxGammaEquivSignedValueGroup g).1.ne_zero he).elim
      · exact Or.inr (Units.ext he)
      · exact Or.inl (Units.ext he)
    let eqv : U.Points ≃ (V.sum W).Points :=
      { toFun := fun ⟨_, g⟩ =>
          if hs : (realPuiseuxGammaEquivSignedValueGroup (g.val 0)).1 = 1 then
            ⟨Sum.inl PUnit.unit, ⟨g.val, g.property, hs⟩⟩
          else
            ⟨Sum.inr PUnit.unit, ⟨g.val, g.property, (hsplit (g.val 0)).resolve_left hs⟩⟩
        invFun := fun
          | ⟨Sum.inl _, g⟩ => ⟨PUnit.unit, ⟨g.val, g.property.1⟩⟩
          | ⟨Sum.inr _, g⟩ => ⟨PUnit.unit, ⟨g.val, g.property.1⟩⟩
        left_inv := fun ⟨_, g⟩ => by
          dsimp only
          split_ifs <;> rfl
        right_inv := fun p => by
          rcases p with ⟨s, g⟩
          cases s with
          | inl u =>
            cases u
            simp only [g.property.2, ↓reduceDIte]
          | inr u =>
            cases u
            have hne : (realPuiseuxGammaEquivSignedValueGroup (g.val 0)).1 ≠ 1 := by
              rw [g.property.2]
              intro h
              exact absurd (congrArg Units.val h) (by decide)
            simp only [hne, ↓reduceDIte] }
    have hhom : Nonempty (U ⟶ V.sum W) := by
      refine ⟨⟨eqv, fun i j => ?_⟩⟩
      cases i
      cases j with
      | inl v =>
        cases v
        change TGammaDefinable {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
            ∃ (x : realPuiseuxIdealValues) (y : posIdealValues),
              x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                eqv ⟨PUnit.unit, x⟩ = ⟨Sum.inl PUnit.unit, y⟩}
        have heq : {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
            ∃ (x : realPuiseuxIdealValues) (y : posIdealValues),
              x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                eqv ⟨PUnit.unit, x⟩ = ⟨Sum.inl PUnit.unit, y⟩} =
            {w | w ∘ Sum.inl ∈ posIdealValues} ∩
              {w | w (.inl 0) = w (.inr 0)} := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨x, y, hx, hy, he⟩
            by_cases hs : (realPuiseuxGammaEquivSignedValueGroup (x.val 0)).1 = 1
            · simp only [eqv, Equiv.coe_fn_mk, hs, ↓reduceDIte] at he
              have hxy : x.val = y.val :=
                congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp he).2)
              refine ⟨?_, ?_⟩
              · rw [← hx]; exact ⟨x.property, hs⟩
              · change (w ∘ Sum.inl) 0 = (w ∘ Sum.inr) 0
                rw [← hx, ← hy, hxy]
            · simp only [eqv, Equiv.coe_fn_mk, hs, ↓reduceDIte] at he
              exact absurd (congrArg Sigma.fst he) (by simp)
          · rintro ⟨hpos, heq0⟩
            have hw_eq : w ∘ Sum.inl = w ∘ Sum.inr := by
              funext k
              rw [Fin.fin_one_eq_zero k]
              exact heq0
            refine ⟨⟨w ∘ Sum.inl, hpos.1⟩, ⟨w ∘ Sum.inr, hw_eq ▸ hpos⟩,
              rfl, rfl, ?_⟩
            have hs : (realPuiseuxGammaEquivSignedValueGroup ((w ∘ Sum.inl) 0)).1 = 1 := hpos.2
            simp only [eqv, Equiv.coe_fn_mk, hs, ↓reduceDIte]
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext hw_eq))
        rw [heq]
        exact tGammaDef_inter
          (tGammaDef_preimage_comp Sum.inl tGammaDefinable_posIdealValues)
          (tGammaDef_coordEq (I := Fin 1 ⊕ Fin 1) (Sum.inl 0) (Sum.inr 0))
      | inr v =>
        cases v
        change TGammaDefinable {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
            ∃ (x : realPuiseuxIdealValues) (y : negIdealValues),
              x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                eqv ⟨PUnit.unit, x⟩ = ⟨Sum.inr PUnit.unit, y⟩}
        have heq : {w : Fin 1 ⊕ Fin 1 → RealPuiseuxGamma |
            ∃ (x : realPuiseuxIdealValues) (y : negIdealValues),
              x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                eqv ⟨PUnit.unit, x⟩ = ⟨Sum.inr PUnit.unit, y⟩} =
            {w | w ∘ Sum.inl ∈ negIdealValues} ∩
              {w | w (.inl 0) = w (.inr 0)} := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨x, y, hx, hy, he⟩
            by_cases hs : (realPuiseuxGammaEquivSignedValueGroup (x.val 0)).1 = 1
            · simp only [eqv, Equiv.coe_fn_mk, hs, ↓reduceDIte] at he
              exact absurd (congrArg Sigma.fst he) (by simp)
            · simp only [eqv, Equiv.coe_fn_mk, hs, ↓reduceDIte] at he
              have hxy : x.val = y.val :=
                congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp he).2)
              refine ⟨?_, ?_⟩
              · rw [← hx]; exact ⟨x.property, (hsplit (x.val 0)).resolve_left hs⟩
              · change (w ∘ Sum.inl) 0 = (w ∘ Sum.inr) 0
                rw [← hx, ← hy, hxy]
          · rintro ⟨hneg, heq0⟩
            have hw_eq : w ∘ Sum.inl = w ∘ Sum.inr := by
              funext k
              rw [Fin.fin_one_eq_zero k]
              exact heq0
            refine ⟨⟨w ∘ Sum.inl, hneg.1⟩, ⟨w ∘ Sum.inr, hw_eq ▸ hneg⟩,
              rfl, rfl, ?_⟩
            have hne : (realPuiseuxGammaEquivSignedValueGroup ((w ∘ Sum.inl) 0)).1 ≠ 1 := by
              rw [hneg.2]
              intro h
              exact absurd (congrArg Units.val h) (by decide)
            simp only [eqv, Equiv.coe_fn_mk, hne, ↓reduceDIte]
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext hw_eq))
        rw [heq]
        exact tGammaDef_inter
          (tGammaDef_preimage_comp Sum.inl tGammaDefinable_negIdealValues)
          (tGammaDef_coordEq (I := Fin 1 ⊕ Fin 1) (Sum.inl 0) (Sum.inr 0))
    exact Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.cut U V W hhom))
  have hiso : tGammaPieceClass posIdealValues tGammaDefinable_posIdealValues =
      tGammaPieceClass negIdealValues tGammaDefinable_negIdealValues :=
    Quotient.sound (RingConGen.Rel.of _ _ (TGammaRelation.iso _ _ ⟨posToNegIdealHom⟩))
  rw [hcut, hiso]

private theorem fieldClass_posMaximalIdeal_eq_lift :
    letI : TopologicalSpace (PuiSort .vf) := Preorder.topology RealPuiseux
    fieldClass MOrd realPuiseuxOrdFullBase posMaximalIdealTVF =
      liftObjectClass ⟨1, tGammaSharpObject posIdealValues tGammaDefinable_posIdealValues⟩ := by
  let : TopologicalSpace (PuiSort .vf) := Preorder.topology RealPuiseux
  let U : RVObject MOrd realPuiseuxOrdFullBase 1 :=
    tGammaSharpObject posIdealValues tGammaDefinable_posIdealValues
  let i0 : Fin U.arity := (0 : Fin 1)
  have hi0 : ∀ i : Fin U.arity, i = i0 := fun i => Fin.fin_one_eq_zero (i : Fin 1)
  apply fieldClass_of_iso
  let e : TConvexIntegral.unaryVFCarrier
        {x : RealPuiseux | 0 < x ∧ x ∈ realPuiseuxValuationRing.nonunits} ≃
      ObjectLift.carrier U :=
    { toFun := fun a =>
        ⟨fun s => match s with
          | .vf => a.val .vf
          | .rv => fun _ => rv realPuiseuxValuationRing (a.val .vf 0),
         ⟨⟨fun _ => rv realPuiseuxValuationRing (a.val .vf 0),
           (mem_tGammaSharp_posIdealValues_iff _).mpr
             ⟨a.val .vf 0, a.property.1, a.property.2, rfl⟩⟩,
          rfl,
          funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl⟩⟩
      invFun := fun b =>
        ⟨fun s => match s with
          | .vf => b.val .vf
          | .rv => Fin.elim0,
         by
           obtain ⟨u, hu1, hu2⟩ := b.property
           have hmem : u.val ∈ tGammaSharp posIdealValues := u.property
           obtain ⟨y, hy_pos, hyM, hy_rv⟩ := (mem_tGammaSharp_posIdealValues_iff u.val).mp hmem
           have hrv_eq : rv realPuiseuxValuationRing (b.val .vf 0) =
               rv realPuiseuxValuationRing y := by
             have h2 : u.val i0 = rv realPuiseuxValuationRing (b.val .vf 0) :=
               congrFun hu2 (0 : Fin 1)
             exact h2.symm.trans hy_rv.symm
           have hval_eq : realPuiseuxValuationRing.valuation (b.val .vf 0) =
               realPuiseuxValuationRing.valuation y := by
             have h := congrArg (unsignedValue realPuiseuxValuationRing) hrv_eq
             simpa [unsignedValue_rv] using h
           have hpos : 0 < b.val .vf 0 := by
             rw [← isPositiveRV_rv_iff realPuiseuxValuationRing
               realPuiseuxValuationRing_isOrderConvex, hrv_eq,
               isPositiveRV_rv_iff realPuiseuxValuationRing
                 realPuiseuxValuationRing_isOrderConvex]
             exact hy_pos
           have hM : b.val .vf 0 ∈ realPuiseuxValuationRing.nonunits := by
             rw [ValuationSubring.mem_nonunits_iff, hval_eq]
             exact (ValuationSubring.mem_nonunits_iff _).mp hyM
           exact ⟨hpos, hM⟩⟩
      left_inv := fun a => by
        apply Subtype.ext; funext s i
        cases s with
        | vf => rfl
        | rv => exact i.elim0
      right_inv := fun b => by
        apply Subtype.ext; funext s i
        cases s with
        | vf => rfl
        | rv =>
          rw [hi0 i]
          obtain ⟨u, hu1, hu2⟩ := b.property
          have h1 : u.val i0 = b.val .rv i0 := congrFun hu1 i0
          have h2 : u.val i0 = rv realPuiseuxValuationRing (b.val .vf 0) :=
            congrFun hu2 (0 : Fin 1)
          exact h2.symm.trans h1 }
  refine ⟨e, ?_⟩
  let W := SumVariables (MixedVariables 1 (Fin 0)) (ObjectLift.Vars U)
  change SortedDefinableOver MOrd realPuiseuxOrdFullBase.carrier
    {w : SortedAssignment PuiSort W |
      ∃ ha : (fun s => w s ∘ Sum.inl) ∈
          TConvexIntegral.unaryVFCarrier
            {x : RealPuiseux | 0 < x ∧ x ∈ realPuiseuxValuationRing.nonunits},
        (e ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr}
  have hEq : {w : SortedAssignment PuiSort W |
        ∃ ha : (fun s => w s ∘ Sum.inl) ∈
            TConvexIntegral.unaryVFCarrier
              {x : RealPuiseux | 0 < x ∧ x ∈ realPuiseuxValuationRing.nonunits},
          (e ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr} =
      {w : SortedAssignment PuiSort W |
        (fun s => w s ∘ Sum.inl) ∈
          TConvexIntegral.unaryVFCarrier
            {x : RealPuiseux | 0 < x ∧ x ∈ realPuiseuxValuationRing.nonunits}} ∩
      ({w : SortedAssignment PuiSort W | w .vf (.inr (0 : Fin 1)) = w .vf (.inl (0 : Fin 1))} ∩
        {w : SortedAssignment PuiSort W |
          w .rv (.inr i0) = rv realPuiseuxValuationRing (w .vf (.inl (0 : Fin 1)))}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨ha, h⟩
      refine ⟨ha, ?_, ?_⟩
      · exact (congrFun (congrFun h .vf) (0 : Fin 1)).symm
      · exact (congrFun (congrFun h .rv) i0).symm
    · rintro ⟨ha, hv, hr⟩
      refine ⟨ha, ?_⟩
      funext s i
      cases s with
      | vf => rw [Fin.fin_one_eq_zero i]; exact hv.symm
      | rv => rw [hi0 i]; exact hr.symm
  rw [hEq]
  refine (TConvexIntegral.unaryVF_posMaximalIdeal_definable.pullback_relabel
    (fun _ => Sum.inl)).inter ?_
  let xL : SortedTerm orderedFieldLanguage ℚ
      (fun s => (realPuiseuxOrdFullBase.carrier s : Type 0) ⊕ W s) .vf :=
    .var (.inr (.inl (0 : Fin 1)))
  let xR : SortedTerm orderedFieldLanguage ℚ
      (fun s => (realPuiseuxOrdFullBase.carrier s : Type 0) ⊕ W s) .vf :=
    .var (.inr (.inr (0 : Fin 1)))
  let rR : SortedTerm orderedFieldLanguage ℚ
      (fun s => (realPuiseuxOrdFullBase.carrier s : Type 0) ⊕ W s) .rv :=
    .var (.inr (.inr i0))
  refine SortedDefinableOver.inter ?_ ?_
  · exact ⟨.equal xR xL, fun _ => Iff.rfl⟩
  · exact ⟨.equal rR (rvOf xL), fun _ => Iff.rfl⟩

private theorem chiT_posMaximalIdeal (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) :
    chiTg I T (kTVFClass posMaximalIdealTVF) = -1 ∧
      chiTb I T (kTVFClass posMaximalIdealTVF) = 0 := by
  let : TopologicalSpace (PuiSort .vf) := Preorder.topology RealPuiseux
  let yPlus : KTGammaStar :=
    SemiringGroupification.of KPlusTGammaStar
      (tGammaPieceClass posIdealValues tGammaDefinable_posIdealValues)
  have hyPlus_mem : yPlus ∈ KTGamma 1 :=
    AddSubgroup.subset_closure ⟨tGammaSingle posIdealValues tGammaDefinable_posIdealValues, rfl⟩
  have h2y : yPlus + yPlus =
      SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass realPuiseuxIdealValues tGammaDefinable_realPuiseuxIdealValues) := by
    rw [tGammaClass_ideal_eq_two_pos, (SemiringGroupification.of KPlusTGammaStar).map_add]
  have hchiG_y : T.tGammaChiG yPlus = -1 := by
    have h := congrArg T.tGammaChiG h2y
    rw [map_add, T.tGammaChiG_ideal] at h
    omega
  have hchiB_y : T.tGammaChiB yPlus = 0 := by
    have h := congrArg T.tGammaChiB h2y
    rw [map_add, T.tGammaChiB_ideal] at h
    omega
  have hpsi : T.psiT ((1 : KTRESStar) ⊗ₜ[KTGammaFinStar] yPlus) =
      SemiringGroupification.of KPlusTRVStar
        (objectClass MOrd realPuiseuxOrdFullBase
          ⟨1, tGammaSharpObject posIdealValues tGammaDefinable_posIdealValues⟩) := by
    rw [T.psiT_tmul, map_one, one_mul, T.valueFactor_of, T.valueFactorPlus_piece]
  have hint : ringIntegralT I (kTVFClass posMaximalIdealTVF) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar))
        (T.psiT ((1 : KTRESStar) ⊗ₜ[KTGammaFinStar] yPlus)) := by
    rw [hpsi, kTVFClass, fieldClass_posMaximalIdeal_eq_lift,
      ← liftClassHom_class I.liftsRV
        ⟨1, tGammaSharpObject posIdealValues tGammaDefinable_posIdealValues⟩,
      ringIntegralT_lift]
  constructor
  · rw [chiTg, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hint,
      T.ETgQuot_mk, T.ETg_psiT TConvexIntegral.kTRESGraded_one_mem hyPlus_mem, hchiG_y,
      map_one, pow_zero, one_mul, neg_one_zsmul]
  · rw [chiTb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hint,
      T.ETbQuot_mk, T.ETb_psiT TConvexIntegral.kTRESGraded_one_mem hyPlus_mem, hchiB_y,
      map_one, mul_zero, zero_zsmul]

private theorem integralR_posMaximalIdeal (I : RealPuiseuxIntegrationAndEulerData) :
    I.integralRg (kTVFClass posMaximalIdealTVF) = -1 ∧
      I.integralRb (kTVFClass posMaximalIdealTVF) = 0 := by
  let : TopologicalSpace (PuiSort .vf) := Preorder.topology RealPuiseux
  let : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let ptObj := residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    realPuiseuxRVPow realPuiseuxOrdFullBase
  have hptFin : ptObj.IsResidue MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel :=
    residuePoint_finite realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxSignedLabel
  have hM_eq : kTVFClass maximalIdealTVF =
      SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨1, ptObj⟩) :=
    congrArg (SemiringGroupification.of KPlusTVFStar)
      TConvexIntegral.fieldClass_maximalIdeal_eq_lift_point
  have hRgM : I.integralRg (kTVFClass maximalIdealTVF) = -1 := by
    rw [hM_eq]
    have h := (I.integralR_lift_residue ptObj hptFin).1
    rw [I.residueEuler_point] at h
    exact h
  have hRbM : I.integralRb (kTVFClass maximalIdealTVF) = 1 := by
    rw [hM_eq]
    have h := (I.integralR_lift_residue ptObj hptFin).2
    rw [I.residueEuler_point] at h
    exact h
  have hsplit := TConvexIntegral.kTVFClass_maximalIdeal_split
  constructor
  · have h := congrArg I.integralRg hsplit
    rw [hRgM, map_add, map_add, map_one] at h
    omega
  · have h := congrArg I.integralRb hsplit
    rw [hRbM, map_add, map_add, map_one] at h
    omega

private theorem kTVFStar_decomp (I : RealPuiseuxIntegrationAndEulerData) (z : KTVFStar) :
    z = (I.integralRb z : KTVFStar) +
      ((I.integralRb z - I.integralRg z : ℤ) : KTVFStar) * kTVFClass posMaximalIdealTVF := by
  let e : KTVFStar ≃+* ℤ × ℤ := I.integralG.trans twoPointProd
  apply e.injective
  have he (x : KTVFStar) : e x = (I.integralRg x, I.integralRb x) := I.twoPointProd_integralG x
  have hpos := integralR_posMaximalIdeal I
  rw [he z, map_add, map_mul, map_intCast, map_intCast, he (kTVFClass posMaximalIdealTVF),
    hpos.1, hpos.2]
  ext <;> simp

end TopologicalMilnor

/-- For every choice of integration and `TΓ`-data `(I, T)`, the geometric Euler characteristic
`chiTg I T` factors as the integer cast of `I.integralRg`. -/
theorem chiTg_eq_intCast_integralRg (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) :
    chiTg I T = (Int.castRingHom KTRES).comp I.integralRg := by
  apply RingHom.ext
  intro z
  conv_lhs => rw [TopologicalMilnor.kTVFStar_decomp I z]
  rw [map_add, map_mul, map_intCast, map_intCast, (TopologicalMilnor.chiT_posMaximalIdeal I T).1]
  change (I.integralRb z : KTRES) + ((I.integralRb z - I.integralRg z : ℤ) : KTRES) * (-1) =
    (I.integralRg z : KTRES)
  rw [Int.cast_sub]
  ring

/-- For every choice of integration and `TΓ`-data `(I, T)`, the bounded Euler characteristic
`chiTb I T` factors as the integer cast of `I.integralRb`. -/
theorem chiTb_eq_intCast_integralRb (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) :
    chiTb I T = (Int.castRingHom KTRES).comp I.integralRb := by
  apply RingHom.ext
  intro z
  conv_lhs => rw [TopologicalMilnor.kTVFStar_decomp I z]
  rw [map_add, map_mul, map_intCast, map_intCast, (TopologicalMilnor.chiT_posMaximalIdeal I T).2]
  change (I.integralRb z : KTRES) + ((I.integralRb z - I.integralRg z : ℤ) : KTRES) * 0 =
    (I.integralRb z : KTRES)
  rw [mul_zero, add_zero]

/-- Any two choices of `RealPuiseuxIntegrationAndEulerData` induce the same geometric Euler
characteristic `K TVF_* →+* ℤ`. -/
theorem integralRg_eq (I I' : RealPuiseuxIntegrationAndEulerData) :
    I.integralRg = I'.integralRg := by
  rcases I.integral_ringHom I'.integralRg with h | h
  · exact h.symm
  · exfalso
    have hv := DFunLike.congr_fun h (kTVFClass posMaximalIdealTVF)
    rw [(TopologicalMilnor.integralR_posMaximalIdeal I').1,
      (TopologicalMilnor.integralR_posMaximalIdeal I).2] at hv
    omega

/-- Any two choices of `RealPuiseuxIntegrationAndEulerData` induce the same bounded Euler
characteristic `K TVF_* →+* ℤ`. -/
theorem integralRb_eq (I I' : RealPuiseuxIntegrationAndEulerData) :
    I.integralRb = I'.integralRb := by
  rcases I.integral_ringHom I'.integralRb with h | h
  · exfalso
    have hv := DFunLike.congr_fun h (kTVFClass posMaximalIdealTVF)
    rw [(TopologicalMilnor.integralR_posMaximalIdeal I').2,
      (TopologicalMilnor.integralR_posMaximalIdeal I).1] at hv
    omega
  · exact h.symm

/-- Any two choices of data `(I, T)` and `(I', T')` induce the same geometric generalized Euler
characteristic `chiTg I T = chiTg I' T' : K TVF_* →+* K TRES`. -/
theorem chiTg_eq (I I' : RealPuiseuxIntegrationAndEulerData)
    (T T' : RealPuiseuxTGammaAndPsiData) :
    chiTg I T = chiTg I' T' := by
  rw [chiTg_eq_intCast_integralRg I T, chiTg_eq_intCast_integralRg I' T', integralRg_eq I I']

/-- Any two choices of data `(I, T)` and `(I', T')` induce the same bounded generalized Euler
characteristic `chiTb I T = chiTb I' T' : K TVF_* →+* K TRES`. -/
theorem chiTb_eq (I I' : RealPuiseuxIntegrationAndEulerData)
    (T T' : RealPuiseuxTGammaAndPsiData) :
    chiTb I T = chiTb I' T' := by
  rw [chiTb_eq_intCast_integralRb I T, chiTb_eq_intCast_integralRb I' T', integralRb_eq I I']

/-- Example 4.8 for every choice of data `(I, T)`: for every real `a > 0`,
`χ^T_g([(0, a] \ 𝓜^+]) = 1` and `χ^T_b([(0, a] \ 𝓜^+]) = 0` in `K TRES`. -/
theorem example_4_8_halfOpenDiff (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) (a : ℝ) (ha : 0 < a) :
    chiTg I T (kTVFClass (halfOpenDiffPosMaximalIdealTVF a)) = 1 ∧
      chiTb I T (kTVFClass (halfOpenDiffPosMaximalIdealTVF a)) = 0 := by
  have hd := TConvexIntegral.kTVFClass_halfOpenDiff_eq_neg a ha
  have hpos := TopologicalMilnor.chiT_posMaximalIdeal I T
  constructor
  · rw [hd, map_neg, hpos.1, neg_neg]
  · rw [hd, map_neg, hpos.2, neg_zero]

/-- Example 4.8 in `ℤ` for every choice of `I`, `T`, and `eK : K TRES ≃+* ℤ`: for every real
`a > 0`, `eK (χ^T_g([(0, a] \ 𝓜^+])) = 1` and `eK (χ^T_b([(0, a] \ 𝓜^+])) = 0`. -/
theorem example_4_8_halfOpenDiff_int (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) (eK : KTRES ≃+* ℤ) (a : ℝ) (ha : 0 < a) :
    eK (chiTg I T (kTVFClass (halfOpenDiffPosMaximalIdealTVF a))) = 1 ∧
      eK (chiTb I T (kTVFClass (halfOpenDiffPosMaximalIdealTVF a))) = 0 := by
  have h := example_4_8_halfOpenDiff I T a ha
  exact ⟨by rw [h.1, map_one], by rw [h.2, map_zero]⟩

/-! ### Part 2: Notation 4.11 (topological and Puiseux Milnor fibres) -/

/-- The squared Euclidean norm `∑ i, x i ^ 2` on `K^N`. -/
def sqNorm {N : ℕ} {K : Type*} [CommRing K] (x : Fin N → K) : K :=
  ∑ i : Fin N, x i ^ 2

/-- The polynomial `∑ i, X_i^2` representing the squared Euclidean norm on `K^N`. -/
def sqNormPoly (N : ℕ) (K : Type*) [CommRing K] : MvPolynomial (Fin N) K :=
  ∑ i : Fin N, MvPolynomial.X i ^ 2

@[simp]
theorem eval_sqNormPoly {N : ℕ} {K : Type*} [CommRing K] (x : Fin N → K) :
    MvPolynomial.eval x (sqNormPoly N K) = sqNorm x := by
  simp [sqNormPoly, sqNorm]

@[simp]
theorem map_sqNormPoly {N : ℕ} {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) :
    MvPolynomial.map φ (sqNormPoly N K) = sqNormPoly N L := by
  simp [sqNormPoly]

theorem sqNorm_nonneg {N : ℕ} {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : Fin N → K) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_sqNorm {N : ℕ} {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : Fin N → K) (i : Fin N) : x i ^ 2 ≤ sqNorm x :=
  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The distinguished positive infinitesimal `t = puiseuxRoot 1 ∈ 𝓜^+` of `RealPuiseux`. -/
def puiseuxUniformizer : RealPuiseux :=
  puiseuxRoot (k := ℝ) 1

theorem puiseuxUniformizer_pos : (0 : RealPuiseux) < puiseuxUniformizer :=
  puiseuxRoot_real_pos 1

theorem puiseuxUniformizer_mem_nonunits :
    puiseuxUniformizer ∈ realPuiseuxValuationRing.nonunits := by
  rw [puiseuxUniformizer, mem_realPuiseuxValuationRing_nonunits_iff, puiseuxRoot_coe,
    HahnSeries.orderTop_single one_ne_zero]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

theorem puiseuxUniformizer_lt_real {a : ℝ} (ha : 0 < a) :
    puiseuxUniformizer < realToRealPuiseux a := by
  have habs := OrderedPuiseux.abs_lt_real_of_mem_nonunits puiseuxUniformizer_mem_nonunits ha
  rwa [abs_of_pos puiseuxUniformizer_pos] at habs

/-- The set `𝓜^+ = {x ∈ 𝓜 | 0 < x}` of positive elements of the maximal ideal of
`RealPuiseux`. -/
def posMaximalIdeal : Set RealPuiseux :=
  {x | 0 < x ∧ x ∈ realPuiseuxValuationRing.nonunits}

/-- The set `𝓤^+ = {r ∈ O \ 𝓜 | 0 < r}` of positive units of `realPuiseuxValuationRing`. -/
def posValuationUnits : Set RealPuiseux :=
  {r | 0 < r ∧ r ∈ realPuiseuxValuationRing ∧ r ∉ realPuiseuxValuationRing.nonunits}

theorem realToRealPuiseux_mem_posValuationUnits {r : ℝ} (hr : 0 < r) :
    realToRealPuiseux r ∈ posValuationUnits := by
  refine ⟨by rw [← map_zero realToRealPuiseux]; exact realToRealPuiseux_strictMono hr,
    realToRealPuiseux_mem_valuationRing r, ?_⟩
  rw [mem_realPuiseuxValuationRing_nonunits_iff, realToRealPuiseux_coe, HahnSeries.C_apply,
    HahnSeries.orderTop_single hr.ne']
  exact lt_irrefl _

theorem mem_nonunits_sq_iff (x : RealPuiseux) :
    x ^ 2 ∈ realPuiseuxValuationRing.nonunits ↔ x ∈ realPuiseuxValuationRing.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff, map_pow]
  constructor
  · intro h
    by_contra hge
    rw [not_lt] at hge
    have h1 : (1 : realPuiseuxValuationRing.ValueGroup) ≤
        realPuiseuxValuationRing.valuation x ^ 2 := by
      rw [sq]
      simpa using mul_le_mul' hge hge
    exact not_lt_of_ge h1 h
  · intro h
    calc realPuiseuxValuationRing.valuation x ^ 2
        = realPuiseuxValuationRing.valuation x * realPuiseuxValuationRing.valuation x := sq _
      _ ≤ realPuiseuxValuationRing.valuation x * 1 := mul_le_mul_of_nonneg_left h.le zero_le
      _ = realPuiseuxValuationRing.valuation x := mul_one _
      _ < 1 := h

/-- A tuple in `RealPuiseux^N` has all coordinates in `𝓜` if and only if its squared Euclidean
norm lies in `𝓜`. -/
theorem sqNorm_mem_nonunits_iff {N : ℕ} (x : Fin N → RealPuiseux) :
    sqNorm x ∈ realPuiseuxValuationRing.nonunits ↔
      ∀ i : Fin N, x i ∈ realPuiseuxValuationRing.nonunits := by
  constructor
  · intro h i
    rw [← mem_nonunits_sq_iff]
    exact mem_nonunits_of_nonneg_of_le (sq_nonneg _) (sq_le_sqNorm x i) h
  · intro h
    have hsum : ∀ s : Finset (Fin N),
        (∑ i ∈ s, x i ^ 2) ∈ realPuiseuxValuationRing.nonunits := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, ValuationSubring.mem_nonunits_iff, map_zero]
        exact zero_lt_one
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, ValuationSubring.mem_nonunits_iff]
        have hi2 : realPuiseuxValuationRing.valuation (x i ^ 2) < 1 :=
          (ValuationSubring.mem_nonunits_iff _).mp ((mem_nonunits_sq_iff _).mpr (h i))
        have hs2 : realPuiseuxValuationRing.valuation (∑ j ∈ s, x j ^ 2) < 1 :=
          (ValuationSubring.mem_nonunits_iff _).mp ih
        exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hi2 hs2)
    exact hsum Finset.univ

theorem sqNorm_lt_sq_of_mem_nonunits {N : ℕ} {x : Fin N → RealPuiseux}
    (hx : ∀ i, x i ∈ realPuiseuxValuationRing.nonunits) {r : RealPuiseux}
    (hr_pos : 0 < r) (hr_notM : r ∉ realPuiseuxValuationRing.nonunits) :
    sqNorm x < r ^ 2 := by
  obtain ⟨c, hc_pos, hc_lt⟩ := exists_pos_real_lt_of_not_mem_nonunits hr_pos hr_notM
  have hsqM : sqNorm x ∈ realPuiseuxValuationRing.nonunits :=
    (sqNorm_mem_nonunits_iff x).mpr hx
  have hlt_c2 : sqNorm x < realToRealPuiseux (c ^ 2) := by
    have habs := OrderedPuiseux.abs_lt_real_of_mem_nonunits hsqM (pow_pos hc_pos 2)
    rwa [abs_of_nonneg (sqNorm_nonneg x)] at habs
  have hc2_lt : realToRealPuiseux (c ^ 2) < r ^ 2 := by
    rw [map_pow]
    have hc_pos' : (0 : RealPuiseux) < realToRealPuiseux c := by
      rw [← map_zero realToRealPuiseux]
      exact realToRealPuiseux_strictMono hc_pos
    nlinarith
  exact hlt_c2.trans hc2_lt

/-! #### Semialgebraic Milnor fibres over `ℝ` and over `RealPuiseux` -/

/-- Auxiliary formula asserting `F_j(x) = 0` for all `j : Fin C.equations`, over `ℝ`. -/
private def chartEquationsFormula (C : GermChart) : Semialgebraic.Formula ℝ C.ambient :=
  Trivialization.conjList ((List.finRange C.equations).map fun j => .zero (C.F j))

private theorem holds_chartEquationsFormula (C : GermChart) (x : Fin C.ambient → ℝ) :
    (chartEquationsFormula C).holds x ↔
      ∀ j : Fin C.equations, MvPolynomial.eval x (C.F j) = 0 := by
  simp [chartEquationsFormula, Trivialization.holds_conjList]

private theorem holds_baseChange_chartEquationsFormula (C : GermChart)
    (x : Fin C.ambient → RealPuiseux) :
    ((chartEquationsFormula C).baseChange RealPuiseux).holds x ↔
      ∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0 := by
  simp [chartEquationsFormula, Trivialization.baseChange_conjList, Trivialization.holds_conjList,
    Semialgebraic.Formula.baseChange, algebraMap_real_realPuiseux_eq]

/-- Notation 4.11: the closed real topological Milnor fibre
`F̄_{a, r} = {x ∈ X(ℝ) | ‖x‖² ≤ r² ∧ f(x) = a}` in a polynomial chart `C`. -/
def closedRealMilnorFiber (C : GermChart) (a r : ℝ) : Set (Fin C.ambient → ℝ) :=
  {x | (∀ j : Fin C.equations, MvPolynomial.eval x (C.F j) = 0) ∧
    sqNorm x ≤ r ^ 2 ∧ MvPolynomial.eval x C.f = a}

/-- Notation 4.11: the open real topological Milnor fibre
`F_{a, r} = {x ∈ X(ℝ) | ‖x‖² < r² ∧ f(x) = a}` in a polynomial chart `C`. -/
def openRealMilnorFiber (C : GermChart) (a r : ℝ) : Set (Fin C.ambient → ℝ) :=
  {x | (∀ j : Fin C.equations, MvPolynomial.eval x (C.F j) = 0) ∧
    sqNorm x < r ^ 2 ∧ MvPolynomial.eval x C.f = a}

theorem isSemialgebraic_closedRealMilnorFiber (C : GermChart) (a r : ℝ) :
    Semialgebraic.IsSemialgebraic (closedRealMilnorFiber C a r) := by
  refine ⟨.and (chartEquationsFormula C)
      (.and (.neg (.pos (sqNormPoly C.ambient ℝ - MvPolynomial.C (r ^ 2))))
        (.zero (C.f - MvPolynomial.C a))), ?_⟩
  ext x
  simp only [closedRealMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    holds_chartEquationsFormula, map_sub, eval_sqNormPoly, MvPolynomial.eval_C,
    sub_pos, not_lt, sub_eq_zero]

theorem isSemialgebraic_openRealMilnorFiber (C : GermChart) (a r : ℝ) :
    Semialgebraic.IsSemialgebraic (openRealMilnorFiber C a r) := by
  refine ⟨.and (chartEquationsFormula C)
      (.and (.pos (MvPolynomial.C (r ^ 2) - sqNormPoly C.ambient ℝ))
        (.zero (C.f - MvPolynomial.C a))), ?_⟩
  ext x
  simp only [openRealMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    holds_chartEquationsFormula, map_sub, eval_sqNormPoly, MvPolynomial.eval_C,
    sub_pos, sub_eq_zero]

/-- The class `[F̄_{a, r}] ∈ KDef ℝ` of the closed real topological Milnor fibre. -/
def closedRealMilnorFiberClass (C : GermChart) (a r : ℝ) : KDef ℝ :=
  KDef.clsSet (closedRealMilnorFiber C a r) (isSemialgebraic_closedRealMilnorFiber C a r)

/-- The class `[F_{a, r}] ∈ KDef ℝ` of the open real topological Milnor fibre. -/
def openRealMilnorFiberClass (C : GermChart) (a r : ℝ) : KDef ℝ :=
  KDef.clsSet (openRealMilnorFiber C a r) (isSemialgebraic_openRealMilnorFiber C a r)

/-- Notation 4.11: the closed Puiseux Milnor fibre
`𝓕̄_r = {x ∈ X(puR) | ‖x‖² ≤ r² ∧ f(x) = t}` for `r ∈ RealPuiseux`. -/
def closedPuiseuxMilnorFiber (C : GermChart) (r : RealPuiseux) :
    Set (Fin C.ambient → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
    sqNorm x ≤ r ^ 2 ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f) = puiseuxUniformizer}

/-- Notation 4.11: the open Puiseux Milnor fibre
`𝓕_r = {x ∈ X(puR) | ‖x‖² < r² ∧ f(x) = t}` for `r ∈ RealPuiseux`. -/
def openPuiseuxMilnorFiber (C : GermChart) (r : RealPuiseux) :
    Set (Fin C.ambient → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
    sqNorm x < r ^ 2 ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f) = puiseuxUniformizer}

/-- Notation 4.11: the boundary `∂𝓕̄_r = {x ∈ X(puR) | ‖x‖² = r² ∧ f(x) = t}` for
`r ∈ RealPuiseux`. -/
def boundaryPuiseuxMilnorFiber (C : GermChart) (r : RealPuiseux) :
    Set (Fin C.ambient → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
    sqNorm x = r ^ 2 ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f) = puiseuxUniformizer}

theorem boundaryPuiseuxMilnorFiber_eq_sdiff (C : GermChart) (r : RealPuiseux) :
    boundaryPuiseuxMilnorFiber C r =
      closedPuiseuxMilnorFiber C r \ openPuiseuxMilnorFiber C r := by
  ext x
  simp only [boundaryPuiseuxMilnorFiber, closedPuiseuxMilnorFiber, openPuiseuxMilnorFiber,
    Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hF, hsq, hf⟩
    exact ⟨⟨hF, hsq.le, hf⟩, fun ⟨_, hlt, _⟩ => hlt.ne hsq⟩
  · rintro ⟨⟨hF, hle, hf⟩, hnot⟩
    refine ⟨hF, le_antisymm hle ?_, hf⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hnot ⟨hF, hlt, hf⟩

theorem openPuiseuxMilnorFiber_disjoint_boundary (C : GermChart) (r : RealPuiseux) :
    Disjoint (openPuiseuxMilnorFiber C r) (boundaryPuiseuxMilnorFiber C r) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hlt, _⟩ ⟨_, heq, _⟩
  exact hlt.ne heq

theorem openPuiseuxMilnorFiber_union_boundary (C : GermChart) (r : RealPuiseux) :
    openPuiseuxMilnorFiber C r ∪ boundaryPuiseuxMilnorFiber C r =
      closedPuiseuxMilnorFiber C r := by
  ext x
  simp only [Set.mem_union, openPuiseuxMilnorFiber, boundaryPuiseuxMilnorFiber,
    closedPuiseuxMilnorFiber, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hF, hlt, hf⟩ | ⟨hF, heq, hf⟩)
    · exact ⟨hF, hlt.le, hf⟩
    · exact ⟨hF, heq.le, hf⟩
  · rintro ⟨hF, hle, hf⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hF, hlt, hf⟩
    · exact Or.inr ⟨hF, heq, hf⟩

theorem isSemialgebraic_closedPuiseuxMilnorFiber (C : GermChart) (r : RealPuiseux) :
    Semialgebraic.IsSemialgebraic (closedPuiseuxMilnorFiber C r) := by
  refine ⟨.and ((chartEquationsFormula C).baseChange RealPuiseux)
      (.and (.neg (.pos (sqNormPoly C.ambient RealPuiseux - MvPolynomial.C (r ^ 2))))
        (.zero (MvPolynomial.map realToRealPuiseux C.f - MvPolynomial.C puiseuxUniformizer))), ?_⟩
  ext x
  simp only [closedPuiseuxMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    holds_baseChange_chartEquationsFormula, map_sub, eval_sqNormPoly, MvPolynomial.eval_C,
    sub_pos, not_lt, sub_eq_zero]

theorem isSemialgebraic_openPuiseuxMilnorFiber (C : GermChart) (r : RealPuiseux) :
    Semialgebraic.IsSemialgebraic (openPuiseuxMilnorFiber C r) := by
  refine ⟨.and ((chartEquationsFormula C).baseChange RealPuiseux)
      (.and (.pos (MvPolynomial.C (r ^ 2) - sqNormPoly C.ambient RealPuiseux))
        (.zero (MvPolynomial.map realToRealPuiseux C.f - MvPolynomial.C puiseuxUniformizer))), ?_⟩
  ext x
  simp only [openPuiseuxMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    holds_baseChange_chartEquationsFormula, map_sub, eval_sqNormPoly, MvPolynomial.eval_C,
    sub_pos, sub_eq_zero]

theorem isSemialgebraic_boundaryPuiseuxMilnorFiber (C : GermChart) (r : RealPuiseux) :
    Semialgebraic.IsSemialgebraic (boundaryPuiseuxMilnorFiber C r) := by
  refine ⟨.and ((chartEquationsFormula C).baseChange RealPuiseux)
      (.and (.zero (sqNormPoly C.ambient RealPuiseux - MvPolynomial.C (r ^ 2)))
        (.zero (MvPolynomial.map realToRealPuiseux C.f - MvPolynomial.C puiseuxUniformizer))), ?_⟩
  ext x
  simp only [boundaryPuiseuxMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
    holds_baseChange_chartEquationsFormula, map_sub, eval_sqNormPoly, MvPolynomial.eval_C,
    sub_eq_zero]

/-- The class `[𝓕̄_r] ∈ KDef RealPuiseux` of the closed Puiseux Milnor fibre. -/
def closedPuiseuxMilnorFiberClass (C : GermChart) (r : RealPuiseux) : KDef RealPuiseux :=
  KDef.clsSet (closedPuiseuxMilnorFiber C r) (isSemialgebraic_closedPuiseuxMilnorFiber C r)

/-- The class `[𝓕_r] ∈ KDef RealPuiseux` of the open Puiseux Milnor fibre. -/
def openPuiseuxMilnorFiberClass (C : GermChart) (r : RealPuiseux) : KDef RealPuiseux :=
  KDef.clsSet (openPuiseuxMilnorFiber C r) (isSemialgebraic_openPuiseuxMilnorFiber C r)

/-- The class `[∂𝓕̄_r] ∈ KDef RealPuiseux` of the boundary of the Puiseux Milnor fibre. -/
def boundaryPuiseuxMilnorFiberClass (C : GermChart) (r : RealPuiseux) : KDef RealPuiseux :=
  KDef.clsSet (boundaryPuiseuxMilnorFiber C r) (isSemialgebraic_boundaryPuiseuxMilnorFiber C r)

/-- Additivity `[𝓕̄_r] = [𝓕_r] + [∂𝓕̄_r]` in `KDef RealPuiseux`. -/
theorem closedPuiseuxMilnorFiberClass_eq_add (C : GermChart) (r : RealPuiseux) :
    closedPuiseuxMilnorFiberClass C r =
      openPuiseuxMilnorFiberClass C r + boundaryPuiseuxMilnorFiberClass C r := by
  unfold closedPuiseuxMilnorFiberClass openPuiseuxMilnorFiberClass boundaryPuiseuxMilnorFiberClass
  have h1 := KDef.cls_eq_of_domain_eq (isSemialgebraic_closedPuiseuxMilnorFiber C r)
    ((isSemialgebraic_openPuiseuxMilnorFiber C r).union
      (isSemialgebraic_boundaryPuiseuxMilnorFiber C r))
    (openPuiseuxMilnorFiber_union_boundary C r).symm
  exact h1.trans (KDef.cls_disjointUnion (isSemialgebraic_openPuiseuxMilnorFiber C r)
    (isSemialgebraic_boundaryPuiseuxMilnorFiber C r)
    (openPuiseuxMilnorFiber_disjoint_boundary C r))

/-! #### The infinitesimal Milnor fibre `𝓕` as a `TVF_*` object -/

/-- Notation 4.11: the infinitesimal Milnor fibre
`𝓕 = {x ∈ X(puR) | ∀ i, x i ∈ 𝓜 ∧ f(x) = t}` in `RealPuiseux^N`. -/
def infinitesimalMilnorFiber (C : GermChart) : Set (Fin C.ambient → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
    (∀ i : Fin C.ambient, x i ∈ realPuiseuxValuationRing.nonunits) ∧
    MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f) = puiseuxUniformizer}

theorem mem_infinitesimalMilnorFiber_iff_sqNorm (C : GermChart)
    (x : Fin C.ambient → RealPuiseux) :
    x ∈ infinitesimalMilnorFiber C ↔
      (∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
      sqNorm x ∈ realPuiseuxValuationRing.nonunits ∧
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f) = puiseuxUniformizer := by
  simp only [infinitesimalMilnorFiber, Set.mem_ofPred_eq, sqNorm_mem_nonunits_iff]

theorem infinitesimalMilnorFiber_subset_open {C : GermChart} {r : RealPuiseux}
    (hr_pos : 0 < r) (hr_notM : r ∉ realPuiseuxValuationRing.nonunits) :
    infinitesimalMilnorFiber C ⊆ openPuiseuxMilnorFiber C r := by
  rintro x ⟨hF, hxM, hf⟩
  exact ⟨hF, sqNorm_lt_sq_of_mem_nonunits hxM hr_pos hr_notM, hf⟩

theorem infinitesimalMilnorFiber_subset_closed {C : GermChart} {r : RealPuiseux}
    (hr_pos : 0 < r) (hr_notM : r ∉ realPuiseuxValuationRing.nonunits) :
    infinitesimalMilnorFiber C ⊆ closedPuiseuxMilnorFiber C r := by
  rintro x ⟨hF, hxM, hf⟩
  exact ⟨hF, (sqNorm_lt_sq_of_mem_nonunits hxM hr_pos hr_notM).le, hf⟩

/-- Notation 4.11: `𝓕 = ⋂_{r ∈ ℝ^+} 𝓕̄_r`. -/
theorem infinitesimalMilnorFiber_eq_iInter_closed_real (C : GermChart) :
    infinitesimalMilnorFiber C =
      ⋂ (r : ℝ) (_ : 0 < r), closedPuiseuxMilnorFiber C (realToRealPuiseux r) := by
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro hx r hr
    have hu := realToRealPuiseux_mem_posValuationUnits hr
    exact infinitesimalMilnorFiber_subset_closed hu.1 hu.2.2 hx
  · intro hall
    have h1 := hall 1 zero_lt_one
    refine ⟨h1.1, fun i => OrderedPuiseux.mem_nonunits_of_abs_lt_inv_nat fun k => ?_, h1.2.2⟩
    have hr_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
    have hk := (hall (((k + 2 : ℕ) : ℝ)⁻¹) hr_pos).2.1
    have hsq_le : x i ^ 2 ≤ (realToRealPuiseux (((k + 2 : ℕ) : ℝ)⁻¹)) ^ 2 :=
      (sq_le_sqNorm x i).trans hk
    have hr_pos' : (0 : RealPuiseux) < realToRealPuiseux (((k + 2 : ℕ) : ℝ)⁻¹) := by
      rw [← map_zero realToRealPuiseux]
      exact realToRealPuiseux_strictMono hr_pos
    have habs_le : |x i| ≤ realToRealPuiseux (((k + 2 : ℕ) : ℝ)⁻¹) := by
      have hsq_abs : |x i| ^ 2 ≤ (realToRealPuiseux (((k + 2 : ℕ) : ℝ)⁻¹)) ^ 2 := by
        simpa [sq_abs] using hsq_le
      nlinarith [abs_nonneg (x i)]
    have hlt_real : (((k + 2 : ℕ) : ℝ)⁻¹) < (((k + 1 : ℕ) : ℝ)⁻¹) := by
      have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hlt2 : ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self (k + 1)
      exact (inv_lt_inv₀ (by positivity) hpos1).mpr hlt2
    have hcast :
        ((k + 1 : ℕ) : RealPuiseux)⁻¹ = realToRealPuiseux (((k + 1 : ℕ) : ℝ)⁻¹) := by
      rw [map_inv₀, map_natCast]
    rw [hcast]
    exact habs_le.trans_lt (realToRealPuiseux_strictMono hlt_real)

/-- Notation 4.11: `𝓕 = ⋂_{r ∈ ℝ^+} 𝓕_r`. -/
theorem infinitesimalMilnorFiber_eq_iInter_open_real (C : GermChart) :
    infinitesimalMilnorFiber C =
      ⋂ (r : ℝ) (_ : 0 < r), openPuiseuxMilnorFiber C (realToRealPuiseux r) := by
  apply Set.Subset.antisymm
  · refine Set.subset_iInter fun r => Set.subset_iInter fun hr => ?_
    have hu := realToRealPuiseux_mem_posValuationUnits hr
    exact infinitesimalMilnorFiber_subset_open hu.1 hu.2.2
  · rw [infinitesimalMilnorFiber_eq_iInter_closed_real]
    refine Set.subset_iInter fun r => Set.subset_iInter fun hr => ?_
    intro x hx
    have h := Set.mem_iInter₂.mp hx r hr
    exact ⟨h.1, h.2.1.le, h.2.2⟩

/-- Notation 4.11: `𝓕 = ⋂_{r ∈ 𝓤^+} 𝓕̄_r`. -/
theorem infinitesimalMilnorFiber_eq_iInter_closed_units (C : GermChart) :
    infinitesimalMilnorFiber C =
      ⋂ r ∈ posValuationUnits, closedPuiseuxMilnorFiber C r := by
  apply Set.Subset.antisymm
  · exact Set.subset_iInter fun r => Set.subset_iInter fun hr =>
      infinitesimalMilnorFiber_subset_closed hr.1 hr.2.2
  · rw [infinitesimalMilnorFiber_eq_iInter_closed_real]
    refine Set.subset_iInter fun r => Set.subset_iInter fun hr => ?_
    intro x hx
    exact Set.mem_iInter₂.mp hx (realToRealPuiseux r) (realToRealPuiseux_mem_posValuationUnits hr)

/-- Notation 4.11: `𝓕 = ⋂_{r ∈ 𝓤^+} 𝓕_r`. -/
theorem infinitesimalMilnorFiber_eq_iInter_open_units (C : GermChart) :
    infinitesimalMilnorFiber C =
      ⋂ r ∈ posValuationUnits, openPuiseuxMilnorFiber C r := by
  apply Set.Subset.antisymm
  · exact Set.subset_iInter fun r => Set.subset_iInter fun hr =>
      infinitesimalMilnorFiber_subset_open hr.1 hr.2.2
  · rw [infinitesimalMilnorFiber_eq_iInter_open_real]
    refine Set.subset_iInter fun r => Set.subset_iInter fun hr => ?_
    intro x hx
    exact Set.mem_iInter₂.mp hx (realToRealPuiseux r) (realToRealPuiseux_mem_posValuationUnits hr)

/-- The infinitesimal Milnor fibre `𝓕` is definable in `realPuiseuxTCVFStructure` over
`realPuiseuxOrdFullBase`. -/
theorem infinitesimalMilnorFiber_definable (C : GermChart) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (semialgebraicVFCarrier (infinitesimalMilnorFiber C)) := by
  let S_alg : Set (Fin C.ambient → RealPuiseux) :=
    {x | (∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f) = puiseuxUniformizer}
  have hS_alg : Semialgebraic.IsSemialgebraic S_alg := by
    refine ⟨.and ((chartEquationsFormula C).baseChange RealPuiseux)
        (.zero (MvPolynomial.map realToRealPuiseux C.f - MvPolynomial.C puiseuxUniformizer)), ?_⟩
    ext x
    simp only [S_alg, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
      holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.eval_C, sub_eq_zero]
  have hcoord (i : Fin C.ambient) :
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
            (MixedVariables C.ambient (Fin 0)) |
          a .vf i ∈ realPuiseuxValuationRing.nonunits} := by
    let relabel : ∀ s, MixedVariables 1 (Fin 0) s → MixedVariables C.ambient (Fin 0) s
      | .vf => fun _ => i
      | .rv => Fin.elim0
    exact TConvexIntegral.unaryVF_maximalIdeal_definable.pullback_relabel relabel
  have hEq : semialgebraicVFCarrier (infinitesimalMilnorFiber C) =
      semialgebraicVFCarrier S_alg ∩
        ⋂ i : Fin C.ambient,
          {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
              (MixedVariables C.ambient (Fin 0)) |
            a .vf i ∈ realPuiseuxValuationRing.nonunits} := by
    ext a
    simp only [semialgebraicVFCarrier, infinitesimalMilnorFiber, S_alg, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [hEq]
  exact (semialgebraicVFCarrier_definable hS_alg).inter (SortedDefinableOver.iInter hcoord)

/-- The infinitesimal Milnor fibre `𝓕` as an object of `TVF_*`. -/
def infinitesimalMilnorFiberVF (C : GermChart) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  ⟨C.ambient,
    { vfArity := C.ambient
      rvArity := 0
      carrier := semialgebraicVFCarrier (infinitesimalMilnorFiber C)
      definable := infinitesimalMilnorFiber_definable C
      dimension := ambient_vf_dimension_bound _
      finiteFibers := fun _ => Set.toFinite _ }⟩

/-- The class `[𝓕] ∈ K TVF_*` of the infinitesimal Milnor fibre. -/
def infinitesimalMilnorFiberClass (C : GermChart) : KTVFStar :=
  kTVFClass (infinitesimalMilnorFiberVF C)

/-! #### The sets `(0, r] \ 𝓜^+` and `(0, r) \ 𝓜^+` as `TVF_*` objects -/

/-- The subset `(0, r] \ 𝓜^+` of `RealPuiseux`. -/
def IocDiffPosMaximalIdeal (r : RealPuiseux) : Set RealPuiseux :=
  Set.Ioc 0 r \ posMaximalIdeal

/-- The subset `(0, r) \ 𝓜^+` of `RealPuiseux`. -/
def IooDiffPosMaximalIdeal (r : RealPuiseux) : Set RealPuiseux :=
  Set.Ioo 0 r \ posMaximalIdeal

theorem unaryVF_IocDiffPosMaximalIdeal_definable (r : RealPuiseux) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (TConvexIntegral.unaryVFCarrier (IocDiffPosMaximalIdeal r)) := by
  have hEq : TConvexIntegral.unaryVFCarrier (IocDiffPosMaximalIdeal r) =
      TConvexIntegral.unaryVFCarrier (Set.Ioc 0 r) ∩
        (TConvexIntegral.unaryVFCarrier posMaximalIdeal)ᶜ := rfl
  rw [hEq]
  exact (TConvexIntegral.unaryVF_Ioc_definable 0 r).inter
    TConvexIntegral.unaryVF_posMaximalIdeal_definable.compl

theorem unaryVF_Ioo_definable (b c : RealPuiseux) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (TConvexIntegral.unaryVFCarrier (Set.Ioo b c)) := by
  have hS : Semialgebraic.IsSemialgebraic {u : Fin 1 → RealPuiseux | u 0 ∈ Set.Ioo b c} := by
    refine ⟨.and (.pos (MvPolynomial.X 0 - MvPolynomial.C b))
        (.pos (MvPolynomial.C c - MvPolynomial.X 0)), ?_⟩
    ext u
    simp [Set.mem_Ioo, sub_pos]
  exact semialgebraicVFCarrier_definable hS

theorem unaryVF_IooDiffPosMaximalIdeal_definable (r : RealPuiseux) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (TConvexIntegral.unaryVFCarrier (IooDiffPosMaximalIdeal r)) := by
  have hEq : TConvexIntegral.unaryVFCarrier (IooDiffPosMaximalIdeal r) =
      TConvexIntegral.unaryVFCarrier (Set.Ioo 0 r) ∩
        (TConvexIntegral.unaryVFCarrier posMaximalIdeal)ᶜ := rfl
  rw [hEq]
  exact (unaryVF_Ioo_definable 0 r).inter
    TConvexIntegral.unaryVF_posMaximalIdeal_definable.compl

/-- The `TVF_*` object `(0, r] \ 𝓜^+` for `r : RealPuiseux`. -/
def IocDiffPosMaximalIdealVF (r : RealPuiseux) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
  TConvexIntegral.unaryVFObject (IocDiffPosMaximalIdeal r)
    (unaryVF_IocDiffPosMaximalIdeal_definable r)

/-- The `TVF_*` object `(0, r) \ 𝓜^+` for `r : RealPuiseux`. -/
def IooDiffPosMaximalIdealVF (r : RealPuiseux) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
  TConvexIntegral.unaryVFObject (IooDiffPosMaximalIdeal r)
    (unaryVF_IooDiffPosMaximalIdeal_definable r)

/-- For a real `a`, `IocDiffPosMaximalIdealVF (realToRealPuiseux a)` has the same `K TVF_*` class
as `halfOpenDiffPosMaximalIdealTVF a`. -/
theorem kTVFClass_IocDiff_real (a : ℝ) :
    kTVFClass (IocDiffPosMaximalIdealVF (realToRealPuiseux a)) =
      kTVFClass (halfOpenDiffPosMaximalIdealTVF a) :=
  rfl

/-- For any positive non-infinitesimal `r : RealPuiseux`,
`[(0, r] \ 𝓜^+] = [(0, r) \ 𝓜^+] + 1` in `K TVF_*`. -/
theorem kTVFClass_IocDiff_eq_IooDiff_add_one {r : RealPuiseux} (hr_pos : 0 < r)
    (hr_notM : r ∉ realPuiseuxValuationRing.nonunits) :
    kTVFClass (IocDiffPosMaximalIdealVF r) =
      kTVFClass (IooDiffPosMaximalIdealVF r) + 1 := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  have hsing_def : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (TConvexIntegral.unaryVFCarrier ({r} : Set RealPuiseux)) := by
    have hS : Semialgebraic.IsSemialgebraic
        {u : Fin 1 → RealPuiseux | u 0 ∈ ({r} : Set RealPuiseux)} :=
      ⟨.zero (MvPolynomial.X 0 - MvPolynomial.C r), by ext u; simp [sub_eq_zero]⟩
    exact semialgebraicVFCarrier_definable hS
  let singObj := TConvexIntegral.unaryVFObject ({r} : Set RealPuiseux) hsing_def
  have hsing_one : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase singObj = 1 := by
    let a₀ :
        SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables 1 (Fin 0)) :=
      fun s => match s with | .vf => fun _ => r | .rv => Fin.elim0
    refine field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (VFRelation.one singObj ⟨a₀, ?_⟩)
    ext a
    change a .vf (0 : Fin 1) = r ↔ a = a₀
    constructor
    · intro h
      funext s i
      cases s with
      | vf => rw [Fin.fin_one_eq_zero i]; exact h
      | rv => exact i.elim0
    · intro h
      exact congrFun (congrFun h .vf) (0 : Fin 1)
  have hcut : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (IocDiffPosMaximalIdealVF r) =
      fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (IooDiffPosMaximalIdealVF r) +
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase singObj := by
    apply TConvexIntegral.unaryVF_cut
    · rw [Set.disjoint_left]
      rintro x ⟨⟨_, hlt⟩, _⟩ rfl
      exact hlt.ne rfl
    · ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, IooDiffPosMaximalIdeal,
        IocDiffPosMaximalIdeal, Set.mem_sdiff, Set.mem_Ioo, Set.mem_Ioc, posMaximalIdeal,
        Set.mem_ofPred_eq]
      constructor
      · rintro (⟨⟨h0, hlt⟩, hnot⟩ | rfl)
        · exact ⟨⟨h0, hlt.le⟩, hnot⟩
        · exact ⟨⟨hr_pos, le_rfl⟩, fun h => hr_notM h.2⟩
      · rintro ⟨⟨h0, hle⟩, hnot⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inl ⟨⟨h0, hlt⟩, hnot⟩
        · exact Or.inr rfl
  rw [kTVFClass, kTVFClass, hcut, hsing_one,
    (SemiringGroupification.of KPlusTVFStar).map_add,
    (SemiringGroupification.of KPlusTVFStar).map_one]

/-! ### Part 3: Lemma 4.13 -/

/-- **Lemma 4.13**: Under semialgebraic trivialization, for every polynomial germ chart `C` there
exists a positive real threshold `s` such that for every positive non-infinitesimal
`r < realToRealPuiseux s` in `RealPuiseux`, in `K TVF_*`:
`[𝓕] = [𝓕̄_r] - [(0, r] \ 𝓜^+] · [∂𝓕̄_r]` and
`[𝓕] = [𝓕_r] - [(0, r) \ 𝓜^+] · [∂𝓕̄_r]`. -/
theorem lemma_4_13 (htriv : SemialgebraicTrivialization) (C : GermChart) :
    ∃ s : ℝ, 0 < s ∧
      ∀ r : RealPuiseux, 0 < r → r ∉ realPuiseuxValuationRing.nonunits →
        r < realToRealPuiseux s →
        infinitesimalMilnorFiberClass C =
          defTInclusion (closedPuiseuxMilnorFiberClass C r) -
            kTVFClass (IocDiffPosMaximalIdealVF r) *
              defTInclusion (boundaryPuiseuxMilnorFiberClass C r) ∧
        infinitesimalMilnorFiberClass C =
          defTInclusion (openPuiseuxMilnorFiberClass C r) -
            kTVFClass (IooDiffPosMaximalIdealVF r) *
              defTInclusion (boundaryPuiseuxMilnorFiberClass C r) := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  let N := C.ambient
  let A : Set (Fin (N + 1) → RealPuiseux) :=
    {z | 0 < z 0 ∧ Fin.tail z ∈ boundaryPuiseuxMilnorFiber C (z 0)}
  have hA : Semialgebraic.IsSemialgebraic A := by
    let φF : Semialgebraic.Formula RealPuiseux (N + 1) :=
      Trivialization.preimageFormula Fin.succ ((chartEquationsFormula C).baseChange RealPuiseux)
    let φNorm : Semialgebraic.Formula RealPuiseux (N + 1) :=
      .zero (MvPolynomial.rename Fin.succ (sqNormPoly N RealPuiseux) - MvPolynomial.X 0 ^ 2)
    let φf : Semialgebraic.Formula RealPuiseux (N + 1) :=
      .zero (MvPolynomial.rename Fin.succ (MvPolynomial.map realToRealPuiseux C.f) -
        MvPolynomial.C puiseuxUniformizer)
    refine ⟨.and (.pos (MvPolynomial.X 0)) (.and φF (.and φNorm φf)), ?_⟩
    ext z
    simp only [A, boundaryPuiseuxMilnorFiber, Set.mem_ofPred_eq, Semialgebraic.Formula.holds,
      φF, φNorm, φf, Trivialization.holds_preimageFormula,
      holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.eval_rename, eval_sqNormPoly,
      map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    rfl
  obtain ⟨k, p, hp, htriv_p⟩ := htriv.trivialize RealPuiseux A hA
  obtain ⟨i, s, hs_pos, hJ_mem⟩ := exists_unit_openPartitionInterval_realPuiseux p hp
  refine ⟨s, hs_pos, fun r hr_pos hr_notM hr_lt => ?_⟩
  let J : Set RealPuiseux := openPartitionInterval p i
  have hr_J : r ∈ J := hJ_mem r hr_pos hr_notM hr_lt
  obtain ⟨e, hproj⟩ := htriv_p i r hr_J
  have hproj_symm : ∀ w : familyRestrict A J, (e.equiv.symm w).val 0 = w.val 0 := by
    intro w
    have h := hproj (e.equiv.symm w)
    rw [e.equiv.apply_symm_apply] at h
    exact h.symm
  have hfiber_r : familyFiber A r = boundaryPuiseuxMilnorFiber C r := by
    ext x
    simp only [mem_familyFiber, A, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, hr_pos,
      true_and]
  have hIoc_sub_J : IocDiffPosMaximalIdeal r ⊆ J := by
    rintro u ⟨⟨hu0, hule⟩, hunot⟩
    have hunotM : u ∉ realPuiseuxValuationRing.nonunits := fun h => hunot ⟨hu0, h⟩
    exact hJ_mem u hu0 hunotM (hule.trans_lt hr_lt)
  -- Definability of `𝓕̄_r \ 𝓕`
  let diffSet : Set (Fin N → RealPuiseux) :=
    closedPuiseuxMilnorFiber C r \ infinitesimalMilnorFiber C
  have hdiff_def : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (semialgebraicVFCarrier diffSet) := by
    have hEq : semialgebraicVFCarrier diffSet =
        semialgebraicVFCarrier (closedPuiseuxMilnorFiber C r) ∩
          (semialgebraicVFCarrier (infinitesimalMilnorFiber C))ᶜ := rfl
    rw [hEq]
    exact (semialgebraicVFCarrier_definable (isSemialgebraic_closedPuiseuxMilnorFiber C r)).inter
      (infinitesimalMilnorFiber_definable C).compl
  let diffObj : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
    ⟨N,
      { vfArity := N
        rvArity := 0
        carrier := semialgebraicVFCarrier diffSet
        definable := hdiff_def
        dimension := ambient_vf_dimension_bound _
        finiteFibers := fun _ => Set.toFinite _ }⟩
  let closedObj : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
    semialgebraicVFObject ⟨N, closedPuiseuxMilnorFiber C r,
      isSemialgebraic_closedPuiseuxMilnorFiber C r⟩
  let bdyObj : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
    semialgebraicVFObject ⟨N, boundaryPuiseuxMilnorFiber C r,
      isSemialgebraic_boundaryPuiseuxMilnorFiber C r⟩
  -- Cut: `[𝓕̄_r] = [𝓕] + [𝓕̄_r \ 𝓕]`
  have hcut : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase closedObj =
      fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (infinitesimalMilnorFiberVF C) +
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase diffObj := by
    have hdisj : Disjoint (semialgebraicVFCarrier (infinitesimalMilnorFiber C))
        (semialgebraicVFCarrier diffSet) := by
      rw [Set.disjoint_left]
      rintro a ha ⟨_, hna⟩
      exact hna ha
    have hcov : semialgebraicVFCarrier (infinitesimalMilnorFiber C) ∪
        semialgebraicVFCarrier diffSet =
        semialgebraicVFCarrier (closedPuiseuxMilnorFiber C r) := by
      ext a
      change a .vf ∈ infinitesimalMilnorFiber C ∪ diffSet ↔
        a .vf ∈ closedPuiseuxMilnorFiber C r
      rw [Set.union_sdiff_cancel (infinitesimalMilnorFiber_subset_closed hr_pos hr_notM)]
    exact field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (VFRelation.cut closedObj (infinitesimalMilnorFiberVF C) diffObj
        (semialgebraicVFCarrier (infinitesimalMilnorFiber C))
        (semialgebraicVFCarrier diffSet)
        (infinitesimalMilnorFiber_definable C) hdiff_def hdisj hcov
        (MixedDefinablyEquivalent.refl (infinitesimalMilnorFiber_definable C))
        (MixedDefinablyEquivalent.refl hdiff_def))
  -- Product bijection: `((0, r] \ 𝓜^+) × ∂𝓕̄_r ≃ 𝓕̄_r \ 𝓕`
  have hposSqrt : ∀ x : Fin N → RealPuiseux, x ∈ diffSet →
      ∃! u : RealPuiseux, 0 < u ∧ u ^ 2 = sqNorm x := by
    intro x ⟨hx_closed, hx_notF⟩
    have hsq_notM : sqNorm x ∉ realPuiseuxValuationRing.nonunits := fun hM =>
      hx_notF ((mem_infinitesimalMilnorFiber_iff_sqNorm C x).mpr
        ⟨hx_closed.1, hM, hx_closed.2.2⟩)
    have hsq_ne : sqNorm x ≠ 0 := by
      intro h0
      apply hsq_notM
      rw [h0, ValuationSubring.mem_nonunits_iff, map_zero]
      exact zero_lt_one
    have hsq_pos : 0 < sqNorm x := lt_of_le_of_ne (sqNorm_nonneg x) hsq_ne.symm
    obtain ⟨v, hv⟩ := realPuiseux_isSquare_of_pos hsq_pos
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hv; exact hsq_ne hv
    refine ⟨|v|, ⟨abs_pos.mpr hv_ne, by rw [sq_abs, sq, ← hv]⟩,
      fun u ⟨hu_pos, hu_sq⟩ => ?_⟩
    have h1 : u ^ 2 = |v| ^ 2 := by rw [hu_sq, sq_abs, sq, ← hv]
    have h2 : (u - |v|) * (u + |v|) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · linarith [abs_pos.mpr hv_ne]
  have hsq_le_sq : ∀ {u : RealPuiseux}, 0 < u → u ≤ r → u ^ 2 ≤ r ^ 2 := fun hu0 hle => by
    rw [sq, sq]
    exact mul_le_mul hle hle hu0.le hr_pos.le
  have hle_of_sq : ∀ {u : RealPuiseux}, u ^ 2 ≤ r ^ 2 → u ≤ r := fun {u} hsq => by
    by_contra hgt
    rw [not_le] at hgt
    have hlt : r ^ 2 < u ^ 2 := by
      rw [sq, sq]
      exact mul_lt_mul'' hgt hgt hr_pos.le hr_pos.le
    exact not_le_of_gt hlt hsq
  have hmemA : ∀ (u : RealPuiseux) (x : Fin N → RealPuiseux), 0 < u →
      x ∈ boundaryPuiseuxMilnorFiber C u → Fin.cons u x ∈ A := by
    intro u x hu hx
    simp only [A, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons]
    exact ⟨hu, hx⟩
  have hprod_equiv :
      MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (mixedProduct (TConvexIntegral.unaryVFCarrier (IocDiffPosMaximalIdeal r))
          (semialgebraicVFCarrier (boundaryPuiseuxMilnorFiber C r)))
        (semialgebraicVFCarrier diffSet) := by
    let Dom := mixedProduct (TConvexIntegral.unaryVFCarrier (IocDiffPosMaximalIdeal r))
      (semialgebraicVFCarrier (boundaryPuiseuxMilnorFiber C r))
    let Cod := semialgebraicVFCarrier diffSet
    let eqv : Dom ≃ Cod :=
      { toFun := fun a =>
          let u : RealPuiseux := a.val .vf (.inl 0)
          let y : Fin N → RealPuiseux := fun j => a.val .vf (.inr j)
          have hu_mem : u ∈ IocDiffPosMaximalIdeal r := a.property.1
          have hy_mem : y ∈ familyFiber A r := hfiber_r.symm ▸ a.property.2
          have hz_mem : Fin.cons u y ∈ familyProd J (familyFiber A r) :=
            (cons_mem_familyProd J (familyFiber A r) u y).mpr ⟨hIoc_sub_J hu_mem, hy_mem⟩
          let w := e.equiv ⟨Fin.cons u y, hz_mem⟩
          have hw0 : w.val 0 = u := by simpa using hproj ⟨Fin.cons u y, hz_mem⟩
          have hw_bdy : Fin.tail w.val ∈ boundaryPuiseuxMilnorFiber C u := by
            have h := w.property.1.2
            rwa [hw0] at h
          ⟨fun s => match s with | .vf => Fin.tail w.val | .rv => Fin.elim0,
            by
              refine ⟨⟨hw_bdy.1, ?_, hw_bdy.2.2⟩, ?_⟩
              · rw [hw_bdy.2.1]
                exact hsq_le_sq hu_mem.1.1 hu_mem.1.2
              · intro hF
                have hsqM : sqNorm (Fin.tail w.val) ∈ realPuiseuxValuationRing.nonunits :=
                  ((mem_infinitesimalMilnorFiber_iff_sqNorm C _).mp hF).2.1
                rw [hw_bdy.2.1, mem_nonunits_sq_iff] at hsqM
                exact hu_mem.2 ⟨hu_mem.1.1, hsqM⟩⟩
        invFun := fun b =>
          let x : Fin N → RealPuiseux := b.val .vf
          let hu_ex := hposSqrt x b.property
          let u : RealPuiseux := hu_ex.choose
          have hu_pos : 0 < u := hu_ex.choose_spec.1.1
          have hu_sq : u ^ 2 = sqNorm x := hu_ex.choose_spec.1.2
          have hu_le : u ≤ r := hle_of_sq (hu_sq.trans_le b.property.1.2.1)
          have hu_notM : u ∉ realPuiseuxValuationRing.nonunits := fun hM =>
            b.property.2 ((mem_infinitesimalMilnorFiber_iff_sqNorm C x).mpr
              ⟨b.property.1.1, hu_sq ▸ (mem_nonunits_sq_iff u).mpr hM, b.property.1.2.2⟩)
          have hu_mem : u ∈ IocDiffPosMaximalIdeal r :=
            ⟨⟨hu_pos, hu_le⟩, fun h => hu_notM h.2⟩
          have hw_mem : Fin.cons u x ∈ familyRestrict A J :=
            (cons_mem_familyRestrict A J u x).mpr
              ⟨hmemA u x hu_pos ⟨b.property.1.1, hu_sq.symm, b.property.1.2.2⟩,
                hIoc_sub_J hu_mem⟩
          let z := e.equiv.symm ⟨Fin.cons u x, hw_mem⟩
          ⟨fun s => match s with
            | .vf => Sum.elim (fun _ => u) (Fin.tail z.val)
            | .rv => fun i => by cases i with | inl j => exact j.elim0 | inr j => exact j.elim0,
           ⟨hu_mem, by
              show Fin.tail z.val ∈ boundaryPuiseuxMilnorFiber C r
              rw [← hfiber_r]
              exact z.property.2⟩⟩
        left_inv := fun a => by
          apply Subtype.ext
          funext s i
          cases s with
          | rv => cases i with | inl j => exact j.elim0 | inr j => exact j.elim0
          | vf =>
            let u : RealPuiseux := a.val .vf (.inl 0)
            let y : Fin N → RealPuiseux := fun j => a.val .vf (.inr j)
            have hu_pos : 0 < u := a.property.1.1.1
            have hu_le : u ≤ r := a.property.1.1.2
            have hz_mem : Fin.cons u y ∈ familyProd J (familyFiber A r) :=
              (cons_mem_familyProd J (familyFiber A r) u y).mpr
                ⟨hIoc_sub_J a.property.1, hfiber_r.symm ▸ a.property.2⟩
            let w := e.equiv ⟨Fin.cons u y, hz_mem⟩
            have hw0 : w.val 0 = u := by simpa using hproj ⟨Fin.cons u y, hz_mem⟩
            have hw_bdy : Fin.tail w.val ∈ boundaryPuiseuxMilnorFiber C u := by
              have h := w.property.1.2; rwa [hw0] at h
            have hdiff_w : Fin.tail w.val ∈ diffSet := by
              refine ⟨⟨hw_bdy.1, ?_, hw_bdy.2.2⟩, ?_⟩
              · rw [hw_bdy.2.1]; exact hsq_le_sq hu_pos hu_le
              · intro hF
                have hM := ((mem_infinitesimalMilnorFiber_iff_sqNorm C _).mp hF).2.1
                rw [hw_bdy.2.1, mem_nonunits_sq_iff] at hM
                exact a.property.1.2 ⟨hu_pos, hM⟩
            have hu_uniq : (hposSqrt (Fin.tail w.val) hdiff_w).choose = u :=
              ((hposSqrt (Fin.tail w.val) hdiff_w).choose_spec.2 u
                ⟨hu_pos, hw_bdy.2.1.symm⟩).symm
            have hcons_w : Fin.cons (hposSqrt (Fin.tail w.val) hdiff_w).choose (Fin.tail w.val) =
                w.val := by
              rw [hu_uniq, ← hw0]
              exact Fin.cons_self_tail w.val
            cases i with
            | inl j =>
              rw [Fin.fin_one_eq_zero j]
              exact hu_uniq
            | inr j =>
              have hw_mem' :
                  Fin.cons (hposSqrt (Fin.tail w.val) hdiff_w).choose (Fin.tail w.val) ∈
                    familyRestrict A J := hcons_w.symm ▸ w.property
              have hsub : (⟨Fin.cons (hposSqrt (Fin.tail w.val) hdiff_w).choose (Fin.tail w.val),
                  hw_mem'⟩ : familyRestrict A J) = w := Subtype.ext hcons_w
              change Fin.tail (e.equiv.symm ⟨Fin.cons (hposSqrt (Fin.tail w.val) hdiff_w).choose
                (Fin.tail w.val), hw_mem'⟩).val j = y j
              rw [hsub, e.equiv.symm_apply_apply]
              simp [y]
        right_inv := fun b => by
          apply Subtype.ext
          funext s i
          cases s with
          | rv => exact i.elim0
          | vf =>
            let x : Fin N → RealPuiseux := b.val .vf
            let hu_ex := hposSqrt x b.property
            let u : RealPuiseux := hu_ex.choose
            have hu_pos : 0 < u := hu_ex.choose_spec.1.1
            have hu_sq : u ^ 2 = sqNorm x := hu_ex.choose_spec.1.2
            have hu_le : u ≤ r := hle_of_sq (hu_sq.trans_le b.property.1.2.1)
            have hu_notM : u ∉ realPuiseuxValuationRing.nonunits := fun hM =>
              b.property.2 ((mem_infinitesimalMilnorFiber_iff_sqNorm C x).mpr
                ⟨b.property.1.1, hu_sq ▸ (mem_nonunits_sq_iff u).mpr hM, b.property.1.2.2⟩)
            have hw_mem : Fin.cons u x ∈ familyRestrict A J :=
              (cons_mem_familyRestrict A J u x).mpr
                ⟨hmemA u x hu_pos ⟨b.property.1.1, hu_sq.symm, b.property.1.2.2⟩,
                  hIoc_sub_J ⟨⟨hu_pos, hu_le⟩, fun h => hu_notM h.2⟩⟩
            let z := e.equiv.symm ⟨Fin.cons u x, hw_mem⟩
            have hz0 : z.val 0 = u := by simpa using hproj_symm ⟨Fin.cons u x, hw_mem⟩
            have hcons_z : Fin.cons u (Fin.tail z.val) = z.val := by
              rw [← hz0]
              exact Fin.cons_self_tail z.val
            have hz_mem' : Fin.cons u (Fin.tail z.val) ∈ familyProd J (familyFiber A r) :=
              hcons_z.symm ▸ z.property
            have hsub : (⟨Fin.cons u (Fin.tail z.val), hz_mem'⟩ :
                familyProd J (familyFiber A r)) = z := Subtype.ext hcons_z
            change Fin.tail (e.equiv ⟨Fin.cons u (Fin.tail z.val), hz_mem'⟩).val i = x i
            rw [hsub, e.equiv.apply_symm_apply]
            simp [x] }
    refine ⟨eqv, ?_⟩
    let W := SumVariables (SumVariables (MixedVariables 1 (Fin 0)) (MixedVariables N (Fin 0)))
      (MixedVariables N (Fin 0))
    let relIoc : ∀ s, MixedVariables 1 (Fin 0) s → W s
      | .vf => fun _ => .inl (.inl 0)
      | .rv => Fin.elim0
    let relGraph : ∀ s, MixedVariables ((N + 1) + (N + 1)) (Fin 0) s → W s
      | .vf => Fin.addCases
          (Fin.cons (.inl (.inl 0)) (fun j => .inl (.inr j)))
          (Fin.cons (.inl (.inl 0)) (fun j => .inr j))
      | .rv => Fin.elim0
    have hrel_vf (w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W) :
        w .vf ∘ relGraph .vf =
          Fin.append (Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inl (.inr j))))
            (Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inr j))) := by
      funext k
      refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · dsimp only [Function.comp_apply, relGraph]
        rw [Fin.addCases_left, Fin.append_left]
        refine Fin.cases ?_ (fun j => ?_) a <;> simp
      · dsimp only [Function.comp_apply, relGraph]
        rw [Fin.addCases_right, Fin.append_right]
        refine Fin.cases ?_ (fun j => ?_) b <;> simp
    have hGraphEq :
        {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          ∃ ha : (fun s => w s ∘ Sum.inl) ∈ Dom,
            (eqv ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr} =
        {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          (fun s => w s ∘ relIoc s) ∈
            TConvexIntegral.unaryVFCarrier (IocDiffPosMaximalIdeal r)} ∩
        {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          (fun s => w s ∘ relGraph s) ∈
            semialgebraicVFCarrier (semialgebraicGraph e.equiv)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, semialgebraicVFCarrier, hrel_vf,
        append_mem_semialgebraicGraph, TConvexIntegral.unaryVFCarrier]
      change (∃ ha : (fun s => w s ∘ Sum.inl) ∈ Dom,
          (eqv ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr) ↔
        w .vf (.inl (.inl 0)) ∈ IocDiffPosMaximalIdeal r ∧
          ∃ hz : Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inl (.inr j))) ∈
              familyProd J (familyFiber A r),
            (e.equiv ⟨_, hz⟩).val =
              Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inr j))
      constructor
      · rintro ⟨ha, heq⟩
        have hu_mem : w .vf (.inl (.inl 0)) ∈ IocDiffPosMaximalIdeal r := ha.1
        have hz_mem : Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inl (.inr j))) ∈
            familyProd J (familyFiber A r) :=
          (cons_mem_familyProd J (familyFiber A r) _ _).mpr
            ⟨hIoc_sub_J hu_mem, hfiber_r.symm ▸ ha.2⟩
        refine ⟨hu_mem, hz_mem, ?_⟩
        let v := (e.equiv ⟨Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inl (.inr j))),
          hz_mem⟩).val
        have htail : Fin.tail v = fun j => w .vf (.inr j) := by
          funext j
          exact congrFun (congrFun heq .vf) j
        have h0 : v 0 = w .vf (.inl (.inl 0)) := by
          simpa using hproj ⟨_, hz_mem⟩
        have hcons : Fin.cons (w .vf (.inl (.inl 0))) (Fin.tail v) = v := by
          rw [← h0]
          exact Fin.cons_self_tail v
        change v = Fin.cons (w .vf (.inl (.inl 0))) (fun j => w .vf (.inr j))
        rw [← htail, hcons]
      · rintro ⟨hu_mem, hz_mem, heval⟩
        have hy_mem : (fun j => w .vf (.inl (.inr j))) ∈ boundaryPuiseuxMilnorFiber C r := by
          rw [← hfiber_r]
          exact ((cons_mem_familyProd J (familyFiber A r) _ _).mp hz_mem).2
        have ha : (fun s => w s ∘ Sum.inl) ∈ Dom := ⟨hu_mem, hy_mem⟩
        refine ⟨ha, ?_⟩
        funext s j
        cases s with
        | rv => exact j.elim0
        | vf =>
          change Fin.tail (e.equiv ⟨_, hz_mem⟩).val j = w .vf (.inr j)
          rw [heval]
          simp
    unfold DefinableRelation
    rw [hGraphEq]
    exact ((unaryVF_IocDiffPosMaximalIdeal_definable r).pullback_relabel relIoc).inter
      ((semialgebraicVFCarrier_definable e.semialgebraic_graph).pullback_relabel relGraph)
  have hprod : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase diffObj =
      fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (IocDiffPosMaximalIdealVF r) *
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase bdyObj :=
    field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (VFRelation.product (IocDiffPosMaximalIdealVF r) bdyObj diffObj hprod_equiv)
  have hfirst : infinitesimalMilnorFiberClass C =
      defTInclusion (closedPuiseuxMilnorFiberClass C r) -
        kTVFClass (IocDiffPosMaximalIdealVF r) *
          defTInclusion (boundaryPuiseuxMilnorFiberClass C r) := by
    have hcls : kTVFClass closedObj =
        infinitesimalMilnorFiberClass C +
          kTVFClass (IocDiffPosMaximalIdealVF r) * kTVFClass bdyObj := by
      unfold infinitesimalMilnorFiberClass kTVFClass
      rw [hcut, hprod, (SemiringGroupification.of KPlusTVFStar).map_add,
        (SemiringGroupification.of KPlusTVFStar).map_mul]
    have hclosed_eq : defTInclusion (closedPuiseuxMilnorFiberClass C r) = kTVFClass closedObj :=
      defTInclusion_clsSet _ _
    have hbdy_eq : defTInclusion (boundaryPuiseuxMilnorFiberClass C r) = kTVFClass bdyObj :=
      defTInclusion_clsSet _ _
    rw [hclosed_eq, hbdy_eq, hcls, add_sub_cancel_right]
  refine ⟨hfirst, ?_⟩
  have hadd : defTInclusion (closedPuiseuxMilnorFiberClass C r) =
      defTInclusion (openPuiseuxMilnorFiberClass C r) +
        defTInclusion (boundaryPuiseuxMilnorFiberClass C r) := by
    rw [closedPuiseuxMilnorFiberClass_eq_add, map_add]
  rw [hfirst, hadd, kTVFClass_IocDiff_eq_IooDiff_add_one hr_pos hr_notM]
  ring

/-! ### Part 4: Lemma 4.14 -/

/-- **Lemma 4.14**: For every polynomial germ chart `C` and real `r > 0`, there is `a₀ > 0` such
that for every real `a ∈ (0, a₀)`, the o-minimal Euler characteristics of `F̄_{a, r}` and
`F_{a, r}` over `ℝ` agree with those of `𝓕̄_r` and `𝓕_r` over `RealPuiseux`. -/
theorem lemma_4_14
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    (C : GermChart) (r : ℝ) (_hr : 0 < r) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r) =
        ominimalEuler hcell heuler RealPuiseux
          (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r)) ∧
      ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) =
        ominimalEuler hcell heuler RealPuiseux
          (openPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
  let N := C.ambient
  let φF : Semialgebraic.Formula ℝ (N + 1) :=
    Trivialization.preimageFormula Fin.succ (chartEquationsFormula C)
  let φf : Semialgebraic.Formula ℝ (N + 1) :=
    .zero (MvPolynomial.rename Fin.succ C.f - MvPolynomial.X 0)
  let φClosed : Semialgebraic.Formula ℝ (N + 1) :=
    .and φF (.and (.neg (.pos (MvPolynomial.rename Fin.succ (sqNormPoly N ℝ) -
      MvPolynomial.C (r ^ 2)))) φf)
  let φOpen : Semialgebraic.Formula ℝ (N + 1) :=
    .and φF (.and (.pos (MvPolynomial.C (r ^ 2) -
      MvPolynomial.rename Fin.succ (sqNormPoly N ℝ))) φf)
  have hClosedR (a : ℝ) :
      familyFiber {z : Fin (N + 1) → ℝ | φClosed.holds z} a = closedRealMilnorFiber C a r := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φClosed, φF, φf, Semialgebraic.Formula.holds,
      Trivialization.holds_preimageFormula, holds_chartEquationsFormula, map_sub,
      MvPolynomial.eval_rename, eval_sqNormPoly, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sub_pos, not_lt, sub_eq_zero, closedRealMilnorFiber]
    rfl
  have hOpenR (a : ℝ) :
      familyFiber {z : Fin (N + 1) → ℝ | φOpen.holds z} a = openRealMilnorFiber C a r := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φOpen, φF, φf, Semialgebraic.Formula.holds,
      Trivialization.holds_preimageFormula, holds_chartEquationsFormula, map_sub,
      MvPolynomial.eval_rename, eval_sqNormPoly, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sub_pos, sub_eq_zero, openRealMilnorFiber]
    rfl
  have hClosedPuR :
      familyFiber {z : Fin (N + 1) → RealPuiseux | (φClosed.baseChange RealPuiseux).holds z}
        puiseuxUniformizer = closedPuiseuxMilnorFiber C (realToRealPuiseux r) := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φClosed, φF, φf,
      Semialgebraic.Formula.baseChange, Trivialization.baseChange_preimageFormula,
      Semialgebraic.Formula.holds, Trivialization.holds_preimageFormula,
      holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.map_rename,
      MvPolynomial.eval_rename, map_sqNormPoly, eval_sqNormPoly, MvPolynomial.map_C,
      MvPolynomial.eval_C, MvPolynomial.map_X, MvPolynomial.eval_X, algebraMap_real_realPuiseux_eq,
      map_pow, sub_pos, not_lt, sub_eq_zero, closedPuiseuxMilnorFiber]
    rfl
  have hOpenPuR :
      familyFiber {z : Fin (N + 1) → RealPuiseux | (φOpen.baseChange RealPuiseux).holds z}
        puiseuxUniformizer = openPuiseuxMilnorFiber C (realToRealPuiseux r) := by
    ext x
    simp only [mem_familyFiber, Set.mem_ofPred_eq, φOpen, φF, φf,
      Semialgebraic.Formula.baseChange, Trivialization.baseChange_preimageFormula,
      Semialgebraic.Formula.holds, Trivialization.holds_preimageFormula,
      holds_baseChange_chartEquationsFormula, map_sub, MvPolynomial.map_rename,
      MvPolynomial.eval_rename, map_sqNormPoly, eval_sqNormPoly, MvPolynomial.map_C,
      MvPolynomial.eval_C, MvPolynomial.map_X, MvPolynomial.eval_X, algebraMap_real_realPuiseux_eq,
      map_pow, sub_pos, sub_eq_zero, openPuiseuxMilnorFiber]
    rfl
  obtain ⟨a₁, ha₁_pos, hEqClosed⟩ :=
    ominimalEuler_family_real_eq_realPuiseux hQE hcell heuler htriv φClosed
  obtain ⟨a₂, ha₂_pos, hEqOpen⟩ :=
    ominimalEuler_family_real_eq_realPuiseux hQE hcell heuler htriv φOpen
  refine ⟨min a₁ a₂, lt_min ha₁_pos ha₂_pos, fun a ha_pos ha_lt => ⟨?_, ?_⟩⟩
  · have h := hEqClosed a ha_pos (ha_lt.trans_le (min_le_left a₁ a₂))
    have hL : KDef.clsSet (familyFiber {z : Fin (N + 1) → ℝ | φClosed.holds z} a)
          (isSemialgebraic_familyFiber ⟨φClosed, rfl⟩ a) =
        closedRealMilnorFiberClass C a r :=
      KDef.cls_eq_of_domain_eq _ (isSemialgebraic_closedRealMilnorFiber C a r) (hClosedR a)
    have hR : KDef.clsSet
          (familyFiber {z : Fin (N + 1) → RealPuiseux | (φClosed.baseChange RealPuiseux).holds z}
            puiseuxUniformizer)
          (isSemialgebraic_familyFiber
            ⟨φClosed.baseChange RealPuiseux, rfl⟩ puiseuxUniformizer) =
        closedPuiseuxMilnorFiberClass C (realToRealPuiseux r) :=
      KDef.cls_eq_of_domain_eq _
        (isSemialgebraic_closedPuiseuxMilnorFiber C (realToRealPuiseux r)) hClosedPuR
    rw [← hL, ← hR]
    exact h
  · have h := hEqOpen a ha_pos (ha_lt.trans_le (min_le_right a₁ a₂))
    have hL : KDef.clsSet (familyFiber {z : Fin (N + 1) → ℝ | φOpen.holds z} a)
          (isSemialgebraic_familyFiber ⟨φOpen, rfl⟩ a) =
        openRealMilnorFiberClass C a r :=
      KDef.cls_eq_of_domain_eq _ (isSemialgebraic_openRealMilnorFiber C a r) (hOpenR a)
    have hR : KDef.clsSet
          (familyFiber {z : Fin (N + 1) → RealPuiseux | (φOpen.baseChange RealPuiseux).holds z}
            puiseuxUniformizer)
          (isSemialgebraic_familyFiber
            ⟨φOpen.baseChange RealPuiseux, rfl⟩ puiseuxUniformizer) =
        openPuiseuxMilnorFiberClass C (realToRealPuiseux r) :=
      KDef.cls_eq_of_domain_eq _
        (isSemialgebraic_openPuiseuxMilnorFiber C (realToRealPuiseux r)) hOpenPuR
    rw [← hL, ← hR]
    exact h

/-! ### Part 5: Proposition 4.12 -/

/-- **Proposition 4.12**: For every polynomial germ chart `C`, there is a positive real `r₀` such
that for every real `r ∈ (0, r₀)` there is a positive real `a₀` with, for every real
`a ∈ (0, a₀)`:
`eK (χ^T_b([𝓕])) = χ([F̄_{a, r}])` and `eK (χ^T_g([𝓕])) = χ([F_{a, r}])`. -/
theorem proposition_4_12
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ)
    (C : GermChart) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        eK (chiTb I T (infinitesimalMilnorFiberClass C)) =
          ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r) ∧
        eK (chiTg I T (infinitesimalMilnorFiberClass C)) =
          ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) := by
  obtain ⟨r₀, hr₀_pos, h413⟩ := lemma_4_13 htriv C
  refine ⟨r₀, hr₀_pos, fun r hr_pos hr_lt => ?_⟩
  have hu := realToRealPuiseux_mem_posValuationUnits hr_pos
  have hrel := (h413 (realToRealPuiseux r) hu.1 hu.2.2 (realToRealPuiseux_strictMono hr_lt)).1
  have h48 := example_4_8_halfOpenDiff_int I T eK r hr_pos
  have hopen := section_4_2_opening hcell heuler I T eK
  have hchiB_closed :
      eK (chiTb I T (defTInclusion (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r)))) =
        ominimalEuler hcell heuler RealPuiseux
          (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    have h := DFunLike.congr_fun hopen.2 (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r))
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h
  have hchiG_closed :
      eK (chiTg I T (defTInclusion (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r)))) =
        ominimalEuler hcell heuler RealPuiseux
          (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    have h := DFunLike.congr_fun hopen.1 (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r))
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h
  have hchiG_bdy :
      eK (chiTg I T (defTInclusion (boundaryPuiseuxMilnorFiberClass C (realToRealPuiseux r)))) =
        ominimalEuler hcell heuler RealPuiseux
          (boundaryPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    have h := DFunLike.congr_fun hopen.1 (boundaryPuiseuxMilnorFiberClass C (realToRealPuiseux r))
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using h
  have hchiB_F : eK (chiTb I T (infinitesimalMilnorFiberClass C)) =
      ominimalEuler hcell heuler RealPuiseux
        (closedPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    rw [hrel, map_sub, map_mul, map_sub, map_mul, hchiB_closed, kTVFClass_IocDiff_real,
      h48.2, zero_mul, sub_zero]
  have hchiG_F : eK (chiTg I T (infinitesimalMilnorFiberClass C)) =
      ominimalEuler hcell heuler RealPuiseux
        (openPuiseuxMilnorFiberClass C (realToRealPuiseux r)) := by
    rw [hrel, map_sub, map_mul, map_sub, map_mul, hchiG_closed, kTVFClass_IocDiff_real,
      h48.1, one_mul, hchiG_bdy, closedPuiseuxMilnorFiberClass_eq_add, map_add,
      add_sub_cancel_right]
  obtain ⟨a₀, ha₀_pos, h414⟩ := lemma_4_14 hQE hcell heuler htriv C r hr_pos
  refine ⟨a₀, ha₀_pos, fun a ha_pos ha_lt => ?_⟩
  have h14 := h414 a ha_pos ha_lt
  exact ⟨hchiB_F.trans h14.1.symm, hchiG_F.trans h14.2.symm⟩

end MotivicMilnor.Section4
