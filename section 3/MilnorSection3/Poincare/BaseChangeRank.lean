import MilnorSection3.Poincare.BaseChangeReal

/-!
# Matrix rank over extended real closed fields

The Jacobian-rank condition used in the affine normalization for Remark 3.24 can be tested on
a finite polynomial matrix. Rank bounds can be written as tests of its square minors, so rank
constancy on a polynomial zero locus is preserved by semialgebraic transfer.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3.BaseChangeRank

open Semialgebraic BaseChangeReal MvPolynomial

section MatrixRank

variable {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ]

private theorem exists_independent_columns (A : Matrix ι κ F) {r : ℕ} (hr : r ≤ A.rank) :
    ∃ v : Fin r → κ, LinearIndependent F (A.col ∘ v) := by
  obtain ⟨f, hf, _, hfInd⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range A.col)
  choose v hv using hf
  let e := Fin.castLE (hr.trans_eq A.rank_eq_finrank_span_cols)
  refine ⟨v ∘ e, ?_⟩
  have he : Function.Injective e := Fin.castLE_injective _
  convert hfInd.comp e he using 1
  funext i
  exact hv (e i)

private theorem le_rank_iff_exists_nonzero_minor (A : Matrix ι κ F) (r : ℕ) :
    r ≤ A.rank ↔ ∃ u : Fin r → ι, ∃ v : Fin r → κ, (A.submatrix u v).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_independent_columns A h
    let B := A.submatrix id v
    have hB : B.transpose.rank = Fintype.card (Fin r) :=
      LinearIndependent.rank_matrix (M := B.transpose) hv
    have hB' : r ≤ B.transpose.rank := by simp [hB]
    obtain ⟨u, hu⟩ := exists_independent_columns B.transpose hB'
    have hM : (A.submatrix u v).rank = Fintype.card (Fin r) :=
      LinearIndependent.rank_matrix (M := A.submatrix u v) hu
    have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM
    have hUnit := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
    exact ⟨u, v, ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero⟩
  · rintro ⟨u, v, h⟩
    have hr := Matrix.rank_submatrix_le A u v
    rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hr

end MatrixRank

private theorem aeval_det_submatrix {R T ι κ : Type} [Field R] [CommRing T] [Algebra R T] {n : ℕ}
    (A : Matrix ι κ (MvPolynomial (Fin n) R)) (x : Fin n → T) {r : ℕ}
    (u : Fin r → ι) (v : Fin r → κ) :
    aeval x (A.submatrix u v).det = ((A.map (aeval x)).submatrix u v).det :=
  (aeval x).map_det (A.submatrix u v)

section Transfer

variable {R S ι κ : Type} [Field R] [Field S] [LinearOrder R] [LinearOrder S]
  [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S] [Algebra R S]
  [RealClosedFieldTransfer R S] [Fintype ι] [Fintype κ] {n : ℕ}

/-- For the Jacobian comparison in Remark 3.24, a finite polynomial matrix of constant rank
on a zero locus retains that rank at every point of the extended zero locus. A larger rank
requires a nonzero larger minor, and a smaller rank forces every minor of the given size to
vanish. -/
theorem rank_aeval_eq_of_rank_eval_eq (A : Matrix ι κ (MvPolynomial (Fin n) R))
    (P : Finset (MvPolynomial (Fin n) R)) (r : ℕ)
    (h : ∀ y : Fin n → R, (∀ p ∈ P, eval y p = 0) → (A.map (eval y)).rank = r)
    (x : Fin n → S) (hx : ∀ p ∈ P, aeval x p = 0) : (A.map (aeval x)).rank = r := by
  classical
  apply le_antisymm
  · by_contra! hr
    obtain ⟨u, v, huv⟩ := (le_rank_iff_exists_nonzero_minor _ (r + 1)).mp hr
    let p := (A.submatrix u v).det
    let φ := (equationsFormula P.toList).and (.neg (.zero p))
    have hxφ : (φ.baseChange S).holds x := by
      refine ⟨(holds_baseChange_equationsFormula P.toList x).mpr
        (fun q hq => hx q (Finset.mem_toList.mp hq)), ?_⟩
      change eval x (map (algebraMap R S) p) ≠ 0
      rw [eval_map, ← show aeval x p = eval₂ (algebraMap R S) x p from rfl]
      exact (aeval_det_submatrix A x u v).trans_ne huv
    obtain ⟨y, hy⟩ := RealClosedFieldTransfer.reflect_nonempty φ ⟨x, hxφ⟩
    change (equationsFormula P.toList).holds y ∧ eval y p ≠ 0 at hy
    have hyRank := h y fun q hq =>
      (holds_equationsFormula P.toList y).mp hy.1 q (Finset.mem_toList.mpr hq)
    have hynz : ((A.map (eval y)).submatrix u v).det ≠ 0 := by
      change ((A.map (aeval y)).submatrix u v).det ≠ 0
      rw [← aeval_det_submatrix A y u v]
      exact hy.2
    have hyGe := (le_rank_iff_exists_nonzero_minor (A.map (eval y)) (r + 1)).mpr ⟨u, v, hynz⟩
    omega
  · by_contra! hr
    let minor (uv : (Fin r → ι) × (Fin r → κ)) := (A.submatrix uv.1 uv.2).det
    let Q := Finset.univ.image minor
    let φ := equationsFormula (P ∪ Q).toList
    have hxφ : (φ.baseChange S).holds x := by
      apply (holds_baseChange_equationsFormula (P ∪ Q).toList x).mpr
      intro q hq
      rcases Finset.mem_union.mp (Finset.mem_toList.mp hq) with hP | hQ
      · exact hx q hP
      · obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp hQ
        change aeval x (A.submatrix u v).det = 0
        rw [aeval_det_submatrix]
        by_contra hnonzero
        exact (not_le_of_gt hr)
          ((le_rank_iff_exists_nonzero_minor (A.map (aeval x)) r).mpr ⟨u, v, hnonzero⟩)
    obtain ⟨y, hy⟩ := RealClosedFieldTransfer.reflect_nonempty φ ⟨x, hxφ⟩
    have hyEq := (holds_equationsFormula (P ∪ Q).toList y).mp hy
    have hyRank := h y fun q hq => hyEq q (Finset.mem_toList.mpr (Finset.mem_union_left Q hq))
    obtain ⟨u, v, huv⟩ := (le_rank_iff_exists_nonzero_minor (A.map (eval y)) r).mp hyRank.ge
    apply huv
    have hyZero := hyEq (minor (u, v)) (Finset.mem_toList.mpr (Finset.mem_union_right P
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)))
    change ((A.map (aeval y)).submatrix u v).det = 0
    rw [← aeval_det_submatrix A y u v]
    exact hyZero

end Transfer

end MotivicMilnor.Section3.BaseChangeRank
