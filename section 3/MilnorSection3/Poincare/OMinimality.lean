import MilnorSection3.Poincare.RealClosedQE
import MilnorSection3.Poincare.RealPuiseuxClosed
import MilnorSection3.Poincare.RealSignChange

/-!
# O-minimality of real closed fields

In one variable, polynomial sign conditions describe finite unions of points and open intervals.
Quantifier elimination gives the same description for sets definable with parameters, including
over the real Puiseux field. The nonunits of a convex valuation subring with a nonzero nonunit
give an example of a set that has no such description.
-/

set_option autoImplicit false

namespace MotivicMilnor.Section3

open Semialgebraic (IsSemialgebraic)

section LinearOrder

variable {R : Type} [LinearOrder R]

/-- A point or an open interval with endpoints in the field or at infinity. -/
def IsPointOrOpenInterval (I : Set R) : Prop :=
  (∃ a, I = {a}) ∨ (∃ a b, I = Set.Ioo a b) ∨ (∃ a, I = Set.Ioi a) ∨
    (∃ a, I = Set.Iio a) ∨ I = Set.univ

/-- A finite union of points and open intervals with endpoints in the field or at infinity. -/
def IsFiniteUnionOfIntervals (s : Set R) : Prop :=
  ∃ F : Set (Set R), F.Finite ∧ (∀ I ∈ F, IsPointOrOpenInterval I) ∧ s = ⋃₀ F

private def openInterval (a : WithBot R) (b : WithTop R) : Set R :=
  {x | a < (x : WithBot R) ∧ (x : WithTop R) < b}

private theorem isPointOrOpenInterval_openInterval (a : WithBot R) (b : WithTop R) :
    IsPointOrOpenInterval (openInterval a b) := by
  induction a using WithBot.recBotCoe <;> induction b using WithTop.recTopCoe
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [openInterval]))))
  · rename_i b
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, by ext x; simp [openInterval]⟩)))
  · rename_i a
    exact Or.inr (Or.inr (Or.inl ⟨a, by ext x; simp [openInterval]⟩))
  · rename_i a b
    exact Or.inr (Or.inl ⟨a, b, by ext x; simp [openInterval]⟩)

private def HasFiniteCutPoints (s : Set R) : Prop :=
  ∃ C : Set R, C.Finite ∧
    ∀ ⦃x y : R⦄, x ≤ y → Disjoint (Set.Icc x y) C → (x ∈ s ↔ y ∈ s)

private theorem finiteUnion_of_hasFiniteCutPoints {s : Set R} (hs : HasFiniteCutPoints s) :
    IsFiniteUnionOfIntervals s := by
  obtain ⟨C, hC, hconst⟩ := hs
  let L : Set (WithBot R) := insert ⊥ ((fun x : R => (x : WithBot R)) '' C)
  let U : Set (WithTop R) := insert ⊤ ((fun x : R => (x : WithTop R)) '' C)
  have hL : L.Finite := (hC.image _).insert _
  have hU : U.Finite := (hC.image _).insert _
  let G : Set (Set R) := (fun x : R => ({x} : Set R)) '' C ∪
    (fun ab : WithBot R × WithTop R => openInterval ab.1 ab.2) '' (L ×ˢ U)
  let F : Set (Set R) := {I ∈ G | I ⊆ s}
  refine ⟨F, ((hC.image _).union ((hL.prod hU).image _)).subset (fun _ h => h.1), ?_, ?_⟩
  · rintro I ⟨⟨x, _, rfl⟩ | ⟨⟨a, b⟩, _, rfl⟩, _⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact isPointOrOpenInterval_openInterval a b
  · ext x
    refine ⟨fun hx => Set.mem_sUnion.mpr ?_, fun hx => ?_⟩
    · by_cases hxC : x ∈ C
      · exact ⟨{x}, ⟨Or.inl ⟨x, hxC, rfl⟩, Set.singleton_subset_iff.mpr hx⟩,
          Set.mem_singleton x⟩
      · -- The nearest endpoints on each side of x enclose an interval with no cut point.
        obtain ⟨a, ha, hmax⟩ := Set.exists_max_image (L ∩ Set.Iio (x : WithBot R)) id
          (hL.inter_of_left _) ⟨⊥, Set.mem_insert _ _, WithBot.bot_lt_coe _⟩
        obtain ⟨b, hb, hmin⟩ := Set.exists_min_image (U ∩ Set.Ioi (x : WithTop R)) id
          (hU.inter_of_left _) ⟨⊤, Set.mem_insert _ _, WithTop.coe_lt_top _⟩
        have hxI : x ∈ openInterval a b := ⟨ha.2, hb.2⟩
        refine ⟨openInterval a b, ⟨Or.inr ⟨(a, b), ⟨ha.1, hb.1⟩, rfl⟩, ?_⟩, hxI⟩
        have hdisjoint {u v : R} (hu : u ∈ openInterval a b) (hv : v ∈ openInterval a b) :
            Disjoint (Set.Icc u v) C := by
          refine Set.disjoint_left.mpr fun z hz hzC => ?_
          rcases lt_or_gt_of_ne (fun heq : z = x => hxC (heq ▸ hzC)) with hzx | hxz
          · have hza : (z : WithBot R) ≤ a := hmax _
              ⟨Set.mem_insert_of_mem _ ⟨z, hzC, rfl⟩, WithBot.coe_lt_coe.mpr hzx⟩
            exact hza.not_gt (hu.1.trans_le (WithBot.coe_le_coe.mpr hz.1))
          · have hbz : b ≤ (z : WithTop R) := hmin _
              ⟨Set.mem_insert_of_mem _ ⟨z, hzC, rfl⟩, WithTop.coe_lt_coe.mpr hxz⟩
            exact hbz.not_gt ((WithTop.coe_le_coe.mpr hz.2).trans_lt hv.2)
        intro y hy
        rcases le_total x y with hxy | hyx
        · exact (hconst hxy (hdisjoint hxI hy)).mp hx
        · exact (hconst hyx (hdisjoint hy hxI)).mpr hx
    · obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp hx
      exact hI.2 hxI

end LinearOrder

private theorem eval_uniqueAlgEquiv {K : Type} [Field K] (p : MvPolynomial (Fin 1) K) (x : K) :
    (MvPolynomial.uniqueAlgEquiv K (Fin 1) p).eval x = MvPolynomial.eval (fun _ => x) p := by
  simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
    (MvPolynomial.eval₂_const_uniqueAlgEquiv (f := p) (φ := RingHom.id K) (a := x))

section RealClosedField

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private theorem finiteCutPoints_polynomial (p : Polynomial R) :
    HasFiniteCutPoints {x | p.eval x = 0} ∧ HasFiniteCutPoints {x | 0 < p.eval x} := by
  by_cases hp : p = 0
  · subst p
    exact ⟨⟨∅, Set.finite_empty, by simp⟩, ⟨∅, Set.finite_empty, by simp⟩⟩
  · let C : Set R := {x | p.IsRoot x}
    have hC : C.Finite := Polynomial.finite_setOfPred_isRoot hp
    have hroot {x y z : R} (hd : Disjoint (Set.Icc x y) C) (hx : x ≤ z) (hy : z ≤ y) :
        p.eval z ≠ 0 := Set.disjoint_left.mp hd ⟨hx, hy⟩
    refine ⟨⟨C, hC, ?_⟩, ⟨C, hC, ?_⟩⟩
    · intro x y hxy hd
      exact iff_of_false (hroot hd le_rfl hxy) (hroot hd hxy le_rfl)
    · intro x y hxy hd
      change 0 < p.eval x ↔ 0 < p.eval y
      constructor
      · intro hx
        by_contra! hy
        obtain ⟨z, hxz, hzy, hz⟩ := RealPointDensity.exists_root_of_sign_change (-p) hxy
          (by simpa using hx.le) (by simpa using hy)
        exact hroot hd hxz hzy (by simpa using hz)
      · intro hy
        by_contra! hx
        obtain ⟨z, hxz, hzy, hz⟩ := RealPointDensity.exists_root_of_sign_change p hxy hx hy.le
        exact hroot hd hxz hzy hz

private theorem finiteCutPoints_formula (φ : Semialgebraic.Formula R 1) :
    HasFiniteCutPoints {x : R | φ.holds (fun _ => x)} := by
  induction φ with
  | zero p =>
    simpa only [Semialgebraic.Formula.holds, ← eval_uniqueAlgEquiv] using
      (finiteCutPoints_polynomial (MvPolynomial.uniqueAlgEquiv R (Fin 1) p)).1
  | pos p =>
    simpa only [Semialgebraic.Formula.holds, ← eval_uniqueAlgEquiv] using
      (finiteCutPoints_polynomial (MvPolynomial.uniqueAlgEquiv R (Fin 1) p)).2
  | and φ ψ hφ hψ =>
    obtain ⟨C, hC, hconstC⟩ := hφ
    obtain ⟨D, hD, hconstD⟩ := hψ
    refine ⟨C ∪ D, hC.union hD, fun x y hxy hd => ?_⟩
    exact (hconstC hxy (hd.mono_right Set.subset_union_left)).and
      (hconstD hxy (hd.mono_right Set.subset_union_right))
  | neg φ hφ =>
    obtain ⟨C, hC, hconst⟩ := hφ
    exact ⟨C, hC, fun _ _ hxy hd => not_congr (hconst hxy hd)⟩

/-- Every semialgebraic subset of the line is a finite union of points and open intervals. -/
theorem isFiniteUnionOfIntervals_of_isSemialgebraic {s : Set (Fin 1 → R)}
    (hs : IsSemialgebraic s) : IsFiniteUnionOfIntervals {x : R | (fun _ => x) ∈ s} := by
  obtain ⟨φ, rfl⟩ := hs
  exact finiteUnion_of_hasFiniteCutPoints (finiteCutPoints_formula φ)

end RealClosedField

/-- An ordered field is o-minimal if every subset of the line definable with parameters
is a finite union of points and open intervals. -/
def IsOMinimalOrderedField (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : Prop :=
  ∀ s : Set R, (Set.univ : Set R).Definable₁ orderedRingLanguage s → IsFiniteUnionOfIntervals s

/-- Quantifier elimination makes a real closed ordered field o-minimal. -/
theorem isOMinimalOrderedField_of_isRealClosed (hQE : RealClosedQuantifierElimination)
    (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    IsOMinimalOrderedField R := by
  intro s hs
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hs
  let φ' := φ.relabel (Sum.map Subtype.val (id : Fin 1 → Fin 1))
  obtain ⟨ψ, hψ, he⟩ := hQE.eliminate φ'
  have hsemi : IsSemialgebraic {x : Fin 1 → R | x 0 ∈ s} := by
    apply (Semialgebraic.isSemialgebraic_iff_exists_isQF _).mpr
    refine ⟨ψ, hψ, Set.ext fun x => ?_⟩
    change x ∈ {x : Fin 1 → R | x 0 ∈ s} ↔ ψ.Realize (Sum.elim id x)
    rw [hφ, Set.mem_ofPred_eq, ← he R (Sum.elim id x),
      FirstOrder.Language.Formula.realize_relabel]
    have hv : Sum.elim id x ∘ Sum.map Subtype.val id =
        Sum.elim (Subtype.val : ↑(Set.univ : Set R) → R) x :=
      funext fun i => by cases i <;> rfl
    rw [hv]
  exact isFiniteUnionOfIntervals_of_isSemialgebraic hsemi

/-- Quantifier elimination makes the ordered field of real Puiseux series o-minimal. -/
theorem realPuiseux_isOMinimal (hQE : RealClosedQuantifierElimination) :
    IsOMinimalOrderedField RealPuiseux :=
  isOMinimalOrderedField_of_isRealClosed hQE RealPuiseux

section OrderedField

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem exists_isLUB_of_isPointOrOpenInterval {I : Set R}
    (hI : IsPointOrOpenInterval I) (hne : I.Nonempty) (hbdd : BddAbove I) :
    ∃ a, IsLUB I a := by
  rcases hI with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · exact ⟨a, isLUB_singleton⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨b, isLUB_Ioo (hx.1.trans hx.2)⟩
  · exact ((isUpperSet_Ioi a).not_bddAbove hne hbdd).elim
  · exact ⟨a, isLUB_Iio⟩
  · exact (not_bddAbove_univ hbdd).elim

private theorem exists_isLUB_sUnion {F : Set (Set R)} (hF : F.Finite)
    (hpieces : ∀ I ∈ F, IsPointOrOpenInterval I) (hne : (⋃₀ F).Nonempty)
    (hbdd : BddAbove (⋃₀ F)) : ∃ a, IsLUB (⋃₀ F) a := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert I F _ _ ih =>
    rw [Set.sUnion_insert] at hne hbdd ⊢
    have hF' := fun J hJ => hpieces J (Set.mem_insert_of_mem I hJ)
    by_cases hI : I.Nonempty
    · obtain ⟨a, ha⟩ := exists_isLUB_of_isPointOrOpenInterval
        (hpieces I (Set.mem_insert I F)) hI (hbdd.mono Set.subset_union_left)
      by_cases hFne : (⋃₀ F).Nonempty
      · obtain ⟨b, hb⟩ := ih hF' hFne (hbdd.mono Set.subset_union_right)
        exact ⟨a ⊔ b, ha.union hb⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hFne, Set.union_empty]
        exact ⟨a, ha⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hI, Set.empty_union] at hne hbdd ⊢
      exact ih hF' hne hbdd

/-- A nonempty, bounded-above set with no least upper bound cannot be a finite union
of points and open intervals. -/
theorem not_isFiniteUnionOfIntervals_of_no_isLUB {s : Set R} (hne : s.Nonempty) (hbdd : BddAbove s)
    (hlub : ∀ a, ¬ IsLUB s a) : ¬ IsFiniteUnionOfIntervals s := by
  rintro ⟨F, hF, hpieces, rfl⟩
  obtain ⟨a, ha⟩ := exists_isLUB_sUnion hF hpieces hne hbdd
  exact hlub a ha

/-- The nonunits of a convex valuation subring with a nonzero nonunit are bounded above
and have no least upper bound. -/
theorem not_isLUB_nonunits (O : ValuationSubring R)
    (hconv : ∀ x y : R, 0 ≤ x → x ≤ y → y ∈ O → x ∈ O) (hne : ∃ x ∈ O.nonunits, x ≠ 0) :
    BddAbove (O.nonunits : Set R) ∧ ∀ a, ¬ IsLUB (O.nonunits : Set R) a := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · intro x hx
    refine le_of_not_gt fun h => ?_
    have hxpos : 0 < x := zero_lt_one.trans h
    have hxinv : x⁻¹ ∈ O :=
      hconv x⁻¹ 1 (inv_nonneg.mpr hxpos.le) ((inv_le_one₀ hxpos).mpr h.le) O.one_mem
    exact (O.mem_nonunits_iff_or.mp hx).elim hxpos.ne' (fun hn => hn hxinv)
  · intro a ha
    obtain ⟨x, hx, hx0⟩ := hne
    have hapos : 0 < a := by
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · exact (neg_pos.mpr hneg).trans_le (ha.1 (O.nonunits.neg_mem hx))
      · exact hpos.trans_le (ha.1 hx)
    have hhalf : a / 2 ∈ upperBounds (O.nonunits : Set R) := by
      intro y hy
      rw [le_div_iff₀ zero_lt_two, mul_two]
      exact ha.1 (O.nonunits.add_mem hy hy)
    exact (not_lt_of_ge (ha.2 hhalf)) (div_lt_self hapos one_lt_two)

/-- The nonunits of a convex valuation subring with a nonzero nonunit cannot be a finite union
of points and open intervals. -/
theorem nonunits_not_isFiniteUnionOfIntervals (O : ValuationSubring R)
    (hconv : ∀ x y : R, 0 ≤ x → x ≤ y → y ∈ O → x ∈ O) (hne : ∃ x ∈ O.nonunits, x ≠ 0) :
    ¬ IsFiniteUnionOfIntervals (O.nonunits : Set R) := by
  obtain ⟨hbdd, hlub⟩ := not_isLUB_nonunits O hconv hne
  exact not_isFiniteUnionOfIntervals_of_no_isLUB ⟨0, O.nonunits.zero_mem⟩ hbdd hlub

end OrderedField

end MotivicMilnor.Section3
