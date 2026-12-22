import MilnorSection4.Literature

/-!
# Singular Euler characteristic

The mod-two singular homology of a Euclidean subset with finitely many clopen convex pieces
is computed by contracting each piece to a point. This gives a semialgebraic decomposition
of the real line for which singular Euler characteristic fails to be additive. Additivity for
locally closed complex algebraic sets follows from the comparison with the o-minimal Euler
characteristic.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicTopology CategoryTheory Limits Set
open MotivicMilnor.Section3
open MotivicMilnor.Section3.VirtualPoincare
open scoped unitInterval

namespace MotivicMilnor.Section4.SingularEuler

/-- A set has finite mod-two Betti numbers if its singular homology is finite-dimensional in
every degree and vanishes in all sufficiently high degrees. -/
def HasFiniteBetti {n : ℕ} (V : Set (Fin n → ℝ)) : Prop :=
  (∀ i, FiniteDimensional (ZMod 2) (homologyF2 V i)) ∧
    ∃ bound : ℕ, ∀ i ≥ bound, IsZero (homologyF2 V i)

/-- The alternating sum of the mod-two singular Betti numbers. When the Betti numbers are finite
and eventually zero, this is also the Euler characteristic of singular cohomology over
`ZMod 2`, since homology and cohomology have the same Betti numbers over a field. -/
def singularEuler {n : ℕ} (V : Set (Fin n → ℝ)) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (bettiF2 V i : ℤ)

private theorem bettiF2_eq_zero_of_isZero {n i : ℕ} {V : Set (Fin n → ℝ)}
    (h : IsZero (homologyF2 V i)) : bettiF2 V i = 0 := by
  have := ModuleCat.subsingleton_of_isZero h
  exact Module.finrank_zero_of_subsingleton

/-- If singular homology vanishes from a degree onward, the Euler sum only uses the degrees
strictly below it. -/
theorem singularEuler_eq_sum_of_vanishing {n bound : ℕ} {V : Set (Fin n → ℝ)}
    (h : ∀ i ≥ bound, IsZero (homologyF2 V i)) :
    singularEuler V = ∑ i ∈ Finset.range bound, (-1 : ℤ) ^ i * (bettiF2 V i : ℤ) := by
  unfold singularEuler
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! hbound
  exact hi (by simp [bettiF2_eq_zero_of_isZero (h i hbound)])

private abbrev singularHomology (i : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} (ZMod 2) :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) i).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))

private def singularHomologyIsoOfHomotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) :
    (singularHomology i).obj (TopCat.of X) ≅ (singularHomology i).obj (TopCat.of Y) := by
  let F := (singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))
  let f := TopCat.ofHom e.toFun
  let g := TopCat.ofHom e.invFun
  let hX : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) := Classical.choice e.left_inv
  let hY : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of Y)) := Classical.choice e.right_inv
  let chainEquiv : HomotopyEquiv (F.obj (TopCat.of X)) (F.obj (TopCat.of Y)) :=
    { hom := F.map f
      inv := F.map g
      homotopyHomInvId := by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.singularChainComplexFunctorObjMap hX _
      homotopyInvHomId := by
        rw [← F.map_comp, ← F.map_id]
        exact TopCat.Homotopy.singularChainComplexFunctorObjMap hY _ }
  exact chainEquiv.toHomologyIso i

private def convexFibersHomotopyEquiv {n : ℕ} {V : Set (Fin n → ℝ)} {J : Type}
    [TopologicalSpace J] [DiscreteTopology J] (P : V → J) (hP : Continuous P)
    (hsurj : Function.Surjective P)
    (hconv : ∀ j, Convex ℝ {x | ∃ hx : x ∈ V, P ⟨x, hx⟩ = j}) :
    ContinuousMap.HomotopyEquiv V J := by
  choose c hc using hsurj
  let p : C(V, J) := ⟨P, hP⟩
  let center : C(J, V) := ⟨c, continuous_of_discreteTopology⟩
  refine ⟨p, center, ?_, ?_⟩
  · let H : I × V → (Fin n → ℝ) := fun z =>
      (1 - (z.1 : ℝ)) • (c (P z.2) : Fin n → ℝ) + (z.1 : ℝ) • (z.2 : Fin n → ℝ)
    have hH (z : I × V) : H z ∈ V := by
      have h₁ : (c (P z.2) : Fin n → ℝ) ∈ {x | ∃ hx : x ∈ V, P ⟨x, hx⟩ = P z.2} :=
        ⟨(c (P z.2)).property, hc (P z.2)⟩
      have h₂ : (z.2 : Fin n → ℝ) ∈ {x | ∃ hx : x ∈ V, P ⟨x, hx⟩ = P z.2} :=
        ⟨z.2.property, rfl⟩
      obtain ⟨h, _⟩ := (convex_iff_add_mem.mp (hconv (P z.2))) h₁ h₂
        (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 (z.1 : ℝ))
      exact h
    have ht : Continuous (fun z : I × V => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × V => (z.2 : Fin n → ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hc' : Continuous (fun z : I × V => (c (P z.2) : Fin n → ℝ)) :=
      continuous_subtype_val.comp ((center.continuous.comp hP).comp continuous_snd)
    have hcont : Continuous H := ((continuous_const.sub ht).smul hc').add (ht.smul hx)
    exact ⟨{
      toFun := fun z => ⟨H z, hH z⟩
      continuous_toFun := hcont.subtype_mk hH
      map_zero_left := fun x => Subtype.ext (by simp [H, center, p])
      map_one_left := fun x => Subtype.ext (by simp [H]) }⟩
  · have heq : p.comp center = ContinuousMap.id J := ContinuousMap.ext hc
    rw [heq]

/-- A continuous surjection to a finite discrete space with convex fibers computes the mod-two
singular homology of its domain. The zeroth Betti number counts the fibers, and the positive-degree
homology vanishes. -/
theorem homologyF2_of_convex_fibers {n : ℕ} {V : Set (Fin n → ℝ)} {J : Type}
    [Fintype J] [TopologicalSpace J] [DiscreteTopology J] (P : V → J) (hP : Continuous P)
    (hsurj : Function.Surjective P)
    (hconv : ∀ j, Convex ℝ {x | ∃ hx : x ∈ V, P ⟨x, hx⟩ = j}) :
    FiniteDimensional (ZMod 2) (homologyF2 V 0) ∧ bettiF2 V 0 = Fintype.card J ∧
      ∀ i ≠ 0, IsZero (homologyF2 V i) := by
  have : TotallyDisconnectedSpace (TopCat.of J) := inferInstanceAs (TotallyDisconnectedSpace J)
  let e := convexFibersHomotopyEquiv P hP hsurj hconv
  let K := ZMod 2
  let R := ModuleCat.of K K
  let iso : homologyF2 V 0 ≅ ModuleCat.of K (J →₀ K) :=
    singularHomologyIsoOfHomotopyEquiv e 0 ≪≫
      singularHomologyFunctorZeroOfTotallyDisconnectedSpace _ R (TopCat.of J) ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit K K J)
  refine ⟨Module.Finite.equiv iso.toLinearEquiv.symm, ?_, fun i hi => ?_⟩
  · exact iso.toLinearEquiv.finrank_eq.trans (Module.finrank_finsupp_self K)
  · exact
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ i R (TopCat.of J) hi).of_iso
        (singularHomologyIsoOfHomotopyEquiv e i)

/-- For a continuous surjection with convex fibers onto a finite discrete space, the domain has
finite Betti numbers and singular Euler characteristic equal to the number of fibers. -/
theorem finiteBetti_and_euler_of_convex_fibers {n : ℕ} {V : Set (Fin n → ℝ)} {J : Type}
    [Fintype J] [TopologicalSpace J] [DiscreteTopology J] (P : V → J) (hP : Continuous P)
    (hsurj : Function.Surjective P)
    (hconv : ∀ j, Convex ℝ {x | ∃ hx : x ∈ V, P ⟨x, hx⟩ = j}) :
    HasFiniteBetti V ∧ singularEuler V = (Fintype.card J : ℤ) := by
  obtain ⟨hzero, hcard, hpos⟩ := homologyF2_of_convex_fibers P hP hsurj hconv
  have hvanish : ∀ i ≥ 1, IsZero (homologyF2 V i) :=
    fun i hi => hpos i (Nat.ne_of_gt hi)
  refine ⟨⟨?_, 1, hvanish⟩, ?_⟩
  · intro i
    rcases eq_or_ne i 0 with rfl | hi
    · exact hzero
    · have := ModuleCat.subsingleton_of_isZero (hpos i hi)
      infer_instance
  · rw [singularEuler_eq_sum_of_vanishing hvanish]
    simp [hcard]

/-- For a finite partition into nonempty clopen convex pieces, the mod-two singular homology
has dimension equal to the number of pieces in degree zero and vanishes in positive degrees. -/
theorem homologyF2_of_clopen_convex_partition {n : ℕ} {V : Set (Fin n → ℝ)}
    {J : Type} [Fintype J]
    (S : J → Set (Fin n → ℝ)) (hcover : V = ⋃ j, S j)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hnonempty : ∀ j, (S j).Nonempty)
    (hclopen : ∀ j, IsClopen ((Subtype.val : V → Fin n → ℝ) ⁻¹' S j))
    (hconv : ∀ j, Convex ℝ (S j)) :
    FiniteDimensional (ZMod 2) (homologyF2 V 0) ∧ bettiF2 V 0 = Fintype.card J ∧
      ∀ i ≠ 0, IsZero (homologyF2 V i) := by
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := discreteTopology_bot J
  have hmem (x : V) : ∃ j, (x : Fin n → ℝ) ∈ S j :=
    Set.mem_iUnion.mp (hcover ▸ x.property)
  let P : V → J := fun x => (hmem x).choose
  have hlabel (x : V) (j : J) : P x = j ↔ (x : Fin n → ℝ) ∈ S j := by
    have hx : (x : Fin n → ℝ) ∈ S (P x) := (hmem x).choose_spec
    constructor
    · rintro rfl
      exact hx
    · intro hj
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hx hj
  have hsub (j : J) : S j ⊆ V := hcover ▸ Set.subset_iUnion S j
  refine homologyF2_of_convex_fibers P (continuous_discrete_rng.mpr ?_) ?_ ?_
  · intro j
    suffices heq : P ⁻¹' {j} = (Subtype.val : V → Fin n → ℝ) ⁻¹' S j by
      rw [heq]
      exact (hclopen j).2
    ext x
    exact hlabel x j
  · intro j
    obtain ⟨x, hx⟩ := hnonempty j
    exact ⟨⟨x, hsub j hx⟩, (hlabel _ j).mpr hx⟩
  · intro j
    suffices heq : {x | ∃ hx : x ∈ V, P ⟨x, hx⟩ = j} = S j by
      rw [heq]
      exact hconv j
    ext x
    exact ⟨fun ⟨hx, h⟩ => (hlabel ⟨x, hx⟩ j).mp h,
      fun hx => ⟨hsub j hx, (hlabel ⟨x, hsub j hx⟩ j).mpr hx⟩⟩

private theorem finiteBetti_and_euler_of_convex {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : Convex ℝ V) (hne : V.Nonempty) :
    HasFiniteBetti V ∧ singularEuler V = 1 := by
  obtain ⟨x, hx⟩ := hne
  have hf (j : Unit) :
      {y | ∃ hy : y ∈ V, (fun _ : V => ()) ⟨y, hy⟩ = j} = V := by
    cases j
    ext y
    simp
  simpa using finiteBetti_and_euler_of_convex_fibers (fun _ : V => ())
    continuous_const (fun j => ⟨⟨x, hx⟩, Subsingleton.elim _ j⟩)
    (fun j => by rw [hf j]; exact hV)

/-- The real line has finite mod-two Betti numbers and singular Euler characteristic one. -/
theorem finiteBetti_and_singularEuler_univ :
    HasFiniteBetti (univ : Set (Fin 1 → ℝ)) ∧
      singularEuler (univ : Set (Fin 1 → ℝ)) = 1 :=
  finiteBetti_and_euler_of_convex convex_univ ⟨0, mem_univ _⟩

/-- The origin has finite mod-two Betti numbers and singular Euler characteristic one. -/
theorem finiteBetti_and_singularEuler_zero :
    HasFiniteBetti ({0} : Set (Fin 1 → ℝ)) ∧ singularEuler ({0} : Set (Fin 1 → ℝ)) = 1 :=
  finiteBetti_and_euler_of_convex (convex_singleton _) ⟨0, mem_singleton _⟩

private abbrev puncturedLine : Set (Fin 1 → ℝ) := {x | x ≠ 0}

private def positive (x : puncturedLine) : Bool := decide (0 < x.val 0)

private theorem coord_ne_zero (x : puncturedLine) : x.val 0 ≠ 0 := by
  intro h
  apply x.property
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  change x.val i = 0
  simpa only [hi] using h

private theorem positive_true_iff (x : puncturedLine) : positive x = true ↔ 0 < x.val 0 := by
  simp [positive]

private theorem positive_false_iff (x : puncturedLine) : positive x = false ↔ x.val 0 < 0 := by
  simp [positive, le_iff_lt_or_eq, coord_ne_zero x]

private theorem continuous_positive : Continuous positive := by
  have h : Continuous (fun x : puncturedLine => x.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hzero : Continuous (fun _ : puncturedLine => (0 : ℝ)) := continuous_const
  apply continuous_discrete_rng.mpr
  intro j
  cases j
  · convert isOpen_lt h hzero using 1
    ext x
    exact positive_false_iff x
  · convert isOpen_lt hzero h using 1
    ext x
    exact positive_true_iff x

private theorem positive_surjective : Function.Surjective positive := by
  have hneg : (fun _ : Fin 1 => (-1 : ℝ)) ≠ 0 := by
    intro h
    have heq : (-1 : ℝ) = 0 := congrFun h 0
    norm_num at heq
  have hpos : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro h
    have heq : (1 : ℝ) = 0 := congrFun h 0
    norm_num at heq
  intro j
  cases j
  · exact ⟨⟨_, hneg⟩, (positive_false_iff _).mpr (by change (-1 : ℝ) < 0; norm_num)⟩
  · exact ⟨⟨_, hpos⟩, (positive_true_iff _).mpr (by change (0 : ℝ) < 1; norm_num)⟩

private theorem convex_positive_fiber (j : Bool) :
    Convex ℝ {x | ∃ hx : x ∈ puncturedLine, positive ⟨x, hx⟩ = j} := by
  let p : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  cases j
  · convert (convex_Iio (𝕜 := ℝ) (0 : ℝ)).linear_preimage p using 1
    ext x
    change (∃ hx : x ≠ 0, positive ⟨x, hx⟩ = false) ↔ x 0 < 0
    constructor
    · rintro ⟨hx, h⟩
      exact (positive_false_iff ⟨x, hx⟩).mp h
    · intro h
      have hx : x ≠ 0 := by
        rintro rfl
        exact lt_irrefl 0 h
      exact ⟨hx, (positive_false_iff ⟨x, hx⟩).mpr h⟩
  · convert (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage p using 1
    ext x
    change (∃ hx : x ≠ 0, positive ⟨x, hx⟩ = true) ↔ 0 < x 0
    constructor
    · rintro ⟨hx, h⟩
      exact (positive_true_iff ⟨x, hx⟩).mp h
    · intro h
      have hx : x ≠ 0 := by
        rintro rfl
        exact lt_irrefl 0 h
      exact ⟨hx, (positive_true_iff ⟨x, hx⟩).mpr h⟩

/-- The punctured real line has finite mod-two Betti numbers and singular Euler characteristic
two. -/
theorem finiteBetti_and_singularEuler_punctured_line :
    HasFiniteBetti {x : Fin 1 → ℝ | x ≠ 0} ∧
      singularEuler {x : Fin 1 → ℝ | x ≠ 0} = 2 := by
  simpa using finiteBetti_and_euler_of_convex_fibers positive continuous_positive
    positive_surjective convex_positive_fiber

/-- Singular Euler characteristic fails to be additive for disjoint semialgebraic subsets of
the real line, even when all three sets have finite mod-two Betti numbers. -/
theorem singularEuler_not_additive :
    ∃ (A B : Set (Fin 1 → ℝ)), Semialgebraic.IsSemialgebraic A ∧
      Semialgebraic.IsSemialgebraic B ∧ Disjoint A B ∧ HasFiniteBetti A ∧ HasFiniteBetti B ∧
      HasFiniteBetti (A ∪ B) ∧
      singularEuler (A ∪ B) ≠ singularEuler A + singularEuler B := by
  have hzero := finiteBetti_and_singularEuler_zero
  have hpunctured := finiteBetti_and_singularEuler_punctured_line
  have huniv := finiteBetti_and_singularEuler_univ
  have hSA := isSemialgebraic_singleton (0 : Fin 1 → ℝ)
  have hB : puncturedLine = ({0} : Set (Fin 1 → ℝ))ᶜ := by
    ext x
    simp [puncturedLine]
  refine ⟨{0}, puncturedLine, hSA, hB.symm ▸ hSA.compl, ?_, hzero.1, hpunctured.1, ?_, ?_⟩
  · rw [hB]
    exact disjoint_compl_right
  · rw [hB, union_compl_self]
    exact huniv.1
  · rw [show ({0} : Set (Fin 1 → ℝ)) ∪ puncturedLine = univ by rw [hB, union_compl_self],
      huniv.2, hzero.2, hpunctured.2]
    norm_num

/-- The common zero set of a finite collection of complex polynomials. -/
def complexZeroSet {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℂ)) :
    Set (Fin n → ℂ) :=
  {z | ∀ p ∈ P, MvPolynomial.eval z p = 0}

/-- A locally closed complex algebraic set is a difference of two common zero sets
of finite collections of complex polynomials. -/
def IsLocallyClosedComplexAlgebraic {n : ℕ} (V : Set (Fin n → ℂ)) : Prop :=
  ∃ P Q : Finset (MvPolynomial (Fin n) ℂ), V = complexZeroSet P \ complexZeroSet Q

/-- A set in complex affine space in interleaved real and imaginary coordinates. -/
def realification {n : ℕ} (V : Set (Fin n → ℂ)) : Set (Fin (2 * n) → ℝ) :=
  complexTupleEquiv n '' V

private theorem isSemialgebraic_realification_zeroSet {n : ℕ}
    (P : Finset (MvPolynomial (Fin n) ℂ)) :
    Semialgebraic.IsSemialgebraic (realification (complexZeroSet P)) := by
  let vanishes (p : MvPolynomial (Fin n) ℂ) : Set (Fin (2 * n) → ℝ) :=
    {x | MvPolynomial.eval x (mvPolyRe p) = 0} ∩
      {x | MvPolynomial.eval x (mvPolyIm p) = 0}
  have h :
      realification (complexZeroSet P) = ⋂ p ∈ P, vanishes p := by
    rw [realification, Equiv.image_eq_preimage_symm]
    ext x
    simp only [complexZeroSet, vanishes, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_inter_iff, Complex.ext_iff, Complex.zero_re, Complex.zero_im,
      re_eval_complexPoly, im_eval_complexPoly]
  rw [h]
  exact Semialgebraic.isSemialgebraic_biInter P vanishes fun p _ =>
    (Semialgebraic.isSemialgebraic_eq_zero (mvPolyRe p)).inter
      (Semialgebraic.isSemialgebraic_eq_zero (mvPolyIm p))

/-- The realification of a locally closed complex algebraic set is semialgebraic. -/
theorem isSemialgebraic_realification {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsLocallyClosedComplexAlgebraic V) :
    Semialgebraic.IsSemialgebraic (realification V) := by
  obtain ⟨P, Q, rfl⟩ := hV
  have h : realification (complexZeroSet P \ complexZeroSet Q) =
      realification (complexZeroSet P) \ realification (complexZeroSet Q) :=
    Set.image_sdiff (complexTupleEquiv n).injective _ _
  rw [h]
  exact isSemialgebraic_sdiff (isSemialgebraic_realification_zeroSet P)
    (isSemialgebraic_realification_zeroSet Q)

/-- The classical comparison for complex algebraic varieties, taken as a hypothesis here.
Their Euler characteristics with and without compact supports agree. See W. Fulton,
*Introduction to Toric Varieties*, p. 95 and pp. 141–142, and G. Laumon,
*Comparaison de caractéristiques d'Euler–Poincaré en cohomologie ℓ-adique*. -/
def ComplexVarietyEulerComparison (L : Section4Literature) : Prop :=
  ∀ (n : ℕ) (V : Set (Fin n → ℂ)) (hV : IsLocallyClosedComplexAlgebraic V),
    HasFiniteBetti (realification V) ∧
      singularEuler (realification V) =
        L.ominimalEuler ℝ (KDef.clsSet (realification V) (isSemialgebraic_realification hV))

/-- If singular and o-minimal Euler characteristics agree on complex varieties, singular
Euler characteristic is additive for a disjoint union of locally closed complex algebraic sets. -/
theorem singularEuler_realification_additive {L : Section4Literature}
    (hcmp : ComplexVarietyEulerComparison L) {n : ℕ} {V V₁ V₂ : Set (Fin n → ℂ)}
    (hV : IsLocallyClosedComplexAlgebraic V)
    (hV₁ : IsLocallyClosedComplexAlgebraic V₁)
    (hV₂ : IsLocallyClosedComplexAlgebraic V₂)
    (hu : V = V₁ ∪ V₂) (hd : V₁ ∩ V₂ = ∅) :
    singularEuler (realification V) =
      singularEuler (realification V₁) + singularEuler (realification V₂) := by
  have hr : realification V = realification V₁ ∪ realification V₂ := by
    simp only [realification, hu, Set.image_union]
  have hdr : Disjoint (realification V₁) (realification V₂) :=
    Set.disjoint_image_of_injective (complexTupleEquiv n).injective
      (Set.disjoint_iff_inter_eq_empty.mpr hd)
  have hs₁ := isSemialgebraic_realification hV₁
  have hs₂ := isSemialgebraic_realification hV₂
  have hcls :
      KDef.clsSet (realification V) (isSemialgebraic_realification hV) =
        KDef.clsSet (realification V₁) hs₁ + KDef.clsSet (realification V₂) hs₂ :=
    (KDef.cls_eq_of_domain_eq (isSemialgebraic_realification hV) (hs₁.union hs₂) hr).trans
      (KDef.cls_disjointUnion hs₁ hs₂ hdr)
  calc
    singularEuler (realification V) =
        L.ominimalEuler ℝ (KDef.clsSet (realification V) (isSemialgebraic_realification hV)) :=
      (hcmp n V hV).2
    _ = L.ominimalEuler ℝ (KDef.clsSet (realification V₁) hs₁) +
        L.ominimalEuler ℝ (KDef.clsSet (realification V₂) hs₂) := by rw [hcls, map_add]
    _ = singularEuler (realification V₁) + singularEuler (realification V₂) :=
      congrArg₂ (· + ·) (hcmp n V₁ hV₁).2.symm (hcmp n V₂ hV₂).2.symm

end MotivicMilnor.Section4.SingularEuler
