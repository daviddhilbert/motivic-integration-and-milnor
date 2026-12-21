import MilnorSection4.SemialgebraicEuler
import MilnorSection4.TConvexIntegral

/-!
# Section 4.2 · The category `Def_T`, the inclusion into `TVF_*`, and the opening of Section 4.2

For the theory `T = RCF`, `Def_T` is the category of semialgebraic sets over `RealPuiseux` (with
parameters) and semialgebraic bijections. Every semialgebraic set in `RealPuiseux^n` is definable
in the two-sorted structure `realPuiseuxTCVFStructure` over the full parameter base
`realPuiseuxOrdFullBase` with zero RV coordinates, VF-dimension at most `n`, and trivially finite
RV fibers, and every semialgebraic bijection is a definable bijection in `TVF_*`.

## Contents

1. **Definability without quantifier elimination**:
   * Polynomials over `RealPuiseux` translate to VF-sorted terms in `realPuiseuxTCVFStructure` with
     parameters from `realPuiseuxOrdFullBase`, and quantifier-free semialgebraic formulas translate
     to sorted formulas.
   * Every semialgebraic set `A ⊆ RealPuiseux^n` defines a `FieldObject` / `VFObject` / `TVFStar`
     object (`semialgebraicFieldObject`, `semialgebraicVFObject`, `semialgebraicTVFStar`), and
     every semialgebraic bijection yields a `ModelTransfer.MixedDefBij`
     (`semialgebraicBijToMixedDefBij`).
   * Under `Semialgebraic.TarskiSeidenberg RealPuiseux` (or quantifier elimination), this is a
     faithful functor `defTFunctor : DefT ⥤ TVFStar`.
2. **Grothendieck ring inclusion**:
   * `defTInclusionPlus : KDefPlus RealPuiseux →+* KPlusTVFStar` and
     `defTInclusion : KDef RealPuiseux →+* KTVFStar`, sending the class of a semialgebraic set `A`
     to `kTVFClass (semialgebraicVFObject A)`, constructed without quantifier elimination.
3. **Opening of Section 4.2**:
   * `section_4_2_opening`: for any ring isomorphism `eK : KTRES ≃+* ℤ`, both compositions
     `eK ∘ χ^T_g ∘ defTInclusion` and `eK ∘ χ^T_b ∘ defTInclusion` equal `ominimalEuler`
     on `KDef RealPuiseux`, by uniqueness of ring homomorphisms `KDef RealPuiseux →+* ℤ`.
   * Pointwise corollaries: for every semialgebraic subset `A ⊆ RealPuiseux^n`, `chiTg I T` and
     `chiTb I T` agree on its class in `KTVFStar`, and `eK` of that common value is the o-minimal
     Euler characteristic of `A`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section3
open MotivicMilnor.Section3.Variety.RealAlgebraicSets (tupleProdEquiv)

namespace MotivicMilnor.Section4

/-! ### Part 1: Translating semialgebraic sets over `RealPuiseux` to `realPuiseuxTCVFStructure` -/

/-- Lift a subset `A ⊆ RealPuiseux^n` to a mixed carrier with `n` VF coordinates and `0` RV
coordinates. -/
def semialgebraicVFCarrier {n : ℕ} (A : Set (Fin n → RealPuiseux)) :
    Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin 0))) :=
  {a | a .vf ∈ A}

namespace DefT

private abbrev PuiSort := CanonicalSort realPuiseuxValuationRing
private abbrev MOrd := realPuiseuxTCVFStructure
private abbrev FullParam (n : ℕ) : TCsort → Type :=
  fun s => (realPuiseuxOrdFullBase.carrier s : Type) ⊕ MixedVariables n (Fin 0) s

private def vfZero {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.zero) (fun i => i.elim0)

private def vfOne {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.one) (fun i => i.elim0)

private def vfSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.sub) (expandHomogeneousArgs ![u, w])

private def vfAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  vfSub u (vfSub vfZero w)

private def vfMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.mul) (expandHomogeneousArgs ![u, w])

private def vfPow {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    ℕ → SortedTerm orderedFieldLanguage ℚ Var .vf
  | 0 => vfOne
  | k + 1 => vfMul (vfPow u k) u

private def vfLe {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  .rel (.vf Rel.le) (expandHomogeneousArgs ![u, w])

private theorem realize_vfZero {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (vfZero (Var := Var)).realize MOrd v = (0 : RealPuiseux) := rfl

private theorem realize_vfOne {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (vfOne (Var := Var)).realize MOrd v = (1 : RealPuiseux) := rfl

private theorem realize_vfSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfSub u w).realize MOrd v = u.realize MOrd v - w.realize MOrd v := rfl

private theorem realize_vfAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfAdd u w).realize MOrd v = u.realize MOrd v + w.realize MOrd v := by
  rw [vfAdd, realize_vfSub, realize_vfSub, realize_vfZero]
  ring

private theorem realize_vfMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfMul u w).realize MOrd v = u.realize MOrd v * w.realize MOrd v := rfl

private theorem realize_vfPow {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .vf) (k : ℕ) (v : ∀ s, Var s → PuiSort s) :
    (vfPow u k).realize MOrd v = (u.realize MOrd v) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vfPow, realize_vfMul, ih, pow_succ]

private theorem realize_vfLe {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (vfLe u w).realize MOrd v ↔ u.realize MOrd v ≤ w.realize MOrd v := Iff.rfl

/-- Translate a multivariate polynomial over `RealPuiseux` into a VF-sorted term over
`realPuiseuxOrdFullBase`. -/
def puiseuxPolyTerm {n : ℕ} (p : MvPolynomial (Fin n) RealPuiseux) :
    SortedTerm orderedFieldLanguage ℚ (FullParam n) .vf :=
  p.support.toList.foldr
    (fun d acc =>
      let coeffTerm : SortedTerm orderedFieldLanguage ℚ (FullParam n) .vf :=
        .var (.inl ⟨p.coeff d, Set.mem_univ _⟩)
      let monTerm : SortedTerm orderedFieldLanguage ℚ (FullParam n) .vf :=
        d.support.toList.foldr
          (fun i mAcc => vfMul (vfPow (.var (.inr i)) (d i)) mAcc)
          vfOne
      vfAdd (vfMul coeffTerm monTerm) acc)
    vfZero

theorem realize_puiseuxPolyTerm {n : ℕ} (p : MvPolynomial (Fin n) RealPuiseux)
    (a : SortedAssignment PuiSort (MixedVariables n (Fin 0))) :
    (puiseuxPolyTerm p).realize MOrd (fun s => Sum.elim Subtype.val (a s)) =
      MvPolynomial.eval (a .vf) p := by
  unfold puiseuxPolyTerm
  let v : ∀ s, FullParam n s → PuiSort s := fun s => Sum.elim Subtype.val (a s)
  have hfold_add : ∀ (l : List (Fin n →₀ ℕ)),
      (l.foldr (fun d acc =>
        vfAdd (vfMul
          (.var (.inl ⟨p.coeff d, Set.mem_univ _⟩))
          (d.support.toList.foldr (fun i mAcc =>
            vfMul (vfPow (.var (.inr i)) (d i)) mAcc) vfOne)) acc)
        vfZero).realize MOrd v =
      (l.map fun d => p.coeff d * ∏ i ∈ d.support, (a .vf i) ^ (d i)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, realize_vfAdd, realize_vfMul, ih]
      congr 1
      have hfold_mul : ∀ (s : List (Fin n)),
          (s.foldr (fun i mAcc => vfMul (vfPow (.var (.inr i)) (d i)) mAcc) vfOne).realize MOrd v =
            (s.map fun i => (a .vf i) ^ (d i)).prod := by
        intro s
        induction s with
        | nil => rfl
        | cons i is ihs =>
          simp only [List.foldr_cons, List.map_cons, List.prod_cons, realize_vfMul, ihs]
          rw [realize_vfPow]
          rfl
      rw [hfold_mul]
      change p.coeff d * _ = _
      congr 1
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
  rw [hfold_add]
  change (p.support.toList.map fun d => p.coeff d * ∏ i ∈ d.support, (a .vf i) ^ (d i)).sum = _
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, MvPolynomial.eval_eq']
  change ∑ d ∈ p.support, p.coeff d * ∏ i ∈ d.support, (a .vf i) ^ (d i) =
    ∑ d ∈ p.support, p.coeff d * ∏ i : Fin n, (a .vf i) ^ (d i)
  refine Finset.sum_congr rfl fun d _ => congrArg _ ?_
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
    simp [Finsupp.notMem_support_iff.mp hi]

/-- Translate a quantifier-free semialgebraic formula over `RealPuiseux` into a sorted formula in
`realPuiseuxTCVFStructure` over `realPuiseuxOrdFullBase`. -/
def formulaToSorted {n : ℕ} :
    Semialgebraic.Formula RealPuiseux n → SortedFormula orderedFieldLanguage ℚ (FullParam n)
  | .zero p => .equal (puiseuxPolyTerm p) vfZero
  | .pos p => (vfLe (puiseuxPolyTerm p) vfZero).neg
  | .and φ ψ => (formulaToSorted φ).conjunction (formulaToSorted ψ)
  | .neg φ => (formulaToSorted φ).neg

theorem realize_formulaToSorted {n : ℕ} (φ : Semialgebraic.Formula RealPuiseux n)
    (a : SortedAssignment PuiSort (MixedVariables n (Fin 0))) :
    (formulaToSorted φ).realize MOrd (fun s => Sum.elim Subtype.val (a s)) ↔
      φ.holds (a .vf) := by
  induction φ with
  | zero p =>
    simp only [formulaToSorted, SortedFormula.realize, realize_puiseuxPolyTerm, realize_vfZero,
      Semialgebraic.Formula.holds]
  | pos p =>
    simp only [formulaToSorted, SortedFormula.realize_neg, realize_vfLe, realize_puiseuxPolyTerm,
      realize_vfZero, not_le, Semialgebraic.Formula.holds]
  | and φ ψ ih₁ ih₂ =>
    simp only [formulaToSorted, SortedFormula.realize_conjunction, ih₁, ih₂,
      Semialgebraic.Formula.holds]
  | neg φ ih =>
    simp only [formulaToSorted, SortedFormula.realize_neg, ih, Semialgebraic.Formula.holds]

end DefT

/-- Every semialgebraic subset of `RealPuiseux^n` lifts to a `SortedDefinableOver` subset of
`MixedVariables n (Fin 0)` in `realPuiseuxTCVFStructure` over `realPuiseuxOrdFullBase`. No
quantifier elimination is required. -/
theorem semialgebraicVFCarrier_definable {n : ℕ} {A : Set (Fin n → RealPuiseux)}
    (hA : Semialgebraic.IsSemialgebraic A) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (semialgebraicVFCarrier A) := by
  obtain ⟨φ, rfl⟩ := hA
  exact ⟨DefT.formulaToSorted φ, fun a => (DefT.realize_formulaToSorted φ a).symm⟩

/-! ### Part 2: Inclusion of `Def_T` objects and bijections into `TVF_*` -/

/-- The `FieldObject` in `TVF[X.arity]` attached to a semialgebraic object `X` over `RealPuiseux`,
with zero RV coordinates, VF-dimension at most `X.arity`, and trivially finite RV fibers. -/
def semialgebraicFieldObject (X : Semialgebraic.Object RealPuiseux) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    FieldObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase X.arity :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  { vfArity := X.arity
    rvArity := 0
    carrier := semialgebraicVFCarrier X.domain
    definable := semialgebraicVFCarrier_definable X.semialgebraic
    dimension := ambient_vf_dimension_bound _
    finiteFibers := fun _ => Set.toFinite _ }

/-- The `VFObject` in `TVF_*` attached to a semialgebraic object `X` over `RealPuiseux`. -/
def semialgebraicVFObject (X : Semialgebraic.Object RealPuiseux) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  ⟨X.arity, semialgebraicFieldObject X⟩

/-- View a semialgebraic object over `RealPuiseux` as an object of `TVFStar`. -/
def semialgebraicTVFStar (X : Semialgebraic.Object RealPuiseux) : TVFStar :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  ⟨semialgebraicVFObject X⟩

/-- A semialgebraic bijection between subsets of `RealPuiseux^n` and `RealPuiseux^m` yields a
definable bijection between their lifted mixed carriers in `realPuiseuxTCVFStructure`. No
quantifier elimination is required. -/
def semialgebraicBijToMixedDefBij {n m : ℕ}
    {A : Set (Fin n → RealPuiseux)} {B : Set (Fin m → RealPuiseux)}
    (e : SemialgebraicBij A B) :
    ModelTransfer.MixedDefBij realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (semialgebraicVFCarrier A) (semialgebraicVFCarrier B) where
  equiv :=
    { toFun := fun a =>
        ⟨fun s => match s with
          | .vf => (e.equiv ⟨a.val .vf, a.property⟩).val
          | .rv => Fin.elim0,
         (e.equiv ⟨a.val .vf, a.property⟩).property⟩
      invFun := fun b =>
        ⟨fun s => match s with
          | .vf => (e.equiv.symm ⟨b.val .vf, b.property⟩).val
          | .rv => Fin.elim0,
         (e.equiv.symm ⟨b.val .vf, b.property⟩).property⟩
      left_inv := fun a => by
        apply Subtype.ext
        funext s i
        cases s with
        | vf =>
          exact congrFun
            (congrArg Subtype.val (e.equiv.symm_apply_apply ⟨a.val .vf, a.property⟩)) i
        | rv => exact i.elim0
      right_inv := fun b => by
        apply Subtype.ext
        funext s i
        cases s with
        | vf =>
          exact congrFun
            (congrArg Subtype.val (e.equiv.apply_symm_apply ⟨b.val .vf, b.property⟩)) i
        | rv => exact i.elim0 }
  graph := by
    let W := SumVariables (MixedVariables n (Fin 0)) (MixedVariables m (Fin 0))
    let relabel : ∀ s, MixedVariables (n + m) (Fin 0) s → W s
      | .vf => finSumFinEquiv.symm
      | .rv => Fin.elim0
    have hrelabel_vf (w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W) :
        w .vf ∘ relabel .vf = Fin.append (w .vf ∘ Sum.inl) (w .vf ∘ Sum.inr) := by
      funext k
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective k
      cases j with
      | inl i =>
        change w .vf (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) =
          Fin.append (w .vf ∘ Sum.inl) (w .vf ∘ Sum.inr) (Fin.castAdd m i)
        simp [Fin.append_left]
      | inr i =>
        change w .vf (finSumFinEquiv.symm (finSumFinEquiv (.inr i))) =
          Fin.append (w .vf ∘ Sum.inl) (w .vf ∘ Sum.inr) (Fin.natAdd n i)
        simp [Fin.append_right]
    have hgraph_def :=
      (semialgebraicVFCarrier_definable e.semialgebraic_graph).pullback_relabel relabel
    unfold DefinableRelation
    convert hgraph_def using 1
    ext w
    change (∃ ha : (w .vf ∘ Sum.inl) ∈ A,
        (fun s => match s with
          | .vf => (e.equiv ⟨w .vf ∘ Sum.inl, ha⟩).val
          | .rv => Fin.elim0) = fun s => w s ∘ Sum.inr) ↔
      (w .vf ∘ relabel .vf) ∈ semialgebraicGraph e.equiv
    rw [hrelabel_vf, append_mem_semialgebraicGraph]
    constructor
    · rintro ⟨ha, heq⟩
      exact ⟨ha, congrFun heq .vf⟩
    · rintro ⟨ha, hvf⟩
      refine ⟨ha, ?_⟩
      funext s i
      cases s with
      | vf => exact congrFun hvf i
      | rv => exact i.elim0

/-- Semialgebraic equivalence over `RealPuiseux` implies mixed definable equivalence in
`realPuiseuxTCVFStructure`. -/
theorem semialgebraicEquiv_to_mixedDefinablyEquivalent {n m : ℕ}
    {A : Set (Fin n → RealPuiseux)} {B : Set (Fin m → RealPuiseux)}
    (h : SemialgebraicEquiv A B) :
    MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (semialgebraicVFCarrier A) (semialgebraicVFCarrier B) :=
  h.elim fun e =>
    let b := semialgebraicBijToMixedDefBij e
    ⟨b.equiv, b.graph⟩

/-- The category `Def_T` for `T = RCF` over `RealPuiseux`: semialgebraic sets over `RealPuiseux`
(with parameters) and semialgebraic bijections. -/
abbrev DefT := DefCat RealPuiseux

/-- Under semialgebraic projection, the inclusion of semialgebraic sets and bijections into `TVF_*`
is a functor `DefT ⥤ TVFStar`. -/
def defTFunctor [Semialgebraic.TarskiSeidenberg RealPuiseux] : DefT ⥤ TVFStar :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  { obj := fun X => semialgebraicTVFStar X.obj
    map := fun f => semialgebraicBijToMixedDefBij f
    map_id := fun X => by
      apply ModelTransfer.MixedDefBij.ext
      intro a
      apply Subtype.ext
      funext s i
      cases s with
      | vf => rfl
      | rv => exact i.elim0
    map_comp := fun f g => by
      apply ModelTransfer.MixedDefBij.ext
      intro a
      apply Subtype.ext
      funext s i
      cases s with
      | vf => rfl
      | rv => exact i.elim0 }

/-- The inclusion functor `DefT ⥤ TVFStar` is faithful. -/
instance defTFunctor_faithful [Semialgebraic.TarskiSeidenberg RealPuiseux] :
    defTFunctor.Faithful where
  map_injective {X Y} f g h := by
    let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    apply SemialgebraicBij.ext
    intro x
    let a : semialgebraicVFCarrier X.obj.domain :=
      ⟨fun s => match s with | .vf => x.val | .rv => Fin.elim0, x.property⟩
    have h' : semialgebraicBijToMixedDefBij f = semialgebraicBijToMixedDefBij g := h
    have ha := congrArg
      (fun m : ModelTransfer.MixedDefBij realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (semialgebraicVFCarrier X.obj.domain) (semialgebraicVFCarrier Y.obj.domain) =>
        (m.equiv a).val .vf) h'
    exact Subtype.ext ha

/-! ### Part 3: The Grothendieck homomorphisms `defTInclusionPlus` and `defTInclusion` -/

private theorem semialgebraicVFCarrier_prod_equiv (X Y : Semialgebraic.Object RealPuiseux) :
    MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (mixedProduct (semialgebraicVFCarrier X.domain) (semialgebraicVFCarrier Y.domain))
      (semialgebraicVFCarrier (semialgebraicProd X.domain Y.domain)) := by
  let p : ∀ s, MixedVariables (X.arity + Y.arity) (Fin 0) s ≃
      SumVariables (MixedVariables X.arity (Fin 0)) (MixedVariables Y.arity (Fin 0)) s
    | .vf => finSumFinEquiv.symm
    | .rv => Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Fin 0)
  have hdef : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (mixedProduct (semialgebraicVFCarrier X.domain) (semialgebraicVFCarrier Y.domain)) :=
    ((semialgebraicVFCarrier_definable X.semialgebraic).pullback_relabel (fun _ => Sum.inl)).inter
      ((semialgebraicVFCarrier_definable Y.semialgebraic).pullback_relabel (fun _ => Sum.inr))
  have heq : semialgebraicVFCarrier (semialgebraicProd X.domain Y.domain) =
      {b : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
          (MixedVariables (X.arity + Y.arity) (Fin 0)) |
        (fun s => b s ∘ (p s).symm) ∈
          mixedProduct (semialgebraicVFCarrier X.domain) (semialgebraicVFCarrier Y.domain)} := by
    ext b
    change (b .vf ∘ Fin.castAdd Y.arity ∈ X.domain ∧
        b .vf ∘ Fin.natAdd X.arity ∈ Y.domain) ↔
      (b .vf ∘ finSumFinEquiv ∘ Sum.inl ∈ X.domain ∧
        b .vf ∘ finSumFinEquiv ∘ Sum.inr ∈ Y.domain)
    have hL : b .vf ∘ finSumFinEquiv ∘ Sum.inl = b .vf ∘ Fin.castAdd Y.arity := by
      funext i; rfl
    have hR : b .vf ∘ finSumFinEquiv ∘ Sum.inr = b .vf ∘ Fin.natAdd X.arity := by
      funext j; rfl
    rw [hL, hR]
  rw [heq]
  exact mixed_reindex_equivalent p _ hdef

/-- Positive Grothendieck semiring homomorphism `KDefPlus RealPuiseux →+* KPlusTVFStar`, sending
the class of a semialgebraic set over `RealPuiseux` to its class in `K₊ TVF_*`. Constructed
without quantifier elimination. -/
def defTInclusionPlus : KDefPlus RealPuiseux →+* KPlusTVFStar :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  KDefPlus.lift
    (fun X => fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (semialgebraicVFObject X))
    (fun {X Y} h =>
      fieldClass_of_iso realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (semialgebraicEquiv_to_mixedDefinablyEquivalent h))
    (fun {X} hX =>
      field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (.zero _ (by
          ext a
          simp only [semialgebraicVFObject, semialgebraicFieldObject, semialgebraicVFCarrier,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, hX])))
    (by
      let a₀ : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
          (MixedVariables 0 (Fin 0)) :=
        fun s => match s with | .vf => Fin.elim0 | .rv => Fin.elim0
      refine field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (.one _ ⟨a₀, ?_⟩)
      ext a
      simp only [semialgebraicVFObject, semialgebraicFieldObject, semialgebraicVFCarrier,
        defUnitObject, Set.mem_ofPred_eq, Set.mem_univ, Set.mem_singleton_iff, true_iff]
      funext s i
      cases s with
      | vf => exact i.elim0
      | rv => exact i.elim0)
    (fun {n A B} hA hB hdisj => by
      have hdisj' : Disjoint (semialgebraicVFCarrier A) (semialgebraicVFCarrier B) := by
        rw [Set.disjoint_left]
        intro a ha hb
        exact Set.disjoint_left.mp hdisj ha hb
      have hcov' : semialgebraicVFCarrier A ∪ semialgebraicVFCarrier B =
          semialgebraicVFCarrier (A ∪ B) := by
        ext a
        simp [semialgebraicVFCarrier]
      exact field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (.cut _ _ _ (semialgebraicVFCarrier A) (semialgebraicVFCarrier B)
          (semialgebraicVFCarrier_definable hA) (semialgebraicVFCarrier_definable hB)
          hdisj' hcov'
          (MixedDefinablyEquivalent.refl (semialgebraicVFCarrier_definable hA))
          (MixedDefinablyEquivalent.refl (semialgebraicVFCarrier_definable hB))))
    (fun X Y =>
      field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
        (.product _ _ _ (semialgebraicVFCarrier_prod_equiv X Y)))

@[simp]
theorem defTInclusionPlus_cls (X : Semialgebraic.Object RealPuiseux) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    defTInclusionPlus (KDefPlus.cls X) =
      fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (semialgebraicVFObject X) :=
  KDefPlus.lift_cls _ _ _ _ _ _ X

/-- The Grothendieck ring homomorphism `i : KDef RealPuiseux →+* KTVFStar` induced by viewing
semialgebraic sets over `RealPuiseux` as objects of `TVF_*`. Constructed without quantifier
elimination. -/
def defTInclusion : KDef RealPuiseux →+* KTVFStar :=
  SemiringGroupification.map defTInclusionPlus

/-- On the class of a semialgebraic object `X`, `defTInclusion` yields `kTVFClass` of the
corresponding `VFObject`. -/
@[simp]
theorem defTInclusion_cls (X : Semialgebraic.Object RealPuiseux) :
    defTInclusion (KDef.cls X) = kTVFClass (semialgebraicVFObject X) := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  unfold defTInclusion KDef.cls KDef.ofPlus kTVFClass
  rw [SemiringGroupification.map_of, defTInclusionPlus_cls]

/-- Set-level form of `defTInclusion_cls`. -/
@[simp]
theorem defTInclusion_clsSet {n : ℕ} (A : Set (Fin n → RealPuiseux))
    (hA : Semialgebraic.IsSemialgebraic A) :
    defTInclusion (KDef.clsSet A hA) = kTVFClass (semialgebraicVFObject ⟨n, A, hA⟩) :=
  defTInclusion_cls ⟨n, A, hA⟩

/-! ### Part 4: Opening of Section 4.2 -/

/-- Opening of Section 4.2: under any ring isomorphism `eK : KTRES ≃+* ℤ`, both generalized
Euler characteristics `χ^T_g` and `χ^T_b` pull back along `defTInclusion` to the o-minimal
Euler characteristic `ominimalEuler : KDef RealPuiseux ≃+* ℤ`. -/
theorem section_4_2_opening
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) :
    eK.toRingHom.comp ((chiTg I T).comp defTInclusion) =
      (ominimalEuler hcell heuler RealPuiseux).toRingHom ∧
    eK.toRingHom.comp ((chiTb I T).comp defTInclusion) =
      (ominimalEuler hcell heuler RealPuiseux).toRingHom :=
  ⟨ominimalEuler_unique hcell heuler RealPuiseux _,
    ominimalEuler_unique hcell heuler RealPuiseux _⟩

/-- The two generalized Euler characteristics `chiTg I T` and `chiTb I T` agree on the image of
`defTInclusion : KDef RealPuiseux →+* KTVFStar`. -/
theorem chiTg_comp_defTInclusion_eq_chiTb_comp_defTInclusion
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ) :
    (chiTg I T).comp defTInclusion = (chiTb I T).comp defTInclusion := by
  have ⟨hg, hb⟩ := section_4_2_opening hcell heuler I T eK
  apply RingHom.ext
  intro x
  apply eK.injective
  have hxg := DFunLike.congr_fun hg x
  have hxb := DFunLike.congr_fun hb x
  exact hxg.trans hxb.symm

/-- Pointwise corollary of the opening of Section 4.2: for every semialgebraic subset
`A ⊆ RealPuiseux^n`, `chiTg I T` and `chiTb I T` agree on its class in `KTVFStar`, and `eK` sends
that common value to the o-minimal Euler characteristic of `A`. -/
theorem section_4_2_opening_pointwise
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ)
    {n : ℕ} (A : Set (Fin n → RealPuiseux)) (hA : Semialgebraic.IsSemialgebraic A) :
    let c : KTVFStar := kTVFClass (semialgebraicVFObject ⟨n, A, hA⟩)
    chiTg I T c = chiTb I T c ∧
      eK (chiTg I T c) = ominimalEuler hcell heuler RealPuiseux (KDef.clsSet A hA) ∧
      eK (chiTb I T c) = ominimalEuler hcell heuler RealPuiseux (KDef.clsSet A hA) := by
  have ⟨hg, hb⟩ := section_4_2_opening hcell heuler I T eK
  have h1 : eK (chiTg I T (kTVFClass (semialgebraicVFObject ⟨n, A, hA⟩))) =
      ominimalEuler hcell heuler RealPuiseux (KDef.clsSet A hA) := by
    have h := DFunLike.congr_fun hg (KDef.clsSet A hA)
    simpa only [RingHom.comp_apply, defTInclusion_clsSet, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe] using h
  have h2 : eK (chiTb I T (kTVFClass (semialgebraicVFObject ⟨n, A, hA⟩))) =
      ominimalEuler hcell heuler RealPuiseux (KDef.clsSet A hA) := by
    have h := DFunLike.congr_fun hb (KDef.clsSet A hA)
    simpa only [RingHom.comp_apply, defTInclusion_clsSet, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe] using h
  exact ⟨eK.injective (h1.trans h2.symm), h1, h2⟩

/-- Pointwise corollary pinned directly against any function `χ` satisfying the three properties of
`SemialgebraicEulerExistence` over `RealPuiseux`. -/
theorem section_4_2_opening_pointwise_euler
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ)
    {χ : (n : ℕ) → Set (Fin n → RealPuiseux) → ℤ}
    (hχ : IsSemialgebraicEuler RealPuiseux χ)
    {n : ℕ} (A : Set (Fin n → RealPuiseux)) (hA : Semialgebraic.IsSemialgebraic A) :
    let c : KTVFStar := kTVFClass (semialgebraicVFObject ⟨n, A, hA⟩)
    chiTg I T c = chiTb I T c ∧ eK (chiTg I T c) = χ n A ∧ eK (chiTb I T c) = χ n A := by
  have h := section_4_2_opening_pointwise hcell heuler I T eK A hA
  rw [ominimalEuler_clsSet hcell heuler RealPuiseux hχ A hA] at h
  exact h

end MotivicMilnor.Section4
