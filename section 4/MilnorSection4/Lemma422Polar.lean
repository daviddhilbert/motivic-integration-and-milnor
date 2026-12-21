import MilnorSection4.ComplexPairs
import MilnorSection4.TConvexIntegral
import MilnorSection4.PuiseuxEuler
import MilnorSection2.Integral
import MilnorSection2.Monomial
import MilnorSection3.Examples.Example322Partition

/-! The unit circle and the polar decomposition of value-group lifts. -/

noncomputable section

open Classical FirstOrder CategoryTheory
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3 SpecialTransformations.Section4

namespace MotivicMilnor.Section4
namespace ComplexPolar

open ComplexPairs
open MotivicMilnor.Section3.Examples.Example322Partition
open DiamondIntegral.Section5.PuiseuxOriginal

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

private abbrev M := realPuiseuxTCVFStructure
private abbrev B := realPuiseuxOrdFullBase
private abbrev F := RealPuiseux
private abbrev V (n : ℕ) := MixedVariables n (Fin 0)
private abbrev A (n : ℕ) := SortedAssignment PuiSort (V n)
private abbrev Terms (W : TCsort → Type) := SortedTerm orderedFieldLanguage ℚ
  (fun s => (B.carrier s : Type) ⊕ W s) .vf

private def coord {W : TCsort → Type} (i : W .vf) : Terms W := .var (.inr i)

private def point {W : TCsort → Type} (x : F) : Terms W := .var (.inl ⟨x, Set.mem_univ x⟩)

private def sq {W : TCsort → Type} (t : Terms W) : Terms W := vfMulTerm t t

private def normTerm {W : TCsort → Type} (x y : Terms W) : Terms W :=
  vfAddTerm (sq x) (sq y)

private theorem realize_sq {W : TCsort → Type} (t : Terms W)
    (v : ∀ s, (B.carrier s ⊕ W s) → PuiSort s) :
    (sq t).realize M v = t.realize M v ^ 2 := by
  simp only [sq, realize_vfMulTerm, pow_two]

private theorem realize_normTerm {W : TCsort → Type} (x y : Terms W)
    (v : ∀ s, (B.carrier s ⊕ W s) → PuiSort s) :
    (normTerm x y).realize M v = x.realize M v ^ 2 + y.realize M v ^ 2 := by
  rw [normTerm, realize_vfAddTerm, realize_sq, realize_sq]

private def ltForm {W : TCsort → Type} (x y : Terms W) :
    SortedFormula orderedFieldLanguage ℚ (fun s => (B.carrier s : Type) ⊕ W s) :=
  (SortedFormula.rel (.vf Rel.le) (expandHomogeneousArgs ![y, x])).neg

private theorem realize_ltForm {W : TCsort → Type} (x y : Terms W)
    (v : ∀ s, (B.carrier s ⊕ W s) → PuiSort s) :
    (ltForm x y).realize M v ↔ x.realize M v < y.realize M v := by
  rw [ltForm, SortedFormula.realize_neg]
  exact not_le

private theorem eq_point_definable {W : TCsort → Type} (i : W .vf) (x : F) :
    SortedDefinableOver M B.carrier {a : SortedAssignment PuiSort W | a .vf i = x} :=
  ⟨.equal (coord i) (point x), fun _ => Iff.rfl⟩

private theorem above_point_definable {W : TCsort → Type} (i : W .vf) (x : F) :
    SortedDefinableOver M B.carrier {a : SortedAssignment PuiSort W | x < a .vf i} := by
  refine ⟨ltForm (point x) (coord i), fun a => ?_⟩
  exact (realize_ltForm (point x) (coord i) (fun s => Sum.elim Subtype.val (a s))).symm

private theorem below_point_definable {W : TCsort → Type} (i : W .vf) (x : F) :
    SortedDefinableOver M B.carrier {a : SortedAssignment PuiSort W | a .vf i < x} := by
  refine ⟨ltForm (coord i) (point x), fun a => ?_⟩
  exact (realize_ltForm (coord i) (point x) (fun s => Sum.elim Subtype.val (a s))).symm

private theorem circle_eq_definable {W : TCsort → Type} (i j : W .vf) :
    SortedDefinableOver M B.carrier
      {a : SortedAssignment PuiSort W | a .vf i ^ 2 + a .vf j ^ 2 = 1} := by
  refine ⟨.equal (normTerm (coord i) (coord j)) vfOneTerm, fun a => ?_⟩
  simp only [SortedFormula.realize, realize_normTerm]
  rfl

private def pureObject {n : ℕ} (S : Set (A n)) (hS : SortedDefinableOver M B.carrier S) :
    letI : TopologicalSpace F := Preorder.topology F
    VFObject M B :=
  letI : TopologicalSpace F := Preorder.topology F
  ⟨n, ⟨n, 0, S, hS, vfDimension_le_arity S, fun _ => Set.toFinite _⟩⟩

private def pack {n : ℕ} (a : Fin n → F) : A n :=
  fun s => match s with
    | .vf => a
    | .rv => Fin.elim0

private theorem pack_vf {n : ℕ} (a : A n) : pack (a .vf) = a := by
  funext s i
  cases s with
  | vf => rfl
  | rv => exact Fin.elim0 i

/-- The real Puiseux unit circle, as a field-sort object. -/
def unitCircleTVF :
    letI : TopologicalSpace F := Preorder.topology F
    VFObject M B :=
  pureObject {a : A 2 | a .vf 0 ^ 2 + a .vf 1 ^ 2 = 1} (circle_eq_definable 0 1)

private theorem class_cut {n : ℕ} (S D E : Set (A n))
    (hS : SortedDefinableOver M B.carrier S)
    (hD : SortedDefinableOver M B.carrier D)
    (hE : SortedDefinableOver M B.carrier E)
    (hdisj : Disjoint D E) (hcov : D ∪ E = S) :
    kTVFClass (pureObject S hS) = kTVFClass (pureObject D hD) + kTVFClass (pureObject E hE) := by
  letI : TopologicalSpace F := Preorder.topology F
  unfold kTVFClass
  rw [← (SemiringGroupification.of KPlusTVFStar).map_add]
  exact congrArg (SemiringGroupification.of KPlusTVFStar)
    (field_scissors_sound M B (.cut (pureObject S hS) (pureObject D hD) (pureObject E hE)
      D E hD hE hdisj hcov (MixedDefinablyEquivalent.refl hD) (MixedDefinablyEquivalent.refl hE)))

private theorem class_point {n : ℕ} (S : Set (A n)) (hS : SortedDefinableOver M B.carrier S)
    (a : A n) (ha : S = {a}) :
    kTVFClass (pureObject S hS) = 1 := by
  letI : TopologicalSpace F := Preorder.topology F
  unfold kTVFClass
  rw [← map_one (SemiringGroupification.of KPlusTVFStar)]
  exact congrArg (SemiringGroupification.of KPlusTVFStar)
    (field_scissors_sound M B (.one (pureObject S hS) ⟨a, ha⟩))


private theorem class_iso :
    letI : TopologicalSpace (PuiSort .vf) := Preorder.topology F
    ∀ U W : VFObject M B, MixedDefinablyEquivalent M B U.2.carrier W.2.carrier →
      kTVFClass U = kTVFClass W := by
  letI : TopologicalSpace (PuiSort .vf) := Preorder.topology F
  intro U W e
  exact congrArg (SemiringGroupification.of KPlusTVFStar) (fieldClass_of_iso M B e)

private theorem class_partition {n : ℕ} (S D : Set (A n))
    (hS : SortedDefinableOver M B.carrier S)
    (hD : SortedDefinableOver M B.carrier D) :
    kTVFClass (pureObject S hS) =
      kTVFClass (pureObject (S ∩ D) (hS.inter hD)) +
        kTVFClass (pureObject (S ∩ Dᶜ) (hS.inter hD.compl)) :=
  class_cut S (S ∩ D) (S ∩ Dᶜ) hS (hS.inter hD) (hS.inter hD.compl)
    (Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁.2))
    (by ext a; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto)

private def openInterval : Set (A 1) := {a | -1 < a .vf 0 ∧ a .vf 0 < 1}

private theorem openInterval_definable : SortedDefinableOver M B.carrier openInterval :=
  (above_point_definable 0 (-1)).inter (below_point_definable 0 1)

private theorem class_openInterval :
    kTVFClass (pureObject openInterval openInterval_definable) = -1 := by
  letI : TopologicalSpace F := Preorder.topology F
  let S := TConvexIntegral.unaryVFCarrier (Set.Ioc (-1 : F) 1)
  have hS : SortedDefinableOver M B.carrier S := TConvexIntegral.unaryVF_Ioc_definable (-1) 1
  let E : Set (A 1) := {a | a .vf 0 = 1}
  have hE : SortedDefinableOver M B.carrier E := eq_point_definable 0 1
  have hcut := class_cut S openInterval E hS openInterval_definable hE
    (Set.disjoint_left.mpr (fun _ ha hb => (ne_of_lt ha.2) hb)) (by
      ext a
      change (-1 < a .vf 0 ∧ a .vf 0 < 1) ∨ a .vf 0 = 1 ↔ -1 < a .vf 0 ∧ a .vf 0 ≤ 1
      constructor
      · rintro (⟨hx, hy⟩ | h)
        · exact ⟨hx, hy.le⟩
        · rw [h]; exact ⟨by norm_num, le_rfl⟩
      · rintro ⟨hx, hy⟩
        rcases lt_or_eq_of_le hy with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h)
  have he := class_point E hE (pack (fun _ => 1)) (by
    ext a
    change a .vf 0 = 1 ↔ a = pack (fun _ => 1)
    constructor
    · intro h
      rw [← pack_vf a]
      congr 1
      funext i
      rwa [Fin.fin_one_eq_zero i]
    · intro h
      rw [h]
      rfl)
  have hS0 : kTVFClass (pureObject S hS) = 0 := by
    have hIso : kTVFClass (pureObject S hS) = kTVFClass (halfOpenIntervalTVF 1) := by
      apply class_iso
      refine TConvexIntegral.unaryVF_affine_iso hS (1 / 2) (1 / 2) (by norm_num) fun a => ?_
      simp only [Set.mem_Ioc, map_one]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨by linarith, by linarith⟩
    rw [hIso]
    let a : ℝ := 1
    have ha : 0 < a := by norm_num
    have hcut := TConvexIntegral.unaryVF_cut
      (TConvexIntegral.unaryVF_Ioc_definable 0 (realToRealPuiseux a))
      TConvexIntegral.unaryVF_posMaximalIdeal_definable
      (TConvexIntegral.unaryVF_IocDiffPosMaximalIdeal_definable a)
      (Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁))
      (Set.union_sdiff_cancel (TConvexIntegral.posMaximalIdeal_subset_Ioc a ha))
    have happ := congrArg (SemiringGroupification.of KPlusTVFStar) hcut
    have hsum : kTVFClass (halfOpenIntervalTVF a) =
        kTVFClass posMaximalIdealTVF + kTVFClass (halfOpenDiffPosMaximalIdealTVF a) :=
      happ.trans ((SemiringGroupification.of KPlusTVFStar).map_add _ _)
    rw [hsum, TConvexIntegral.kTVFClass_halfOpenDiff_eq_neg a ha, add_neg_cancel]
  rw [hS0, he] at hcut
  exact eq_neg_of_add_eq_zero_left hcut.symm

private def circle : Set (A 2) := {a | a .vf 0 ^ 2 + a .vf 1 ^ 2 = 1}

private theorem circle_definable : SortedDefinableOver M B.carrier circle :=
  circle_eq_definable 0 1

private def arc (upper : Bool) : Set (A 2) :=
  circle ∩ {a | if upper then 0 < a .vf 1 else a .vf 1 < 0}

private theorem arc_definable (upper : Bool) : SortedDefinableOver M B.carrier (arc upper) := by
  cases upper
  · exact circle_definable.inter (below_point_definable 1 0)
  · exact circle_definable.inter (above_point_definable 1 0)

private def altitude (x : F) : F := PuiseuxEuler.rcfSqrt F (1 - x ^ 2)

private theorem altitude_sq {x : F} (hx : -1 < x ∧ x < 1) : altitude x ^ 2 = 1 - x ^ 2 := by
  unfold altitude
  rw [pow_two]
  apply PuiseuxEuler.rcfSqrt_mul_self
  nlinarith [mul_pos (show 0 < 1 - x by linarith) (show 0 < 1 + x by linarith)]

private theorem altitude_pos {x : F} (hx : -1 < x ∧ x < 1) : 0 < altitude x := by
  have h : 0 < 1 - x ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 - x by linarith) (show 0 < 1 + x by linarith)]
  have hnonneg : 0 ≤ altitude x := PuiseuxEuler.rcfSqrt_nonneg_of_nonneg F h.le
  have hsq := altitude_sq hx
  by_contra hn
  have hz : altitude x = 0 := le_antisymm (le_of_not_gt hn) hnonneg
  nlinarith

private theorem arc_x_in_interval {upper : Bool} {a : A 2} (ha : a ∈ arc upper) :
    -1 < a .vf 0 ∧ a .vf 0 < 1 := by
  rcases ha with ⟨hcircle, hsign⟩
  change a .vf 0 ^ 2 + a .vf 1 ^ 2 = 1 at hcircle
  have hy : a .vf 1 ≠ 0 := by
    cases upper
    · exact ne_of_lt hsign
    · exact ne_of_gt hsign
  have hy2 := sq_pos_of_ne_zero hy
  constructor
  · by_contra! h
    nlinarith [sq_nonneg (a .vf 0 + 1)]
  · by_contra! h
    nlinarith [sq_nonneg (a .vf 0 - 1)]

private theorem arc_project_bijective (upper : Bool) :
    Function.Bijective (fun a : arc upper =>
      (⟨pack (fun _ => a.val .vf 0), arc_x_in_interval a.property⟩ : openInterval)) := by
  constructor
  · intro a b hab
    have hx : a.val .vf 0 = b.val .vf 0 :=
      congrArg (fun z : openInterval => z.val .vf 0) hab
    have ha : a.val .vf 0 ^ 2 + a.val .vf 1 ^ 2 = 1 := a.property.1
    have hb : b.val .vf 0 ^ 2 + b.val .vf 1 ^ 2 = 1 := b.property.1
    have hs : (a.val .vf 1 - b.val .vf 1) * (a.val .vf 1 + b.val .vf 1) = 0 := by
      rw [hx] at ha
      linarith
    have hsign : a.val .vf 1 + b.val .vf 1 ≠ 0 := by
      cases upper
      · exact ne_of_lt (add_neg a.property.2 b.property.2)
      · exact ne_of_gt (add_pos a.property.2 b.property.2)
    have hy := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hsign)
    apply Subtype.ext
    funext s i
    cases s with
    | vf => fin_cases i <;> assumption
    | rv => exact Fin.elim0 i
  · intro a
    let x := a.val .vf 0
    let y := altitude x
    have hx : -1 < x ∧ x < 1 := a.property
    have hy := altitude_pos hx
    have hs := altitude_sq hx
    let z := pack ![x, if upper then y else -y]
    have hz : z ∈ arc upper := by
      change x ^ 2 + (if upper then y else -y) ^ 2 = 1 ∧
        (if upper then 0 < (if upper then y else -y) else (if upper then y else -y) < 0)
      cases upper
      · simpa only [Bool.false_eq_true, ↓reduceIte, neg_sq, y, hs, add_sub_cancel, true_and] using neg_lt_zero.mpr hy
      · simpa only [↓reduceIte, y, hs, add_sub_cancel, true_and] using hy
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    rw [← pack_vf a.val]
    exact congrArg pack (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)

private theorem arc_project (upper : Bool) : MixedDefinablyEquivalent M B (arc upper) openInterval := by
  let f := fun a : arc upper =>
    (⟨pack (fun _ => a.val .vf 0), arc_x_in_interval a.property⟩ : openInterval)
  refine ⟨Equiv.ofBijective f (arc_project_bijective upper), ?_⟩
  have h : DefinableRelation M B.carrier (fun (a : A 2) (b : A 1) => a .vf 0 = b .vf 0) :=
    SortedDefinableOver.coordinate_eq (M := M) (A := B.carrier) (Var := SumVariables (V 2) (V 1))
      .vf (.inl 0) (.inr 0)
  refine (h.inter_left (arc_definable upper)).congr fun a b => ?_
  constructor
  · rintro ⟨he, ha⟩
    refine ⟨ha, ?_⟩
    change pack (fun _ => a .vf 0) = b
    rw [← pack_vf b]
    congr 1
    funext i
    rwa [Fin.fin_one_eq_zero i]
  · rintro ⟨ha, hb⟩
    exact ⟨congrArg (fun z : A 1 => z .vf 0) hb, ha⟩

/-- The unit circle has class zero in the field-sort Grothendieck ring. -/
theorem unitCircle_class_zero : kTVFClass unitCircleTVF = 0 := by
  letI : TopologicalSpace F := Preorder.topology F
  let c (S : Set (A 2)) (hS : SortedDefinableOver M B.carrier S) := kTVFClass (pureObject S hS)
  let D : Set (A 2) := {a | 0 < a .vf 1}
  let E : Set (A 2) := {a | a .vf 1 < 0}
  let H : Set (A 2) := {a | a .vf 0 = 1}
  have hD : SortedDefinableOver M B.carrier D := above_point_definable 1 0
  have hE : SortedDefinableOver M B.carrier E := below_point_definable 1 0
  have hH : SortedDefinableOver M B.carrier H := eq_point_definable 0 1
  have h₁ := class_partition circle D circle_definable hD
  have h₂ := class_partition (circle ∩ Dᶜ) E (circle_definable.inter hD.compl) hE
  have h₃ := class_partition ((circle ∩ Dᶜ) ∩ Eᶜ) H
    ((circle_definable.inter hD.compl).inter hE.compl) hH
  have hUpper : c (circle ∩ D) (circle_definable.inter hD) = -1 :=
    (class_iso _ _ (arc_project true)).trans class_openInterval
  have hLower : c ((circle ∩ Dᶜ) ∩ E) ((circle_definable.inter hD.compl).inter hE) = -1 := by
    have he : (circle ∩ Dᶜ) ∩ E = arc false := by
      ext a
      change ((a ∈ circle ∧ ¬ 0 < a .vf 1) ∧ a .vf 1 < 0) ↔
        a ∈ circle ∧ a .vf 1 < 0
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.asymm⟩, h.2⟩⟩
    unfold c
    have h_eq (S : Set (A 2)) (hS : SortedDefinableOver M B.carrier S) (h : S = arc false) :
        kTVFClass (pureObject S hS) = kTVFClass (pureObject (arc false) (arc_definable false)) := by
      subst S
      rfl
    exact (h_eq _ _ he).trans ((class_iso _ _ (arc_project false)).trans class_openInterval)
  have endpoints (a : A 2) :
      a ∈ (circle ∩ Dᶜ) ∩ Eᶜ ↔ (a .vf 0 = 1 ∨ a .vf 0 = -1) ∧ a .vf 1 = 0 := by
    change ((a .vf 0 ^ 2 + a .vf 1 ^ 2 = 1 ∧ ¬ 0 < a .vf 1) ∧ ¬ a .vf 1 < 0) ↔ _
    constructor
    · rintro ⟨⟨h, hn₁⟩, hn₂⟩
      have hy := le_antisymm (le_of_not_gt hn₁) (le_of_not_gt hn₂)
      rw [hy, zero_pow (by decide), add_zero] at h
      have hmul : (a .vf 0 - 1) * (a .vf 0 + 1) = 0 := by linarith
      exact ⟨(mul_eq_zero.mp hmul).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left, hy⟩
    · rintro ⟨(hx | hx), hy⟩
      · simp [hx, hy]
      · simp [hx, hy]
  have pair_eq (a : A 2) (x : F) :
      (a .vf 0 = x ∧ a .vf 1 = 0) ↔ a = pack ![x, 0] := by
    constructor
    · rintro ⟨hx, hy⟩
      funext s i
      cases s with
      | vf => fin_cases i <;> assumption
      | rv => exact Fin.elim0 i
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
  have hRight : c (((circle ∩ Dᶜ) ∩ Eᶜ) ∩ H)
      (((circle_definable.inter hD.compl).inter hE.compl).inter hH) = 1 := by
    apply class_point _ _ (pack ![1, 0])
    ext a
    change (a ∈ (circle ∩ Dᶜ) ∩ Eᶜ ∧ a .vf 0 = 1) ↔ _
    rw [endpoints, Set.mem_singleton_iff, ← pair_eq]
    tauto
  have hLeft : c (((circle ∩ Dᶜ) ∩ Eᶜ) ∩ Hᶜ)
      (((circle_definable.inter hD.compl).inter hE.compl).inter hH.compl) = 1 := by
    apply class_point _ _ (pack ![-1, 0])
    ext a
    change (a ∈ (circle ∩ Dᶜ) ∩ Eᶜ ∧ a .vf 0 ≠ 1) ↔ _
    rw [endpoints, Set.mem_singleton_iff, ← pair_eq]
    have hNe : (-1 : F) ≠ 1 := by norm_num
    constructor
    · exact fun ⟨⟨hx, hy⟩, hn⟩ => ⟨hx.resolve_left hn, hy⟩
    · exact fun ⟨hx, hy⟩ => ⟨⟨Or.inr hx, hy⟩, hx ▸ hNe⟩
  change c circle circle_definable = 0
  change c circle circle_definable = c (circle ∩ D) _ + c (circle ∩ Dᶜ) _ at h₁
  change c (circle ∩ Dᶜ) _ = c ((circle ∩ Dᶜ) ∩ E) _ + c ((circle ∩ Dᶜ) ∩ Eᶜ) _ at h₂
  change c ((circle ∩ Dᶜ) ∩ Eᶜ) _ =
    c (((circle ∩ Dᶜ) ∩ Eᶜ) ∩ H) _ + c (((circle ∩ Dᶜ) ∩ Eᶜ) ∩ Hᶜ) _ at h₃
  rw [h₁, h₂, h₃, hUpper, hLower, hRight, hLeft]
  ring


/-- The nonnegative Euclidean length of a pair over the real Puiseux field. -/
def polarRadius (x y : F) : F := PuiseuxEuler.rcfSqrt F (x ^ 2 + y ^ 2)

private theorem polarRadius_nonneg (x y : F) : 0 ≤ polarRadius x y :=
  PuiseuxEuler.rcfSqrt_nonneg_of_nonneg F (by positivity)

private theorem polarRadius_sq (x y : F) : polarRadius x y ^ 2 = x ^ 2 + y ^ 2 := by
  rw [polarRadius, pow_two]
  exact PuiseuxEuler.rcfSqrt_mul_self F (by positivity)

private theorem same_of_sq {x y : F} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by
  have hf : (x - y) * (x + y) = 0 := by linarith
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · exact sub_eq_zero.mp h₁
  · linarith

private theorem polarRadius_pos {x y : F} (h : x ≠ 0 ∨ y ≠ 0) : 0 < polarRadius x y := by
  have hsum : 0 < x ^ 2 + y ^ 2 := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero h)
  have hsq := polarRadius_sq x y
  have hnonneg := polarRadius_nonneg x y
  by_contra! hn
  rw [le_antisymm hn hnonneg, zero_pow (by decide)] at hsq
  exact hsum.ne' hsq.symm

private def radialAxis {n : ℕ} (S : Set (A n)) (i j : Fin n) : Set (A n) :=
  S ∩ {a | 0 < a .vf i} ∩ {a | a .vf j = 0}

set_option maxHeartbeats 1000000 in
private theorem radialAxis_definable {n : ℕ} {S : Set (A n)} {i j : Fin n}
    (hS : SortedDefinableOver M B.carrier S) : SortedDefinableOver M B.carrier (radialAxis S i j) := by
  exact (hS.inter (above_point_definable (W := V n) i 0)).inter (eq_point_definable (W := V n) j 0)

private def radialProduct {n : ℕ} (S : Set (A n)) (i j : Fin n) :=
  mixedProduct (radialAxis S i j) circle

private def radialMul {n : ℕ} {S : Set (A n)} {i j : Fin n} (a : radialProduct S i j) : A n :=
  pack fun k => if k = i then a.val .vf (.inl i) * a.val .vf (.inr 0)
    else if k = j then a.val .vf (.inl i) * a.val .vf (.inr 1) else a.val .vf (.inl k)

private theorem radialMul_eq {n : ℕ} {S : Set (A n)} {i j : Fin n} (hij : i ≠ j)
    (a : radialProduct S i j) :
    radialMul a .vf i ^ 2 + radialMul a .vf j ^ 2 = a.val .vf (.inl i) ^ 2 := by
  have hc : a.val .vf (.inr 0) ^ 2 + a.val .vf (.inr 1) ^ 2 = 1 := a.property.2
  simp only [radialMul, pack, ↓reduceIte, Ne.symm hij, mul_pow]
  rw [← mul_add, hc, mul_one]

private def radialNormalize {n : ℕ} (i j : Fin n) (a : A n) : A n :=
  pack fun k => if k = i then polarRadius (a .vf i) (a .vf j)
    else if k = j then 0 else a .vf k

private def radialDirection {n : ℕ} (i j : Fin n) (a : A n) : A 2 :=
  pack ![a .vf i / polarRadius (a .vf i) (a .vf j),
    a .vf j / polarRadius (a .vf i) (a .vf j)]

private theorem radialDirection_mem {n : ℕ} (i j : Fin n) (a : A n)
    (hn : polarRadius (a .vf i) (a .vf j) ≠ 0) :
    radialDirection i j a ∈ circle := by
  change (a .vf i / _) ^ 2 + (a .vf j / _) ^ 2 = 1
  rw [div_pow, div_pow, ← add_div, ← polarRadius_sq, div_self (pow_ne_zero 2 hn)]

private theorem radialNormalize_norm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : A n) :
    radialNormalize i j a .vf i ^ 2 + radialNormalize i j a .vf j ^ 2 =
      a .vf i ^ 2 + a .vf j ^ 2 := by
  simp [radialNormalize, pack, Ne.symm hij, polarRadius_sq]

private theorem radialMul_graph {n : ℕ} {S : Set (A n)} {i j : Fin n}
    (hS : SortedDefinableOver M B.carrier S) :
    DefinableRelation M B.carrier (fun (a : SortedAssignment PuiSort (SumVariables (V n) (V 2)))
      (b : A n) => ∃ ha : a ∈ radialProduct S i j, radialMul ⟨a, ha⟩ = b) := by
  let W := SumVariables (SumVariables (V n) (V 2)) (V n)
  let t (k : Fin n) : Terms W :=
    if k = i then vfMulTerm (coord (.inl (.inl i))) (coord (.inl (.inr 0)))
    else if k = j then vfMulTerm (coord (.inl (.inl i))) (coord (.inl (.inr 1)))
    else coord (.inl (.inl k))
  have hcoord (k : Fin n) :
      SortedDefinableOver M B.carrier {a : SortedAssignment PuiSort W |
        (if k = i then a .vf (.inl (.inl i)) * a .vf (.inl (.inr 0))
          else if k = j then a .vf (.inl (.inl i)) * a .vf (.inl (.inr 1))
          else a .vf (.inl (.inl k))) = a .vf (.inr k)} := by
    refine ⟨.equal (t k) (coord (.inr k)), fun a => ?_⟩
    by_cases hi : k = i
    · simp only [t, hi, ↓reduceIte, SortedFormula.realize, realize_vfMulTerm]
      rfl
    · by_cases hj : k = j
      · subst k
        simp only [t, hi, ↓reduceIte, SortedFormula.realize, realize_vfMulTerm]
        rfl
      · simp only [t, hi, hj, ↓reduceIte, SortedFormula.realize]
        rfl
  have hdom : SortedDefinableOver M B.carrier (radialProduct S i j) :=
    ((radialAxis_definable hS).pullback_relabel (fun _ => Sum.inl)).inter
      (circle_definable.pullback_relabel (fun _ => Sum.inr))
  have h := (SortedDefinableOver.iInter hcoord).inter
    (hdom.pullback_relabel (fun _ => Sum.inl))
  unfold DefinableRelation
  convert h using 1
  symm
  ext a
  all_goals
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨he, ha⟩
        refine ⟨ha, ?_⟩
        funext s k
        cases s with
        | vf => exact he k
        | rv => exact Fin.elim0 k
      · rintro ⟨ha, he⟩
        exact ⟨fun k => congrFun (congrFun he .vf) k, ha⟩

private theorem radial_decomposition {n : ℕ} (S : Set (A n))
    (hS : SortedDefinableOver M B.carrier S) {i j : Fin n} (hij : i ≠ j)
    (hnonzero : ∀ a ∈ S, a .vf i ≠ 0 ∨ a .vf j ≠ 0)
    (hinvariant : ∀ a b : A n, (∀ k, k ≠ i → k ≠ j → a .vf k = b .vf k) →
      a .vf i ^ 2 + a .vf j ^ 2 = b .vf i ^ 2 + b .vf j ^ 2 → (a ∈ S ↔ b ∈ S)) :
    MixedDefinablyEquivalent M B (radialProduct S i j) S := by
  have hmem (a : radialProduct S i j) : radialMul a ∈ S := by
    let b : A n := fun s => a.val s ∘ Sum.inl
    have hb : b ∈ radialAxis S i j := a.property.1
    have hz : b .vf j = 0 := hb.2
    apply (hinvariant b (radialMul a) (fun k hki hkj => by simp [radialMul, pack, b, hki, hkj]) ?_).mp hb.1.1
    rw [radialMul_eq hij, hz, zero_pow (by decide), add_zero]
    rfl
  let f : radialProduct S i j → S := fun a => ⟨radialMul a, hmem a⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b he
      have he' : radialMul a = radialMul b := congrArg Subtype.val he
      have hs : a.val .vf (.inl i) ^ 2 = b.val .vf (.inl i) ^ 2 := by
        rw [← radialMul_eq hij a, ← radialMul_eq hij b, he']
      have ha : 0 < a.val .vf (.inl i) := a.property.1.1.2
      have hb : 0 < b.val .vf (.inl i) := b.property.1.1.2
      have hrad := same_of_sq ha.le hb.le hs
      apply Subtype.ext
      funext s k
      cases s with
      | vf =>
        rcases k with k | k
        · by_cases hki : k = i
          · simpa only [hki] using hrad
          · by_cases hkj : k = j
            · subst k
              exact (show a.val .vf (.inl j) = 0 from a.property.1.2).trans
                (show b.val .vf (.inl j) = 0 from b.property.1.2).symm
            · simpa [radialMul, pack, hki, hkj] using congrFun (congrFun he' .vf) k
        · have hi := congrFun (congrFun he' .vf) i
          have hj := congrFun (congrFun he' .vf) j
          simp only [radialMul, pack, ↓reduceIte, Ne.symm hij, ← hrad] at hi hj
          fin_cases k
          · exact mul_left_cancel₀ ha.ne' hi
          · exact mul_left_cancel₀ ha.ne' hj
      | rv => exact Sum.elim Fin.elim0 Fin.elim0 k
    · intro b
      let a := radialNormalize i j b.val
      let d := radialDirection i j b.val
      have hp := polarRadius_pos (hnonzero b.val b.property)
      have ha : a ∈ S := (hinvariant a b.val (fun k hki hkj => by
        simp [a, radialNormalize, pack, hki, hkj]) (radialNormalize_norm hij b.val)).mpr b.property
      have har : a ∈ radialAxis S i j := by
        exact ⟨⟨ha, by simpa [a, radialNormalize, pack] using hp⟩,
          by simp [a, radialNormalize, pack, Ne.symm hij]⟩
      have hd : d ∈ circle := radialDirection_mem i j b.val hp.ne'
      let c : radialProduct S i j := ⟨fun s => Sum.elim (a s) (d s), har, hd⟩
      refine ⟨c, Subtype.ext ?_⟩
      change radialMul c = b.val
      funext s k
      cases s with
      | vf =>
        by_cases hki : k = i
        · subst k
          simp [c, radialMul, a, d, radialNormalize, radialDirection, pack, div_eq_mul_inv,
            mul_left_comm, hp.ne']
        · by_cases hkj : k = j
          · subst k
            simp [c, radialMul, a, d, radialNormalize, radialDirection, pack, div_eq_mul_inv,
              mul_left_comm, hp.ne', hki]
          · simp [c, radialMul, a, radialNormalize, pack, hki, hkj]
      | rv => exact Fin.elim0 k
  exact ⟨Equiv.ofBijective f hbij, radialMul_graph hS⟩

set_option maxHeartbeats 1000000 in
private theorem radial_class_zero {n : ℕ} (S : Set (A n))
    (hS : SortedDefinableOver M B.carrier S) {i j : Fin n} (hij : i ≠ j)
    (hnonzero : ∀ a ∈ S, a .vf i ≠ 0 ∨ a .vf j ≠ 0)
    (hinvariant : ∀ a b : A n, (∀ k, k ≠ i → k ≠ j → a .vf k = b .vf k) →
      a .vf i ^ 2 + a .vf j ^ 2 = b .vf i ^ 2 + b .vf j ^ 2 → (a ∈ S ↔ b ∈ S)) :
    kTVFClass (pureObject S hS) = 0 := by
  letI : TopologicalSpace F := Preorder.topology F
  let U := pureObject S hS
  let V := pureObject (radialAxis S i j) (radialAxis_definable hS)
  let r := fieldClass M B V
  let c := fieldClass M B unitCircleTVF
  let f := SemiringGroupification.of KPlusTVFStar
  have hprod : fieldClass M B U = r * c :=
    field_scissors_sound M B (VFRelation.product V unitCircleTVF U
      (radial_decomposition S hS hij hnonzero hinvariant))
  change f (fieldClass M B U) = 0
  calc
    _ = f (r * c) := congrArg f hprod
    _ = f r * f c := f.map_mul r c
    _ = f r * 0 := congrArg (fun z => f r * z) unitCircle_class_zero
    _ = 0 := mul_zero _

private theorem valuation_polarRadius (a b : F) :
    realPuiseuxValuationRing.valuation (polarRadius a b) =
      max (realPuiseuxValuationRing.valuation a) (realPuiseuxValuationRing.valuation b) := by
  let w := realPuiseuxValuationRing.valuation
  have hr := polarRadius_sq a b
  have hnonneg := polarRadius_nonneg a b
  have ha : |a| ≤ polarRadius a b := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg a) hnonneg two_ne_zero).mp
    rw [sq_abs, hr]
    exact le_add_of_nonneg_right (sq_nonneg b)
  have hb : |b| ≤ polarRadius a b := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg b) hnonneg two_ne_zero).mp
    rw [sq_abs, hr]
    exact le_add_of_nonneg_left (sq_nonneg a)
  change w _ = max (w _) (w _)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · apply (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp
    rw [← map_pow, hr]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_pow]
      exact pow_le_pow_left' (le_max_left _ _) _
    · rw [map_pow]
      exact pow_le_pow_left' (le_max_right _ _) _
  · rw [← valuation_abs realPuiseuxValuationRing a]
    exact valuation_le_of_nonneg_le realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      (abs_nonneg a) ha
  · rw [← valuation_abs realPuiseuxValuationRing b]
    exact valuation_le_of_nonneg_le realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      (abs_nonneg b) hb

private theorem orderTop_polarRadius (a b : F) :
    (polarRadius a b : HahnSeries ℚ ℝ).orderTop =
      min (a : HahnSeries ℚ ℝ).orderTop (b : HahnSeries ℚ ℝ).orderTop := by
  have hv := valuation_polarRadius a b
  rcases le_total (a : HahnSeries ℚ ℝ).orderTop (b : HahnSeries ℚ ℝ).orderTop with hab | hab
  · rw [min_eq_left hab]
    rw [max_eq_left ((realPuiseux_orderTop_le_iff_valuation_le a b).mp hab)] at hv
    exact le_antisymm ((realPuiseux_orderTop_le_iff_valuation_le _ _).mpr hv.ge)
      ((realPuiseux_orderTop_le_iff_valuation_le _ _).mpr hv.le)
  · rw [min_eq_right hab]
    rw [max_eq_right ((realPuiseux_orderTop_le_iff_valuation_le b a).mp hab)] at hv
    exact le_antisymm ((realPuiseux_orderTop_le_iff_valuation_le _ _).mpr hv.ge)
      ((realPuiseux_orderTop_le_iff_valuation_le _ _).mpr hv.le)

private theorem ambient_value_of_norm_eq (P : PuiseuxAmbient) {a b c d : F}
    (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    Values.vfValueHom (ambientComplexPuiseuxHom P (pairToComplexPuiseux (a, b))) =
      Values.vfValueHom (ambientComplexPuiseuxHom P (pairToComplexPuiseux (c, d))) := by
  have ho : ((pairToComplexPuiseux (a, b) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      ((pairToComplexPuiseux (c, d) : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop := by
    have he : polarRadius a b = polarRadius c d := by
      unfold polarRadius
      rw [h]
    rw [complexPuiseux_orderTop_pair, complexPuiseux_orderTop_pair,
      ← orderTop_polarRadius, ← orderTop_polarRadius, he]
  exact le_antisymm ((ambientComplexPuiseuxHom_vfValueHom_le_iff P _ _).mpr ho.le)
    ((ambientComplexPuiseuxHom_vfValueHom_le_iff P _ _).mpr ho.ge)

private abbrev closedP := closedPuiseuxPaperGround
private abbrev ambient := DiamondIntegral.Section8.Closed.ambient
private abbrev GammaPiece (l : ℕ) := GammaGroundGammaPiece closedP.hc closedP.B_Γ l

private def preimageRV {l : ℕ} (I : GammaPiece l) :=
  Monomial.rvUnitObject closedP (gammaGroundRVUnitGammaPreimage I)

private theorem mem_lift_preimageRV {l : ℕ} (I : GammaPiece l)
    (c : Fin l → DiamondIntegral.Section2.VF ambient.N) (t : Fin l → CanonicalRV.RVSort ambient.N) :
    (c, t) ∈ (gammaGroundObjectLift (preimageRV I)).carrier ↔
      t = DiamondIntegral.Section2.tupleRV ambient.N c ∧
      ∃ u : Fin l → (CanonicalRV.RVSort ambient.N)ˣ,
        rvUnitTupleValues u ∈ I.carrier ∧ (fun i => (u i : CanonicalRV.RVSort ambient.N)) = t := by
  rw [mem_gammaGroundObjectLift]
  have hiff := Monomial.mem_rvUnitObject_domain_iff closedP (gammaGroundRVUnitGammaPreimage I) t
  constructor
  · rintro ⟨u, hu, hv⟩
    have ht : t ∈ (preimageRV I).domain.carrier := by
      change u.val = t at hu
      rw [← hu]
      exact u.property
    exact ⟨hu.symm.trans hv, hiff.mp ht⟩
  · rintro ⟨ht, hu⟩
    exact ⟨⟨t, hiff.mpr hu⟩, rfl, ht⟩

private theorem ambientRV_of_field (c : ComplexPuiseux) :
    ambientRVOfNormal ambient (rvOfField c) = CanonicalRV.encodedRv (ambientComplexPuiseuxHom ambient c) :=
  RealGround.ambientComplexPuiseuxRVEquiv_rvOfField ambient c

private theorem lifted_gamma_change_coords {l : ℕ} (I : GammaPiece l)
    {c d : Fin l → ComplexPuiseux} {t : Fin l → PuiseuxOriginal.RV}
    (h : ambientMixedOfPuiseux ambient c t ∈ (gammaGroundObjectLift (preimageRV I)).carrier)
    (hval : ∀ i, Values.vfValueHom (ambientComplexPuiseuxHom ambient (c i)) =
      Values.vfValueHom (ambientComplexPuiseuxHom ambient (d i))) :
    ambientMixedOfPuiseux ambient d (rvOfField ∘ d) ∈
      (gammaGroundObjectLift (preimageRV I)).carrier := by
  obtain ⟨ht, u, hu, hu'⟩ := (mem_lift_preimageRV I _ _).mp h
  have hv (i : Fin l) :
      Values.vrv (CanonicalRV.encodedRv (ambientComplexPuiseuxHom ambient (d i))) =
        Values.vrv (u i : CanonicalRV.RVSort ambient.N) := by
    rw [congrFun hu' i, congrFun ht i]
    exact (hval i).symm
  have hn (i : Fin l) : CanonicalRV.encodedRv (ambientComplexPuiseuxHom ambient (d i)) ≠ 0 := by
    intro hz
    have hu0 : Values.vrv (u i : CanonicalRV.RVSort ambient.N) = 0 := by
      rw [← hv i, hz, RVOperations.vrv_zero]
    exact (rvUnitTupleValues u i).property (hu0.trans Values.infinity_eq_zero.symm)
  let v (i : Fin l) := Units.mk0 (CanonicalRV.encodedRv (ambientComplexPuiseuxHom ambient (d i))) (hn i)
  have he : rvUnitTupleValues v = rvUnitTupleValues u := by
    funext i
    apply Subtype.ext
    exact hv i
  have htuple : (ambientRVOfNormal ambient ∘ (rvOfField ∘ d)) =
      DiamondIntegral.Section2.tupleRV ambient.N (ambientComplexPuiseuxHom ambient ∘ d) := by
    funext i
    exact ambientRV_of_field (d i)
  exact (mem_lift_preimageRV I _ _).mpr ⟨htuple, v, he.symm ▸ hu, htuple.symm⟩

private abbrev MixedA (n r : ℕ) := SortedAssignment PuiSort (MixedVariables n (Fin r))

private def fieldProjection {n r : ℕ} (S : Set (MixedA n r)) : Set (A n) :=
  {a | ∃ b ∈ S, b .vf = a .vf}

private theorem fieldProjection_relation {n r : ℕ} :
    DefinableRelation M B.carrier (fun (x : MixedA n r) (y : A n) => x .vf = y .vf) := by
  let W := SumVariables (MixedVariables n (Fin r)) (V n)
  have h (i : Fin n) := SortedDefinableOver.coordinate_eq (M := M) (A := B.carrier) (Var := W)
    .vf (Sum.inl i) (Sum.inr i)
  unfold DefinableRelation
  convert SortedDefinableOver.iInter h using 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  exact funext_iff

private theorem fieldProjection_definable {n r : ℕ} {S : Set (MixedA n r)}
    (hS : SortedDefinableOver M B.carrier S) : SortedDefinableOver M B.carrier (fieldProjection S) :=
  fieldProjection_relation.image hS

private theorem fieldProjection_iso {n r : ℕ} {S : Set (MixedA n r)}
    (hS : SortedDefinableOver M B.carrier S) (hinj : Set.InjOn (fun a : MixedA n r => a .vf) S) :
    MixedDefinablyEquivalent M B S (fieldProjection S) := by
  let f (b : S) : fieldProjection S := ⟨pack (b.val .vf), b.val, b.property, rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (hinj a.property b.property (congrArg (fun a : fieldProjection S => a.val .vf) h))
    · rintro ⟨a, b, hb, he⟩
      exact ⟨⟨b, hb⟩, Subtype.ext ((congrArg pack he).trans (pack_vf a))⟩
  refine ⟨Equiv.ofBijective f hbij, (fieldProjection_relation.inter_left hS).congr ?_⟩
  intro a b
  constructor
  · rintro ⟨hab, ha⟩
    exact ⟨ha, (congrArg pack hab).trans (pack_vf b)⟩
  · rintro ⟨ha, hab⟩
    exact ⟨congrArg (fun a : A n => a .vf) hab, ha⟩

private def realLift {l : ℕ} (I : GammaPiece l) : Set (MixedA (2 * l) (2 * l)) :=
  interpMixedSet ambient (gammaGroundObjectLift (preimageRV I)).carrier

private theorem realLift_field_inj {l : ℕ} (I : GammaPiece l) :
    Set.InjOn (fun a : MixedA (2 * l) (2 * l) => a .vf) (realLift I) := by
  rintro a ⟨c, t, hc, ht, hmem⟩ b ⟨d, u, hd, hu, hmem'⟩ he
  have hcd := (vfTupleEquiv l).injective (hc.symm.trans (he.trans hd))
  subst d
  have he' := ((mem_lift_preimageRV I _ _).mp hmem).1.trans ((mem_lift_preimageRV I _ _).mp hmem').1.symm
  have htu : t = u := funext fun i => ambientRVOfNormal_injective ambient (congrFun he' i)
  subst u
  funext s
  cases s with
  | vf => exact he
  | rv => exact ht.trans hu.symm

private def realIndex {l : ℕ} (i : Fin l) : Fin (2 * l) := ⟨2 * i.val, by omega⟩
private def imagIndex {l : ℕ} (i : Fin l) : Fin (2 * l) := ⟨2 * i.val + 1, by omega⟩

private theorem realLift_nonzero {l : ℕ} (I : GammaPiece l) (j : Fin l)
    (a : A (2 * l)) (ha : a ∈ fieldProjection (realLift I)) :
    a .vf (realIndex j) ≠ 0 ∨ a .vf (imagIndex j) ≠ 0 := by
  obtain ⟨b, ⟨c, t, hb, _, hm⟩, he⟩ := ha
  have hco : c j ≠ 0 := by
    intro hz
    apply gammaGroundObjectLift_vf_coordinates_nonzero (preimageRV I) _ hm j
    change ambientComplexPuiseuxHom ambient (c j) = 0
    rw [hz, map_zero]
  by_contra! hn
  apply hco
  have hp : vfTupleEquiv l c = a .vf := hb.symm.trans he
  rw [← (vfTupleEquiv l).symm_apply_apply c, hp]
  change pairToComplexPuiseux (a .vf (realIndex j), a .vf (imagIndex j)) = 0
  rw [hn.1, hn.2]
  exact map_zero complexPuiseuxRingEquivGaussian.symm

private theorem realLift_radial_invariant {l : ℕ} (I : GammaPiece l) (j : Fin l)
    (a b : A (2 * l))
    (hrest : ∀ k, k ≠ realIndex j → k ≠ imagIndex j → a .vf k = b .vf k)
    (hnorm : a .vf (realIndex j) ^ 2 + a .vf (imagIndex j) ^ 2 =
      b .vf (realIndex j) ^ 2 + b .vf (imagIndex j) ^ 2)
    (ha : a ∈ fieldProjection (realLift I)) : b ∈ fieldProjection (realLift I) := by
  obtain ⟨z, ⟨c, t, hc, _, hm⟩, he⟩ := ha
  let d := (vfTupleEquiv l).symm (b .vf)
  let dRV := rvOfField ∘ d
  have hc' : c = (vfTupleEquiv l).symm (a .vf) := by
    apply (vfTupleEquiv l).injective
    rw [Equiv.apply_symm_apply]
    exact hc.symm.trans he
  have hd : vfTupleEquiv l d = b .vf := (vfTupleEquiv l).apply_symm_apply _
  refine ⟨mixedAssignment (b .vf) (rvTupleEmbed l dRV), ⟨d, dRV, hd.symm, rfl, ?_⟩, rfl⟩
  apply lifted_gamma_change_coords I hm
  intro i
  rw [hc']
  change Values.vfValueHom (ambientComplexPuiseuxHom ambient
      (pairToComplexPuiseux (a .vf (realIndex i), a .vf (imagIndex i)))) =
    Values.vfValueHom (ambientComplexPuiseuxHom ambient
      (pairToComplexPuiseux (b .vf (realIndex i), b .vf (imagIndex i))))
  by_cases hi : i = j
  · subst i
    exact ambient_value_of_norm_eq ambient hnorm
  · have hrr : realIndex i ≠ realIndex j := by
      intro h
      apply hi
      apply Fin.ext
      have hh := congrArg Fin.val h
      dsimp [realIndex] at hh
      omega
    have hri : realIndex i ≠ imagIndex j := by
      intro h
      have hh := congrArg Fin.val h
      dsimp [realIndex, imagIndex] at hh
      omega
    have hir : imagIndex i ≠ realIndex j := by
      intro h
      have hh := congrArg Fin.val h
      dsimp [realIndex, imagIndex] at hh
      omega
    have hii : imagIndex i ≠ imagIndex j := by
      intro h
      apply hi
      apply Fin.ext
      have hh := congrArg Fin.val h
      dsimp [imagIndex] at hh
      omega
    rw [hrest _ hrr hri, hrest _ hir hii]


/-- The real interpretation of the lift of a positive-degree value-group piece has class zero. -/
theorem closedD_VF_gammaPreimage_eq_zero {l : ℕ} (I : GammaPiece l) (hl : 0 < l) :
    closedD_VF (Algebra.GrothendieckAddGroup.of
      (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite (preimageRV I)))) = 0 := by
  letI : TopologicalSpace F := Preorder.topology F
  let U := gammaGroundObjectLiftFinite (preimageRV I)
  let R := complexFiniteVFObjToVFObject ambient U
  have hdef : SortedDefinableOver M B.carrier (realLift I) := R.2.definable
  let j : Fin l := ⟨0, hl⟩
  have hj : realIndex j ≠ imagIndex j := by
    intro h
    have hh := congrArg Fin.val h
    dsimp [realIndex, imagIndex] at hh
    omega
  change D_VF ambient (Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass U)) = 0
  rw [D_VF_class]
  change kTVFClass R = 0
  rw [class_iso R (pureObject (fieldProjection (realLift I)) (fieldProjection_definable hdef))
    (fieldProjection_iso hdef (realLift_field_inj I))]
  exact radial_class_zero _ (fieldProjection_definable hdef) hj (realLift_nonzero I j) fun a b h₁ h₂ =>
    ⟨realLift_radial_invariant I j a b h₁ h₂,
      realLift_radial_invariant I j b a (fun k hk₁ hk₂ => (h₁ k hk₁ hk₂).symm) h₂.symm⟩

/-- The tagged lift of a single positive-degree value-group piece has real class zero. -/
theorem closedD_VF_gammaSingleLift_eq_zero {l : ℕ} (I : GammaPiece l) (hl : 0 < l) :
    closedD_VF (Algebra.GrothendieckAddGroup.of
      (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite (GammaGroundGammaObject.single I).rvLift))) = 0 := by
  rw [← liftMap_class closedP, ← Monomial.gammaPreimage_rvClass_eq_single_rvLift closedP I, liftMap_class closedP]
  exact closedD_VF_gammaPreimage_eq_zero I hl

end ComplexPolar
end MotivicMilnor.Section4
