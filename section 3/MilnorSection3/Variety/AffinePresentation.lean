import MilnorSection3.Variety.Scissors
import FubiniTheorems.Decomposition.InvariantAffineStratification

/-!
# Section 3 · Finite affine presentations and affine generation of `K Var_k`

Formalization of finite locally closed affine decompositions of algebraic varieties over a
field `k`, generation of `K_+ Var_k` and `K Var_k` by classes of affine varieties, independence
of the affine presentation, and the equivalence `Variety.AffineK k ≃+* Variety.K k` between
the Grothendieck ring presented by affine varieties with affine closed-open scissors and the full
Grothendieck ring `K Var_k`.

Classes are computed through affine charts. This file constructs:

* `Variety.AffineObject k`: the subtype of affine algebraic varieties over `k`;
* `Variety.AffinePresentation X`: a finite immersed presentation of `X` whose pieces are affine;
* `Variety.finite_affine_presentation X`: every variety `X` over `k` admits an
  `AffinePresentation X` (reusing `orderedOpenPiece`, `orderedOpenPiece_closed`, and
  `orderedOpenPiece_unique` on a finite affine open cover);
* `Variety.AffinePresentation.value_eq_cls`, `Variety.AffinePresentation.value_independent`, and
  `Variety.AffinePresentation.commonRefinement`: any two affine presentations of `X` have a common
  affine refinement and yield the same class `Variety.cls X`;
* `Variety.clsPlus_eq_sum_affine`, `Variety.cls_eq_sum_affine`,
  `Variety.addSubgroup_closure_affine_eq_top`, `Variety.subring_closure_affine_eq_top`,
  `Variety.homPlus_ext_affine`, and `Variety.hom_ext_affine`: affine varieties generate
  `K_+ Var_k` and `K Var_k` (in fact `K Var_k` is generated as an additive group by affine
  classes);
* `Variety.affinePresentation k`, `Variety.AffineK k`, `Variety.affineCls`,
  `Variety.AffinePresentation.affineValue_independent`, and `Variety.affineRingEquiv k`: the
  Grothendieck ring presented solely by affine varieties and affine closed-open scissors is
  canonically isomorphic to `K Var_k`, and the sum of affine classes over an `AffinePresentation`
  is independent of the presentation already in `AffineK k` (proved via Noetherian finite affine
  open covers and `finite_locallyClosed_scissor_partition`).

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.Variety.AffinePresentation`.
* The affine presentation structures, generation theorems, and affine-ring equivalence live in
  `MotivicMilnor.Section3.Variety`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open DiamondIntegral.Section5 SpecialTransformations.Section4

namespace MotivicMilnor.Section3

namespace Variety

/-- An affine algebraic variety over a field `k`. -/
abbrev AffineObject (k : Type) [Field k] := {X : Object k // IsAffine X.scheme}

/-- A finite disjoint partition of a variety `X` over `k` into locally closed affine subvarieties. -/
structure AffinePresentation {k : Type} [Field k] (X : Object k) where
  /-- The underlying immersed presentation of `X`. -/
  presentation : ImmersedPresentation X Set.univ
  /-- Every piece of the presentation is affine. -/
  affine : ∀ i, IsAffine (presentation.piece i).scheme

/-! ### The Grothendieck ring presented by affine varieties -/

section AffineRingDefs

variable {k : Type} [Field k]

/-- The empty variety as an `AffineObject k`. -/
def affineEmptyObject (k : Type) [Field k] : AffineObject k :=
  ⟨emptyObject k, emptyObject_isAffine k⟩

/-- The unit variety `Spec k` as an `AffineObject k`. -/
def affinePointObject (k : Type) [Field k] : AffineObject k :=
  ⟨pointObject k, pointObject_isAffine k⟩

/-- The reduced product of two affine varieties over `k`, as an `AffineObject k`. -/
def affineProduct (X Y : AffineObject k) : AffineObject k :=
  ⟨product X.val Y.val, @product_isAffine k _ X.val Y.val X.property Y.property⟩

/-- The positive scissor presentation of affine algebraic varieties over `k`, using affine
isomorphisms, the empty variety, `Spec k`, reduced products, and affine closed-open scissors
`[X] = [Y] + [Z]` (with `X, Y, Z` affine). -/
def affinePresentation (k : Type) [Field k] :
    PositiveGrothendieck.Presentation (AffineObject k) where
  iso X Y := Nonempty (Iso X.val Y.val)
  empty := affineEmptyObject k
  unit := affinePointObject k
  product := affineProduct
  scissor Y Z X E := ClosedOpen X.val Y.val Z.val ∧ E = affineEmptyObject k

/-- The positive Grothendieck semiring presented by affine varieties over `k`. -/
abbrev AffineKPlus (k : Type) [Field k] :=
  PositiveGrothendieck.KPlus (affinePresentation k)

/-- The Grothendieck ring presented by affine varieties over `k` with affine closed-open
scissors. -/
abbrev AffineK (k : Type) [Field k] :=
  PositiveGrothendieck.KRing (affinePresentation k)

/-- The class of an affine variety in `AffineK k`. -/
def affineCls (X : AffineObject k) : AffineK k :=
  PositiveGrothendieck.ringOf (affinePresentation k) X

/-- A scissor-multiplicative invariant of affine algebraic varieties over `k`. -/
structure AffineInvariant (k : Type) [Field k] (R : Type*) [CommSemiring R] where
  /-- The value assigned to each affine variety over `k`. -/
  toFun : AffineObject k → R
  /-- Invariance under isomorphisms of varieties over `k`. -/
  iso : ∀ {X Y : AffineObject k}, Iso X.val Y.val → toFun X = toFun Y
  /-- The empty variety maps to `0`. -/
  empty : toFun (affineEmptyObject k) = 0
  /-- The unit variety `Spec k` maps to `1`. -/
  unit : toFun (affinePointObject k) = 1
  /-- Reduced products map to products in `R`. -/
  product : ∀ X Y : AffineObject k, toFun (affineProduct X Y) = toFun X * toFun Y
  /-- Affine closed-open scissors map to addition in `R`. -/
  scissor : ∀ {X Y Z : AffineObject k},
    ClosedOpen X.val Y.val Z.val → toFun X = toFun Y + toFun Z

/-- Convert an `AffineInvariant` into a `PositiveGrothendieck.Invariant` for
`affinePresentation k`. -/
def AffineInvariant.toPositive {R : Type*} [CommSemiring R] (I : AffineInvariant k R) :
    PositiveGrothendieck.Invariant (affinePresentation k) (R := R) where
  toFun := I.toFun
  iso h := h.elim I.iso
  empty := I.empty
  unit := I.unit
  product := I.product
  scissor h := by
    rcases h with ⟨hco, rfl⟩
    rw [I.empty, add_zero]
    exact (I.scissor hco).symm

/-- Lift an `AffineInvariant` valued in a commutative ring `R` to a ring homomorphism
`AffineK k →+* R`. -/
def affineLift {R : Type*} [CommRing R] (I : AffineInvariant k R) : AffineK k →+* R :=
  PositiveGrothendieck.ringUniversalEquiv (affinePresentation k) I.toPositive

@[simp]
theorem affineLift_affineCls {R : Type*} [CommRing R] (I : AffineInvariant k R)
    (X : AffineObject k) : affineLift I (affineCls X) = I.toFun X :=
  PositiveGrothendieck.ringUniversalEquiv_of (affinePresentation k) I.toPositive X

/-- Two ring homomorphisms out of `AffineK k` agree as soon as they agree on all affine variety
classes `affineCls X`. -/
theorem affineHom_ext {R : Type*} [CommRing R] {F G : AffineK k →+* R}
    (h : ∀ X : AffineObject k, F (affineCls X) = G (affineCls X)) : F = G := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro x
  have hplus :
      F.comp (PositiveGrothendieck.completionHom (affinePresentation k)) =
        G.comp (PositiveGrothendieck.completionHom (affinePresentation k)) :=
    PositiveGrothendieck.hom_ext (affinePresentation k) h
  exact DFunLike.congr_fun hplus x

theorem affineCls_iso {X Y : AffineObject k} (e : Iso X.val Y.val) :
    affineCls X = affineCls Y :=
  congrArg (PositiveGrothendieck.completionHom (affinePresentation k))
    (PositiveGrothendieck.of_iso (affinePresentation k) ⟨e⟩)

@[simp]
theorem affineCls_emptyObject (k : Type) [Field k] :
    affineCls (affineEmptyObject k) = 0 :=
  (congrArg (PositiveGrothendieck.completionHom (affinePresentation k))
    (PositiveGrothendieck.of_empty (affinePresentation k))).trans (map_zero _)

theorem affineCls_empty (X : AffineObject k) (h : IsEmpty X.val.scheme) :
    affineCls X = 0 :=
  (affineCls_iso (isoEmptyOfIsEmpty X.val h)).trans (affineCls_emptyObject k)

@[simp]
theorem affineCls_pointObject (k : Type) [Field k] :
    affineCls (affinePointObject k) = 1 :=
  (congrArg (PositiveGrothendieck.completionHom (affinePresentation k))
    (PositiveGrothendieck.of_unit (affinePresentation k))).trans (map_one _)

theorem affineCls_product (X Y : AffineObject k) :
    affineCls (affineProduct X Y) = affineCls X * affineCls Y :=
  (congrArg (PositiveGrothendieck.completionHom (affinePresentation k))
    (PositiveGrothendieck.of_product (affinePresentation k) X Y)).trans (map_mul _ _ _)

theorem affineCls_scissor {X Y Z : AffineObject k} (h : ClosedOpen X.val Y.val Z.val) :
    affineCls X = affineCls Y + affineCls Z := by
  have hs := PositiveGrothendieck.of_scissor (affinePresentation k)
    (show (affinePresentation k).scissor Y Z X (affineEmptyObject k) from ⟨h, rfl⟩)
  have hcomp := congrArg (PositiveGrothendieck.completionHom (affinePresentation k)) hs
  simp only [map_add] at hcomp
  change affineCls Y + affineCls Z = affineCls X + affineCls (affineEmptyObject k) at hcomp
  rw [affineCls_emptyObject, add_zero] at hcomp
  exact hcomp.symm

/-- The canonical ring homomorphism `AffineK k →+* K k` sending `affineCls X ↦ cls X.val`. -/
def ofAffineK (k : Type) [Field k] : AffineK k →+* K k :=
  affineLift
    { toFun := fun X => cls X.val
      iso := fun e => cls_iso e
      empty := cls_emptyObject k
      unit := cls_pointObject k
      product := fun X Y => cls_product X.val Y.val
      scissor := fun h => cls_scissor h }

@[simp]
theorem ofAffineK_affineCls (X : AffineObject k) : ofAffineK k (affineCls X) = cls X.val :=
  affineLift_affineCls _ X

end AffineRingDefs

/-! ### Auxiliary lemmas for affine covers, stratifications, and affine scissors -/

namespace AffinePresentation

variable {k : Type} [Field k]

attribute [local instance] Object.compact Object.reduced
attribute [local instance] reducedClosedScheme_isReduced reducedClosedInclusion_isClosedImmersion

/-- Every algebraic variety over `k` admits a finite open cover by affine opens. -/
theorem finite_affine_open_cover (X : Object k) :
    ∃ (n : ℕ) (U : Fin n → X.scheme.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (∀ x : X.scheme, ∃ i, x ∈ U i) := by
  have hpt : ∀ x : X.scheme, ∃ U : X.scheme.Opens, IsAffineOpen U ∧ x ∈ U := fun x => by
    obtain ⟨U, hU, hxU, _⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X.scheme) (x := x) (U := ⊤) (by trivial)
    exact ⟨U, hU, hxU⟩
  choose V hV hmem using hpt
  have hcov : (Set.univ : Set X.scheme) ⊆ ⋃ x : X.scheme, (V x : Set X.scheme) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X.scheme => (V x : Set X.scheme)) (fun x => (V x).isOpen) hcov
  let n := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  refine ⟨n, fun i => V (e i).val, fun i => hV (e i).val, fun z => ?_⟩
  have hz := hs (Set.mem_univ z)
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hxs, hzx⟩ := Set.mem_iUnion.mp hx
  refine ⟨e.symm ⟨x, hxs⟩, ?_⟩
  change z ∈ V (e (e.symm ⟨x, hxs⟩)).val
  rw [e.apply_symm_apply]
  exact hzx

/-- Every open subset of an algebraic variety over `k` is a finite union of affine opens (by
Noetherianity of the underlying Zariski space). -/
theorem finite_affine_open_cover_of_isOpen (X : Object k) (W : Set X.scheme) (hW : IsOpen W) :
    ∃ (n : ℕ) (U : Fin n → X.scheme.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ W = ⋃ i, (U i : Set X.scheme) := by
  let _ : NoetherianSpace X.scheme := X.noetherian
  have hpt : ∀ x : W, ∃ U : X.scheme.Opens,
      IsAffineOpen U ∧ x.val ∈ U ∧ (U : Set X.scheme) ⊆ W := fun x => by
    obtain ⟨U, hU, hxU, hUW⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X.scheme) (x := x.val) (U := ⟨W, hW⟩) x.property
    exact ⟨U, hU, hxU, hUW⟩
  choose V hV hmem hsub using hpt
  have hcov : W ⊆ ⋃ x : W, (V x : Set X.scheme) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact W).elim_finite_subcover
    (fun x : W => (V x : Set X.scheme)) (fun x => (V x).isOpen) hcov
  let n := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  refine ⟨n, fun i => V (e i).val, fun i => hV (e i).val, ?_⟩
  ext z
  constructor
  · intro hz
    have hzs := hs hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hzs
    obtain ⟨hxs, hzx⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxs⟩, ?_⟩
    change z ∈ (V (e (e.symm ⟨x, hxs⟩)).val : Set X.scheme)
    rw [e.apply_symm_apply]
    exact hzx
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact hsub (e i).val hi

/-- A closed subset of an affine open `U ⊆ X` gives an affine immersed subvariety of `X`. -/
theorem affine_closed_piece (X : Object k) (U : X.scheme.Opens) (hU : IsAffineOpen U)
    (S : Set X.scheme) (hSU : S ⊆ U) (hS : IsClosed {x : U | x.val ∈ S}) :
    ∃ (Y : Object k) (i : Morphism Y X),
      IsImmersion i.hom ∧ IsAffine Y.scheme ∧ Set.range i.hom = S := by
  have : IsAffine U.toScheme := hU
  let C : Closeds U.toScheme := ⟨{x : U | x.val ∈ S}, hS⟩
  let j : reducedClosedScheme C ⟶ X.scheme := reducedClosedInclusion C ≫ U.ι
  have hj : IsImmersion j := by dsimp only [j]; infer_instance
  have hAff : IsAffine (reducedClosedScheme C) :=
    isAffine_of_isAffineHom (reducedClosedInclusion C)
  have hR : Set.range j = S := by
    change Set.range (U.ι ∘ reducedClosedInclusion C) = S
    rw [Set.range_comp, reducedClosedInclusion_range]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, hSU hx⟩, hx, rfl⟩
  exact ⟨immersedObject X j, immersedInclusion X j, hj, hAff, hR⟩

/-- Every `orderedOpenPiece U i` is locally closed. -/
theorem orderedOpenPiece_isLocallyClosed {T : Type*} [TopologicalSpace T] {n : ℕ}
    (U : Fin n → Opens T) (i : Fin n) : IsLocallyClosed (orderedOpenPiece U i) := by
  have he : orderedOpenPiece U i =
      (U i : Set T) ∩ (⋂ (j : Fin n) (_ : j < i), (U j : Set T)ᶜ) := by
    ext z
    simp only [orderedOpenPiece, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    rfl
  rw [he]
  exact (U i).isOpen.isLocallyClosed.inter
    (isClosed_iInter (fun j => isClosed_iInter (fun _ => (U j).isOpen.isClosed_compl))).isLocallyClosed

/-- Positive-semiring scissor induction for a finite open cover of a closed subset `Z ⊆ X`:
`clsPlus (closedObject X Z)` equals the sum of the classes of the ordered pieces
`Z ∩ orderedOpenPiece U i`. -/
theorem clsPlus_orderedOpenCover_aux :
    ∀ (n : ℕ) (X : Object k) (Z : Closeds X.scheme) (U : Fin n → X.scheme.Opens),
      (∀ x ∈ (Z : Set X.scheme), ∃ i, x ∈ U i) →
      clsPlus (closedObject X Z) =
        ∑ i : Fin n,
          clsPlus (locallyClosedObject X ((Z : Set X.scheme) ∩ orderedOpenPiece U i)
            (Z.isClosed.isLocallyClosed.inter (orderedOpenPiece_isLocallyClosed U i))) := by
  intro n
  induction n with
  | zero =>
    intro X Z U hcov
    have hemp : IsEmpty (closedObject X Z).scheme := ⟨fun x => by
      have hx : (closedInclusion X Z).hom x ∈ (Z : Set X.scheme) :=
        (closedInclusion_range X Z).subset ⟨x, rfl⟩
      obtain ⟨i, _⟩ := hcov _ hx
      exact Fin.elim0 i⟩
    rw [clsPlus_empty _ hemp, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    intro X Z U hcov
    let Z₁ : Closeds X.scheme :=
      ⟨(Z : Set X.scheme) \ (U 0 : Set X.scheme), Z.isClosed.sdiff (U 0).isOpen⟩
    have hS0 : IsLocallyClosed ((Z : Set X.scheme) ∩ (U 0 : Set X.scheme)) :=
      Z.isClosed.isLocallyClosed.inter (U 0).isOpen.isLocallyClosed
    have hincZ : IsClosedImmersion (closedInclusion X Z).hom :=
      closedInclusion_isClosedImmersion X Z
    have hincZ₁ : IsClosedImmersion (closedInclusion X Z₁).hom :=
      closedInclusion_isClosedImmersion X Z₁
    have hinc0 : IsImmersion (locallyClosedInclusion X _ hS0).hom :=
      locallyClosedInclusion_isImmersion X _ hS0
    let iC : Morphism (closedObject X Z₁) (closedObject X Z) :=
      immersionLift (closedInclusion X Z) (closedInclusion X Z₁) (by
        rw [closedInclusion_range, closedInclusion_range]
        exact Set.sdiff_subset)
    let jO : Morphism (locallyClosedObject X ((Z : Set X.scheme) ∩ (U 0 : Set X.scheme)) hS0)
        (closedObject X Z) :=
      immersionLift (closedInclusion X Z) (locallyClosedInclusion X _ hS0) (by
        rw [locallyClosedInclusion_range, closedInclusion_range]
        exact Set.inter_subset_left)
    have hiC_imm : IsImmersion iC.hom := immersionLift_isImmersion _ _ _
    have hjO_imm : IsImmersion jO.hom := immersionLift_isImmersion _ _ _
    have hrC : Set.range iC.hom = (closedInclusion X Z).hom ⁻¹' (Z₁ : Set X.scheme) := by
      rw [immersionLift_range, closedInclusion_range]
    have hrO : Set.range jO.hom = (closedInclusion X Z).hom ⁻¹' (U 0 : Set X.scheme) := by
      rw [immersionLift_range, locallyClosedInclusion_range]
      ext x
      have hx : (closedInclusion X Z).hom x ∈ (Z : Set X.scheme) :=
        (closedInclusion_range X Z).subset ⟨x, rfl⟩
      exact and_iff_right hx
    have hcomp : Set.range jO.hom = (Set.range iC.hom)ᶜ := by
      rw [hrO, hrC]
      ext x
      have hx : (closedInclusion X Z).hom x ∈ (Z : Set X.scheme) :=
        (closedInclusion_range X Z).subset ⟨x, rfl⟩
      change (closedInclusion X Z).hom x ∈ (U 0 : Set X.scheme) ↔
        ¬((closedInclusion X Z).hom x ∈ (Z : Set X.scheme) ∧
          (closedInclusion X Z).hom x ∉ (U 0 : Set X.scheme))
      exact ⟨fun h h' => h'.2 h, fun h => by_contra fun hn => h ⟨hx, hn⟩⟩
    have hiC_cl : IsClosedImmersion iC.hom :=
      immersion_closed_of_range iC (by rw [hrC]; exact Z₁.isClosed.preimage (closedInclusion X Z).hom.continuous)
    have hjO_op : IsOpenImmersion jO.hom :=
      immersion_open_of_range jO (by rw [hrO]; exact (U 0).isOpen.preimage (closedInclusion X Z).hom.continuous)
    have hsplit : clsPlus (closedObject X Z) =
        clsPlus (closedObject X Z₁) +
          clsPlus (locallyClosedObject X ((Z : Set X.scheme) ∩ (U 0 : Set X.scheme)) hS0) :=
      clsPlus_scissor ⟨iC, jO, hiC_cl, hjO_op, hcomp⟩
    let U' : Fin m → X.scheme.Opens := fun j => U j.succ
    have hcov' : ∀ x ∈ (Z₁ : Set X.scheme), ∃ j : Fin m, x ∈ U' j := by
      intro x hx
      obtain ⟨i, hi⟩ := hcov x hx.1
      refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
      intro h0
      exact False.elim (hx.2 h0)
    have hih := ih X Z₁ U' hcov'
    rw [hsplit, hih, Fin.sum_univ_succ, add_comm]
    congr 1
    · have h0eq : (Z : Set X.scheme) ∩ (U 0 : Set X.scheme) =
          (Z : Set X.scheme) ∩ orderedOpenPiece U 0 := by
        ext x
        simp only [Set.mem_inter_iff, orderedOpenPiece, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hxZ, hx0⟩ => ⟨hxZ, hx0, fun j hj => False.elim (Fin.not_lt_zero j hj)⟩,
          fun ⟨hxZ, hx0, _⟩ => ⟨hxZ, hx0⟩⟩
      have := locallyClosedInclusion_isImmersion X _ hS0
      have := locallyClosedInclusion_isImmersion X _
        (Z.isClosed.isLocallyClosed.inter (orderedOpenPiece_isLocallyClosed U 0))
      exact clsPlus_immersed_eq (locallyClosedInclusion X _ hS0)
        (locallyClosedInclusion X _
          (Z.isClosed.isLocallyClosed.inter (orderedOpenPiece_isLocallyClosed U 0)))
        (by rw [locallyClosedInclusion_range, locallyClosedInclusion_range, h0eq])
    · apply Finset.sum_congr rfl
      intro j _
      have hjeq : (Z₁ : Set X.scheme) ∩ orderedOpenPiece U' j =
          (Z : Set X.scheme) ∩ orderedOpenPiece U j.succ := by
        ext x
        simp only [Set.mem_inter_iff, orderedOpenPiece, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxZ, hx0⟩, hxj, hlt⟩
          refine ⟨hxZ, hxj, fun l hl => ?_⟩
          exact Fin.cases (fun _ => hx0) (fun r hr => hlt r (Fin.succ_lt_succ_iff.mp hr)) l hl
        · rintro ⟨hxZ, hxj, hlt⟩
          exact ⟨⟨hxZ, hlt 0 (Fin.succ_pos j)⟩, hxj, fun r hr =>
            hlt r.succ (Fin.succ_lt_succ_iff.mpr hr)⟩
      have := locallyClosedInclusion_isImmersion X _
        (Z₁.isClosed.isLocallyClosed.inter (orderedOpenPiece_isLocallyClosed U' j))
      have := locallyClosedInclusion_isImmersion X _
        (Z.isClosed.isLocallyClosed.inter (orderedOpenPiece_isLocallyClosed U j.succ))
      exact clsPlus_immersed_eq
        (locallyClosedInclusion X _
          (Z₁.isClosed.isLocallyClosed.inter (orderedOpenPiece_isLocallyClosed U' j)))
        (locallyClosedInclusion X _
          (Z.isClosed.isLocallyClosed.inter (orderedOpenPiece_isLocallyClosed U j.succ)))
        (by rw [locallyClosedInclusion_range, locallyClosedInclusion_range, hjeq])

/-! #### Affine closed-open scissor calculus in `AffineK k` -/

/-- A closed subvariety of an affine variety, bundled as an `AffineObject k`. -/
def closedAffine (Y : AffineObject k) (Z : Closeds Y.val.scheme) : AffineObject k :=
  ⟨closedObject Y.val Z, @closedObject_isAffine k _ Y.val Y.property Z⟩

/-- The intersection of a closed subvariety `E` of an affine variety `Y` with an affine open
`U ⊆ Y`, bundled as an `AffineObject k`. -/
def closedInterAffineOpen (Y : AffineObject k) (E : Closeds Y.val.scheme)
    (U : Y.val.scheme.Opens) (hU : IsAffineOpen U) : AffineObject k :=
  letI : IsClosedImmersion (closedInclusion Y.val E).hom :=
    closedInclusion_isClosedImmersion Y.val E
  let V : (closedObject Y.val E).scheme.Opens := (closedInclusion Y.val E).hom ⁻¹ᵁ U
  ⟨openObject (closedObject Y.val E) V,
    openObject_isAffine (closedObject Y.val E) V (hU.preimage (closedInclusion Y.val E).hom)⟩

/-- The canonical immersion of `closedInterAffineOpen Y E U hU` into `Y.val`. -/
def closedInterAffineOpenInclusion (Y : AffineObject k) (E : Closeds Y.val.scheme)
    (U : Y.val.scheme.Opens) (hU : IsAffineOpen U) :
    Morphism (closedInterAffineOpen Y E U hU).val Y.val :=
  (closedInclusion Y.val E).comp
    (openInclusion (closedObject Y.val E) ((closedInclusion Y.val E).hom ⁻¹ᵁ U))

theorem closedInterAffineOpenInclusion_isImmersion (Y : AffineObject k) (E : Closeds Y.val.scheme)
    (U : Y.val.scheme.Opens) (hU : IsAffineOpen U) :
    IsImmersion (closedInterAffineOpenInclusion Y E U hU).hom := by
  have := closedInclusion_isClosedImmersion Y.val E
  have := openInclusion_isOpenImmersion (closedObject Y.val E)
    ((closedInclusion Y.val E).hom ⁻¹ᵁ U)
  change IsImmersion ((openInclusion _ _).hom ≫ (closedInclusion Y.val E).hom)
  infer_instance

theorem closedInterAffineOpenInclusion_range (Y : AffineObject k) (E : Closeds Y.val.scheme)
    (U : Y.val.scheme.Opens) (hU : IsAffineOpen U) :
    Set.range (closedInterAffineOpenInclusion Y E U hU).hom =
      (E : Set Y.val.scheme) ∩ (U : Set Y.val.scheme) := by
  change Set.range ((closedInclusion Y.val E).hom ∘
    ((closedInclusion Y.val E).hom ⁻¹ᵁ U).ι) = _
  rw [Set.range_comp, Scheme.Opens.range_ι]
  change (closedInclusion Y.val E).hom ''
    ((closedInclusion Y.val E).hom ⁻¹' (U : Set Y.val.scheme)) = _
  rw [Set.image_preimage_eq_inter_range, closedInclusion_range, Set.inter_comm]

/-- Splitting a closed subvariety `E` of an affine variety `Y` by an affine open `U` gives an
affine closed-open scissor relation in `AffineK k`. -/
theorem affineCls_closed_split_affineOpen (Y : AffineObject k) (E : Closeds Y.val.scheme)
    (U : Y.val.scheme.Opens) (hU : IsAffineOpen U) :
    affineCls (closedAffine Y E) =
      affineCls (closedAffine Y
          ⟨(E : Set Y.val.scheme) \ (U : Set Y.val.scheme), E.isClosed.sdiff U.isOpen⟩) +
        affineCls (closedInterAffineOpen Y E U hU) := by
  let E_cl : Closeds Y.val.scheme :=
    ⟨(E : Set Y.val.scheme) \ (U : Set Y.val.scheme), E.isClosed.sdiff U.isOpen⟩
  have hincE : IsClosedImmersion (closedInclusion Y.val E).hom :=
    closedInclusion_isClosedImmersion Y.val E
  have hincEcl : IsClosedImmersion (closedInclusion Y.val E_cl).hom :=
    closedInclusion_isClosedImmersion Y.val E_cl
  let i : Morphism (closedObject Y.val E_cl) (closedObject Y.val E) :=
    immersionLift (closedInclusion Y.val E) (closedInclusion Y.val E_cl) (by
      rw [closedInclusion_range, closedInclusion_range]
      exact Set.sdiff_subset)
  let V : (closedObject Y.val E).scheme.Opens := (closedInclusion Y.val E).hom ⁻¹ᵁ U
  let j : Morphism (openObject (closedObject Y.val E) V) (closedObject Y.val E) :=
    openInclusion (closedObject Y.val E) V
  have hi_imm : IsImmersion i.hom := immersionLift_isImmersion _ _ _
  have hr_i : Set.range i.hom = (closedInclusion Y.val E).hom ⁻¹' (E_cl : Set Y.val.scheme) := by
    rw [immersionLift_range, closedInclusion_range]
  have hi_cl : IsClosedImmersion i.hom :=
    immersion_closed_of_range i
      (by rw [hr_i]; exact E_cl.isClosed.preimage (closedInclusion Y.val E).hom.continuous)
  have hj_op : IsOpenImmersion j.hom := openInclusion_isOpenImmersion (closedObject Y.val E) V
  have hcomp : Set.range j.hom = (Set.range i.hom)ᶜ := by
    rw [openInclusion_range, hr_i]
    ext x
    have hx : (closedInclusion Y.val E).hom x ∈ (E : Set Y.val.scheme) :=
      (closedInclusion_range Y.val E).subset ⟨x, rfl⟩
    change (closedInclusion Y.val E).hom x ∈ (U : Set Y.val.scheme) ↔
      ¬((closedInclusion Y.val E).hom x ∈ (E : Set Y.val.scheme) ∧
        (closedInclusion Y.val E).hom x ∉ (U : Set Y.val.scheme))
    exact ⟨fun h h' => h'.2 h, fun h => by_contra fun hn => h ⟨hx, hn⟩⟩
  exact affineCls_scissor (X := closedAffine Y E) (Y := closedAffine Y E_cl)
    (Z := closedInterAffineOpen Y E U hU) ⟨i, j, hi_cl, hj_op, hcomp⟩

/-- Two closed subvarieties of an affine variety with equal underlying sets have equal classes in
`AffineK k`. -/
theorem affineCls_closed_congr (Y : AffineObject k) {A B : Closeds Y.val.scheme}
    (h : (A : Set Y.val.scheme) = (B : Set Y.val.scheme)) :
    affineCls (closedAffine Y A) = affineCls (closedAffine Y B) := by
  have := closedInclusion_isClosedImmersion Y.val A
  have := closedInclusion_isClosedImmersion Y.val B
  have hrange : Set.range (closedInclusion Y.val A).hom = Set.range (closedInclusion Y.val B).hom := by
    rw [closedInclusion_range, closedInclusion_range, h]
  exact affineCls_iso (X := closedAffine Y A) (Y := closedAffine Y B)
    (immersionIso (closedInclusion Y.val A) (closedInclusion Y.val B) hrange)

/-- Induction proving `[A ∪ B] + [A ∩ B] = [A] + [B]` in `AffineK k` for closed subvarieties
`A, B` of an affine variety `Y` when `Bᶜ` is covered by `n` affine opens. -/
theorem affineCls_closed_union_inter_aux :
    ∀ (n : ℕ) (Y : AffineObject k) (A B : Closeds Y.val.scheme)
      (U : Fin n → Y.val.scheme.Opens),
      (∀ i, IsAffineOpen (U i)) →
      (B : Set Y.val.scheme)ᶜ = ⋃ i, (U i : Set Y.val.scheme) →
      affineCls (closedAffine Y (A ⊔ B)) + affineCls (closedAffine Y (A ⊓ B)) =
        affineCls (closedAffine Y A) + affineCls (closedAffine Y B) := by
  intro n
  induction n with
  | zero =>
    intro Y A B U _ hB
    have hBtop : (B : Set Y.val.scheme) = Set.univ := by
      have : (B : Set Y.val.scheme)ᶜ = ∅ := by simpa using hB
      exact Set.compl_empty_iff.mp this
    have hsup : ((A ⊔ B : Closeds Y.val.scheme) : Set Y.val.scheme) = (B : Set Y.val.scheme) := by
      change (A : Set Y.val.scheme) ∪ (B : Set Y.val.scheme) = (B : Set Y.val.scheme)
      rw [hBtop, Set.union_univ]
    have hinf : ((A ⊓ B : Closeds Y.val.scheme) : Set Y.val.scheme) = (A : Set Y.val.scheme) := by
      change (A : Set Y.val.scheme) ∩ (B : Set Y.val.scheme) = (A : Set Y.val.scheme)
      rw [hBtop, Set.inter_univ]
    rw [affineCls_closed_congr Y hsup, affineCls_closed_congr Y hinf, add_comm]
  | succ m ih =>
    intro Y A B U hU hB
    let U₀ := U 0
    have hU₀ : IsAffineOpen U₀ := hU 0
    have hBU₀ : (B : Set Y.val.scheme) ⊆ (U₀ : Set Y.val.scheme)ᶜ := by
      intro x hxB hxU₀
      have hxBc : x ∈ (B : Set Y.val.scheme)ᶜ := by
        rw [hB]
        exact Set.mem_iUnion.mpr ⟨0, hxU₀⟩
      exact hxBc hxB
    have hsplit_sup := affineCls_closed_split_affineOpen Y (A ⊔ B) U₀ hU₀
    have hsplit_A := affineCls_closed_split_affineOpen Y A U₀ hU₀
    have hopen_eq :
        affineCls (closedInterAffineOpen Y (A ⊔ B) U₀ hU₀) =
          affineCls (closedInterAffineOpen Y A U₀ hU₀) := by
      have := closedInterAffineOpenInclusion_isImmersion Y (A ⊔ B) U₀ hU₀
      have := closedInterAffineOpenInclusion_isImmersion Y A U₀ hU₀
      apply affineCls_iso
      apply immersionIso (closedInterAffineOpenInclusion Y (A ⊔ B) U₀ hU₀)
        (closedInterAffineOpenInclusion Y A U₀ hU₀)
      rw [closedInterAffineOpenInclusion_range, closedInterAffineOpenInclusion_range]
      ext x
      constructor
      · rintro ⟨hxA | hxB, hxU₀⟩
        · exact ⟨hxA, hxU₀⟩
        · exact False.elim (hBU₀ hxB hxU₀)
      · rintro ⟨hxA, hxU₀⟩
        exact ⟨Or.inl hxA, hxU₀⟩
    let Z₀ : Closeds Y.val.scheme := ⟨(U₀ : Set Y.val.scheme)ᶜ, U₀.isOpen.isClosed_compl⟩
    let Y' : AffineObject k := closedAffine Y Z₀
    let ι : Morphism Y'.val Y.val := closedInclusion Y.val Z₀
    have hι_cl : IsClosedImmersion ι.hom := closedInclusion_isClosedImmersion Y.val Z₀
    have hι_range : Set.range ι.hom = (U₀ : Set Y.val.scheme)ᶜ := closedInclusion_range Y.val Z₀
    let A' : Closeds Y'.val.scheme := ⟨ι.hom ⁻¹' (A : Set Y.val.scheme), A.isClosed.preimage ι.hom.continuous⟩
    let B' : Closeds Y'.val.scheme := ⟨ι.hom ⁻¹' (B : Set Y.val.scheme), B.isClosed.preimage ι.hom.continuous⟩
    let U' : Fin m → Y'.val.scheme.Opens := fun j => ι.hom ⁻¹ᵁ U j.succ
    have hU' : ∀ j, IsAffineOpen (U' j) := fun j => (hU j.succ).preimage ι.hom
    have hB' : (B' : Set Y'.val.scheme)ᶜ = ⋃ j, (U' j : Set Y'.val.scheme) := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion]
      change ι.hom y ∉ (B : Set Y.val.scheme) ↔ ∃ j : Fin m, ι.hom y ∈ U j.succ
      have hyU₀ : ι.hom y ∉ (U₀ : Set Y.val.scheme) := by
        have hy : ι.hom y ∈ (U₀ : Set Y.val.scheme)ᶜ := hι_range.subset ⟨y, rfl⟩
        exact hy
      have hmem : ι.hom y ∈ (B : Set Y.val.scheme)ᶜ ↔ ∃ i : Fin (m + 1), ι.hom y ∈ U i := by
        rw [hB, Set.mem_iUnion]
        rfl
      rw [show (ι.hom y ∉ (B : Set Y.val.scheme)) ↔ ι.hom y ∈ (B : Set Y.val.scheme)ᶜ from Iff.rfl, hmem]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.cases (fun h0 => False.elim (hyU₀ h0)) (fun j hj => ⟨j, hj⟩) i hi
      · rintro ⟨j, hj⟩
        exact ⟨j.succ, hj⟩
    have hih := ih Y' A' B' U' hU' hB'
    have hpull_eq : ∀ (C : Closeds Y'.val.scheme) (D : Closeds Y.val.scheme),
        (C : Set Y'.val.scheme) = ι.hom ⁻¹' (D : Set Y.val.scheme) →
        (D : Set Y.val.scheme) ⊆ (U₀ : Set Y.val.scheme)ᶜ →
        affineCls (closedAffine Y' C) = affineCls (closedAffine Y D) := by
      intro C D hCD hDU₀
      have hincC : IsClosedImmersion (closedInclusion Y'.val C).hom :=
        closedInclusion_isClosedImmersion Y'.val C
      have hincD : IsClosedImmersion (closedInclusion Y.val D).hom :=
        closedInclusion_isClosedImmersion Y.val D
      have hcomp_imm : IsImmersion (ι.comp (closedInclusion Y'.val C)).hom := by
        change IsImmersion ((closedInclusion Y'.val C).hom ≫ ι.hom)
        infer_instance
      apply affineCls_iso
      apply immersionIso (ι.comp (closedInclusion Y'.val C)) (closedInclusion Y.val D)
      rw [closedInclusion_range]
      change Set.range (ι.hom ∘ (closedInclusion Y'.val C).hom) = (D : Set Y.val.scheme)
      rw [Set.range_comp, closedInclusion_range, hCD, Set.image_preimage_eq_inter_range, hι_range]
      exact Set.inter_eq_left.mpr hDU₀
    have h_sup' : affineCls (closedAffine Y' (A' ⊔ B')) =
        affineCls (closedAffine Y
          ⟨((A ⊔ B : Closeds Y.val.scheme) : Set Y.val.scheme) \ (U₀ : Set Y.val.scheme),
            (A ⊔ B).isClosed.sdiff U₀.isOpen⟩) := by
      apply hpull_eq
      · ext y
        have hy : ι.hom y ∉ (U₀ : Set Y.val.scheme) := hι_range.subset ⟨y, rfl⟩
        change (ι.hom y ∈ (A : Set Y.val.scheme) ∨ ι.hom y ∈ (B : Set Y.val.scheme)) ↔
          (ι.hom y ∈ (A : Set Y.val.scheme) ∨ ι.hom y ∈ (B : Set Y.val.scheme)) ∧
            ι.hom y ∉ (U₀ : Set Y.val.scheme)
        simp [hy]
      · exact fun x hx => hx.2
    have h_inf' : affineCls (closedAffine Y' (A' ⊓ B')) = affineCls (closedAffine Y (A ⊓ B)) := by
      apply hpull_eq
      · rfl
      · exact fun x hx => hBU₀ hx.2
    have h_A' : affineCls (closedAffine Y' A') =
        affineCls (closedAffine Y
          ⟨(A : Set Y.val.scheme) \ (U₀ : Set Y.val.scheme), A.isClosed.sdiff U₀.isOpen⟩) := by
      apply hpull_eq
      · ext y
        have hy : ι.hom y ∉ (U₀ : Set Y.val.scheme) := hι_range.subset ⟨y, rfl⟩
        change ι.hom y ∈ (A : Set Y.val.scheme) ↔
          ι.hom y ∈ (A : Set Y.val.scheme) ∧ ι.hom y ∉ (U₀ : Set Y.val.scheme)
        simp [hy]
      · exact fun x hx => hx.2
    have h_B' : affineCls (closedAffine Y' B') = affineCls (closedAffine Y B) :=
      hpull_eq B' B rfl hBU₀
    rw [h_sup', h_inf', h_A', h_B'] at hih
    rw [hsplit_sup, hsplit_A, hopen_eq]
    calc
      (affineCls (closedAffine Y ⟨((A ⊔ B : Closeds Y.val.scheme) : Set Y.val.scheme) \ (U₀ : Set Y.val.scheme),
          (A ⊔ B).isClosed.sdiff U₀.isOpen⟩) +
        affineCls (closedInterAffineOpen Y A U₀ hU₀)) +
        affineCls (closedAffine Y (A ⊓ B))
          = (affineCls (closedAffine Y ⟨((A ⊔ B : Closeds Y.val.scheme) : Set Y.val.scheme) \ (U₀ : Set Y.val.scheme),
              (A ⊔ B).isClosed.sdiff U₀.isOpen⟩) +
            affineCls (closedAffine Y (A ⊓ B))) +
            affineCls (closedInterAffineOpen Y A U₀ hU₀) := by abel
      _ = (affineCls (closedAffine Y ⟨(A : Set Y.val.scheme) \ (U₀ : Set Y.val.scheme),
              A.isClosed.sdiff U₀.isOpen⟩) +
            affineCls (closedAffine Y B)) +
            affineCls (closedInterAffineOpen Y A U₀ hU₀) := by rw [hih]
      _ = (affineCls (closedAffine Y ⟨(A : Set Y.val.scheme) \ (U₀ : Set Y.val.scheme),
              A.isClosed.sdiff U₀.isOpen⟩) +
            affineCls (closedInterAffineOpen Y A U₀ hU₀)) +
            affineCls (closedAffine Y B) := by abel

/-- Closed union-intersection additivity in `AffineK k`: for any two closed subsets `A, B` of an
affine variety `Y`, `[A ∪ B] + [A ∩ B] = [A] + [B]`. -/
theorem affineCls_closed_union_inter (Y : AffineObject k) (A B : Closeds Y.val.scheme) :
    affineCls (closedAffine Y (A ⊔ B)) + affineCls (closedAffine Y (A ⊓ B)) =
      affineCls (closedAffine Y A) + affineCls (closedAffine Y B) := by
  obtain ⟨n, U, hU, hB⟩ :=
    finite_affine_open_cover_of_isOpen Y.val (B : Set Y.val.scheme)ᶜ B.isClosed.isOpen_compl
  exact affineCls_closed_union_inter_aux n Y A B U hU hB

/-- For a locally closed subset `S` of an affine variety `Y`, `closure S \ S` is closed. -/
theorem isClosed_closure_diff_of_isLocallyClosed {T : Type*} [TopologicalSpace T]
    {S : Set T} (hS : IsLocallyClosed S) : IsClosed (closure S \ S) := by
  simpa only [coborder, compl_compl] using hS.isOpen_coborder.isClosed_compl

/-- The class in `AffineK k` assigned to a locally closed subset `S` of an affine variety `Y`,
defined as `[closure S] - [closure S \ S]`. -/
def affineSubsetValue (Y : AffineObject k) (S : Set Y.val.scheme) : AffineK k :=
  if h : IsLocallyClosed S then
    affineCls (closedAffine Y (Closeds.closure S)) -
      affineCls (closedAffine Y ⟨closure S \ S, isClosed_closure_diff_of_isLocallyClosed h⟩)
  else 0

theorem affineSubsetValue_of_locallyClosed (Y : AffineObject k) (S : Set Y.val.scheme)
    (hS : IsLocallyClosed S) :
    affineSubsetValue Y S =
      affineCls (closedAffine Y (Closeds.closure S)) -
        affineCls (closedAffine Y ⟨closure S \ S, isClosed_closure_diff_of_isLocallyClosed hS⟩) := by
  simp only [affineSubsetValue, hS, ↓reduceDIte]

theorem affineSubsetValue_empty (Y : AffineObject k) : affineSubsetValue Y ∅ = 0 := by
  rw [affineSubsetValue_of_locallyClosed Y ∅ isClosed_empty.isLocallyClosed]
  have h1 : IsEmpty (closedAffine Y (Closeds.closure (∅ : Set Y.val.scheme))).val.scheme :=
    ⟨fun x => by
      have hx := (closedInclusion_range Y.val (Closeds.closure (∅ : Set Y.val.scheme))).subset ⟨x, rfl⟩
      simp at hx⟩
  have h2 : IsEmpty (closedAffine Y ⟨closure (∅ : Set Y.val.scheme) \ ∅,
      isClosed_closure_diff_of_isLocallyClosed isClosed_empty.isLocallyClosed⟩).val.scheme :=
    ⟨fun x => by
      have hx := (closedInclusion_range Y.val ⟨closure (∅ : Set Y.val.scheme) \ ∅,
        isClosed_closure_diff_of_isLocallyClosed isClosed_empty.isLocallyClosed⟩).subset ⟨x, rfl⟩
      simp at hx⟩
  rw [affineCls_empty _ h1, affineCls_empty _ h2, sub_self]

/-- Splitting `affineSubsetValue Y S` by the closed complement `Uᶜ` of a single affine open `U`. -/
theorem affineSubsetValue_split_affineOpen (Y : AffineObject k) (S : Set Y.val.scheme)
    (hS : IsLocallyClosed S) (U : Y.val.scheme.Opens) (hU : IsAffineOpen U) :
    affineSubsetValue Y S =
      affineSubsetValue Y (S ∩ (U : Set Y.val.scheme)ᶜ) +
        affineSubsetValue Y (S ∩ (U : Set Y.val.scheme)) := by
  have hSc : IsLocallyClosed (S ∩ (U : Set Y.val.scheme)ᶜ) :=
    hS.inter U.isOpen.isClosed_compl.isLocallyClosed
  have hSo : IsLocallyClosed (S ∩ (U : Set Y.val.scheme)) :=
    hS.inter U.isOpen.isLocallyClosed
  let C : Closeds Y.val.scheme := Closeds.closure S
  let K : Closeds Y.val.scheme := ⟨closure S \ S, isClosed_closure_diff_of_isLocallyClosed hS⟩
  let C₁ : Closeds Y.val.scheme := Closeds.closure (S ∩ (U : Set Y.val.scheme)ᶜ)
  let K₁ : Closeds Y.val.scheme :=
    ⟨closure (S ∩ (U : Set Y.val.scheme)ᶜ) \ (S ∩ (U : Set Y.val.scheme)ᶜ),
      isClosed_closure_diff_of_isLocallyClosed hSc⟩
  let C₂ : Closeds Y.val.scheme := Closeds.closure (S ∩ (U : Set Y.val.scheme))
  let K₂ : Closeds Y.val.scheme :=
    ⟨closure (S ∩ (U : Set Y.val.scheme)) \ (S ∩ (U : Set Y.val.scheme)),
      isClosed_closure_diff_of_isLocallyClosed hSo⟩
  let CUc : Closeds Y.val.scheme := ⟨(C : Set Y.val.scheme) \ (U : Set Y.val.scheme), C.isClosed.sdiff U.isOpen⟩
  let KUc : Closeds Y.val.scheme := ⟨(K : Set Y.val.scheme) \ (U : Set Y.val.scheme), K.isClosed.sdiff U.isOpen⟩
  have hC_split := affineCls_closed_split_affineOpen Y C U hU
  have hK_split := affineCls_closed_split_affineOpen Y K U hU
  have hC₂_split := affineCls_closed_split_affineOpen Y C₂ U hU
  have hK₂_split := affineCls_closed_split_affineOpen Y K₂ U hU
  -- Term 1: `[CUc] - [KUc] = [C₁] - [K₁]` via closed union-intersection on `C₁` and `KUc`.
  have hC₁_sub : (C₁ : Set Y.val.scheme) ⊆ (CUc : Set Y.val.scheme) := by
    have hsub1 : closure (S ∩ (U : Set Y.val.scheme)ᶜ) ⊆ closure S :=
      closure_mono Set.inter_subset_left
    have hsub2 : closure (S ∩ (U : Set Y.val.scheme)ᶜ) ⊆ (U : Set Y.val.scheme)ᶜ :=
      closure_minimal Set.inter_subset_right U.isOpen.isClosed_compl
    exact fun x hx => ⟨hsub1 hx, hsub2 hx⟩
  have hsup1 : ((C₁ ⊔ KUc : Closeds Y.val.scheme) : Set Y.val.scheme) = (CUc : Set Y.val.scheme) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hC₁_sub hx
      · exact ⟨hx.1.1, hx.2⟩
    · rintro ⟨hxC, hxU⟩
      by_cases hxS : x ∈ S
      · exact Or.inl (subset_closure ⟨hxS, hxU⟩)
      · exact Or.inr ⟨⟨hxC, hxS⟩, hxU⟩
  have hinf1 : ((C₁ ⊓ KUc : Closeds Y.val.scheme) : Set Y.val.scheme) = (K₁ : Set Y.val.scheme) := by
    ext x
    constructor
    · rintro ⟨hxC₁, ⟨_, hxS⟩, _⟩
      exact ⟨hxC₁, fun h => hxS h.1⟩
    · rintro ⟨hxC₁, hxSU⟩
      have hxCU := hC₁_sub hxC₁
      refine ⟨hxC₁, ⟨hxCU.1, fun hxS => hxSU ⟨hxS, hxCU.2⟩⟩, hxCU.2⟩
  have hterm1 :
      affineCls (closedAffine Y CUc) - affineCls (closedAffine Y KUc) =
        affineCls (closedAffine Y C₁) - affineCls (closedAffine Y K₁) := by
    have hui := affineCls_closed_union_inter Y C₁ KUc
    rw [affineCls_closed_congr Y hsup1, affineCls_closed_congr Y hinf1] at hui
    exact sub_eq_sub_iff_add_eq_add.mpr hui
  -- Term 2: `[C₂] - [K₂] = [C ∩ U] - [K ∩ U]` since `C₂ \ U = K₂ \ U`, `C₂ ∩ U = C ∩ U`, `K₂ ∩ U = K ∩ U`.
  have hC₂K₂_diff :
      ((C₂ : Set Y.val.scheme) \ (U : Set Y.val.scheme)) =
        ((K₂ : Set Y.val.scheme) \ (U : Set Y.val.scheme)) := by
    ext x
    constructor
    · rintro ⟨hxC₂, hxU⟩
      exact ⟨⟨hxC₂, fun h => hxU h.2⟩, hxU⟩
    · rintro ⟨⟨hxC₂, _⟩, hxU⟩
      exact ⟨hxC₂, hxU⟩
  have hC₂_inter_U :
      (C₂ : Set Y.val.scheme) ∩ (U : Set Y.val.scheme) =
        (C : Set Y.val.scheme) ∩ (U : Set Y.val.scheme) := by
    apply Set.Subset.antisymm
    · exact Set.inter_subset_inter_left _ (closure_mono Set.inter_subset_left)
    · exact fun x hx => ⟨U.isOpen.closure_inter hx, hx.2⟩
  have hK₂_inter_U :
      (K₂ : Set Y.val.scheme) ∩ (U : Set Y.val.scheme) =
        (K : Set Y.val.scheme) ∩ (U : Set Y.val.scheme) := by
    ext x
    constructor
    · rintro ⟨⟨hxC₂, hxSU⟩, hxU⟩
      have hxC : x ∈ (C : Set Y.val.scheme) := (hC₂_inter_U.subset ⟨hxC₂, hxU⟩).1
      exact ⟨⟨hxC, fun hxS => hxSU ⟨hxS, hxU⟩⟩, hxU⟩
    · rintro ⟨⟨hxC, hxS⟩, hxU⟩
      have hxC₂ : x ∈ (C₂ : Set Y.val.scheme) := (hC₂_inter_U.superset ⟨hxC, hxU⟩).1
      exact ⟨⟨hxC₂, fun h => hxS h.1⟩, hxU⟩
  have hC₂_open_eq :
      affineCls (closedInterAffineOpen Y C₂ U hU) =
        affineCls (closedInterAffineOpen Y C U hU) := by
    have := closedInterAffineOpenInclusion_isImmersion Y C₂ U hU
    have := closedInterAffineOpenInclusion_isImmersion Y C U hU
    exact affineCls_iso (immersionIso
      (closedInterAffineOpenInclusion Y C₂ U hU)
      (closedInterAffineOpenInclusion Y C U hU)
      (by rw [closedInterAffineOpenInclusion_range, closedInterAffineOpenInclusion_range,
        hC₂_inter_U]))
  have hK₂_open_eq :
      affineCls (closedInterAffineOpen Y K₂ U hU) =
        affineCls (closedInterAffineOpen Y K U hU) := by
    have := closedInterAffineOpenInclusion_isImmersion Y K₂ U hU
    have := closedInterAffineOpenInclusion_isImmersion Y K U hU
    exact affineCls_iso (immersionIso
      (closedInterAffineOpenInclusion Y K₂ U hU)
      (closedInterAffineOpenInclusion Y K U hU)
      (by rw [closedInterAffineOpenInclusion_range, closedInterAffineOpenInclusion_range,
        hK₂_inter_U]))
  have hterm2 :
      affineCls (closedAffine Y C₂) - affineCls (closedAffine Y K₂) =
        affineCls (closedInterAffineOpen Y C U hU) -
          affineCls (closedInterAffineOpen Y K U hU) := by
    rw [hC₂_split, hK₂_split, hC₂_open_eq, hK₂_open_eq,
      affineCls_closed_congr Y (A := ⟨(C₂ : Set Y.val.scheme) \ (U : Set Y.val.scheme),
        C₂.isClosed.sdiff U.isOpen⟩) (B := ⟨(K₂ : Set Y.val.scheme) \ (U : Set Y.val.scheme),
        K₂.isClosed.sdiff U.isOpen⟩) hC₂K₂_diff]
    abel
  rw [affineSubsetValue_of_locallyClosed Y S hS,
    affineSubsetValue_of_locallyClosed Y (S ∩ (U : Set Y.val.scheme)ᶜ) hSc,
    affineSubsetValue_of_locallyClosed Y (S ∩ (U : Set Y.val.scheme)) hSo]
  change affineCls (closedAffine Y C) - affineCls (closedAffine Y K) =
    (affineCls (closedAffine Y C₁) - affineCls (closedAffine Y K₁)) +
      (affineCls (closedAffine Y C₂) - affineCls (closedAffine Y K₂))
  rw [← hterm1, hterm2, hC_split, hK_split]
  change (affineCls (closedAffine Y CUc) + affineCls (closedInterAffineOpen Y C U hU)) -
      (affineCls (closedAffine Y KUc) + affineCls (closedInterAffineOpen Y K U hU)) = _
  abel

/-- Induction splitting `affineSubsetValue Y S` by any closed subset `W` whose complement is a
union of `n` affine opens. -/
theorem affineSubsetValue_split_aux :
    ∀ (n : ℕ) (Y : AffineObject k) (S : Set Y.val.scheme) (_ : IsLocallyClosed S)
      (W : Set Y.val.scheme) (U : Fin n → Y.val.scheme.Opens),
      (∀ i, IsAffineOpen (U i)) →
      Wᶜ = ⋃ i, (U i : Set Y.val.scheme) →
      affineSubsetValue Y S = affineSubsetValue Y (S ∩ W) + affineSubsetValue Y (S \ W) := by
  intro n
  induction n with
  | zero =>
    intro Y S _ W U _ hW
    have hWuniv : W = Set.univ := by
      have : Wᶜ = ∅ := by simpa using hW
      exact Set.compl_empty_iff.mp this
    rw [hWuniv, Set.inter_univ, Set.sdiff_univ, affineSubsetValue_empty, add_zero]
  | succ m ih =>
    intro Y S hS W U hU hW
    let U₀ := U 0
    let W₀ : Set Y.val.scheme := (U₀ : Set Y.val.scheme)ᶜ
    let W' : Set Y.val.scheme := (⋃ j : Fin m, (U j.succ : Set Y.val.scheme))ᶜ
    have hW_eq : W = W₀ ∩ W' := by
      ext x
      have h1 : x ∈ Wᶜ ↔ ∃ i : Fin (m + 1), x ∈ U i := by
        rw [hW, Set.mem_iUnion]
        rfl
      constructor
      · intro hxW
        have hnot : ¬∃ i : Fin (m + 1), x ∈ U i := fun h => h1.mpr h hxW
        exact ⟨fun hx0 => hnot ⟨0, hx0⟩, fun hx' => by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
          exact hnot ⟨j.succ, hj⟩⟩
      · rintro ⟨hx0, hx'⟩
        by_contra hxWc
        obtain ⟨i, hi⟩ := h1.mp hxWc
        refine Fin.cases (fun h0 => hx0 h0) (fun j hj => hx' (Set.mem_iUnion.mpr ⟨j, hj⟩)) i hi
    have hW_closed : IsClosed W := by
      rw [← isOpen_compl_iff, hW]
      exact isOpen_iUnion (fun i => (U i).isOpen)
    have hSW₀ : IsLocallyClosed (S ∩ W₀) := hS.inter U₀.isOpen.isClosed_compl.isLocallyClosed
    have hSdW : IsLocallyClosed (S \ W) := hS.inter hW_closed.isOpen_compl.isLocallyClosed
    have h1 := affineSubsetValue_split_affineOpen Y S hS U₀ (hU 0)
    have h2 := ih Y (S ∩ W₀) hSW₀ W' (fun j => U j.succ) (fun j => hU j.succ) (compl_compl _)
    have h3 := affineSubsetValue_split_affineOpen Y (S \ W) hSdW U₀ (hU 0)
    have heq1 : (S ∩ W₀) ∩ W' = S ∩ W := by rw [hW_eq, Set.inter_assoc]
    have heq2 : (S \ W) ∩ W₀ = (S ∩ W₀) \ W' := by
      ext x
      rw [hW_eq]
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    have heq3 : (S \ W) ∩ (U₀ : Set Y.val.scheme) = S ∩ (U₀ : Set Y.val.scheme) := by
      ext x
      rw [hW_eq]
      simp only [Set.mem_inter_iff, Set.mem_sdiff, W₀, Set.mem_compl_iff]
      tauto
    rw [heq1] at h2
    rw [heq2, heq3] at h3
    rw [h1, h2, h3]
    abel

/-- Splitting `affineSubsetValue Y S` by any closed subset `W` of an affine variety `Y`. -/
theorem affineSubsetValue_split (Y : AffineObject k) (S W : Set Y.val.scheme)
    (hS : IsLocallyClosed S) (hW : IsClosed W) :
    affineSubsetValue Y S = affineSubsetValue Y (S ∩ W) + affineSubsetValue Y (S \ W) := by
  obtain ⟨n, U, hU, hWc⟩ :=
    finite_affine_open_cover_of_isOpen Y.val Wᶜ hW.isOpen_compl
  exact affineSubsetValue_split_aux n Y S hS W U hU hWc

/-- The `LocallyClosedScissorFunction` on an affine variety `Y` valued in `AffineK k`. -/
def affineScissorFunction (Y : AffineObject k) :
    LocallyClosedScissorFunction Y.val.scheme (AffineK k) where
  admissible _ := True
  empty_admissible := trivial
  inter_admissible _ _ := trivial
  sdiff_admissible _ _ := trivial
  closure_admissible _ := trivial
  value := affineSubsetValue Y
  empty := affineSubsetValue_empty Y
  split S W hS _ hW _ := affineSubsetValue_split Y S W hS hW

/-- For an affine variety `A` immersed in an affine variety `Y`, `affineCls A` equals
`affineSubsetValue Y (Set.range f.hom)`. -/
theorem affineCls_eq_affineSubsetValue {Y A : AffineObject k}
    (f : Morphism A.val Y.val) [IsImmersion f.hom] :
    affineCls A = affineSubsetValue Y (Set.range f.hom) := by
  let S := Set.range f.hom
  have hS : IsLocallyClosed S := f.hom.isLocallyClosed_range
  let C : Closeds Y.val.scheme := Closeds.closure S
  let K : Closeds Y.val.scheme := ⟨closure S \ S, isClosed_closure_diff_of_isLocallyClosed hS⟩
  have hincC : IsClosedImmersion (closedInclusion Y.val C).hom :=
    closedInclusion_isClosedImmersion Y.val C
  have hincK : IsClosedImmersion (closedInclusion Y.val K).hom :=
    closedInclusion_isClosedImmersion Y.val K
  let i : Morphism (closedObject Y.val K) (closedObject Y.val C) :=
    immersionLift (closedInclusion Y.val C) (closedInclusion Y.val K) (by
      rw [closedInclusion_range, closedInclusion_range]
      exact Set.sdiff_subset)
  let j : Morphism A.val (closedObject Y.val C) :=
    immersionLift (closedInclusion Y.val C) f (by
      rw [closedInclusion_range]
      exact subset_closure)
  have hi_imm : IsImmersion i.hom := immersionLift_isImmersion _ _ _
  have hj_imm : IsImmersion j.hom := immersionLift_isImmersion _ _ _
  have hr_i : Set.range i.hom = (closedInclusion Y.val C).hom ⁻¹' (K : Set Y.val.scheme) := by
    rw [immersionLift_range, closedInclusion_range]
  have hr_j : Set.range j.hom = (closedInclusion Y.val C).hom ⁻¹' S := by
    rw [immersionLift_range]
  have hcomp : Set.range j.hom = (Set.range i.hom)ᶜ := by
    rw [hr_j, hr_i]
    ext x
    have hx : (closedInclusion Y.val C).hom x ∈ closure S :=
      (closedInclusion_range Y.val C).subset ⟨x, rfl⟩
    change (closedInclusion Y.val C).hom x ∈ S ↔
      ¬((closedInclusion Y.val C).hom x ∈ closure S ∧ (closedInclusion Y.val C).hom x ∉ S)
    exact ⟨fun h h' => h'.2 h, fun h => by_contra fun hn => h ⟨hx, hn⟩⟩
  have hi_cl : IsClosedImmersion i.hom :=
    immersion_closed_of_range i
      (by rw [hr_i]; exact K.isClosed.preimage (closedInclusion Y.val C).hom.continuous)
  have hj_op : IsOpenImmersion j.hom :=
    immersion_open_of_range j (by
      rw [hcomp]
      exact i.hom.isClosedEmbedding.isClosed_range.isOpen_compl)
  have hsc : affineCls (closedAffine Y C) = affineCls (closedAffine Y K) + affineCls A :=
    affineCls_scissor (X := closedAffine Y C) (Y := closedAffine Y K) (Z := A)
      ⟨i, j, hi_cl, hj_op, hcomp⟩
  rw [affineSubsetValue_of_locallyClosed Y S hS]
  exact eq_sub_of_add_eq' hsc.symm

/-- Additivity of `affineCls` for an affine variety `Y` partitioned into finitely many affine
immersed subvarieties. -/
theorem affineCls_finite_immersed_partition (Y : AffineObject k) {ι : Type*} [Fintype ι]
    (A : ι → AffineObject k) (f : ∀ i, Morphism (A i).val Y.val) [∀ i, IsImmersion (f i).hom]
    (hpart : ∀ x : Y.val.scheme, ∃! i, x ∈ Set.range (f i).hom) :
    affineCls Y = ∑ i, affineCls (A i) := by
  have huniv : affineCls Y = affineSubsetValue Y Set.univ := by
    have : IsImmersion (Morphism.id Y.val).hom := inferInstanceAs (IsImmersion (𝟙 Y.val.scheme))
    have hr : Set.range (Morphism.id Y.val).hom = Set.univ := by
      change Set.range (id : Y.val.scheme → Y.val.scheme) = Set.univ
      exact Set.range_id
    rw [← hr]
    exact affineCls_eq_affineSubsetValue (Y := Y) (A := Y) (Morphism.id Y.val)
  have hsum : affineSubsetValue Y Set.univ =
      ∑ i : ι, affineSubsetValue Y (Set.range (f i).hom) :=
    finite_locallyClosed_scissor_partition (affineScissorFunction Y) Finset.univ Set.univ
      (fun i => Set.range (f i).hom) isClosed_univ.isLocallyClosed trivial
      (fun i _ => (f i).hom.isLocallyClosed_range) (fun _ _ => trivial)
      (fun _ _ => Set.subset_univ _)
      (by
        intro i _ j _ hne
        apply Set.disjoint_left.mpr
        intro x hxi hxj
        obtain ⟨l, _, huniq⟩ := hpart x
        exact hne ((huniq i hxi).trans (huniq j hxj).symm))
      (fun x _ => let ⟨i, hi, _⟩ := hpart x; ⟨i, Finset.mem_univ i, hi⟩)
  rw [huniv, hsum]
  apply Finset.sum_congr rfl
  intro i _
  exact (affineCls_eq_affineSubsetValue (f i)).symm

end AffinePresentation

/-! ### Existence, independence, and affine-generator presentation of `K Var_k` -/

section MainResults

variable {k : Type} [Field k]

/-- The sum of the `K k`-classes of the pieces of an `AffinePresentation`. -/
def AffinePresentation.value {X : Object k} (c : AffinePresentation X) : K k :=
  c.presentation.value

/-- The sum of the `AffineK k`-classes of the pieces of an `AffinePresentation`. -/
def AffinePresentation.affineValue {X : Object k} (c : AffinePresentation X) : AffineK k :=
  letI := c.presentation.finite
  ∑ i, affineCls ⟨c.presentation.piece i, c.affine i⟩

/-- The trivial one-piece `AffinePresentation` of an affine variety. -/
def AffinePresentation.trivial (X : Object k) [IsAffine X.scheme] : AffinePresentation X where
  presentation :=
    { index := PUnit
      finite := inferInstance
      piece := fun _ => X
      inclusion := fun _ => Morphism.id X
      immersion := fun _ => inferInstanceAs (IsImmersion (𝟙 X.scheme))
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        simp only [Set.mem_univ, true_iff, Morphism.id_hom]
        exact ⟨PUnit.unit, Set.mem_range.mpr ⟨x, rfl⟩,
          fun y _ => Subsingleton.elim y PUnit.unit⟩ }
  affine := fun _ => inferInstance

/-- Every algebraic variety over a field `k` admits a finite partition into locally closed affine
subvarieties. -/
theorem finite_affine_presentation (X : Object k) : Nonempty (AffinePresentation X) := by
  obtain ⟨n, U, hU, hcov⟩ := AffinePresentation.finite_affine_open_cover X
  choose Y f hf hAff hR using fun i : Fin n =>
    AffinePresentation.affine_closed_piece X (U i) (hU i) (orderedOpenPiece U i)
      (fun _ hz => hz.1) (orderedOpenPiece_closed U i)
  refine ⟨⟨{
    index := Fin n
    finite := inferInstance
    piece := Y
    inclusion := f
    immersion := hf
    contained := fun _ => Set.subset_univ _
    partition := fun x => by
      simpa only [hR, Set.mem_univ, true_iff] using orderedOpenPiece_unique U hcov x }, hAff⟩⟩

/-- A chosen finite affine presentation of a variety `X` over `k`. -/
def defaultAffinePresentation (X : Object k) : AffinePresentation X :=
  Classical.choice (finite_affine_presentation X)

/-- The `K k`-value of any `AffinePresentation X` equals `cls X`. -/
theorem AffinePresentation.value_eq_cls {X : Object k} (c : AffinePresentation X) :
    c.value = cls X :=
  c.presentation.value_eq_cls

/-- Independence of the `K k`-value of an `AffinePresentation X`. -/
theorem AffinePresentation.value_independent {X : Object k} (c d : AffinePresentation X) :
    c.value = d.value :=
  c.presentation.value_independent d.presentation

/-- The common refinement of two `AffinePresentation`s of `X` is again an `AffinePresentation`
of `X` (using separatedness of `X`). -/
def AffinePresentation.commonRefinement {X : Object k}
    (c d : AffinePresentation X) : AffinePresentation X := by
  letI := c.presentation.finite
  letI := d.presentation.finite
  have := c.presentation.immersion
  have := d.presentation.immersion
  have hAffC := c.affine
  have hAffD := d.affine
  refine
    { presentation :=
        { index := c.presentation.index × d.presentation.index
          finite := inferInstance
          piece := fun p =>
            commonImmersionObject (c.presentation.inclusion p.1) (d.presentation.inclusion p.2)
          inclusion := fun p =>
            (c.presentation.inclusion p.1).comp
              (commonImmersionLeft (c.presentation.inclusion p.1) (d.presentation.inclusion p.2))
          immersion := fun p => by
            have := commonImmersionLeft_isImmersion
              (c.presentation.inclusion p.1) (d.presentation.inclusion p.2)
            change IsImmersion ((commonImmersionLeft _ _).hom ≫ (c.presentation.inclusion p.1).hom)
            infer_instance
          contained := fun _ => Set.subset_univ _
          partition := fun x => by
            simp only [Set.mem_univ, true_iff]
            obtain ⟨i, hi, huniq_i⟩ := (c.presentation.partition x).mp (Set.mem_univ x)
            obtain ⟨j, hj, huniq_j⟩ := (d.presentation.partition x).mp (Set.mem_univ x)
            have hrange (p : c.presentation.index × d.presentation.index) :
                x ∈ Set.range ((c.presentation.inclusion p.1).comp
                    (commonImmersionLeft (c.presentation.inclusion p.1)
                      (d.presentation.inclusion p.2))).hom ↔
                  x ∈ Set.range (c.presentation.inclusion p.1).hom ∧
                    x ∈ Set.range (d.presentation.inclusion p.2).hom := by
              change x ∈ Set.range ((c.presentation.inclusion p.1).hom ∘
                (commonImmersionLeft (c.presentation.inclusion p.1)
                  (d.presentation.inclusion p.2)).hom) ↔ _
              rw [Set.range_comp, commonImmersionLeft_range, Set.image_preimage_eq_inter_range,
                Set.inter_comm]
              rfl
            refine ⟨(i, j), (hrange (i, j)).mpr ⟨hi, hj⟩, ?_⟩
            rintro ⟨i', j'⟩ hp'
            obtain ⟨hi', hj'⟩ := (hrange (i', j')).mp hp'
            exact Prod.ext (huniq_i i' hi') (huniq_j j' hj') }
      affine := fun p =>
        commonImmersionObject_isAffine
          (c.presentation.inclusion p.1) (d.presentation.inclusion p.2) }

/-- Push forward an `AffinePresentation X` along an isomorphism `e : Iso X Y`. -/
def AffinePresentation.ofIso {X Y : Object k} (c : AffinePresentation X) (e : Iso X Y) :
    AffinePresentation Y where
  presentation :=
    { index := c.presentation.index
      finite := c.presentation.finite
      piece := c.presentation.piece
      inclusion := fun i => e.toMorphism.comp (c.presentation.inclusion i)
      immersion := fun i => by
        have := c.presentation.immersion i
        change IsImmersion ((c.presentation.inclusion i).hom ≫ e.iso.hom)
        infer_instance
      contained := fun _ => Set.subset_univ _
      partition := fun y => by
        simp only [Set.mem_univ, true_iff]
        have hrange (i : c.presentation.index) :
            y ∈ Set.range (e.toMorphism.comp (c.presentation.inclusion i)).hom ↔
              e.iso.inv y ∈ Set.range (c.presentation.inclusion i).hom := by
          constructor
          · rintro ⟨z, hz⟩
            refine ⟨z, ?_⟩
            have h1 := congrArg e.iso.inv hz
            change e.iso.inv (e.iso.hom ((c.presentation.inclusion i).hom z)) = e.iso.inv y at h1
            have h2 : e.iso.inv (e.iso.hom ((c.presentation.inclusion i).hom z)) =
                (c.presentation.inclusion i).hom z :=
              (Scheme.homeoOfIso e.iso).symm_apply_apply _
            exact h2.symm.trans h1
          · rintro ⟨z, hz⟩
            refine ⟨z, ?_⟩
            change e.iso.hom ((c.presentation.inclusion i).hom z) = y
            rw [hz]
            exact (Scheme.homeoOfIso e.iso).apply_symm_apply y
        obtain ⟨i, hi, huniq⟩ := (c.presentation.partition (e.iso.inv y)).mp (Set.mem_univ _)
        exact ⟨i, (hrange i).mpr hi, fun j hj => huniq j ((hrange j).mp hj)⟩ }
  affine := c.affine

/-- The product of two `AffinePresentation`s is an `AffinePresentation` of the reduced product. -/
def AffinePresentation.product {X Y : Object k}
    (c : AffinePresentation X) (d : AffinePresentation Y) :
    AffinePresentation (Variety.product X Y) := by
  letI := c.presentation.finite
  letI := d.presentation.finite
  have := c.presentation.immersion
  have := d.presentation.immersion
  have := c.affine
  have := d.affine
  exact
    { presentation :=
        { index := c.presentation.index × d.presentation.index
          finite := inferInstance
          piece := fun p => Variety.product (c.presentation.piece p.1) (d.presentation.piece p.2)
          inclusion := fun p =>
            productMap (c.presentation.inclusion p.1) (d.presentation.inclusion p.2)
          immersion := fun p => productMap_immersion _ _
          contained := fun _ => Set.subset_univ _
          partition := fun z => by
            simp only [Set.mem_univ, true_iff]
            obtain ⟨i, hi, huniq_i⟩ :=
              (c.presentation.partition ((productFst X Y).hom z)).mp (Set.mem_univ _)
            obtain ⟨j, hj, huniq_j⟩ :=
              (d.presentation.partition ((productSnd X Y).hom z)).mp (Set.mem_univ _)
            refine ⟨(i, j), by dsimp only; rw [productMap_range]; exact ⟨hi, hj⟩, ?_⟩
            rintro ⟨i', j'⟩ hz'
            rw [productMap_range] at hz'
            exact Prod.ext (huniq_i i' hz'.1) (huniq_j j' hz'.2) }
      affine := fun p =>
        product_isAffine (c.presentation.piece p.1) (d.presentation.piece p.2) }

/-- Combine `AffinePresentation`s of `Y` and `Z` along a closed-open decomposition of `X`. -/
def AffinePresentation.ofClosedOpen {X Y Z : Object k}
    (i : Morphism Y X) (j : Morphism Z X)
    [IsClosedImmersion i.hom] [IsOpenImmersion j.hom]
    (hcomp : Set.range j.hom = (Set.range i.hom)ᶜ)
    (cY : AffinePresentation Y) (cZ : AffinePresentation Z) :
    AffinePresentation X := by
  letI := cY.presentation.finite
  letI := cZ.presentation.finite
  have := cY.presentation.immersion
  have := cZ.presentation.immersion
  exact
    { presentation :=
        { index := cY.presentation.index ⊕ cZ.presentation.index
          finite := inferInstance
          piece := Sum.elim cY.presentation.piece cZ.presentation.piece
          inclusion := fun a => match a with
            | Sum.inl b => i.comp (cY.presentation.inclusion b)
            | Sum.inr c => j.comp (cZ.presentation.inclusion c)
          immersion := fun a => match a with
            | Sum.inl b => by
                change IsImmersion ((cY.presentation.inclusion b).hom ≫ i.hom)
                infer_instance
            | Sum.inr c => by
                change IsImmersion ((cZ.presentation.inclusion c).hom ≫ j.hom)
                infer_instance
          contained := fun _ => Set.subset_univ _
          partition := fun x => by
            simp only [Set.mem_univ, true_iff]
            by_cases hx : x ∈ Set.range i.hom
            · obtain ⟨y, rfl⟩ := hx
              obtain ⟨b, hb, huniq⟩ := (cY.presentation.partition y).mp (Set.mem_univ y)
              refine ⟨Sum.inl b, ?_, ?_⟩
              · obtain ⟨w, hw⟩ := hb
                refine ⟨w, ?_⟩
                change i.hom ((cY.presentation.inclusion b).hom w) = i.hom y
                rw [hw]
              · rintro (b' | c') ⟨w, hw⟩
                · have hwy : (cY.presentation.inclusion b').hom w = y :=
                    i.hom.isEmbedding.injective hw
                  exact congrArg Sum.inl (huniq b' ⟨w, hwy⟩)
                · have hmemj : i.hom y ∈ Set.range j.hom :=
                    ⟨(cZ.presentation.inclusion c').hom w, hw⟩
                  rw [hcomp] at hmemj
                  exact False.elim (hmemj ⟨y, rfl⟩)
            · have hxj : x ∈ Set.range j.hom := by rw [hcomp]; exact hx
              obtain ⟨z, rfl⟩ := hxj
              obtain ⟨c, hc, huniq⟩ := (cZ.presentation.partition z).mp (Set.mem_univ z)
              refine ⟨Sum.inr c, ?_, ?_⟩
              · obtain ⟨w, hw⟩ := hc
                refine ⟨w, ?_⟩
                change j.hom ((cZ.presentation.inclusion c).hom w) = j.hom z
                rw [hw]
              · rintro (b' | c') ⟨w, hw⟩
                · exact False.elim (hx ⟨(cY.presentation.inclusion b').hom w, hw⟩)
                · have hwz : (cZ.presentation.inclusion c').hom w = z :=
                    j.hom.isEmbedding.injective hw
                  exact congrArg Sum.inr (huniq c' ⟨w, hwz⟩) }
      affine := fun a => match a with
        | Sum.inl b => cY.affine b
        | Sum.inr c => cZ.affine c }

/-! #### Generation of `K_+ Var_k` and `K Var_k` by affine varieties -/

/-- Every variety class in the positive Grothendieck semiring `KPlus k` is a finite sum of
classes of affine varieties. -/
theorem clsPlus_eq_sum_affine (X : Object k) :
    ∃ (n : ℕ) (A : Fin n → Object k),
      (∀ i, IsAffine (A i).scheme) ∧ clsPlus X = ∑ i, clsPlus (A i) := by
  obtain ⟨n, U, hU, hcov⟩ := AffinePresentation.finite_affine_open_cover X
  choose A f hf hAff hR using fun i : Fin n =>
    AffinePresentation.affine_closed_piece X (U i) (hU i) (orderedOpenPiece U i)
      (fun _ hz => hz.1) (orderedOpenPiece_closed U i)
  refine ⟨n, A, hAff, ?_⟩
  have htop : clsPlus X = clsPlus (closedObject X ⊤) := by
    have := closedInclusion_isClosedImmersion X ⊤
    have : IsImmersion (Morphism.id X).hom := inferInstanceAs (IsImmersion (𝟙 X.scheme))
    exact clsPlus_immersed_eq (Morphism.id X) (closedInclusion X ⊤)
      (by rw [closedInclusion_range]; exact Set.range_id)
  rw [htop, AffinePresentation.clsPlus_orderedOpenCover_aux n X ⊤ U (fun x _ => hcov x)]
  apply Finset.sum_congr rfl
  intro i _
  have := hf i
  have := locallyClosedInclusion_isImmersion X _
    ((⊤ : Closeds X.scheme).isClosed.isLocallyClosed.inter
      (AffinePresentation.orderedOpenPiece_isLocallyClosed U i))
  exact clsPlus_immersed_eq _ (f i) (by
    rw [locallyClosedInclusion_range, hR i]
    exact Set.univ_inter _)

/-- Every variety class in the Grothendieck ring `K k` is a finite sum of classes of affine
varieties. -/
theorem cls_eq_sum_affine (X : Object k) :
    ∃ (n : ℕ) (A : Fin n → Object k),
      (∀ i, IsAffine (A i).scheme) ∧ cls X = ∑ i, cls (A i) := by
  obtain ⟨n, A, hAff, hsum⟩ := clsPlus_eq_sum_affine X
  refine ⟨n, A, hAff, ?_⟩
  have := congrArg (completionHom k) hsum
  simpa only [completionHom_clsPlus, map_sum] using this

/-- Two semiring homomorphisms out of `KPlus k` agree as soon as they agree on all affine
varieties. -/
theorem homPlus_ext_affine {R : Type*} [CommSemiring R] {F G : KPlus k →+* R}
    (h : ∀ X : Object k, IsAffine X.scheme → F (clsPlus X) = G (clsPlus X)) : F = G := by
  apply homPlus_ext
  intro X
  obtain ⟨n, A, hAff, hsum⟩ := clsPlus_eq_sum_affine X
  rw [hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h (A i) (hAff i))

/-- Two ring homomorphisms out of `K k` agree as soon as they agree on all affine varieties. -/
theorem hom_ext_affine {R : Type*} [CommRing R] {F G : K k →+* R}
    (h : ∀ X : Object k, IsAffine X.scheme → F (cls X) = G (cls X)) : F = G := by
  apply hom_ext
  intro X
  obtain ⟨n, A, hAff, hsum⟩ := cls_eq_sum_affine X
  rw [hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h (A i) (hAff i))

/-- Every element of `KPlus k` is a finite sum of classes of affine varieties. -/
theorem exists_eq_sum_affine_KPlus (a : KPlus k) :
    ∃ (n : ℕ) (A : Fin n → Object k),
      (∀ i, IsAffine (A i).scheme) ∧ a = ∑ i, clsPlus (A i) := by
  obtain ⟨p, rfl⟩ := (PositiveGrothendieck.congruence (presentation k)).mk'_surjective a
  induction p using MvPolynomial.induction_on with
  | C m =>
    refine ⟨m, fun _ => pointObject k, fun _ => pointObject_isAffine k, ?_⟩
    have hm : MvPolynomial.C m = (m : MvPolynomial (Object k) ℕ) := map_natCast MvPolynomial.C m
    change PositiveGrothendieck.quotientHom (presentation k) (MvPolynomial.C m) = _
    rw [hm, map_natCast]
    simp [clsPlus_pointObject]
  | add p q ihp ihq =>
    obtain ⟨n₁, A₁, hA₁, hp⟩ := ihp
    obtain ⟨n₂, A₂, hA₂, hq⟩ := ihq
    refine ⟨n₁ + n₂, Fin.append A₁ A₂, fun i => ?_, ?_⟩
    · exact Fin.addCases (fun j => by simpa only [Fin.append_left] using hA₁ j)
        (fun j => by simpa only [Fin.append_right] using hA₂ j) i
    · rw [map_add, hp, hq, Fin.sum_univ_add]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
      · simp [Fin.append_left]
      · simp [Fin.append_right]
  | mul_X p X ihp =>
    obtain ⟨n₁, A₁, hA₁, hp⟩ := ihp
    obtain ⟨n₂, A₂, hA₂, hX⟩ := clsPlus_eq_sum_affine X
    let e : Fin (n₁ * n₂) ≃ Fin n₁ × Fin n₂ := finProdFinEquiv.symm
    refine ⟨n₁ * n₂, fun t => Variety.product (A₁ (e t).1) (A₂ (e t).2),
      fun t => @product_isAffine k _ _ _ (hA₁ (e t).1) (hA₂ (e t).2), ?_⟩
    rw [map_mul, hp]
    change (∑ i, clsPlus (A₁ i)) * clsPlus X = _
    rw [hX, Finset.sum_mul_sum]
    calc
      ∑ i : Fin n₁, ∑ j : Fin n₂, clsPlus (A₁ i) * clsPlus (A₂ j)
          = ∑ q : Fin n₁ × Fin n₂, clsPlus (Variety.product (A₁ q.1) (A₂ q.2)) := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact (clsPlus_product (A₁ i) (A₂ j)).symm
      _ = ∑ t : Fin (n₁ * n₂), clsPlus (Variety.product (A₁ (e t).1) (A₂ (e t).2)) :=
            (Equiv.sum_comp e _).symm

/-- The classes of affine varieties generate `K Var_k` as an additive group. -/
theorem addSubgroup_closure_affine_eq_top (k : Type) [Field k] :
    AddSubgroup.closure {z : K k | ∃ X : Object k, IsAffine X.scheme ∧ z = cls X} = ⊤ := by
  let H : AddSubgroup (K k) :=
    AddSubgroup.closure {z : K k | ∃ X : Object k, IsAffine X.scheme ∧ z = cls X}
  have hof : ∀ a : KPlus k, completionHom k a ∈ H := fun a => by
    obtain ⟨n, A, hA, rfl⟩ := exists_eq_sum_affine_KPlus a
    rw [map_sum]
    exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨A i, hA i, rfl⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  exact H.sub_mem (hof a) (hof b)

/-- The classes of affine varieties generate `K Var_k` as a ring. -/
theorem subring_closure_affine_eq_top (k : Type) [Field k] :
    Subring.closure {z : K k | ∃ X : Object k, IsAffine X.scheme ∧ z = cls X} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hle :
      AddSubgroup.closure {z : K k | ∃ X : Object k, IsAffine X.scheme ∧ z = cls X} ≤
        (Subring.closure {z : K k | ∃ X : Object k, IsAffine X.scheme ∧ z = cls X}).toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    exact Subring.subset_closure
  have hz : z ∈ AddSubgroup.closure {z : K k | ∃ X : Object k, IsAffine X.scheme ∧ z = cls X} := by
    rw [addSubgroup_closure_affine_eq_top k]
    trivial
  exact hle hz

/-! #### Independence of `AffinePresentation.affineValue` and the equivalence `AffineK k ≃+* K k` -/

/-- Any two finite affine presentations of a variety `X` over `k` have the same sum of classes
already in `AffineK k`. -/
theorem AffinePresentation.affineValue_independent {X : Object k}
    (c d : AffinePresentation X) : c.affineValue = d.affineValue := by
  let _ := c.presentation.finite
  let _ := d.presentation.finite
  have := c.presentation.immersion
  have := d.presentation.immersion
  have := c.affine
  have := d.affine
  let P : c.presentation.index → d.presentation.index → AffineObject k := fun i j =>
    ⟨commonImmersionObject (c.presentation.inclusion i) (d.presentation.inclusion j),
      commonImmersionObject_isAffine (c.presentation.inclusion i) (d.presentation.inclusion j)⟩
  have hc (i : c.presentation.index) :
      affineCls ⟨c.presentation.piece i, c.affine i⟩ = ∑ j, affineCls (P i j) := by
    have : ∀ j, IsImmersion
        (commonImmersionLeft (c.presentation.inclusion i) (d.presentation.inclusion j)).hom :=
      fun j => commonImmersionLeft_isImmersion _ _
    apply AffinePresentation.affineCls_finite_immersed_partition
      ⟨c.presentation.piece i, c.affine i⟩ (P i)
      (fun j => commonImmersionLeft (c.presentation.inclusion i) (d.presentation.inclusion j))
    intro x
    obtain ⟨j, hj, huniq⟩ :=
      (d.presentation.partition ((c.presentation.inclusion i).hom x)).mp (Set.mem_univ _)
    have he (l : d.presentation.index) :
        x ∈ Set.range (commonImmersionLeft (c.presentation.inclusion i)
            (d.presentation.inclusion l)).hom ↔
          (c.presentation.inclusion i).hom x ∈ Set.range (d.presentation.inclusion l).hom := by
      rw [commonImmersionLeft_range]
      rfl
    exact ⟨j, (he j).mpr hj, fun l hl => huniq l ((he l).mp hl)⟩
  have hd (j : d.presentation.index) :
      affineCls ⟨d.presentation.piece j, d.affine j⟩ = ∑ i, affineCls (P i j) := by
    have : ∀ i, IsImmersion
        (commonImmersionRight (c.presentation.inclusion i) (d.presentation.inclusion j)).hom :=
      fun i => commonImmersionRight_isImmersion _ _
    apply AffinePresentation.affineCls_finite_immersed_partition
      ⟨d.presentation.piece j, d.affine j⟩ (fun i => P i j)
      (fun i => commonImmersionRight (c.presentation.inclusion i) (d.presentation.inclusion j))
    intro y
    obtain ⟨i, hi, huniq⟩ :=
      (c.presentation.partition ((d.presentation.inclusion j).hom y)).mp (Set.mem_univ _)
    have he (l : c.presentation.index) :
        y ∈ Set.range (commonImmersionRight (c.presentation.inclusion l)
            (d.presentation.inclusion j)).hom ↔
          (d.presentation.inclusion j).hom y ∈ Set.range (c.presentation.inclusion l).hom := by
      rw [commonImmersionRight_range]
      rfl
    exact ⟨i, (he i).mpr hi, fun l hl => huniq l ((he l).mp hl)⟩
  change (∑ i, affineCls ⟨c.presentation.piece i, c.affine i⟩) =
    ∑ j, affineCls ⟨d.presentation.piece j, d.affine j⟩
  simp_rw [hc, hd]
  exact Finset.sum_comm

/-- The inverse ring homomorphism `K k →+* AffineK k`, sending each variety class `[X]` to the
sum of the affine classes of any finite affine presentation of `X`. -/
def toAffineK (k : Type) [Field k] : K k →+* AffineK k :=
  lift
    { toFun := fun X => (defaultAffinePresentation X).affineValue
      iso := fun {X Y} e => by
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation Y)
          ((defaultAffinePresentation X).ofIso e)]
        rfl
      empty := by
        have := emptyObject_isAffine k
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation (emptyObject k))
          (AffinePresentation.trivial (emptyObject k))]
        change ∑ _ : PUnit, affineCls (affineEmptyObject k) = 0
        simp
      unit := by
        have := pointObject_isAffine k
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation (pointObject k))
          (AffinePresentation.trivial (pointObject k))]
        change ∑ _ : PUnit, affineCls (affinePointObject k) = 1
        simp
      product := fun X Y => by
        let c := defaultAffinePresentation X
        let d := defaultAffinePresentation Y
        let _ := c.presentation.finite
        let _ := d.presentation.finite
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation (product X Y))
          (c.product d)]
        change ∑ p : c.presentation.index × d.presentation.index,
            affineCls (affineProduct ⟨c.presentation.piece p.1, c.affine p.1⟩
              ⟨d.presentation.piece p.2, d.affine p.2⟩) =
          (∑ i, affineCls ⟨c.presentation.piece i, c.affine i⟩) *
            (∑ j, affineCls ⟨d.presentation.piece j, d.affine j⟩)
        simp_rw [affineCls_product]
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      scissor := fun {X Y Z} h => by
        obtain ⟨i, j, hi, hj, hcomp⟩ := h
        let cY := defaultAffinePresentation Y
        let cZ := defaultAffinePresentation Z
        let _ := cY.presentation.finite
        let _ := cZ.presentation.finite
        rw [AffinePresentation.affineValue_independent (defaultAffinePresentation X)
          (AffinePresentation.ofClosedOpen i j hcomp cY cZ)]
        change ∑ a : cY.presentation.index ⊕ cZ.presentation.index, _ = _
        rw [Fintype.sum_sum_type]
        rfl }

/-- For any finite affine presentation `c` of `X`, `toAffineK k (cls X) = c.affineValue`. -/
theorem toAffineK_cls_eq_affineValue {X : Object k} (c : AffinePresentation X) :
    toAffineK k (cls X) = c.affineValue := by
  rw [toAffineK, lift_cls]
  exact AffinePresentation.affineValue_independent _ c

@[simp]
theorem toAffineK_cls_affine (X : AffineObject k) :
    toAffineK k (cls X.val) = affineCls X := by
  have := X.property
  rw [toAffineK_cls_eq_affineValue (AffinePresentation.trivial X.val)]
  change ∑ _ : PUnit, affineCls X = affineCls X
  simp

/-- The Grothendieck ring `AffineK k` presented by affine varieties with affine closed-open
scissors is canonically isomorphic to `K Var_k`. -/
def affineRingEquiv (k : Type) [Field k] : AffineK k ≃+* K k where
  toFun := ofAffineK k
  invFun := toAffineK k
  left_inv x := by
    have hcomp : (toAffineK k).comp (ofAffineK k) = RingHom.id (AffineK k) := by
      apply affineHom_ext
      intro X
      simp
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    have hcomp : (ofAffineK k).comp (toAffineK k) = RingHom.id (K k) := by
      apply hom_ext_affine
      intro X hX
      have h := toAffineK_cls_affine ⟨X, hX⟩
      simp [h]
    exact DFunLike.congr_fun hcomp x
  map_mul' := (ofAffineK k).map_mul
  map_add' := (ofAffineK k).map_add

@[simp]
theorem affineRingEquiv_affineCls (X : AffineObject k) :
    affineRingEquiv k (affineCls X) = cls X.val :=
  ofAffineK_affineCls X

theorem affineRingEquiv_symm_cls {X : Object k} (c : AffinePresentation X) :
    (affineRingEquiv k).symm (cls X) = c.affineValue :=
  toAffineK_cls_eq_affineValue c

end MainResults

end Variety

end MotivicMilnor.Section3
