import MilnorSection4.PuiseuxEuler
import Section4.UngradedResidueClasses
import Section5.LiftDimensionInduction

/-!
# Section 4 · T-convex categories over `puR` and model transfer from generalized-Euler

Formalization of the opening of Section 4.1 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

## Contents

1. **General category wrappers** (`MotivicMilnor.Section4.ModelTransfer`):
   Category structures `VFCat`, `VFTotalCat`, `RVCat`, `RVTotalCat`, `RVAtMostCat`,
   `RESGradedCat`, `RESCat` over any two-sorted structure `M` and parameter substructure `S`,
   whose objects are generalized-Euler's `FieldObject`, `VFObject`, `RVObject`, `RVTaggedObject`,
   residue `RVObject`, and finite-valued `RVFamily`, and whose morphisms are `S`-definable
   bijections.
2. **Paper's categories and Grothendieck semirings/rings over `puR`** (`MotivicMilnor.Section4`):
   `TVF k`, `TVFStar`, `TRV k`, `TRVAtMost k`, `TRVStar`, `TRESGraded k`, `TRES`, together with
   their Grothendieck semirings, filtrations, blowup congruences `isp`, and Grothendieck rings,
   formulated in the two-sorted `L_RCF^RV`-structure `realPuiseuxTCVFStructure` of
   `OrderedPuiseux.lean` with all parameters allowed (`realPuiseuxOrdFullBase`).
3. **Definitional-extension invariance on `puR`**:
   Proof that `SortedDefinableOver realPuiseuxTCVFStructure A D ↔
   SortedDefinableOver realPuiseuxUnivTCVFStructure A D` for every parameter set `A` and every
   set `D`, yielding strict category equivalences and semiring/ring isomorphisms between the
   `orderedFieldLanguage` and `rcfUnivLanguage` presentations of `puR`.
4. **Elementary restriction and extension** (`d ↪ₑ c` with `B = e(d)`):
   Every set definable over `B` in `c` is the unique extension of its restriction (trace) on `d`,
   and every `d`-definable set extends canonically to a `B`-definable set in `c` whose trace on
   `e(d)` is its image; the same holds for definable bijections (graphs), compatibly with
   products, disjoint unions, lifting `𝕃`, and every object condition of generalized-Euler's
   categories (`vfDimension`, `FieldObject.finiteFibers`, `RVObject.finiteFibers`,
   `RVObject.nonzero`, `RVObject.IsResidue`, `RVFamily.HasFiniteValues`, `DegreeAtMost`).
5. **Category equivalences, Grothendieck isomorphisms, and transferred integration/Euler
   characteristics on `puR`**:
   Under the same hypotheses as `realPuiseux_generalized_euler_fullBase`, equivalences of
   categories between `TVF[k]`, `TRV[k]`, `TRV[≤k]`, `TRES[k]`, `TRES` and generalized-Euler's
   categories over `B` in `c`, ring/semiring isomorphisms of all Grothendieck semirings and
   rings, and transfer of `∫₊ : K₊ TVF[k] ≃+ K₊ TRV[≤k]/isp`, `∫₊ : K₊ TVF_* ≃+* K₊ TRV[*]/isp`,
   `∫ : K TVF_* ≃+* K TRV[*]/(1_K + [P])`, `∫^G : K TVF_* ≃+* ℤ^{(2)}[X]`, and the two unique
   Euler characteristics `∫^R_g, ∫^R_b : K TVF_* →+* ℤ` directly to `puR`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-! ### Part 1: Category wrappers for generalized-Euler's definable categories -/

namespace ModelTransfer

universe z

section CategoryWrappers

variable {L : FirstOrder.Language.{0, 0}} {E : Type} {X : TCsort → Type 0}
variable (M : SortedStructure L E X) (S : SortedSubstructure M)

/-! #### 1A. `VF[k]` and `VF_*` categories -/

/-- Wrapper giving `FieldObject M S k` a `CategoryTheory.SmallCategory` instance whose morphisms
are `S`-definable bijections. -/
structure VFCat [TopologicalSpace (X .vf)] (k : ℕ) where
  obj : FieldObject M S k

/-- Wrapper giving `VFObject M S` (`Σ k, FieldObject M S k`) a `CategoryTheory.SmallCategory`
instance whose morphisms are `S`-definable bijections. -/
structure VFTotalCat [TopologicalSpace (X .vf)] where
  obj : VFObject M S

/-- A definable bijection between two mixed definable sets over `S`. -/
structure MixedDefBij {V W : TCsort → Type}
    (A : Set (SortedAssignment X V)) (B : Set (SortedAssignment X W)) where
  equiv : A ≃ B
  graph : DefinableRelation M S.carrier (fun a b => ∃ ha : a ∈ A, (equiv ⟨a, ha⟩).val = b)

@[ext]
theorem MixedDefBij.ext {V W : TCsort → Type}
    {A : Set (SortedAssignment X V)} {B : Set (SortedAssignment X W)}
    {f g : MixedDefBij M S A B} (h : ∀ x, f.equiv x = g.equiv x) : f = g := by
  cases f; cases g
  congr
  exact Equiv.ext h

def MixedDefBij.refl {V : TCsort → Type} [Finite (V .vf)] [Finite (V .rv)]
    {A : Set (SortedAssignment X V)} (hA : SortedDefinableOver M S.carrier A) :
    MixedDefBij M S A A where
  equiv := Equiv.refl A
  graph := (DefinableRelation.diagonal.inter_left hA).congr
    (fun _ _ => ⟨fun ⟨h, ha⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨h, ha⟩⟩)

def MixedDefBij.symm {V W : TCsort → Type}
    {A : Set (SortedAssignment X V)} {B : Set (SortedAssignment X W)}
    (f : MixedDefBij M S A B) : MixedDefBij M S B A where
  equiv := f.equiv.symm
  graph := f.graph.transpose.congr fun b a => by
    constructor
    · rintro ⟨ha, eq⟩
      have hb : b ∈ B := eq ▸ (f.equiv ⟨a, ha⟩).property
      have hEq : f.equiv ⟨a, ha⟩ = ⟨b, hb⟩ := Subtype.ext eq
      exact ⟨hb, congrArg Subtype.val (f.equiv.symm_apply_eq.2 hEq.symm)⟩
    · rintro ⟨hb, eq⟩
      have ha : a ∈ A := eq ▸ (f.equiv.symm ⟨b, hb⟩).property
      have hEq : f.equiv.symm ⟨b, hb⟩ = ⟨a, ha⟩ := Subtype.ext eq
      exact ⟨ha, congrArg Subtype.val (f.equiv.symm_apply_eq.1 hEq).symm⟩

def MixedDefBij.trans {V W Y : TCsort → Type} [Finite (W .vf)] [Finite (W .rv)]
    {A : Set (SortedAssignment X V)} {B : Set (SortedAssignment X W)}
    {C : Set (SortedAssignment X Y)}
    (f : MixedDefBij M S A B) (g : MixedDefBij M S B C) : MixedDefBij M S A C where
  equiv := f.equiv.trans g.equiv
  graph := (f.graph.comp g.graph).congr fun a c => by
    constructor
    · rintro ⟨b, ⟨ha, eab⟩, hb, ebc⟩
      have eq : f.equiv ⟨a, ha⟩ = ⟨b, hb⟩ := Subtype.ext eab
      refine ⟨ha, ?_⟩
      change (g.equiv (f.equiv ⟨a, ha⟩)).val = c
      rw [eq]; exact ebc
    · rintro ⟨ha, eq⟩
      exact ⟨(f.equiv ⟨a, ha⟩).val, ⟨ha, rfl⟩, (f.equiv ⟨a, ha⟩).property, eq⟩

instance [TopologicalSpace (X .vf)] (k : ℕ) : SmallCategory (VFCat M S k) where
  Hom A B := MixedDefBij M S A.obj.carrier B.obj.carrier
  id A := MixedDefBij.refl M S A.obj.definable
  comp f g := f.trans M S g
  id_comp _ := MixedDefBij.ext M S (fun _ => rfl)
  comp_id _ := MixedDefBij.ext M S (fun _ => rfl)
  assoc _ _ _ := MixedDefBij.ext M S (fun _ => rfl)

instance [TopologicalSpace (X .vf)] : SmallCategory (VFTotalCat M S) where
  Hom A B := MixedDefBij M S A.obj.2.carrier B.obj.2.carrier
  id A := MixedDefBij.refl M S A.obj.2.definable
  comp f g := f.trans M S g
  id_comp _ := MixedDefBij.ext M S (fun _ => rfl)
  comp_id _ := MixedDefBij.ext M S (fun _ => rfl)
  assoc _ _ _ := MixedDefBij.ext M S (fun _ => rfl)

/-- Every morphism in `VFCat M S k` is an isomorphism. -/
def VFCat.isoOfHom [TopologicalSpace (X .vf)] {k : ℕ} {A B : VFCat M S k} (f : A ⟶ B) : A ≅ B where
  hom := f
  inv := f.symm M S
  hom_inv_id := MixedDefBij.ext M S (fun x => f.equiv.symm_apply_apply x)
  inv_hom_id := MixedDefBij.ext M S (fun x => f.equiv.apply_symm_apply x)

/-- Isomorphism in `VFCat M S k` coincides with `MixedDefinablyEquivalent`. -/
theorem VFCat.nonempty_iso_iff [TopologicalSpace (X .vf)] {k : ℕ} (A B : VFCat M S k) :
    Nonempty (A ≅ B) ↔ MixedDefinablyEquivalent M S A.obj.carrier B.obj.carrier :=
  ⟨fun ⟨i⟩ => ⟨i.hom.equiv, i.hom.graph⟩, fun ⟨e, he⟩ => ⟨VFCat.isoOfHom M S ⟨e, he⟩⟩⟩

/-- Isomorphism in `VFTotalCat M S` coincides with `MixedDefinablyEquivalent`. -/
theorem VFTotalCat.nonempty_iso_iff [TopologicalSpace (X .vf)] (A B : VFTotalCat M S) :
    Nonempty (A ≅ B) ↔ MixedDefinablyEquivalent M S A.obj.2.carrier B.obj.2.carrier :=
  ⟨fun ⟨i⟩ => ⟨i.hom.equiv, i.hom.graph⟩, fun ⟨e, he⟩ =>
    ⟨{ hom := ⟨e, he⟩
       inv := MixedDefBij.symm M S ⟨e, he⟩
       hom_inv_id := MixedDefBij.ext M S (fun x => e.symm_apply_apply x)
       inv_hom_id := MixedDefBij.ext M S (fun x => e.apply_symm_apply x) }⟩⟩

/-! #### 1B. `RV[k]`, `RV[*]`, `RV[≤k]`, `RES[k]`, and `RES` categories -/

/-- A definable bijection between two RV definable sets over `S`. -/
structure RVDefBij {I J : Type} (U : Set (I → X .rv)) (V : Set (J → X .rv)) where
  equiv : U ≃ V
  graph : SortedDefinableOver M S.carrier (rvGraph (fun x => (equiv x).val))

@[ext]
theorem RVDefBij.ext {I J : Type} {U : Set (I → X .rv)} {V : Set (J → X .rv)}
    {f g : RVDefBij M S U V} (h : ∀ x, f.equiv x = g.equiv x) : f = g := by
  cases f; cases g
  congr
  exact Equiv.ext h

def RVDefBij.refl {I : Type} [Finite I] {U : Set (I → X .rv)} (hU : isRVSet M S U) :
    RVDefBij M S U U where
  equiv := Equiv.refl U
  graph := by
    let W := RVVariables (I ⊕ I)
    have hD := hU.pullback_relabel (W := W) (fun s => match s with | .vf => PEmpty.elim | .rv => Sum.inl)
    have hEq := SortedDefinableOver.iInter (fun i : I =>
      SortedDefinableOver.coordinate_eq (M := M) (A := S.carrier) (Var := W) .rv (.inl i) (.inr i))
    convert hD.inter hEq using 1
    ext a
    simp only [rvGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨?_, fun i => (congrFun hx i).symm.trans (congrFun hy i)⟩
      change a .rv ∘ Sum.inl ∈ U
      exact hx ▸ x.property
    · rintro ⟨hmem, heq⟩
      exact ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, funext heq⟩

def RVDefBij.symm {I J : Type} {U : Set (I → X .rv)} {V : Set (J → X .rv)}
    (f : RVDefBij M S U V) : RVDefBij M S V U where
  equiv := f.equiv.symm
  graph := definable_rvGraph_inverse f.equiv f.graph

def RVDefBij.trans {I J K : Type} [Finite J]
    {U : Set (I → X .rv)} {V : Set (J → X .rv)} {W : Set (K → X .rv)}
    (f : RVDefBij M S U V) (g : RVDefBij M S V W) : RVDefBij M S U W where
  equiv := f.equiv.trans g.equiv
  graph := definable_rvGraph_comp f.equiv g.equiv f.graph g.graph

/-- Wrapper giving `RVObject M S k` a `SmallCategory` instance (definable bijections of carriers). -/
structure RVCat (k : ℕ) where
  obj : RVObject M S k

instance (k : ℕ) : SmallCategory (RVCat M S k) where
  Hom U V := RVDefBij M S U.obj.carrier V.obj.carrier
  id U := RVDefBij.refl M S U.obj.definable
  comp f g := f.trans M S g
  id_comp _ := RVDefBij.ext M S (fun _ => rfl)
  comp_id _ := RVDefBij.ext M S (fun _ => rfl)
  assoc _ _ _ := RVDefBij.ext M S (fun _ => rfl)

theorem RVCat.nonempty_iso_iff {k : ℕ} (U V : RVCat M S k) :
    Nonempty (U ≅ V) ↔ U.obj.Isomorphic M S V.obj :=
  ⟨fun ⟨i⟩ => ⟨i.hom.equiv, i.hom.graph⟩, fun ⟨e, he⟩ =>
    ⟨{ hom := ⟨e, he⟩
       inv := RVDefBij.symm M S ⟨e, he⟩
       hom_inv_id := RVDefBij.ext M S (fun x => e.symm_apply_apply x)
       inv_hom_id := RVDefBij.ext M S (fun x => e.apply_symm_apply x) }⟩⟩

/-- A definable bijection between two tagged RV families over `S`. -/
structure RVFamilyDefBij (A B : RVFamily M S) where
  equiv : A.Points ≃ B.Points
  graph : ∀ i j, isRVSet M S (RVFamily.graphPiece A B equiv i j)

@[ext]
theorem RVFamilyDefBij.ext {A B : RVFamily M S} {f g : RVFamilyDefBij M S A B}
    (h : ∀ x, f.equiv x = g.equiv x) : f = g := by
  cases f; cases g
  congr
  exact Equiv.ext h

def RVFamilyDefBij.refl (A : RVFamily M S) : RVFamilyDefBij M S A A where
  equiv := Equiv.refl A.Points
  graph i j := by
    by_cases h : i = j
    · subst j
      have hg := (RVDefBij.refl M S (A.definable i)).graph
      unfold isRVSet
      convert hg using 1
      ext a
      simp only [RVFamily.graphPiece, rvGraph, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, y, hx, hy, hxy⟩
        have hxy' : x = y := (Sigma.mk.inj_iff.mp hxy).2.eq
        exact ⟨x, hx, hxy' ▸ hy⟩
      · rintro ⟨x, hx, hy⟩
        exact ⟨x, x, hx, hy, rfl⟩
    · have hemp : RVFamily.graphPiece A A (Equiv.refl _) i j = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, _, hxy⟩ => h (congrArg Sigma.fst hxy)
      rw [hemp]
      exact ⟨.falsum, fun _ => Iff.rfl⟩

def RVFamilyDefBij.symm {A B : RVFamily M S} (f : RVFamilyDefBij M S A B) :
    RVFamilyDefBij M S B A where
  equiv := f.equiv.symm
  graph := RVFamily.inverse_graph A B f.equiv f.graph

def RVFamilyDefBij.trans {A B C : RVFamily M S}
    (f : RVFamilyDefBij M S A B) (g : RVFamilyDefBij M S B C) :
    RVFamilyDefBij M S A C where
  equiv := f.equiv.trans g.equiv
  graph i k := by
    let via (j : B.Tag) := {w : A.Coord i ⊕ C.Coord k → X .rv |
      ∃ y : B.Coord j → X .rv,
        Sum.elim (w ∘ Sum.inl) y ∈ RVFamily.graphPiece A B f.equiv i j ∧
        Sum.elim y (w ∘ Sum.inr) ∈ RVFamily.graphPiece B C g.equiv j k}
    have defVia (j : B.Tag) : isRVSet M S (via j) := by
      let W := AddRVCoordinates (RVVariables (A.Coord i ⊕ C.Coord k)) (B.Coord j)
      have h1 : SortedDefinableOver M S.carrier
          {a : ∀ s, W s → X s |
            a .rv ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∈ RVFamily.graphPiece A B f.equiv i j} :=
        (f.graph i j).pullback_relabel (W := W)
          (fun s => match s with | .vf => PEmpty.elim | .rv => Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
      have h2 : SortedDefinableOver M S.carrier
          {a : ∀ s, W s → X s |
            a .rv ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) ∈ RVFamily.graphPiece B C g.equiv j k} :=
        (g.graph j k).pullback_relabel (W := W)
          (fun s => match s with | .vf => PEmpty.elim | .rv => Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
      have hproj := SortedDefinableOver.project_rv_coordinates (h1.inter h2)
      unfold isRVSet
      convert hproj using 1
      ext a
      simp only [via, Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine exists_congr fun y => ?_
      have e1 : Sum.elim (a .rv) y ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr =
          Sum.elim (a .rv ∘ Sum.inl) y := by
        funext t; cases t <;> rfl
      have e2 : Sum.elim (a .rv) y ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) =
          Sum.elim y (a .rv ∘ Sum.inr) := by
        funext t; cases t <;> rfl
      change (Sum.elim (a .rv ∘ Sum.inl) y ∈ RVFamily.graphPiece A B f.equiv i j ∧
        Sum.elim y (a .rv ∘ Sum.inr) ∈ RVFamily.graphPiece B C g.equiv j k) ↔
        (Sum.elim (a .rv) y ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∈ RVFamily.graphPiece A B f.equiv i j ∧
        Sum.elim (a .rv) y ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) ∈ RVFamily.graphPiece B C g.equiv j k)
      rw [e1, e2]
    have eq : RVFamily.graphPiece A C (f.equiv.trans g.equiv) i k = ⋃ j, via j := by
      ext w; rw [Set.mem_iUnion]; constructor
      · rintro ⟨x, z, hx, hz, h⟩
        let y := f.equiv ⟨i, x⟩
        exact ⟨y.1, y.2.val, ⟨x, y.2, hx, rfl, rfl⟩, y.2, z, rfl, hz, h⟩
      · rintro ⟨j, p, ⟨x, y, hx, hy, hf'⟩, y', z, hy', hz, hg'⟩
        have hEq : y = y' := Subtype.ext (hy.trans hy'.symm)
        exact ⟨x, z, hx, hz, (congrArg g.equiv hf').trans (hEq.symm ▸ hg')⟩
    rw [eq]
    have hU := SortedDefinableOver.iUnion defVia
    unfold isRVSet
    convert hU using 1
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]

/-- Degree-preserving definable bijection between two tagged graded RV objects (`RV[*]`). -/
structure RVTaggedDefBij (U V : RVTaggedObject M S) extends
    RVFamilyDefBij M S (taggedGradedFamily M S U.2) (taggedGradedFamily M S V.2) where
  preserve_deg : ∀ x, (V.2 (equiv x).1).1 = (U.2 x.1).1

@[ext]
theorem RVTaggedDefBij.ext {U V : RVTaggedObject M S} {f g : RVTaggedDefBij M S U V}
    (h : ∀ x, f.equiv x = g.equiv x) : f = g := by
  cases f; cases g
  congr
  exact RVFamilyDefBij.ext M S h

/-- Wrapper giving `RVTaggedObject M S` (`RV[*]`) a `SmallCategory` instance. -/
structure RVTotalCat where
  obj : RVTaggedObject M S

instance : SmallCategory (RVTotalCat M S) where
  Hom U V := RVTaggedDefBij M S U.obj V.obj
  id _ := ⟨RVFamilyDefBij.refl M S _, fun _ => rfl⟩
  comp f g :=
    ⟨f.toRVFamilyDefBij.trans M S g.toRVFamilyDefBij,
      fun x => (g.preserve_deg (f.equiv x)).trans (f.preserve_deg x)⟩
  id_comp _ := RVTaggedDefBij.ext M S (fun _ => rfl)
  comp_id _ := RVTaggedDefBij.ext M S (fun _ => rfl)
  assoc _ _ _ := RVTaggedDefBij.ext M S (fun _ => rfl)

theorem RVTotalCat.nonempty_iso_iff (U V : RVTotalCat M S) :
    Nonempty (U ≅ V) ↔ U.obj.Iso V.obj := by
  constructor
  · rintro ⟨i⟩
    exact ⟨i.hom.equiv, i.hom.preserve_deg, i.hom.graph⟩
  · rintro ⟨e, hdeg, hgr⟩
    let f : RVTaggedDefBij M S U.obj V.obj := ⟨⟨e, hgr⟩, hdeg⟩
    let finv : RVTaggedDefBij M S V.obj U.obj :=
      ⟨(RVFamilyDefBij.symm M S ⟨e, hgr⟩), fun y => by
        change (U.obj.2 (e.symm y).1).1 = (V.obj.2 y.1).1
        have h := hdeg (e.symm y)
        rw [e.apply_symm_apply] at h
        exact h.symm⟩
    exact ⟨{ hom := f
             inv := finv
             hom_inv_id := RVTaggedDefBij.ext M S (fun x => e.symm_apply_apply x)
             inv_hom_id := RVTaggedDefBij.ext M S (fun x => e.apply_symm_apply x) }⟩

/-- Wrapper giving `RV[≤k]` (tagged RV objects of degree at most `k`) a `SmallCategory` instance
as a full subcategory of `RVTotalCat M S`. -/
structure RVAtMostCat (k : ℕ) where
  obj : RVTaggedObject M S
  degreeAtMost : obj.DegreeAtMost k

instance (k : ℕ) : SmallCategory (RVAtMostCat M S k) where
  Hom U V := RVTaggedDefBij M S U.obj V.obj
  id _ := ⟨RVFamilyDefBij.refl M S _, fun _ => rfl⟩
  comp f g :=
    ⟨f.toRVFamilyDefBij.trans M S g.toRVFamilyDefBij,
      fun x => (g.preserve_deg (f.equiv x)).trans (f.preserve_deg x)⟩
  id_comp _ := RVTaggedDefBij.ext M S (fun _ => rfl)
  comp_id _ := RVTaggedDefBij.ext M S (fun _ => rfl)
  assoc _ _ _ := RVTaggedDefBij.ext M S (fun _ => rfl)

/-- Wrapper giving `RES[k]` (full subcategory of `RV[k]` on objects with finite value image)
a `SmallCategory` instance. -/
structure RESGradedCat {Γ : Type*} (v : X .rv → Γ) (k : ℕ) where
  obj : RVObject M S k
  isResidue : obj.IsResidue M S v

instance {Γ : Type*} (v : X .rv → Γ) (k : ℕ) : SmallCategory (RESGradedCat M S v k) where
  Hom U V := RVDefBij M S U.obj.carrier V.obj.carrier
  id U := RVDefBij.refl M S U.obj.definable
  comp f g := f.trans M S g
  id_comp _ := RVDefBij.ext M S (fun _ => rfl)
  comp_id _ := RVDefBij.ext M S (fun _ => rfl)
  assoc _ _ _ := RVDefBij.ext M S (fun _ => rfl)

/-- Wrapper giving ungraded `RES` (finite tagged disjoint unions of definable RV sets with
finitely many values, and all definable bijections) a `Category.{0, 1}` instance matching
generalized-Euler's `finiteValueFamilies`. -/
structure RESCat {Γ : Type*} (v : X .rv → Γ) where
  obj : RVFamily M S
  hasFiniteValues : obj.HasFiniteValues M S v

instance {Γ : Type*} (v : X .rv → Γ) : Category.{0, 1} (RESCat M S v) where
  Hom A B := RVFamilyDefBij M S A.obj B.obj
  id A := RVFamilyDefBij.refl M S A.obj
  comp f g := f.trans M S g
  id_comp _ := RVFamilyDefBij.ext M S (fun _ => rfl)
  comp_id _ := RVFamilyDefBij.ext M S (fun _ => rfl)
  assoc _ _ _ := RVFamilyDefBij.ext M S (fun _ => rfl)

theorem RESCat.nonempty_iso_iff {Γ : Type*} (v : X .rv → Γ) (A B : RESCat M S v) :
    Nonempty (A ≅ B) ↔ A.obj.Iso B.obj :=
  ⟨fun ⟨i⟩ => ⟨i.hom.equiv, i.hom.graph⟩, fun ⟨e, he⟩ =>
    ⟨{ hom := ⟨e, he⟩
       inv := RVFamilyDefBij.symm M S ⟨e, he⟩
       hom_inv_id := RVFamilyDefBij.ext M S (fun x => e.symm_apply_apply x)
       inv_hom_id := RVFamilyDefBij.ext M S (fun x => e.apply_symm_apply x) }⟩⟩

end CategoryWrappers

end ModelTransfer

/-! ### Part 2: Paper's T-convex categories and Grothendieck semirings/rings over `puR` -/

/-- The full parameter substructure of `realPuiseuxTCVFStructure` (the `L_RCF^RV`-structure of
`OrderedPuiseux.lean`), allowing every element of `puR` and `RV₀(puR)` as a parameter.

Formalizes §4.1. -/
def realPuiseuxOrdFullBase : SortedSubstructure realPuiseuxTCVFStructure where
  carrier _ := Set.univ
  closed _ _ _ := Set.mem_univ _

/-- Membership of `rv(-1)` in the full parameter base `realPuiseuxOrdFullBase`. -/
theorem realPuiseuxOrdNeg :
    rv realPuiseuxValuationRing (-1) ∈ realPuiseuxOrdFullBase.carrier .rv :=
  Set.mem_univ _

/-- The signed valuation label `vrv : RV₀(puR) → Γ(puR)` (with `0 ↦ 1`, matching
generalized-Euler's `signedLabel`) used to test finiteness of value images in `TRES[k]` and
`TRES`. -/
abbrev realPuiseuxSignedLabel :
    RealPuiseuxRV0 → SignedValueGroup realPuiseuxValuationRing :=
  signedLabel realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex

/-- **§4.1 (`TVF[k]`)**: The category `TVF[k]` of `puR`-definable mixed sets (in
`realPuiseuxTCVFStructure` with all parameters allowed) of VF-dimension at most `k` with finite
RV-fibers over each VF-tuple, and `puR`-definable bijections as morphisms.

Formalizes §4.1.

Note on Lean form: formulated with `generalized-Euler`'s `FieldObject` (explicit VF/RV arities,
`vfDimension ≤ k`, and finite RV-fibers over each VF-tuple) in the two-sorted structure
`realPuiseuxTCVFStructure` of `OrderedPuiseux.lean` with full parameter base
`realPuiseuxOrdFullBase`. -/
abbrev TVF (k : ℕ) :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  ModelTransfer.VFCat realPuiseuxTCVFStructure realPuiseuxOrdFullBase k

/-- **§4.1 (`TVF_*`)**: The total `T`-convex VF category over `puR` with all parameters allowed,
whose objects are pairs `(k, A)` with `A ∈ TVF[k]` and whose morphisms are `puR`-definable
bijections.

Formalizes §4.1. -/
abbrev TVFStar :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  ModelTransfer.VFTotalCat realPuiseuxTCVFStructure realPuiseuxOrdFullBase

/-- **§4.1 (`TRV[k]`)**: The category `TRV[k]` of `puR`-definable RV sets equipped with a
`puR`-definable finite-to-one map to `(RV(puR))^k` (nonzero coordinates), and `puR`-definable
bijections as morphisms.

Formalizes §4.1.

Note on Lean form: formulated with `generalized-Euler`'s `RVObject` in `realPuiseuxTCVFStructure`
over `realPuiseuxOrdFullBase`. -/
abbrev TRV (k : ℕ) :=
  ModelTransfer.RVCat realPuiseuxTCVFStructure realPuiseuxOrdFullBase k

/-- **§4.1 (`TRV[*]`)**: The graded category of finite tagged disjoint unions of objects in
`TRV[k]` over `puR` with degree-preserving `puR`-definable bijections. -/
abbrev TRVStar :=
  ModelTransfer.RVTotalCat realPuiseuxTCVFStructure realPuiseuxOrdFullBase

/-- **§4.1 (`TRV[≤k]`)**: The full subcategory of `TRV[*]` consisting of objects whose nonempty
components all have degree at most `k`. -/
abbrev TRVAtMost (k : ℕ) :=
  ModelTransfer.RVAtMostCat realPuiseuxTCVFStructure realPuiseuxOrdFullBase k

/-- **§4.1 (`TRES[k]`)**: The full subcategory of `TRV[k]` on objects whose image under the
signed valuation map `vrv` is finite.

Formalizes §4.1. -/
abbrev TRESGraded (k : ℕ) :=
  ModelTransfer.RESGradedCat realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    realPuiseuxSignedLabel k

/-- **§4.1 (`TRES`)**: The ungraded residue category over `puR` of finite tagged disjoint unions
of `puR`-definable subsets of `RV₀(puR)^n` with finitely many values under `vrv`, and all
`puR`-definable bijections as morphisms.

Formalizes §4.1.

Note on Lean form: matches `generalized-Euler`'s ungraded residue category `RVFamily` with
`HasFiniteValues` (`Section4.UngradedResidueClasses`). -/
abbrev TRES :=
  ModelTransfer.RESCat realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel

/-- The Grothendieck semiring `K₊ TVF_*` over `puR` (in `realPuiseuxTCVFStructure`, all
parameters allowed). -/
abbrev KPlusTVFStar :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  VFSemiring realPuiseuxTCVFStructure realPuiseuxOrdFullBase

/-- The degree-`k` Grothendieck semigroup `K₊ TVF[k] ⊆ K₊ TVF_*` over `puR`. -/
abbrev KPlusTVF (k : ℕ) :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  vfDimensionAtMost realPuiseuxOrdFullBase k

/-- The Grothendieck ring `K TVF_*` over `puR`. -/
abbrev KTVFStar := SemiringGroupification.Ring KPlusTVFStar

/-- The graded Grothendieck semiring `K₊ TRV[*]` over `puR`. -/
abbrev KPlusTRVStar :=
  RVSemiring realPuiseuxTCVFStructure realPuiseuxOrdFullBase

/-- The degree-`≤ k` Grothendieck semigroup `K₊ TRV[≤ k] ⊆ K₊ TRV[*]` over `puR`. -/
abbrev KPlusTRVAtMost (k : ℕ) :=
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  rvDegreeAtMost realPuiseuxOrdFullBase k

/-- The graded Grothendieck ring `K TRV[*]` over `puR`. -/
abbrev KTRVStar := SemiringGroupification.Ring KPlusTRVStar

/-- The blowup congruence `isp` on `K₊ TRV[*]` over `puR`. -/
abbrev realPuiseuxBlowupCongruence : RingCon KPlusTRVStar :=
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  gradedBlowupCongruence realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg

/-- The quotient semiring `K₊ TRV[*] / isp` over `puR`. -/
abbrev KPlusTRVStarModIsp := realPuiseuxBlowupCongruence.Quotient

/-- The degree-`≤ k` quotient semigroup `K₊ TRV[≤ k] / isp[k]` over `puR`. -/
abbrev KPlusTRVAtMostModIsp (k : ℕ) :=
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  RVAtMostModIsp realPuiseuxOrdFullBase realPuiseuxOrdNeg k

/-- The elementary blowup ideal `(1_K + [P])` in `K TRV[*]` over `puR`. -/
abbrev realPuiseuxElementaryBlowupIdeal : Ideal KTRVStar :=
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  elementaryBlowupIdeal realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg

/-- The graded residue Grothendieck semiring `K₊ TRES[*]` over `puR`. -/
abbrev KPlusTRESStar :=
  ResidueSemiring realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel

/-- The graded residue Grothendieck ring `K TRES[*]` over `puR`. -/
abbrev KTRESStar := SemiringGroupification.Ring KPlusTRESStar

/-- The ungraded residue Grothendieck semiring `K₊ TRES` over `puR`. -/
abbrev KPlusTRES :=
  finiteValueFamilies realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel

/-- The ungraded residue Grothendieck ring `K TRES` over `puR`. -/
abbrev KTRES := SemiringGroupification.Ring KPlusTRES

/-! ### Part 3: Definitional-extension invariance on `puR` (`orderedFieldLanguage` ↔ `rcfUnivLanguage`) -/

namespace ModelTransfer

section LanguageEquivalence

private abbrev PuiSort := CanonicalSort realPuiseuxValuationRing
private abbrev MOrd := realPuiseuxTCVFStructure
private abbrev MUniv := realPuiseuxUnivTCVFStructure

/-! #### 3A. Forward direction: `orderedFieldLanguage` → `rcfUnivLanguage` -/

/-- Lift a function symbol of `orderedFieldLanguage` to `rcfUnivLanguage`. -/
def liftFuncSymbol : {ss : List TCsort} → {s : TCsort} →
    FunctionSymbol orderedFieldLanguage ℚ ss s → FunctionSymbol rcfUnivLanguage ℚ ss s
  | _, _, .vf f => .vf (orderedFieldToRcfUniv.onFunction f)
  | _, _, .rvZero => .rvZero
  | _, _, .rvOne => .rvOne
  | _, _, .rvMul => .rvMul
  | _, _, .rvInv => .rvInv
  | _, _, .residue f => .residue (orderedFieldToRcfUniv.onFunction f)
  | _, _, .power e => .power e
  | _, _, .rv => .rv

/-- Lift a relation symbol of `orderedFieldLanguage` to `rcfUnivLanguage`. -/
def liftRelSymbol : {ss : List TCsort} →
    RelationSymbol orderedFieldLanguage ss → RelationSymbol rcfUnivLanguage ss
  | _, .vf r => .vf (orderedFieldToRcfUniv.onRelation r)
  | _, .residueNonzero => .residueNonzero
  | _, .rvLE => .rvLE

/-- Lift a sorted term from `orderedFieldLanguage` to `rcfUnivLanguage`. -/
def liftSortedTerm {Var : TCsort → Type*} : {s : TCsort} →
    SortedTerm orderedFieldLanguage ℚ Var s → SortedTerm rcfUnivLanguage ℚ Var s
  | _, .var x => .var x
  | _, .app f ts => .app (liftFuncSymbol f) (fun i => liftSortedTerm (ts i))

/-- Lift a sorted formula from `orderedFieldLanguage` to `rcfUnivLanguage`. -/
def liftSortedFormula {Var : TCsort → Type*} :
    SortedFormula orderedFieldLanguage ℚ Var → SortedFormula rcfUnivLanguage ℚ Var
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (liftSortedTerm t₁) (liftSortedTerm t₂)
  | .rel r ts => .rel (liftRelSymbol r) (fun i => liftSortedTerm (ts i))
  | .imp φ ψ => .imp (liftSortedFormula φ) (liftSortedFormula ψ)
  | .all s φ => .all s (liftSortedFormula φ)

theorem realize_liftFuncSymbol {ss : List TCsort} {s : TCsort}
    (f : FunctionSymbol orderedFieldLanguage ℚ ss s) (xs : SortedArgs PuiSort ss) :
    MUniv.funMap (liftFuncSymbol f) xs = MOrd.funMap f xs := by
  cases f with
  | vf g =>
    cases g <;> rfl
  | rvZero => rfl
  | rvOne => rfl
  | rvMul => rfl
  | rvInv => rfl
  | residue g =>
    change extendResidueOperation realPuiseuxValuationRing _ _ =
      extendResidueOperation realPuiseuxValuationRing _ _
    cases g <;> rfl
  | power e => rfl
  | rv => rfl

theorem realize_liftRelSymbol {ss : List TCsort}
    (r : RelationSymbol orderedFieldLanguage ss) (xs : SortedArgs PuiSort ss) :
    MUniv.relMap (liftRelSymbol r) xs ↔ MOrd.relMap r xs := by
  cases r with
  | vf g => cases g; rfl
  | residueNonzero => rfl
  | rvLE => rfl

theorem realize_liftSortedTerm {Var : TCsort → Type*}
    (v : ∀ s, Var s → PuiSort s) {s : TCsort} (t : SortedTerm orderedFieldLanguage ℚ Var s) :
    (liftSortedTerm t).realize MUniv v = t.realize MOrd v := by
  induction t with
  | var => rfl
  | app f ts ih =>
    simp only [liftSortedTerm, SortedTerm.realize, ih, realize_liftFuncSymbol]

theorem realize_liftSortedFormula {Var : TCsort → Type*}
    (φ : SortedFormula orderedFieldLanguage ℚ Var) :
    ∀ v : (∀ s, Var s → PuiSort s),
      (liftSortedFormula φ).realize MUniv v ↔ φ.realize MOrd v := by
  induction φ with
  | falsum => intro _; rfl
  | equal t₁ t₂ => intro v; simp only [liftSortedFormula, SortedFormula.realize, realize_liftSortedTerm]
  | rel r ts =>
    intro v
    simp only [liftSortedFormula, SortedFormula.realize, realize_liftSortedTerm, realize_liftRelSymbol]
  | imp φ ψ ihφ ihψ =>
    intro v; simp only [liftSortedFormula, SortedFormula.realize, ihφ v, ihψ v]
  | all s φ ih =>
    intro v; exact forall_congr' (fun x => ih (extendSortedAssignment v x))

/-! #### 3B. Backward direction: `rcfUnivLanguage` → `orderedFieldLanguage` -/

/-- Convenience constructors for terms and formulas in `orderedFieldLanguage` (VF sort). -/
private def ordVfZero {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.zero) (fun i => i.elim0)

private def ordVfOne {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.one) (fun i => i.elim0)

private def ordVfSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.sub) (expandHomogeneousArgs ![u, w])

private def ordVfAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  ordVfSub u (ordVfSub ordVfZero w)

private def ordVfMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedTerm orderedFieldLanguage ℚ Var .vf :=
  .app (.vf Func.mul) (expandHomogeneousArgs ![u, w])

private def ordVfLe {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  .rel (.vf Rel.le) (expandHomogeneousArgs ![u, w])

private def ordVfPow {Var : TCsort → Type*}
    (x : SortedTerm orderedFieldLanguage ℚ Var .vf) : ℕ →
    SortedTerm orderedFieldLanguage ℚ Var .vf
  | 0 => ordVfOne
  | n + 1 => ordVfMul (ordVfPow x n) x

private def ordVfMonicPoly {Var : TCsort → Type*} :
    ∀ {n : ℕ}, (Fin n → SortedTerm orderedFieldLanguage ℚ Var .vf) →
      SortedTerm orderedFieldLanguage ℚ Var .vf →
      SortedTerm orderedFieldLanguage ℚ Var .vf
  | 0, _, _ => ordVfOne
  | _ + 1, a, x =>
      ordVfAdd (ordVfMul (ordVfMonicPoly (fun i => a i.succ) x) x) (a 0)

private theorem realize_ordVfZero {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (ordVfZero (Var := Var)).realize MOrd v = (0 : RealPuiseux) := rfl

private theorem realize_ordVfOne {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (ordVfOne (Var := Var)).realize MOrd v = (1 : RealPuiseux) := rfl

private theorem realize_ordVfSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfSub u w).realize MOrd v = u.realize MOrd v - w.realize MOrd v := by
  change (u.realize MOrd v - w.realize MOrd v) = _
  rfl

private theorem realize_ordVfAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfAdd u w).realize MOrd v = u.realize MOrd v + w.realize MOrd v := by
  rw [ordVfAdd, realize_ordVfSub, realize_ordVfSub, realize_ordVfZero]
  ring

private theorem realize_ordVfMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfMul u w).realize MOrd v = u.realize MOrd v * w.realize MOrd v := by
  change (u.realize MOrd v * w.realize MOrd v) = _
  rfl

private theorem realize_ordVfLe {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s) :
    (ordVfLe u w).realize MOrd v ↔ u.realize MOrd v ≤ w.realize MOrd v := by
  change (u.realize MOrd v ≤ w.realize MOrd v) ↔ _
  rfl

private theorem realize_ordVfMonicPoly {Var : TCsort → Type*} :
    ∀ {n : ℕ} (a : Fin n → SortedTerm orderedFieldLanguage ℚ Var .vf)
      (x : SortedTerm orderedFieldLanguage ℚ Var .vf) (v : ∀ s, Var s → PuiSort s),
      (ordVfMonicPoly a x).realize MOrd v =
        (x.realize MOrd v) ^ n + ∑ i : Fin n, (a i).realize MOrd v * (x.realize MOrd v) ^ (i : ℕ)
  | 0, _, _, _ => by simp [ordVfMonicPoly, realize_ordVfOne]
  | n + 1, a, x, v => by
    simp only [ordVfMonicPoly, realize_ordVfAdd, realize_ordVfMul, realize_ordVfMonicPoly]
    rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul, Fin.val_zero, pow_zero, mul_one, pow_succ]
    have hsum : ∑ i : Fin n, (a i.succ).realize MOrd v * (x.realize MOrd v) ^ (i : ℕ) * x.realize MOrd v =
        ∑ i : Fin n, (a i.succ).realize MOrd v * (x.realize MOrd v) ^ (i.succ : ℕ) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ, mul_assoc]
    rw [hsum]; ring

/-- Convenience constructors for embedded-residue terms and formulas in `orderedFieldLanguage`
(RV sort). -/
private def ordResZero {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvZero (fun i => i.elim0)

private def ordResOne {Var : TCsort → Type*} : SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app .rvOne (fun i => i.elim0)

private def ordResSub {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app (.residue Func.sub) (expandHomogeneousArgs ![u, w])

private def ordResAdd {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  ordResSub u (ordResSub ordResZero w)

private def ordResMul {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedTerm orderedFieldLanguage ℚ Var .rv :=
  .app (.residue Func.mul) (expandHomogeneousArgs ![u, w])

private def ordResLe {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  .rel .rvLE (expandHomogeneousArgs ![u, w])

/-- Formula asserting that an RV term lies in the embedded residue field `Set.range (residueRV O)`. -/
private def ordInResidue {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .rv) :
    SortedFormula orderedFieldLanguage ℚ Var :=
  (SortedFormula.equal u ordResZero).disjunction
    (.rel .residueNonzero (expandHomogeneousArgs ![u]))

private def ordResMonicPoly {Var : TCsort → Type*} :
    ∀ {n : ℕ}, (Fin n → SortedTerm orderedFieldLanguage ℚ Var .rv) →
      SortedTerm orderedFieldLanguage ℚ Var .rv →
      SortedTerm orderedFieldLanguage ℚ Var .rv
  | 0, _, _ => ordResOne
  | _ + 1, a, x =>
      ordResAdd (ordResMul (ordResMonicPoly (fun i => a i.succ) x) x) (a 0)

private theorem realize_ordResZero {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (ordResZero (Var := Var)).realize MOrd v = (0 : RealPuiseuxRV0) := rfl

private theorem realize_ordResOne {Var : TCsort → Type*} (v : ∀ s, Var s → PuiSort s) :
    (ordResOne (Var := Var)).realize MOrd v = (1 : RealPuiseuxRV0) := rfl

private theorem realize_ordInResidue {Var : TCsort → Type*}
    (u : SortedTerm orderedFieldLanguage ℚ Var .rv) (v : ∀ s, Var s → PuiSort s) :
    (ordInResidue u).realize MOrd v ↔ u.realize MOrd v ∈ Set.range (residueRV realPuiseuxValuationRing) := by
  simp only [ordInResidue, SortedFormula.realize_disjunction, SortedFormula.realize,
    realize_ordResZero, range_residueRV]
  change u.realize MOrd v = 0 ∨ unsignedValue realPuiseuxValuationRing (u.realize MOrd v) = 1 ↔ _
  rfl

private theorem realize_ordResSub_on_residue {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) (v : ∀ s, Var s → PuiSort s)
    (r s : Residue realPuiseuxValuationRing)
    (hu : u.realize MOrd v = residueRV realPuiseuxValuationRing r)
    (hw : w.realize MOrd v = residueRV realPuiseuxValuationRing s) :
    (ordResSub u w).realize MOrd v = residueRV realPuiseuxValuationRing (r - s) := by
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := standardStructure (Residue realPuiseuxValuationRing)
  change extendResidueOperation realPuiseuxValuationRing
    (fun a : Fin 2 → Residue realPuiseuxValuationRing => a 0 - a 1)
    (homogeneousArgs (fun i => (expandHomogeneousArgs ![u, w] i).realize MOrd v)) = _
  have harg : homogeneousArgs (fun i => (expandHomogeneousArgs ![u, w] i).realize MOrd v) =
      residueRV realPuiseuxValuationRing ∘ ![r, s] := by
    rw [show (fun i => (expandHomogeneousArgs ![u, w] i).realize MOrd v) =
      expandHomogeneousArgs (fun j => (![u, w] j).realize MOrd v) by
      funext i; fin_cases i <;> rfl]
    rw [homogeneousArgs_expand]
    funext j; fin_cases j
    · exact hu
    · exact hw
  rw [harg, extendResidueOperation_on_residue]
  rfl

private theorem realize_ordResAdd_on_residue {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) (v : ∀ s, Var s → PuiSort s)
    (r s : Residue realPuiseuxValuationRing)
    (hu : u.realize MOrd v = residueRV realPuiseuxValuationRing r)
    (hw : w.realize MOrd v = residueRV realPuiseuxValuationRing s) :
    (ordResAdd u w).realize MOrd v = residueRV realPuiseuxValuationRing (r + s) := by
  have hz : (ordResZero (Var := Var)).realize MOrd v = residueRV realPuiseuxValuationRing 0 :=
    (residueRV_zero realPuiseuxValuationRing).symm
  have hneg := realize_ordResSub_on_residue ordResZero w v 0 s hz hw
  have hadd := realize_ordResSub_on_residue u (ordResSub ordResZero w) v r (0 - s) hu hneg
  rw [ordResAdd]
  simpa only [zero_sub, sub_neg_eq_add] using hadd

private theorem realize_ordResMul_on_residue {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) (v : ∀ s, Var s → PuiSort s)
    (r s : Residue realPuiseuxValuationRing)
    (hu : u.realize MOrd v = residueRV realPuiseuxValuationRing r)
    (hw : w.realize MOrd v = residueRV realPuiseuxValuationRing s) :
    (ordResMul u w).realize MOrd v = residueRV realPuiseuxValuationRing (r * s) := by
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := standardStructure (Residue realPuiseuxValuationRing)
  change extendResidueOperation realPuiseuxValuationRing
    (fun a : Fin 2 → Residue realPuiseuxValuationRing => a 0 * a 1)
    (homogeneousArgs (fun i => (expandHomogeneousArgs ![u, w] i).realize MOrd v)) = _
  have harg : homogeneousArgs (fun i => (expandHomogeneousArgs ![u, w] i).realize MOrd v) =
      residueRV realPuiseuxValuationRing ∘ ![r, s] := by
    rw [show (fun i => (expandHomogeneousArgs ![u, w] i).realize MOrd v) =
      expandHomogeneousArgs (fun j => (![u, w] j).realize MOrd v) by
      funext i; fin_cases i <;> rfl]
    rw [homogeneousArgs_expand]
    funext j; fin_cases j
    · exact hu
    · exact hw
  rw [harg, extendResidueOperation_on_residue]
  rfl

private theorem realize_ordResLe_on_residue {Var : TCsort → Type*}
    (u w : SortedTerm orderedFieldLanguage ℚ Var .rv) (v : ∀ s, Var s → PuiSort s)
    (r s : Residue realPuiseuxValuationRing)
    (hu : u.realize MOrd v = residueRV realPuiseuxValuationRing r)
    (hw : w.realize MOrd v = residueRV realPuiseuxValuationRing s) :
    letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    (ordResLe u w).realize MOrd v ↔ r ≤ s := by
  letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  change (u.realize MOrd v ≤ w.realize MOrd v) ↔ r ≤ s
  rw [hu, hw]
  exact (residueRV_strictMono realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).le_iff_le

private theorem realize_ordResMonicPoly_on_residue {Var : TCsort → Type*} :
    ∀ {n : ℕ} (a : Fin n → SortedTerm orderedFieldLanguage ℚ Var .rv)
      (x : SortedTerm orderedFieldLanguage ℚ Var .rv) (v : ∀ s, Var s → PuiSort s)
      (ra : Fin n → Residue realPuiseuxValuationRing) (rx : Residue realPuiseuxValuationRing),
      (∀ i, (a i).realize MOrd v = residueRV realPuiseuxValuationRing (ra i)) →
      x.realize MOrd v = residueRV realPuiseuxValuationRing rx →
      (ordResMonicPoly a x).realize MOrd v =
        residueRV realPuiseuxValuationRing
          (rx ^ n + ∑ i : Fin n, ra i * rx ^ (i : ℕ))
  | 0, _, _, _, _, _, _, _ => by
    simp only [ordResMonicPoly, realize_ordResOne, pow_zero, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    exact (residueRV_one realPuiseuxValuationRing).symm
  | n + 1, a, x, v, ra, rx, ha, hx => by
    have ih := realize_ordResMonicPoly_on_residue (fun i => a i.succ) x v (fun i => ra i.succ) rx
      (fun i => ha i.succ) hx
    have hmul := realize_ordResMul_on_residue _ x v _ rx ih hx
    have hadd := realize_ordResAdd_on_residue _ (a 0) v _ (ra 0) hmul (ha 0)
    rw [ordResMonicPoly, hadd]
    congr 1
    rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul, Fin.val_zero, pow_zero, mul_one, pow_succ]
    have hsum : ∑ i : Fin n, ra i.succ * rx ^ (i : ℕ) * rx =
        ∑ i : Fin n, ra i.succ * rx ^ (i.succ : ℕ) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ, mul_assoc]
    rw [hsum]; ring

/-- Existential quantification over a list of argument sorts. -/
private def addSortList (Var : TCsort → Type*) : List TCsort → TCsort → Type _
  | [], t => Var t
  | s :: ss, t => AddSortedVar (addSortList Var ss) s t

private def extendSortList {Var : TCsort → Type*} {X : TCsort → Type*}
    (v : ∀ t, Var t → X t) : ∀ {ss : List TCsort}, SortedArgs X ss →
    ∀ t, addSortList Var ss t → X t
  | [], _, t => v t
  | _ :: _, xs, t =>
      extendSortedAssignment (extendSortList v (fun i => xs i.succ)) (xs 0) t

private def sortListVar {Var : TCsort → Type*} :
    ∀ {ss : List TCsort} (i : Fin ss.length), addSortList Var ss (ss.get i)
  | _ :: _, ⟨0, _⟩ => .inr ⟨rfl⟩
  | _ :: _, ⟨k + 1, hk⟩ => .inl (sortListVar ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private def sortListOldVar {Var : TCsort → Type*} :
    ∀ {ss : List TCsort} {t : TCsort}, Var t → addSortList Var ss t
  | [], _, x => x
  | _ :: _, _, x => .inl (sortListOldVar x)

private theorem extendSortList_var {Var : TCsort → Type*} {X : TCsort → Type*}
    (v : ∀ t, Var t → X t) :
    ∀ {ss : List TCsort} (xs : SortedArgs X ss) (i : Fin ss.length),
      extendSortList v xs (ss.get i) (sortListVar i) = xs i
  | _ :: _, _, ⟨0, _⟩ => rfl
  | _ :: _, xs, ⟨k + 1, hk⟩ => extendSortList_var v (fun i => xs i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem extendSortList_old {Var : TCsort → Type*} {X : TCsort → Type*}
    (v : ∀ t, Var t → X t) :
    ∀ {ss : List TCsort} (xs : SortedArgs X ss) {t : TCsort} (x : Var t),
      extendSortList v xs t (sortListOldVar x) = v t x
  | [], _, _, _ => rfl
  | _ :: _, xs, _, x => extendSortList_old v (fun i => xs i.succ) x

private def exSortList {Var : TCsort → Type*} :
    ∀ {ss : List TCsort},
      SortedFormula orderedFieldLanguage ℚ (addSortList Var ss) →
      SortedFormula orderedFieldLanguage ℚ Var
  | [], φ => φ
  | s :: _, φ => exSortList (SortedFormula.all s φ.neg).neg

private theorem realize_exSortList {Var : TCsort → Type*} {X : TCsort → Type*}
    (M : SortedStructure orderedFieldLanguage ℚ X) :
    ∀ {ss : List TCsort} (φ : SortedFormula orderedFieldLanguage ℚ (addSortList Var ss))
      (v : ∀ t, Var t → X t),
      (exSortList φ).realize M v ↔ ∃ xs : SortedArgs X ss, φ.realize M (extendSortList v xs)
  | [], φ, v => by
    simp only [exSortList]
    exact ⟨fun h => ⟨fun i => i.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | s :: ss, φ, v => by
    rw [exSortList, realize_exSortList]
    constructor
    · rintro ⟨xs, hxs⟩
      simp only [SortedFormula.realize_neg, SortedFormula.realize, not_forall, not_not] at hxs
      obtain ⟨x0, hx0⟩ := hxs
      let xs' : SortedArgs X (s :: ss) := Fin.cases x0 xs
      exact ⟨xs', hx0⟩
    · rintro ⟨xs, hxs⟩
      refine ⟨fun i => xs i.succ, ?_⟩
      simp only [SortedFormula.realize_neg, SortedFormula.realize, not_forall, not_not]
      exact ⟨xs 0, hxs⟩

/-- Finite conjunction over `Fin n`. -/
private def andFin {L : FirstOrder.Language} {E : Type*} {Var : TCsort → Type*} :
    ∀ {n : ℕ}, (Fin n → SortedFormula L E Var) → SortedFormula L E Var
  | 0, _ => SortedFormula.falsum.neg
  | _ + 1, fs => (fs 0).conjunction (andFin (fun i => fs i.succ))

private theorem realize_andFin {L : Language} {E : Type*} {Var : TCsort → Type*}
    {X : TCsort → Type*} (M : SortedStructure L E X) (v : ∀ t, Var t → X t) :
    ∀ {n : ℕ} (fs : Fin n → SortedFormula L E Var),
      (andFin fs).realize M v ↔ ∀ i : Fin n, (fs i).realize M v
  | 0, _ => by
    simp only [andFin, SortedFormula.realize_neg, SortedFormula.realize, not_false_eq_true,
      true_iff]
    intro i; exact i.elim0
  | _ + 1, fs => by
    rw [andFin, SortedFormula.realize_conjunction, realize_andFin]
    exact (Fin.forall_fin_succ (P := fun i => (fs i).realize M v)).symm

/-- Graph formula in `orderedFieldLanguage` for VF function symbols of `rcfUnivLanguage`. -/
private def vfFuncGraph {Var : TCsort → Type*} :
    {n : ℕ} → RcfUnivFunc n →
    SortedArgs (SortedTerm orderedFieldLanguage ℚ Var) (List.replicate n .vf) →
    SortedTerm orderedFieldLanguage ℚ Var .vf →
    SortedFormula orderedFieldLanguage ℚ Var
  | _, .zero, _, y => SortedFormula.equal y (.app (.vf Func.zero) (fun i => i.elim0))
  | _, .one, _, y => SortedFormula.equal y (.app (.vf Func.one) (fun i => i.elim0))
  | _, .inv, xs, y => SortedFormula.equal y (.app (.vf Func.inv) xs)
  | _, .sub, xs, y => SortedFormula.equal y (.app (.vf Func.sub) xs)
  | _, .mul, xs, y => SortedFormula.equal y (.app (.vf Func.mul) xs)
  | _, .sqrt, xs, y =>
      let x := homogeneousArgs xs 0
      ((ordVfLe ordVfZero x).conjunction
        ((ordVfLe ordVfZero y).conjunction (SortedFormula.equal (ordVfMul y y) x))).disjunction
        ((ordVfLe ordVfZero x).neg.conjunction (SortedFormula.equal y ordVfZero))
  | _, .oddRoot k, xs, y =>
      let a := homogeneousArgs xs
      let aLift : Fin (2 * k + 1) → SortedTerm orderedFieldLanguage ℚ (AddSortedVar Var .vf) .vf :=
        fun i => (a i).relabel (fun _ => Sum.inl)
      let yLift : SortedTerm orderedFieldLanguage ℚ (AddSortedVar Var .vf) .vf :=
        y.relabel (fun _ => Sum.inl)
      let w : SortedTerm orderedFieldLanguage ℚ (AddSortedVar Var .vf) .vf := .var (.inr ⟨rfl⟩)
      (SortedFormula.equal (ordVfMonicPoly a y) ordVfZero).conjunction
        (SortedFormula.all .vf (.imp (SortedFormula.equal (ordVfMonicPoly aLift w) ordVfZero) (ordVfLe yLift w)))

/-- Graph formula in `orderedFieldLanguage` for residue function symbols of `rcfUnivLanguage`. -/
private def resFuncGraph {Var : TCsort → Type*} :
    {n : ℕ} → RcfUnivFunc n →
    SortedArgs (SortedTerm orderedFieldLanguage ℚ Var) (List.replicate n .rv) →
    SortedTerm orderedFieldLanguage ℚ Var .rv →
    SortedFormula orderedFieldLanguage ℚ Var
  | _, .zero, _, y => SortedFormula.equal y (.app (.residue Func.zero) (fun i => i.elim0))
  | _, .one, _, y => SortedFormula.equal y (.app (.residue Func.one) (fun i => i.elim0))
  | _, .inv, xs, y => SortedFormula.equal y (.app (.residue Func.inv) xs)
  | _, .sub, xs, y => SortedFormula.equal y (.app (.residue Func.sub) xs)
  | _, .mul, xs, y => SortedFormula.equal y (.app (.residue Func.mul) xs)
  | _, .sqrt, xs, y =>
      let x := homogeneousArgs xs 0
      ((ordInResidue x).conjunction
        ((ordInResidue y).conjunction
          (((ordResLe ordResZero x).conjunction
            ((ordResLe ordResZero y).conjunction (SortedFormula.equal (ordResMul y y) x))).disjunction
            ((ordResLe ordResZero x).neg.conjunction (SortedFormula.equal y ordResZero))))).disjunction
      ((ordInResidue x).neg.conjunction (SortedFormula.equal y ordResZero))
  | _, .oddRoot k, xs, y =>
      let a := homogeneousArgs xs
      let allInRes := andFin (fun i : Fin (2 * k + 1) => ordInResidue (a i))
      let aLift : Fin (2 * k + 1) → SortedTerm orderedFieldLanguage ℚ (AddSortedVar Var .rv) .rv :=
        fun i => (a i).relabel (fun _ => Sum.inl)
      let yLift : SortedTerm orderedFieldLanguage ℚ (AddSortedVar Var .rv) .rv :=
        y.relabel (fun _ => Sum.inl)
      let w : SortedTerm orderedFieldLanguage ℚ (AddSortedVar Var .rv) .rv := .var (.inr ⟨rfl⟩)
      (allInRes.conjunction
        ((ordInResidue y).conjunction
          ((SortedFormula.equal (ordResMonicPoly a y) ordResZero).conjunction
            (SortedFormula.all .rv (.imp (ordInResidue w)
              (.imp (SortedFormula.equal (ordResMonicPoly aLift w) ordResZero) (ordResLe yLift w))))))).disjunction
      (allInRes.neg.conjunction (SortedFormula.equal y ordResZero))

/-- Graph formula in `orderedFieldLanguage` for every function symbol of `rcfUnivLanguage`. -/
private def funcSymbolGraph {Var : TCsort → Type*} :
    {ss : List TCsort} → {s : TCsort} → FunctionSymbol rcfUnivLanguage ℚ ss s →
    SortedArgs (SortedTerm orderedFieldLanguage ℚ Var) ss →
    SortedTerm orderedFieldLanguage ℚ Var s →
    SortedFormula orderedFieldLanguage ℚ Var
  | _, _, .vf g, xs, y => vfFuncGraph g xs y
  | _, _, .rvZero, _, y => SortedFormula.equal y (.app .rvZero (fun i => i.elim0))
  | _, _, .rvOne, _, y => SortedFormula.equal y (.app .rvOne (fun i => i.elim0))
  | _, _, .rvMul, xs, y => SortedFormula.equal y (.app .rvMul xs)
  | _, _, .rvInv, xs, y => SortedFormula.equal y (.app .rvInv xs)
  | _, _, .power e, xs, y => SortedFormula.equal y (.app (.power e) xs)
  | _, _, .rv, xs, y => SortedFormula.equal y (.app .rv xs)
  | _, _, .residue g, xs, y => resFuncGraph g xs y

private theorem realize_funcSymbolGraph {Var : TCsort → Type*}
    {ss : List TCsort} {s : TCsort} (f : FunctionSymbol rcfUnivLanguage ℚ ss s)
    (xs : SortedArgs (SortedTerm orderedFieldLanguage ℚ Var) ss)
    (y : SortedTerm orderedFieldLanguage ℚ Var s)
    (v : ∀ t, Var t → PuiSort t) :
    (funcSymbolGraph f xs y).realize MOrd v ↔
      y.realize MOrd v = MUniv.funMap f (fun i => (xs i).realize MOrd v) := by
  cases f with
  | vf g =>
    cases g with
    | zero | one | inv | sub | mul => rfl
    | sqrt =>
      simp only [funcSymbolGraph, vfFuncGraph, SortedFormula.realize_disjunction,
        SortedFormula.realize_conjunction, SortedFormula.realize_neg, SortedFormula.realize,
        realize_ordVfLe, realize_ordVfZero, realize_ordVfMul]
      have harg : homogeneousArgs (fun i => (xs i).realize MOrd v) 0 =
          (homogeneousArgs xs 0).realize MOrd v := by
        have h := homogeneousArgs_map (f := fun _ (t : SortedTerm orderedFieldLanguage ℚ Var _) => t.realize MOrd v) xs
        exact congrFun h 0
      change ((0 ≤ _ ∧ 0 ≤ _ ∧ _ * _ = _) ∨ (¬(0 ≤ _) ∧ _ = 0)) ↔
        _ = PuiseuxEuler.rcfSqrt RealPuiseux (homogeneousArgs (fun i => (xs i).realize MOrd v) 0)
      rw [harg]
      constructor
      · exact PuiseuxEuler.rcfSqrt_unique RealPuiseux
      · intro hy
        rw [hy]
        by_cases hx : 0 ≤ (homogeneousArgs xs 0).realize MOrd v
        · exact Or.inl ⟨hx, PuiseuxEuler.rcfSqrt_nonneg_of_nonneg RealPuiseux hx,
            PuiseuxEuler.rcfSqrt_mul_self RealPuiseux hx⟩
        · exact Or.inr ⟨hx, PuiseuxEuler.rcfSqrt_of_not_nonneg RealPuiseux hx⟩
    | oddRoot k =>
      simp only [funcSymbolGraph, vfFuncGraph, SortedFormula.realize_conjunction,
        SortedFormula.realize, realize_ordVfMonicPoly, realize_ordVfZero, realize_ordVfLe,
        SortedTerm.realize_relabel]
      have harg : homogeneousArgs (fun i => (xs i).realize MOrd v) =
          fun i => (homogeneousArgs xs i).realize MOrd v :=
        homogeneousArgs_map (f := fun _ (t : SortedTerm orderedFieldLanguage ℚ Var _) => t.realize MOrd v) xs
      have hLift (w : RealPuiseux) (i : Fin (2 * k + 1)) :
          (homogeneousArgs xs i).realize MOrd (fun t => extendSortedAssignment (s := .vf) v w t ∘ Sum.inl) =
            (homogeneousArgs xs i).realize MOrd v := rfl
      have hYLift (w : RealPuiseux) :
          y.realize MOrd (fun t => extendSortedAssignment (s := .vf) v w t ∘ Sum.inl) = y.realize MOrd v := rfl
      have hEval (z : RealPuiseux) :
          z ^ (2 * k + 1) + ∑ i : Fin (2 * k + 1), (homogeneousArgs xs i).realize MOrd v * z ^ (i : ℕ) =
            (PuiseuxEuler.monicOddPoly RealPuiseux (fun i => (homogeneousArgs xs i).realize MOrd v)).eval z := by
        simp [PuiseuxEuler.monicOddPoly, Polynomial.eval_finsetSum]
      change (_ = 0 ∧ ∀ w : RealPuiseux, _ = 0 → _ ≤ w) ↔
        y.realize MOrd v = PuiseuxEuler.rcfOddRoot RealPuiseux k (homogeneousArgs (fun i => (xs i).realize MOrd v))
      simp only [hLift, hYLift, hEval, harg]
      constructor
      · rintro ⟨hroot, hmin⟩
        exact PuiseuxEuler.rcfOddRoot_unique RealPuiseux k _ hroot hmin
      · intro hy
        rw [hy]
        exact ⟨PuiseuxEuler.rcfOddRoot_eval_eq_zero RealPuiseux k _,
          fun _ hw => PuiseuxEuler.rcfOddRoot_le_of_eval_eq_zero RealPuiseux k _ hw⟩
  | rvZero | rvOne | rvMul | rvInv | power _ | rv => rfl
  | residue g =>
    cases g with
    | zero | one | inv | sub | mul => rfl
    | sqrt =>
      letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      letI := PuiseuxEuler.realPuiseuxResidueStrictOrderedRing
      letI := PuiseuxEuler.realPuiseuxResidueIsRealClosed
      letI := PuiseuxEuler.realPuiseuxResidueUnivStructure
      simp only [funcSymbolGraph, resFuncGraph, SortedFormula.realize_disjunction,
        SortedFormula.realize_conjunction, SortedFormula.realize_neg, SortedFormula.realize,
        realize_ordInResidue, realize_ordResZero]
      have harg : homogeneousArgs (fun i => (xs i).realize MOrd v) 0 =
          (homogeneousArgs xs 0).realize MOrd v :=
        congrFun (homogeneousArgs_map (f := fun _ (t : SortedTerm orderedFieldLanguage ℚ Var _) => t.realize MOrd v) xs) 0
      change (_ ∨ _) ↔ y.realize MOrd v = extendResidueOperation realPuiseuxValuationRing
        (fun a : Fin 1 → Residue realPuiseuxValuationRing =>
          PuiseuxEuler.rcfSqrt (Residue realPuiseuxValuationRing) (a 0))
        (homogeneousArgs (fun i => (xs i).realize MOrd v))
      by_cases hx : (homogeneousArgs xs 0).realize MOrd v ∈ Set.range (residueRV realPuiseuxValuationRing)
      · have hall : ∀ i : Fin 1, homogeneousArgs (fun j => (xs j).realize MOrd v) i ∈
            Set.range (residueRV realPuiseuxValuationRing) := by
          intro i; rw [Fin.fin_one_eq_zero i, harg]; exact hx
        rw [extendResidueOperation_of_mem_range _ _ hall]
        obtain ⟨r, hr⟩ := hx
        have hcomp : rvResidue realPuiseuxValuationRing (homogeneousArgs (fun j => (xs j).realize MOrd v) 0) = r := by
          rw [harg, ← hr, rvResidue_residueRV]
        simp only [Function.comp_apply, hcomp]
        constructor
        · rintro (⟨_, ⟨ry, hry⟩, hbody⟩ | ⟨hnot, _⟩)
          · have h0 : (ordResZero (Var := Var)).realize MOrd v = residueRV realPuiseuxValuationRing 0 :=
              (residueRV_zero realPuiseuxValuationRing).symm
            rw [realize_ordResLe_on_residue ordResZero (homogeneousArgs xs 0) v 0 r h0 hr.symm,
              realize_ordResLe_on_residue ordResZero y v 0 ry h0 hry.symm,
              realize_ordResMul_on_residue y y v ry ry hry.symm hry.symm,
              ← hr, ← hry, (residueRV_injective realPuiseuxValuationRing).eq_iff,
              ← residueRV_zero realPuiseuxValuationRing,
              (residueRV_injective realPuiseuxValuationRing).eq_iff] at hbody
            rw [← hry]
            exact congrArg (residueRV realPuiseuxValuationRing)
              (PuiseuxEuler.rcfSqrt_unique (Residue realPuiseuxValuationRing) hbody)
          · exact absurd ⟨r, hr⟩ hnot
        · intro hy
          left
          refine ⟨⟨r, hr⟩, ⟨PuiseuxEuler.rcfSqrt (Residue realPuiseuxValuationRing) r, hy.symm⟩, ?_⟩
          have h0 : (ordResZero (Var := Var)).realize MOrd v = residueRV realPuiseuxValuationRing 0 :=
            (residueRV_zero realPuiseuxValuationRing).symm
          rw [realize_ordResLe_on_residue ordResZero (homogeneousArgs xs 0) v 0 r h0 hr.symm,
            realize_ordResLe_on_residue ordResZero y v 0 _ h0 hy,
            realize_ordResMul_on_residue y y v _ _ hy hy,
            ← hr, hy, (residueRV_injective realPuiseuxValuationRing).eq_iff,
            ← residueRV_zero realPuiseuxValuationRing,
            (residueRV_injective realPuiseuxValuationRing).eq_iff]
          by_cases hr0 : 0 ≤ r
          · exact Or.inl ⟨hr0, PuiseuxEuler.rcfSqrt_nonneg_of_nonneg _ hr0,
              PuiseuxEuler.rcfSqrt_mul_self _ hr0⟩
          · exact Or.inr ⟨hr0, PuiseuxEuler.rcfSqrt_of_not_nonneg _ hr0⟩
      · have hex : ∃ i : Fin 1, homogeneousArgs (fun j => (xs j).realize MOrd v) i ∉
            Set.range (residueRV realPuiseuxValuationRing) := ⟨0, harg ▸ hx⟩
        rw [extendResidueOperation_off_residue _ _ hex]
        constructor
        · rintro (⟨hmem, _⟩ | ⟨_, hy0⟩)
          · exact absurd hmem hx
          · exact hy0
        · intro hy0
          exact Or.inr ⟨hx, hy0⟩
    | oddRoot k =>
      letI := residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      letI := PuiseuxEuler.realPuiseuxResidueStrictOrderedRing
      letI := PuiseuxEuler.realPuiseuxResidueIsRealClosed
      letI := PuiseuxEuler.realPuiseuxResidueUnivStructure
      simp only [funcSymbolGraph, resFuncGraph, SortedFormula.realize_disjunction,
        SortedFormula.realize_conjunction, SortedFormula.realize_neg, SortedFormula.realize,
        realize_andFin, realize_ordInResidue, realize_ordResZero]
      have harg : homogeneousArgs (fun i => (xs i).realize MOrd v) =
          fun i => (homogeneousArgs xs i).realize MOrd v :=
        homogeneousArgs_map (f := fun _ (t : SortedTerm orderedFieldLanguage ℚ Var _) => t.realize MOrd v) xs
      change (_ ∨ _) ↔ y.realize MOrd v = extendResidueOperation realPuiseuxValuationRing
        (PuiseuxEuler.rcfOddRoot (Residue realPuiseuxValuationRing) k)
        (homogeneousArgs (fun i => (xs i).realize MOrd v))
      by_cases hall : ∀ i : Fin (2 * k + 1), (homogeneousArgs xs i).realize MOrd v ∈
          Set.range (residueRV realPuiseuxValuationRing)
      · rw [extendResidueOperation_of_mem_range _ _ (by rw [harg]; exact hall)]
        choose ra hra using hall
        have hcomp : rvResidue realPuiseuxValuationRing ∘ homogeneousArgs (fun j => (xs j).realize MOrd v) = ra := by
          funext i
          rw [Function.comp_apply, harg]
          dsimp only
          rw [← hra i, rvResidue_residueRV]
        rw [hcomp]
        have hEval (z : Residue realPuiseuxValuationRing) :
            z ^ (2 * k + 1) + ∑ i : Fin (2 * k + 1), ra i * z ^ (i : ℕ) =
              (PuiseuxEuler.monicOddPoly (Residue realPuiseuxValuationRing) ra).eval z := by
          simp [PuiseuxEuler.monicOddPoly, Polynomial.eval_finsetSum]
        constructor
        · rintro (⟨_, ⟨ry, hry⟩, hroot, hmin⟩ | ⟨hnot, _⟩)
          · have hroot' : (PuiseuxEuler.monicOddPoly (Residue realPuiseuxValuationRing) ra).eval ry = 0 := by
              rw [realize_ordResMonicPoly_on_residue _ y v ra ry (fun i => (hra i).symm) hry.symm,
                ← residueRV_zero realPuiseuxValuationRing,
                (residueRV_injective realPuiseuxValuationRing).eq_iff, hEval] at hroot
              exact hroot
            have hmin' : ∀ rw : Residue realPuiseuxValuationRing,
                (PuiseuxEuler.monicOddPoly (Residue realPuiseuxValuationRing) ra).eval rw = 0 → ry ≤ rw := by
              intro rw hrw
              have hstep := hmin (residueRV realPuiseuxValuationRing rw) ⟨rw, rfl⟩
              have haLift : ∀ i, ((homogeneousArgs xs i).relabel (fun _ => Sum.inl)).realize MOrd
                  (extendSortedAssignment (s := .rv) v (residueRV realPuiseuxValuationRing rw)) =
                  residueRV realPuiseuxValuationRing (ra i) := fun i => by
                rw [SortedTerm.realize_relabel]; exact (hra i).symm
              have hyLift : (y.relabel (fun _ => Sum.inl)).realize MOrd
                  (extendSortedAssignment (s := .rv) v (residueRV realPuiseuxValuationRing rw)) =
                  residueRV realPuiseuxValuationRing ry := by
                rw [SortedTerm.realize_relabel]; exact hry.symm
              have hwLift : (SortedTerm.var (.inr ⟨rfl⟩) :
                  SortedTerm orderedFieldLanguage ℚ (AddSortedVar Var .rv) .rv).realize MOrd
                  (extendSortedAssignment (s := .rv) v (residueRV realPuiseuxValuationRing rw)) =
                  residueRV realPuiseuxValuationRing rw := rfl
              rw [realize_ordResMonicPoly_on_residue _ _ _ ra rw haLift hwLift,
                ← residueRV_zero realPuiseuxValuationRing,
                (residueRV_injective realPuiseuxValuationRing).eq_iff, hEval,
                realize_ordResLe_on_residue _ _ _ ry rw hyLift hwLift] at hstep
              exact hstep hrw
            rw [← hry]
            exact congrArg (residueRV realPuiseuxValuationRing)
              (PuiseuxEuler.rcfOddRoot_unique (Residue realPuiseuxValuationRing) k ra hroot' hmin')
          · exact absurd (fun i => ⟨ra i, hra i⟩) hnot
        · intro hy
          left
          refine ⟨fun i => ⟨ra i, hra i⟩,
            ⟨PuiseuxEuler.rcfOddRoot (Residue realPuiseuxValuationRing) k ra, hy.symm⟩, ?_, ?_⟩
          · rw [realize_ordResMonicPoly_on_residue _ y v ra _ (fun i => (hra i).symm) hy,
              ← residueRV_zero realPuiseuxValuationRing,
              (residueRV_injective realPuiseuxValuationRing).eq_iff, hEval]
            exact PuiseuxEuler.rcfOddRoot_eval_eq_zero _ k ra
          · rintro w ⟨rw, rfl⟩ hroot
            have haLift : ∀ i, ((homogeneousArgs xs i).relabel (fun _ => Sum.inl)).realize MOrd
                (extendSortedAssignment (s := .rv) v (residueRV realPuiseuxValuationRing rw)) =
                residueRV realPuiseuxValuationRing (ra i) := fun i => by
              rw [SortedTerm.realize_relabel]; exact (hra i).symm
            have hyLift : (y.relabel (fun _ => Sum.inl)).realize MOrd
                (extendSortedAssignment (s := .rv) v (residueRV realPuiseuxValuationRing rw)) =
                residueRV realPuiseuxValuationRing (PuiseuxEuler.rcfOddRoot (Residue realPuiseuxValuationRing) k ra) := by
              rw [SortedTerm.realize_relabel]; exact hy
            have hwLift : (SortedTerm.var (.inr ⟨rfl⟩) :
                SortedTerm orderedFieldLanguage ℚ (AddSortedVar Var .rv) .rv).realize MOrd
                (extendSortedAssignment (s := .rv) v (residueRV realPuiseuxValuationRing rw)) =
                residueRV realPuiseuxValuationRing rw := rfl
            rw [realize_ordResMonicPoly_on_residue _ _ _ ra rw haLift hwLift,
              ← residueRV_zero realPuiseuxValuationRing,
              (residueRV_injective realPuiseuxValuationRing).eq_iff, hEval] at hroot
            rw [realize_ordResLe_on_residue _ _ _ _ rw hyLift hwLift]
            exact PuiseuxEuler.rcfOddRoot_le_of_eval_eq_zero _ k ra hroot
      · have hex : ∃ i : Fin (2 * k + 1), homogeneousArgs (fun j => (xs j).realize MOrd v) i ∉
            Set.range (residueRV realPuiseuxValuationRing) := by
          rw [harg]
          exact Classical.not_forall.mp hall
        rw [extendResidueOperation_off_residue _ _ hex]
        constructor
        · rintro (⟨hmem, _⟩ | ⟨_, hy0⟩)
          · exact absurd hmem hall
          · exact hy0
        · intro hy0
          exact Or.inr ⟨hall, hy0⟩

/-- Translate a `rcfUnivLanguage` sorted term into a graph formula in `orderedFieldLanguage`
defining `y = t.realize MUniv v`. -/
def sortedTermGraph {Var : TCsort → Type*} :
    {s : TCsort} → SortedTerm rcfUnivLanguage ℚ Var s →
    SortedFormula orderedFieldLanguage ℚ (AddSortedVar Var s)
  | _, .var x => .equal (.var (.inr ⟨rfl⟩)) (.var (.inl x))
  | _, .app f ts =>
      exSortList
        ((andFin fun i =>
            (sortedTermGraph (ts i)).relabel (fun _ w =>
              match w with
              | .inl x => sortListOldVar (.inl x)
              | .inr ⟨h⟩ => h ▸ sortListVar i)).conjunction
          (funcSymbolGraph f (fun i => .var (sortListVar i))
            (.var (sortListOldVar (.inr ⟨rfl⟩)))))

theorem realize_sortedTermGraph {Var : TCsort → Type*}
    {s : TCsort} (t : SortedTerm rcfUnivLanguage ℚ Var s)
    (v : ∀ u, Var u → PuiSort u) (y : PuiSort s) :
    (sortedTermGraph t).realize MOrd (extendSortedAssignment v y) ↔ y = t.realize MUniv v := by
  induction t with
  | var x => rfl
  | app f ts ih =>
    rw [sortedTermGraph, realize_exSortList]
    constructor
    · rintro ⟨xs, hxs⟩
      rw [SortedFormula.realize_conjunction, realize_andFin, realize_funcSymbolGraph] at hxs
      have hargs : ∀ i, xs i = (ts i).realize MUniv v := by
        intro i
        have hi := hxs.1 i
        rw [SortedFormula.realize_relabel] at hi
        have heq : (fun u => extendSortList (extendSortedAssignment v y) xs u ∘
            (fun w => match w with
              | .inl x => sortListOldVar (.inl x)
              | .inr ⟨h⟩ => h ▸ sortListVar i)) =
            extendSortedAssignment v (xs i) := by
          funext u w
          rcases w with x | ⟨⟨h⟩⟩
          · exact extendSortList_old _ _ _
          · subst h
            exact extendSortList_var (extendSortedAssignment v y) xs i
        rw [heq] at hi
        exact (ih i (xs i)).mp hi
      have hval : y = MUniv.funMap f xs := by
        have h2 := hxs.2
        simp only [SortedTerm.realize, extendSortList_old, extendSortList_var] at h2
        exact h2
      rw [hval, SortedTerm.realize]
      congr 1
      funext i
      exact hargs i
    · rintro rfl
      refine ⟨fun i => (ts i).realize MUniv v, ?_⟩
      rw [SortedFormula.realize_conjunction, realize_andFin, realize_funcSymbolGraph]
      refine ⟨fun i => ?_, ?_⟩
      · rw [SortedFormula.realize_relabel]
        have heq : (fun u => extendSortList
            (extendSortedAssignment v ((SortedTerm.app f ts).realize MUniv v))
            (fun j => (ts j).realize MUniv v) u ∘
            (fun w => match w with
              | .inl x => sortListOldVar (.inl x)
              | .inr ⟨h⟩ => h ▸ sortListVar i)) =
            extendSortedAssignment v ((ts i).realize MUniv v) := by
          funext u w
          rcases w with x | ⟨⟨h⟩⟩
          · exact extendSortList_old _ _ _
          · subst h
            exact extendSortList_var
              (extendSortedAssignment v ((SortedTerm.app f ts).realize MUniv v))
              (fun j => (ts j).realize MUniv v) i
        rw [heq]
        exact (ih i _).mpr rfl
      · simp only [SortedTerm.realize, extendSortList_old, extendSortList_var]
        rfl

/-- Map a relation symbol of `rcfUnivLanguage` back to the identical symbol of
`orderedFieldLanguage`. -/
private def unliftRelSymbol : {ss : List TCsort} →
    RelationSymbol rcfUnivLanguage ss → RelationSymbol orderedFieldLanguage ss
  | _, .vf .le => .vf Rel.le
  | _, .residueNonzero => .residueNonzero
  | _, .rvLE => .rvLE

private theorem realize_unliftRelSymbol {ss : List TCsort}
    (r : RelationSymbol rcfUnivLanguage ss) (xs : SortedArgs PuiSort ss) :
    MOrd.relMap (unliftRelSymbol r) xs ↔ MUniv.relMap r xs := by
  cases r with
  | vf g => cases g; rfl
  | residueNonzero => rfl
  | rvLE => rfl

/-- Translate any `rcfUnivLanguage` sorted formula into a semantically equivalent
`orderedFieldLanguage` sorted formula over `puR`. -/
def translateSortedFormula {Var : TCsort → Type*} :
    SortedFormula rcfUnivLanguage ℚ Var → SortedFormula orderedFieldLanguage ℚ Var
  | .falsum => .falsum
  | .equal (s := s) t₁ t₂ =>
      (SortedFormula.all s ((sortedTermGraph t₁).conjunction (sortedTermGraph t₂)).neg).neg
  | .rel r ts =>
      exSortList
        ((andFin fun i =>
            (sortedTermGraph (ts i)).relabel (fun _ w =>
              match w with
              | .inl x => sortListOldVar x
              | .inr ⟨h⟩ => h ▸ sortListVar i)).conjunction
          (.rel (unliftRelSymbol r) (fun i => .var (sortListVar i))))
  | .imp φ ψ => .imp (translateSortedFormula φ) (translateSortedFormula ψ)
  | .all s φ => .all s (translateSortedFormula φ)

theorem realize_translateSortedFormula {Var : TCsort → Type*}
    (φ : SortedFormula rcfUnivLanguage ℚ Var) :
    ∀ v : (∀ s, Var s → PuiSort s),
      (translateSortedFormula φ).realize MOrd v ↔ φ.realize MUniv v := by
  induction φ with
  | falsum => intro _; rfl
  | equal t₁ t₂ =>
    intro v
    simp only [translateSortedFormula, SortedFormula.realize_neg, SortedFormula.realize,
      SortedFormula.realize_conjunction, not_forall, not_not, realize_sortedTermGraph]
    exact ⟨fun ⟨y, h1, h2⟩ => h1.symm.trans h2, fun h => ⟨t₁.realize MUniv v, rfl, h⟩⟩
  | rel r ts =>
    intro v
    rw [translateSortedFormula, realize_exSortList]
    constructor
    · rintro ⟨xs, hxs⟩
      rw [SortedFormula.realize_conjunction, realize_andFin] at hxs
      have hargs : ∀ i, xs i = (ts i).realize MUniv v := by
        intro i
        have hi := hxs.1 i
        rw [SortedFormula.realize_relabel] at hi
        have heq : (fun u => extendSortList v xs u ∘
            (fun w => match w with
              | .inl x => sortListOldVar x
              | .inr ⟨h⟩ => h ▸ sortListVar i)) =
            extendSortedAssignment v (xs i) := by
          funext u w
          rcases w with x | ⟨⟨h⟩⟩
          · exact extendSortList_old _ _ _
          · subst h
            exact extendSortList_var v xs i
        rw [heq] at hi
        exact (realize_sortedTermGraph (ts i) v (xs i)).mp hi
      have hrel := hxs.2
      simp only [SortedFormula.realize, SortedTerm.realize, extendSortList_var,
        realize_unliftRelSymbol] at hrel
      change MUniv.relMap r (fun i => (ts i).realize MUniv v)
      rwa [show (fun i => (ts i).realize MUniv v) = xs from funext fun i => (hargs i).symm]
    · intro hrel
      refine ⟨fun i => (ts i).realize MUniv v, ?_⟩
      rw [SortedFormula.realize_conjunction, realize_andFin]
      refine ⟨fun i => ?_, ?_⟩
      · rw [SortedFormula.realize_relabel]
        have heq : (fun u => extendSortList v (fun j => (ts j).realize MUniv v) u ∘
            (fun w => match w with
              | .inl x => sortListOldVar x
              | .inr ⟨h⟩ => h ▸ sortListVar i)) =
            extendSortedAssignment v ((ts i).realize MUniv v) := by
          funext u w
          rcases w with x | ⟨⟨h⟩⟩
          · exact extendSortList_old _ _ _
          · subst h
            exact extendSortList_var v (fun j => (ts j).realize MUniv v) i
        rw [heq]
        exact (realize_sortedTermGraph (ts i) v _).mpr rfl
      · simp only [SortedFormula.realize, SortedTerm.realize, extendSortList_var,
          realize_unliftRelSymbol]
        exact hrel
  | imp φ ψ ihφ ihψ =>
    intro v; simp only [translateSortedFormula, SortedFormula.realize, ihφ v, ihψ v]
  | all s φ ih =>
    intro v; exact forall_congr' (fun x => ih (extendSortedAssignment v x))

/-- **Definitional-extension invariance on `puR`**: for every variable family `Var`, every
parameter set `A`, and every set `D`, definability in `realPuiseuxTCVFStructure`
(`orderedFieldLanguage`) is equivalent to definability in `realPuiseuxUnivTCVFStructure`
(`rcfUnivLanguage`). -/
theorem sortedDefinableOver_realPuiseuxTCVF_iff_univ {Var : TCsort → Type}
    (A : ∀ s, Set (PuiSort s)) (D : Set (SortedAssignment PuiSort Var)) :
    SortedDefinableOver MOrd A D ↔ SortedDefinableOver MUniv A D := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨liftSortedFormula φ, fun x => (hφ x).trans (realize_liftSortedFormula φ _).symm⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨translateSortedFormula φ, fun x => (hφ x).trans (realize_translateSortedFormula φ _).symm⟩

theorem isRVSet_realPuiseuxTCVF_iff_univ {I : Type} (D : Set (I → RealPuiseuxRV0)) :
    isRVSet MOrd realPuiseuxOrdFullBase D ↔ isRVSet MUniv realPuiseuxFullBase D :=
  sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _

theorem definableRelation_realPuiseuxTCVF_iff_univ {U V : TCsort → Type}
    (R : SortedAssignment PuiSort U → SortedAssignment PuiSort V → Prop) :
    DefinableRelation MOrd realPuiseuxOrdFullBase.carrier R ↔
      DefinableRelation MUniv realPuiseuxFullBase.carrier R :=
  sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _

theorem mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ {U V : TCsort → Type}
    (A : Set (SortedAssignment PuiSort U)) (B : Set (SortedAssignment PuiSort V)) :
    MixedDefinablyEquivalent MOrd realPuiseuxOrdFullBase A B ↔
      MixedDefinablyEquivalent MUniv realPuiseuxFullBase A B :=
  exists_congr fun _ => definableRelation_realPuiseuxTCVF_iff_univ _

theorem rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ {I J : Type}
    (A : Set (I → RealPuiseuxRV0)) (B : Set (J → RealPuiseuxRV0)) :
    RVDefinablyEquivalent MOrd realPuiseuxOrdFullBase.carrier A B ↔
      RVDefinablyEquivalent MUniv realPuiseuxFullBase.carrier A B :=
  exists_congr fun _ => sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _

/-! #### 3C. Strict category equivalences and semiring/ring isomorphisms (`MOrd` ↔ `MUniv`) -/

section CategoricalEquiv

local instance : TopologicalSpace (PuiSort .vf) := Preorder.topology RealPuiseux

def ordFieldObjToUniv {k : ℕ}
    (A : FieldObject MOrd realPuiseuxOrdFullBase k) :
    FieldObject MUniv realPuiseuxFullBase k where
  vfArity := A.vfArity
  rvArity := A.rvArity
  carrier := A.carrier
  definable := (sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp A.definable
  dimension := A.dimension
  finiteFibers := A.finiteFibers

def univFieldObjToOrd {k : ℕ}
    (A : FieldObject MUniv realPuiseuxFullBase k) :
    FieldObject MOrd realPuiseuxOrdFullBase k where
  vfArity := A.vfArity
  rvArity := A.rvArity
  carrier := A.carrier
  definable := (sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr A.definable
  dimension := A.dimension
  finiteFibers := A.finiteFibers

def ordRVObjToUniv {k : ℕ} (U : RVObject MOrd realPuiseuxOrdFullBase k) :
    RVObject MUniv realPuiseuxFullBase k where
  arity := U.arity
  carrier := U.carrier
  definable := (isRVSet_realPuiseuxTCVF_iff_univ _).mp U.definable
  label := U.label
  graph := (sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp U.graph
  nonzero := U.nonzero
  finiteFibers := U.finiteFibers

def univRVObjToOrd {k : ℕ} (U : RVObject MUniv realPuiseuxFullBase k) :
    RVObject MOrd realPuiseuxOrdFullBase k where
  arity := U.arity
  carrier := U.carrier
  definable := (isRVSet_realPuiseuxTCVF_iff_univ _).mpr U.definable
  label := U.label
  graph := (sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr U.graph
  nonzero := U.nonzero
  finiteFibers := U.finiteFibers

def ordTaggedObjToUniv (U : RVTaggedObject MOrd realPuiseuxOrdFullBase) :
    RVTaggedObject MUniv realPuiseuxFullBase :=
  ⟨U.1, fun l => ⟨(U.2 l).1, ordRVObjToUniv (U.2 l).2⟩⟩

def univTaggedObjToOrd (U : RVTaggedObject MUniv realPuiseuxFullBase) :
    RVTaggedObject MOrd realPuiseuxOrdFullBase :=
  ⟨U.1, fun l => ⟨(U.2 l).1, univRVObjToOrd (U.2 l).2⟩⟩

def ordRVFamilyToUniv (A : RVFamily MOrd realPuiseuxOrdFullBase) :
    RVFamily MUniv realPuiseuxFullBase where
  Tag := A.Tag
  finiteTag := A.finiteTag
  Coord := A.Coord
  finiteCoord := A.finiteCoord
  piece := A.piece
  definable i := (isRVSet_realPuiseuxTCVF_iff_univ _).mp (A.definable i)

def univRVFamilyToOrd (A : RVFamily MUniv realPuiseuxFullBase) :
    RVFamily MOrd realPuiseuxOrdFullBase where
  Tag := A.Tag
  finiteTag := A.finiteTag
  Coord := A.Coord
  finiteCoord := A.finiteCoord
  piece := A.piece
  definable i := (isRVSet_realPuiseuxTCVF_iff_univ _).mpr (A.definable i)

/-- Strict category equivalence `TVF k ≌ VFCat MUniv realPuiseuxFullBase k`. -/
def ordToUnivVFCatEquiv (k : ℕ) :
    VFCat MOrd realPuiseuxOrdFullBase k ≌ VFCat MUniv realPuiseuxFullBase k where
  functor :=
    { obj := fun A => ⟨ordFieldObjToUniv A.obj⟩
      map := fun f => ⟨f.equiv, (definableRelation_realPuiseuxTCVF_iff_univ _).mp f.graph⟩
      map_id := fun _ => MixedDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => MixedDefBij.ext _ _ (fun _ => rfl) }
  inverse :=
    { obj := fun A => ⟨univFieldObjToOrd A.obj⟩
      map := fun f => ⟨f.equiv, (definableRelation_realPuiseuxTCVF_iff_univ _).mpr f.graph⟩
      map_id := fun _ => MixedDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => MixedDefBij.ext _ _ (fun _ => rfl) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => MixedDefBij.ext _ _ (fun _ => rfl))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => MixedDefBij.ext _ _ (fun _ => rfl))
  functor_unitIso_comp := fun _ => MixedDefBij.ext _ _ (fun _ => rfl)

/-- Strict category equivalence `TVFStar ≌ VFTotalCat MUniv realPuiseuxFullBase`. -/
def ordToUnivVFTotalCatEquiv :
    VFTotalCat MOrd realPuiseuxOrdFullBase ≌ VFTotalCat MUniv realPuiseuxFullBase where
  functor :=
    { obj := fun A => ⟨⟨A.obj.1, ordFieldObjToUniv A.obj.2⟩⟩
      map := fun f => ⟨f.equiv, (definableRelation_realPuiseuxTCVF_iff_univ _).mp f.graph⟩
      map_id := fun _ => MixedDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => MixedDefBij.ext _ _ (fun _ => rfl) }
  inverse :=
    { obj := fun A => ⟨⟨A.obj.1, univFieldObjToOrd A.obj.2⟩⟩
      map := fun f => ⟨f.equiv, (definableRelation_realPuiseuxTCVF_iff_univ _).mpr f.graph⟩
      map_id := fun _ => MixedDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => MixedDefBij.ext _ _ (fun _ => rfl) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => MixedDefBij.ext _ _ (fun _ => rfl))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => MixedDefBij.ext _ _ (fun _ => rfl))
  functor_unitIso_comp := fun _ => MixedDefBij.ext _ _ (fun _ => rfl)

/-- Strict category equivalence `TRV k ≌ RVCat MUniv realPuiseuxFullBase k`. -/
def ordToUnivRVCatEquiv (k : ℕ) :
    RVCat MOrd realPuiseuxOrdFullBase k ≌ RVCat MUniv realPuiseuxFullBase k where
  functor :=
    { obj := fun U => ⟨ordRVObjToUniv U.obj⟩
      map := fun f => ⟨f.equiv, (sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp f.graph⟩
      map_id := fun _ => RVDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVDefBij.ext _ _ (fun _ => rfl) }
  inverse :=
    { obj := fun U => ⟨univRVObjToOrd U.obj⟩
      map := fun f => ⟨f.equiv, (sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr f.graph⟩
      map_id := fun _ => RVDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVDefBij.ext _ _ (fun _ => rfl) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVDefBij.ext _ _ (fun _ => rfl))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVDefBij.ext _ _ (fun _ => rfl))
  functor_unitIso_comp := fun _ => RVDefBij.ext _ _ (fun _ => rfl)

/-- Strict category equivalence `TRVStar ≌ RVTotalCat MUniv realPuiseuxFullBase`. -/
def ordToUnivRVTotalCatEquiv :
    RVTotalCat MOrd realPuiseuxOrdFullBase ≌ RVTotalCat MUniv realPuiseuxFullBase where
  functor :=
    { obj := fun U => ⟨ordTaggedObjToUniv U.obj⟩
      map := fun f =>
        ⟨⟨f.equiv, fun i j => (isRVSet_realPuiseuxTCVF_iff_univ _).mp (f.graph i j)⟩, f.preserve_deg⟩
      map_id := fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVTaggedDefBij.ext _ _ (fun _ => rfl) }
  inverse :=
    { obj := fun U => ⟨univTaggedObjToOrd U.obj⟩
      map := fun f =>
        ⟨⟨f.equiv, fun i j => (isRVSet_realPuiseuxTCVF_iff_univ _).mpr (f.graph i j)⟩, f.preserve_deg⟩
      map_id := fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVTaggedDefBij.ext _ _ (fun _ => rfl) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl))
  functor_unitIso_comp := fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl)

/-- Strict category equivalence `TRVAtMost k ≌ RVAtMostCat MUniv realPuiseuxFullBase k`. -/
def ordToUnivRVAtMostCatEquiv (k : ℕ) :
    RVAtMostCat MOrd realPuiseuxOrdFullBase k ≌ RVAtMostCat MUniv realPuiseuxFullBase k where
  functor :=
    { obj := fun U => ⟨ordTaggedObjToUniv U.obj, U.degreeAtMost⟩
      map := fun f =>
        ⟨⟨f.equiv, fun i j => (isRVSet_realPuiseuxTCVF_iff_univ _).mp (f.graph i j)⟩, f.preserve_deg⟩
      map_id := fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVTaggedDefBij.ext _ _ (fun _ => rfl) }
  inverse :=
    { obj := fun U => ⟨univTaggedObjToOrd U.obj, U.degreeAtMost⟩
      map := fun f =>
        ⟨⟨f.equiv, fun i j => (isRVSet_realPuiseuxTCVF_iff_univ _).mpr (f.graph i j)⟩, f.preserve_deg⟩
      map_id := fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVTaggedDefBij.ext _ _ (fun _ => rfl) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl))
  functor_unitIso_comp := fun _ => RVTaggedDefBij.ext _ _ (fun _ => rfl)

/-- Strict category equivalence `TRESGraded k ≌ RESGradedCat MUniv realPuiseuxFullBase ... k`. -/
def ordToUnivRESGradedCatEquiv (k : ℕ) :
    RESGradedCat MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel k ≌
      RESGradedCat MUniv realPuiseuxFullBase realPuiseuxSignedLabel k where
  functor :=
    { obj := fun U => ⟨ordRVObjToUniv U.obj, U.isResidue⟩
      map := fun f => ⟨f.equiv, (sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp f.graph⟩
      map_id := fun _ => RVDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVDefBij.ext _ _ (fun _ => rfl) }
  inverse :=
    { obj := fun U => ⟨univRVObjToOrd U.obj, U.isResidue⟩
      map := fun f => ⟨f.equiv, (sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr f.graph⟩
      map_id := fun _ => RVDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVDefBij.ext _ _ (fun _ => rfl) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVDefBij.ext _ _ (fun _ => rfl))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVDefBij.ext _ _ (fun _ => rfl))
  functor_unitIso_comp := fun _ => RVDefBij.ext _ _ (fun _ => rfl)

/-- Strict category equivalence `TRES ≌ RESCat MUniv realPuiseuxFullBase ...`. -/
def ordToUnivRESCatEquiv :
    RESCat MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel ≌
      RESCat MUniv realPuiseuxFullBase realPuiseuxSignedLabel where
  functor :=
    { obj := fun A => ⟨ordRVFamilyToUniv A.obj, A.hasFiniteValues⟩
      map := fun f => ⟨f.equiv, fun i j => (isRVSet_realPuiseuxTCVF_iff_univ _).mp (f.graph i j)⟩
      map_id := fun _ => RVFamilyDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVFamilyDefBij.ext _ _ (fun _ => rfl) }
  inverse :=
    { obj := fun A => ⟨univRVFamilyToOrd A.obj, A.hasFiniteValues⟩
      map := fun f => ⟨f.equiv, fun i j => (isRVSet_realPuiseuxTCVF_iff_univ _).mpr (f.graph i j)⟩
      map_id := fun _ => RVFamilyDefBij.ext _ _ (fun _ => rfl)
      map_comp := fun _ _ => RVFamilyDefBij.ext _ _ (fun _ => rfl) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVFamilyDefBij.ext _ _ (fun _ => rfl))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => RVFamilyDefBij.ext _ _ (fun _ => rfl))
  functor_unitIso_comp := fun _ => RVFamilyDefBij.ext _ _ (fun _ => rfl)

def ordVFObjEquiv :
    VFObject MOrd realPuiseuxOrdFullBase ≃ VFObject MUniv realPuiseuxFullBase where
  toFun A := ⟨A.1, ordFieldObjToUniv A.2⟩
  invFun A := ⟨A.1, univFieldObjToOrd A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ordToUniv_vfRelation
    {a b : VFExpression MOrd realPuiseuxOrdFullBase}
    (h : VFRelation MOrd realPuiseuxOrdFullBase a b) :
    VFRelation MUniv realPuiseuxFullBase
      (MvPolynomial.rename ordVFObjEquiv a) (MvPolynomial.rename ordVFObjEquiv b) := by
  cases h with
  | iso A B h =>
    simp only [MvPolynomial.rename_X]
    exact .iso (ordVFObjEquiv A) (ordVFObjEquiv B)
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp h)
  | zero A h =>
    simp only [MvPolynomial.rename_X, map_zero]
    exact .zero (ordVFObjEquiv A) h
  | one A h =>
    simp only [MvPolynomial.rename_X, map_one]
    exact .one (ordVFObjEquiv A) h
  | cut A B C D E hd he disj cover iB iC =>
    simp only [MvPolynomial.rename_X, map_add]
    exact .cut (ordVFObjEquiv A) (ordVFObjEquiv B) (ordVFObjEquiv C) D E
      ((sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hd)
      ((sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp he)
      disj cover
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp iB)
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp iC)
  | product A B C e =>
    simp only [MvPolynomial.rename_X, map_mul]
    exact .product (ordVFObjEquiv A) (ordVFObjEquiv B) (ordVFObjEquiv C)
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp e)

private theorem univToOrd_vfRelation
    {a b : VFExpression MUniv realPuiseuxFullBase}
    (h : VFRelation MUniv realPuiseuxFullBase a b) :
    VFRelation MOrd realPuiseuxOrdFullBase
      (MvPolynomial.rename ordVFObjEquiv.symm a) (MvPolynomial.rename ordVFObjEquiv.symm b) := by
  cases h with
  | iso A B h =>
    simp only [MvPolynomial.rename_X]
    exact .iso (ordVFObjEquiv.symm A) (ordVFObjEquiv.symm B)
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr h)
  | zero A h =>
    simp only [MvPolynomial.rename_X, map_zero]
    exact .zero (ordVFObjEquiv.symm A) h
  | one A h =>
    simp only [MvPolynomial.rename_X, map_one]
    exact .one (ordVFObjEquiv.symm A) h
  | cut A B C D E hd he disj cover iB iC =>
    simp only [MvPolynomial.rename_X, map_add]
    exact .cut (ordVFObjEquiv.symm A) (ordVFObjEquiv.symm B) (ordVFObjEquiv.symm C) D E
      ((sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr hd)
      ((sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr he)
      disj cover
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr iB)
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr iC)
  | product A B C e =>
    simp only [MvPolynomial.rename_X, map_mul]
    exact .product (ordVFObjEquiv.symm A) (ordVFObjEquiv.symm B) (ordVFObjEquiv.symm C)
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr e)

/-- Semiring isomorphism `K₊ TVF_*` (`MOrd`) `≃+*` `VFSemiring MUniv realPuiseuxFullBase`. -/
def ordToUnivVFSemiringEquiv :
    VFSemiring MOrd realPuiseuxOrdFullBase ≃+* VFSemiring MUniv realPuiseuxFullBase := by
  let fwdPoly := MvPolynomial.rename (R := ℕ) ordVFObjEquiv
  let bwdPoly := MvPolynomial.rename (R := ℕ) ordVFObjEquiv.symm
  let fwd : VFSemiring MOrd realPuiseuxOrdFullBase →+* VFSemiring MUniv realPuiseuxFullBase :=
    (ringConGen (VFRelation MOrd realPuiseuxOrdFullBase)).lift
      (((ringConGen (VFRelation MUniv realPuiseuxFullBase)).mk').comp fwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun _ _ h => field_scissors_sound MUniv realPuiseuxFullBase (ordToUniv_vfRelation h))
  let bwd : VFSemiring MUniv realPuiseuxFullBase →+* VFSemiring MOrd realPuiseuxOrdFullBase :=
    (ringConGen (VFRelation MUniv realPuiseuxFullBase)).lift
      (((ringConGen (VFRelation MOrd realPuiseuxOrdFullBase)).mk').comp bwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun _ _ h => field_scissors_sound MOrd realPuiseuxOrdFullBase (univToOrd_vfRelation h))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen (VFRelation MUniv realPuiseuxFullBase)).mk'_surjective x
    change (ringConGen _).mk' (fwdPoly (bwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename, show (ordVFObjEquiv ∘ ordVFObjEquiv.symm) = id from funext fun _ => rfl,
      MvPolynomial.rename_id]
    rfl
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen (VFRelation MOrd realPuiseuxOrdFullBase)).mk'_surjective x
    change (ringConGen _).mk' (bwdPoly (fwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename, show (ordVFObjEquiv.symm ∘ ordVFObjEquiv) = id from funext fun _ => rfl,
      MvPolynomial.rename_id]
    rfl

theorem ordToUnivVFSemiringEquiv_fieldClass
    (A : VFObject MOrd realPuiseuxOrdFullBase) :
    ordToUnivVFSemiringEquiv (fieldClass MOrd realPuiseuxOrdFullBase A) =
      fieldClass MUniv realPuiseuxFullBase ⟨A.1, ordFieldObjToUniv A.2⟩ := by
  change (ringConGen (VFRelation MUniv realPuiseuxFullBase)).mk'
      (MvPolynomial.rename ordVFObjEquiv (MvPolynomial.X A)) = _
  rw [MvPolynomial.rename_X]
  rfl

def ordGradedObjEquiv :
    GradedObject MOrd realPuiseuxOrdFullBase ≃ GradedObject MUniv realPuiseuxFullBase where
  toFun U := ⟨U.1, ordRVObjToUniv U.2⟩
  invFun U := ⟨U.1, univRVObjToOrd U.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ordToUniv_rvRelation
    {a b : RVExpression MOrd realPuiseuxOrdFullBase}
    (h : RVRelation MOrd realPuiseuxOrdFullBase a b) :
    RVRelation MUniv realPuiseuxFullBase
      (MvPolynomial.rename ordGradedObjEquiv a) (MvPolynomial.rename ordGradedObjEquiv b) := by
  cases h with
  | iso U V e =>
    simp only [MvPolynomial.rename_X]
    exact .iso (ordRVObjToUniv U) (ordRVObjToUniv V)
      ((rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp e)
  | zero U h =>
    simp only [MvPolynomial.rename_X, map_zero]
    exact .zero (ordRVObjToUniv U) h
  | one U h =>
    simp only [MvPolynomial.rename_X, map_one]
    exact .one (ordRVObjToUniv U) h
  | cut U V W A B ha hb disj cover ea eb =>
    simp only [MvPolynomial.rename_X, map_add]
    exact .cut (ordRVObjToUniv U) (ordRVObjToUniv V) (ordRVObjToUniv W) A B
      ((isRVSet_realPuiseuxTCVF_iff_univ _).mp ha)
      ((isRVSet_realPuiseuxTCVF_iff_univ _).mp hb)
      disj cover
      ((rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp ea)
      ((rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp eb)
  | prod U V W e =>
    simp only [MvPolynomial.rename_X, map_mul]
    exact .prod (ordRVObjToUniv U) (ordRVObjToUniv V) (ordRVObjToUniv W)
      ((rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp e)

private theorem univToOrd_rvRelation
    {a b : RVExpression MUniv realPuiseuxFullBase}
    (h : RVRelation MUniv realPuiseuxFullBase a b) :
    RVRelation MOrd realPuiseuxOrdFullBase
      (MvPolynomial.rename ordGradedObjEquiv.symm a) (MvPolynomial.rename ordGradedObjEquiv.symm b) := by
  cases h with
  | iso U V e =>
    simp only [MvPolynomial.rename_X]
    exact .iso (univRVObjToOrd U) (univRVObjToOrd V)
      ((rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr e)
  | zero U h =>
    simp only [MvPolynomial.rename_X, map_zero]
    exact .zero (univRVObjToOrd U) h
  | one U h =>
    simp only [MvPolynomial.rename_X, map_one]
    exact .one (univRVObjToOrd U) h
  | cut U V W A B ha hb disj cover ea eb =>
    simp only [MvPolynomial.rename_X, map_add]
    exact .cut (univRVObjToOrd U) (univRVObjToOrd V) (univRVObjToOrd W) A B
      ((isRVSet_realPuiseuxTCVF_iff_univ _).mpr ha)
      ((isRVSet_realPuiseuxTCVF_iff_univ _).mpr hb)
      disj cover
      ((rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr ea)
      ((rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr eb)
  | prod U V W e =>
    simp only [MvPolynomial.rename_X, map_mul]
    exact .prod (univRVObjToOrd U) (univRVObjToOrd V) (univRVObjToOrd W)
      ((rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr e)

/-- Semiring isomorphism `K₊ TRV[*]` (`MOrd`) `≃+*` `RVSemiring MUniv realPuiseuxFullBase`. -/
def ordToUnivRVSemiringEquiv :
    RVSemiring MOrd realPuiseuxOrdFullBase ≃+* RVSemiring MUniv realPuiseuxFullBase := by
  let fwdPoly := MvPolynomial.rename (R := ℕ) ordGradedObjEquiv
  let bwdPoly := MvPolynomial.rename (R := ℕ) ordGradedObjEquiv.symm
  let fwd : RVSemiring MOrd realPuiseuxOrdFullBase →+* RVSemiring MUniv realPuiseuxFullBase :=
    (ringConGen (RVRelation MOrd realPuiseuxOrdFullBase)).lift
      (((ringConGen (RVRelation MUniv realPuiseuxFullBase)).mk').comp fwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun _ _ h => scissors_sound MUniv realPuiseuxFullBase (ordToUniv_rvRelation h))
  let bwd : RVSemiring MUniv realPuiseuxFullBase →+* RVSemiring MOrd realPuiseuxOrdFullBase :=
    (ringConGen (RVRelation MUniv realPuiseuxFullBase)).lift
      (((ringConGen (RVRelation MOrd realPuiseuxOrdFullBase)).mk').comp bwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun _ _ h => scissors_sound MOrd realPuiseuxOrdFullBase (univToOrd_rvRelation h))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen (RVRelation MUniv realPuiseuxFullBase)).mk'_surjective x
    change (ringConGen _).mk' (fwdPoly (bwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename,
      show (ordGradedObjEquiv ∘ ordGradedObjEquiv.symm) = id from funext fun _ => rfl,
      MvPolynomial.rename_id]
    rfl
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen (RVRelation MOrd realPuiseuxOrdFullBase)).mk'_surjective x
    change (ringConGen _).mk' (bwdPoly (fwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename,
      show (ordGradedObjEquiv.symm ∘ ordGradedObjEquiv) = id from funext fun _ => rfl,
      MvPolynomial.rename_id]
    rfl

theorem ordToUnivRVSemiringEquiv_objectClass
    (U : GradedObject MOrd realPuiseuxOrdFullBase) :
    ordToUnivRVSemiringEquiv (objectClass MOrd realPuiseuxOrdFullBase U) =
      objectClass MUniv realPuiseuxFullBase ⟨U.1, ordRVObjToUniv U.2⟩ := by
  change (ringConGen (RVRelation MUniv realPuiseuxFullBase)).mk'
      (MvPolynomial.rename ordGradedObjEquiv (MvPolynomial.X U)) = _
  rw [MvPolynomial.rename_X]
  rfl

/-- Semiring isomorphism `K₊ TRES[*]` (`MOrd`) `≃+*` `ResidueSemiring MUniv realPuiseuxFullBase`. -/
def ordToUnivResidueSemiringEquiv :
    ResidueSemiring MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel ≃+*
      ResidueSemiring MUniv realPuiseuxFullBase realPuiseuxSignedLabel := by
  let eObj : ResidueObject MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel ≃
      ResidueObject MUniv realPuiseuxFullBase realPuiseuxSignedLabel :=
    { toFun := fun U => ⟨ordGradedObjEquiv U.1, U.2⟩
      invFun := fun U => ⟨ordGradedObjEquiv.symm U.1, U.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let fwdPoly := MvPolynomial.rename (R := ℕ) eObj
  let bwdPoly := MvPolynomial.rename (R := ℕ) eObj.symm
  have hRelFwd (a b : MvPolynomial (ResidueObject MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel) ℕ)
      (h : residueRelation MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel a b) :
      residueRelation MUniv realPuiseuxFullBase realPuiseuxSignedLabel (fwdPoly a) (fwdPoly b) := by
    unfold residueRelation at h ⊢
    have hcomp (p : MvPolynomial (ResidueObject MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel) ℕ) :
        MvPolynomial.rename Subtype.val (fwdPoly p) =
          MvPolynomial.rename ordGradedObjEquiv (MvPolynomial.rename Subtype.val p) := by
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
    rw [hcomp a, hcomp b]
    exact ordToUniv_rvRelation h
  have hRelBwd (a b : MvPolynomial (ResidueObject MUniv realPuiseuxFullBase realPuiseuxSignedLabel) ℕ)
      (h : residueRelation MUniv realPuiseuxFullBase realPuiseuxSignedLabel a b) :
      residueRelation MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel (bwdPoly a) (bwdPoly b) := by
    unfold residueRelation at h ⊢
    have hcomp (p : MvPolynomial (ResidueObject MUniv realPuiseuxFullBase realPuiseuxSignedLabel) ℕ) :
        MvPolynomial.rename Subtype.val (bwdPoly p) =
          MvPolynomial.rename ordGradedObjEquiv.symm (MvPolynomial.rename Subtype.val p) := by
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
    rw [hcomp a, hcomp b]
    exact univToOrd_rvRelation h
  let fwd : ResidueSemiring MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel →+*
      ResidueSemiring MUniv realPuiseuxFullBase realPuiseuxSignedLabel :=
    (ringConGen _).lift (((ringConGen _).mk').comp fwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun a b h => Quotient.sound (RingConGen.Rel.of _ _ (hRelFwd a b h)))
  let bwd : ResidueSemiring MUniv realPuiseuxFullBase realPuiseuxSignedLabel →+*
      ResidueSemiring MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel :=
    (ringConGen _).lift (((ringConGen _).mk').comp bwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun a b h => Quotient.sound (RingConGen.Rel.of _ _ (hRelBwd a b h)))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen _).mk'_surjective x
    change (ringConGen _).mk' (fwdPoly (bwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename, show (eObj ∘ eObj.symm) = id from funext fun _ => rfl,
      MvPolynomial.rename_id]
    rfl
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen _).mk'_surjective x
    change (ringConGen _).mk' (bwdPoly (fwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename, show (eObj.symm ∘ eObj) = id from funext fun _ => rfl,
      MvPolynomial.rename_id]
    rfl

theorem ordToUnivResidueSemiringEquiv_residueClass {k : ℕ}
    (U : RVObject MOrd realPuiseuxOrdFullBase k)
    (hu : U.IsResidue MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel) :
    ordToUnivResidueSemiringEquiv (residueClass U hu) =
      residueClass (ordRVObjToUniv U) hu := by
  change (ringConGen _).mk' (MvPolynomial.rename _ (MvPolynomial.X _)) = _
  rw [MvPolynomial.rename_X]
  rfl

/-- Semiring isomorphism `RVFamily.Classes MOrd ≃+* RVFamily.Classes MUniv`. -/
def ordToUnivRVFamilyClassesEquiv :
    RVFamily.Classes MOrd realPuiseuxOrdFullBase ≃+* RVFamily.Classes MUniv realPuiseuxFullBase := by
  let fwdFun : RVFamily.Classes MOrd realPuiseuxOrdFullBase →
      RVFamily.Classes MUniv realPuiseuxFullBase :=
    Quotient.lift (fun A => RVFamily.cls (ordRVFamilyToUniv A)) (fun A B ⟨e, he⟩ =>
      Quotient.sound ⟨e, fun i j => (isRVSet_realPuiseuxTCVF_iff_univ _).mp (he i j)⟩)
  let bwdFun : RVFamily.Classes MUniv realPuiseuxFullBase →
      RVFamily.Classes MOrd realPuiseuxOrdFullBase :=
    Quotient.lift (fun A => RVFamily.cls (univRVFamilyToOrd A)) (fun A B ⟨e, he⟩ =>
      Quotient.sound ⟨e, fun i j => (isRVSet_realPuiseuxTCVF_iff_univ _).mpr (he i j)⟩)
  exact
    { toFun := fwdFun
      invFun := bwdFun
      left_inv := by rintro ⟨A⟩; rfl
      right_inv := by rintro ⟨A⟩; rfl
      map_mul' := by
        rintro ⟨A⟩ ⟨B⟩
        exact Quotient.sound (RVFamily.iso_refl _)
      map_add' := by
        rintro ⟨A⟩ ⟨B⟩
        exact Quotient.sound (RVFamily.iso_retag _ _ (Equiv.refl _) fun i => by
          rcases i with i | j
          · exact rv_reindex_equivalent MUniv realPuiseuxFullBase (Equiv.refl _) _
              ((ordRVFamilyToUniv A).definable i)
          · exact rv_reindex_equivalent MUniv realPuiseuxFullBase (Equiv.refl _) _
              ((ordRVFamilyToUniv B).definable j)) }

/-- Semiring isomorphism `K₊ TRES` (`MOrd`) `≃+*` `finiteValueFamilies MUniv realPuiseuxFullBase`. -/
def ordToUnivFiniteValueFamiliesEquiv :
    finiteValueFamilies MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel ≃+*
      finiteValueFamilies MUniv realPuiseuxFullBase realPuiseuxSignedLabel where
  toFun x := ⟨ordToUnivRVFamilyClassesEquiv x.1, by
    obtain ⟨A, hA, hx⟩ := x.2
    exact ⟨ordRVFamilyToUniv A, hA, by rw [← hx]; rfl⟩⟩
  invFun y := ⟨ordToUnivRVFamilyClassesEquiv.symm y.1, by
    obtain ⟨A, hA, hy⟩ := y.2
    exact ⟨univRVFamilyToOrd A, hA, by rw [← hy]; rfl⟩⟩
  left_inv x := Subtype.ext (ordToUnivRVFamilyClassesEquiv.symm_apply_apply x.1)
  right_inv y := Subtype.ext (ordToUnivRVFamilyClassesEquiv.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul ordToUnivRVFamilyClassesEquiv _ _)
  map_add' _ _ := Subtype.ext (map_add ordToUnivRVFamilyClassesEquiv _ _)

theorem ordToUnivRVSemiringEquiv_residuePoint :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
    letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
      PuiseuxEuler.realPuiseuxResidueUnivStructure
    ordToUnivRVSemiringEquiv
      (residuePointClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase) =
      residuePointClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxFullBase := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
  letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
    PuiseuxEuler.realPuiseuxResidueUnivStructure
  change ordToUnivRVSemiringEquiv (objectClass MOrd realPuiseuxOrdFullBase _) =
    objectClass MUniv realPuiseuxFullBase _
  rw [ordToUnivRVSemiringEquiv_objectClass]
  apply scissors_sound MUniv realPuiseuxFullBase
  apply RVRelation.iso
  exact ⟨(RVDefBij.refl MUniv realPuiseuxFullBase (residuePointObject realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxFullBase).definable).equiv,
    (RVDefBij.refl MUniv realPuiseuxFullBase (residuePointObject realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxFullBase).definable).graph⟩

theorem ordToUnivRVSemiringEquiv_multiplier
    (hnegU : rv realPuiseuxValuationRing (-1) ∈ realPuiseuxFullBase.carrier .rv) :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
    letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
      PuiseuxEuler.realPuiseuxResidueUnivStructure
    ordToUnivRVSemiringEquiv
      (multiplierClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg) =
      multiplierClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxFullBase hnegU := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
  letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
    PuiseuxEuler.realPuiseuxResidueUnivStructure
  change ordToUnivRVSemiringEquiv (objectClass MOrd realPuiseuxOrdFullBase _) =
    objectClass MUniv realPuiseuxFullBase _
  rw [ordToUnivRVSemiringEquiv_objectClass]
  apply scissors_sound MUniv realPuiseuxFullBase
  apply RVRelation.iso
  exact ⟨(RVDefBij.refl MUniv realPuiseuxFullBase (multiplierObject realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxFullBase hnegU).definable).equiv,
    (RVDefBij.refl MUniv realPuiseuxFullBase (multiplierObject realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxFullBase hnegU).definable).graph⟩

theorem ordToUnivVFSemiringEquiv_liftObjectClass
    (U : GradedObject MOrd realPuiseuxOrdFullBase) :
    ordToUnivVFSemiringEquiv (liftObjectClass U) =
      liftObjectClass (⟨U.1, ordRVObjToUniv U.2⟩ : GradedObject MUniv realPuiseuxFullBase) := by
  rw [liftObjectClass, liftObjectClass, ordToUnivVFSemiringEquiv_fieldClass]
  apply fieldClass_of_iso MUniv realPuiseuxFullBase
  change MixedDefinablyEquivalent MUniv realPuiseuxFullBase
    (ObjectLift.carrier (ordRVObjToUniv U.2)) (ObjectLift.carrier (ordRVObjToUniv U.2))
  exact MixedDefinablyEquivalent.refl (ObjectLift.definable (ordRVObjToUniv U.2))

theorem ordToUnivFiniteValueFamiliesEquiv_forgetDegree
    (a : ResidueSemiring MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel) :
    ordToUnivFiniteValueFamiliesEquiv (forgetDegree MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel a) =
      forgetDegree MUniv realPuiseuxFullBase realPuiseuxSignedLabel (ordToUnivResidueSemiringEquiv a) := by
  obtain ⟨p, rfl⟩ := (ringConGen (residueRelation MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel)).mk'_surjective a
  have hhom : (ordToUnivFiniteValueFamiliesEquiv.toRingHom.comp
        (forgetDegree MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel)).comp
        (ringConGen (residueRelation MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel)).mk' =
      ((forgetDegree MUniv realPuiseuxFullBase realPuiseuxSignedLabel).comp
        ordToUnivResidueSemiringEquiv.toRingHom).comp
        (ringConGen (residueRelation MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel)).mk' := by
    apply MvPolynomial.ringHom_ext
    · intro n
      change ordToUnivFiniteValueFamiliesEquiv
          (forgetDegree MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel ((ringConGen _).mk' (MvPolynomial.C n))) =
        forgetDegree MUniv realPuiseuxFullBase realPuiseuxSignedLabel
          (ordToUnivResidueSemiringEquiv ((ringConGen _).mk' (MvPolynomial.C n)))
      rw [show (MvPolynomial.C n : MvPolynomial _ ℕ) = (n : MvPolynomial _ ℕ) from rfl]
      simp only [map_natCast]
    · rintro ⟨⟨k, U⟩, hu⟩
      apply Subtype.ext
      change ordToUnivRVFamilyClassesEquiv
          ((forgetDegree MOrd realPuiseuxOrdFullBase realPuiseuxSignedLabel (residueClass U hu) :
            RVFamily.Classes MOrd realPuiseuxOrdFullBase)) =
        (forgetDegree MUniv realPuiseuxFullBase realPuiseuxSignedLabel
          (ordToUnivResidueSemiringEquiv (residueClass U hu)) :
            RVFamily.Classes MUniv realPuiseuxFullBase)
      rw [forgetDegree_class, ordToUnivResidueSemiringEquiv_residueClass, forgetDegree_class]
      exact Quotient.sound (RVFamily.iso_refl _)
  exact DFunLike.congr_fun hhom p

theorem ordToUniv_liftsRVIsomorphisms_iff :
    LiftsRVIsomorphisms MOrd realPuiseuxOrdFullBase ↔
      LiftsRVIsomorphisms MUniv realPuiseuxFullBase := by
  constructor
  · intro hOrd k U V hEq
    have hUV : RVDefinablyEquivalent MOrd realPuiseuxOrdFullBase.carrier
        (univRVObjToOrd U).carrier (univRVObjToOrd V).carrier :=
      (rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr hEq
    exact (mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp
      (hOrd (univRVObjToOrd U) (univRVObjToOrd V) hUV)
  · intro hUniv k U V hEq
    have hUV : RVDefinablyEquivalent MUniv realPuiseuxFullBase.carrier
        (ordRVObjToUniv U).carrier (ordRVObjToUniv V).carrier :=
      (rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp hEq
    exact (mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr
      (hUniv (ordRVObjToUniv U) (ordRVObjToUniv V) hUV)

theorem ordToUniv_mixedVFDimensionInvariant_iff :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
    letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
      PuiseuxEuler.realPuiseuxResidueUnivStructure
    MixedVFDimensionInvariant realPuiseuxOrdFullBase ↔
      MixedVFDimensionInvariant realPuiseuxFullBase := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
  letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
    PuiseuxEuler.realPuiseuxResidueUnivStructure
  constructor
  · intro hOrd n m d k A B hA hB hEq
    exact hOrd ((sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr hA)
      ((sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr hB)
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mpr hEq)
  · intro hUniv n m d k A B hA hB hEq
    exact hUniv ((sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hA)
      ((sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hB)
      ((mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).mp hEq)

end CategoricalEquiv

end LanguageEquivalence

/-! ### Part 3.5: Generic algebraic transfer for Grothendieck semirings, filtrations, blowup
quotients, and ideals -/

section AlgebraTransfer

variable {K₁ K₂ : Type 0}
  [Field K₁] [LinearOrder K₁] [IsStrictOrderedRing K₁] [TopologicalSpace K₁] [OrderTopology K₁]
  [Field K₂] [LinearOrder K₂] [IsStrictOrderedRing K₂] [TopologicalSpace K₂] [OrderTopology K₂]
  {L₁ L₂ : FirstOrder.Language.{0, 0}} [L₁.Structure K₁] [L₂.Structure K₂]
  {E₁ E₂ : Type}
  {O₁ : ValuationSubring K₁} [L₁.Structure (Residue O₁)] {hO₁ : IsOrderConvex O₁}
  {P₁ : E₁ → RV0 O₁ → RV0 O₁}
  {O₂ : ValuationSubring K₂} [L₂.Structure (Residue O₂)] {hO₂ : IsOrderConvex O₂}
  {P₂ : E₂ → RV0 O₂ → RV0 O₂}

local notation "M₁" => canonicalStructure (L := L₁) O₁ hO₁ P₁
local notation "M₂" => canonicalStructure (L := L₂) O₂ hO₂ P₂

/-- Transfer of the degree-`≤ k` VF filtration `vfDimensionAtMost` along a VF semiring equivalence
matching `fieldClass` and preserving VF-dimension degree. -/
def vfDimensionAtMostEquiv
    {S₁ : SortedSubstructure M₁} {S₂ : SortedSubstructure M₂}
    (eVF : VFSemiring M₁ S₁ ≃+* VFSemiring M₂ S₂)
    (fVF : VFObject M₁ S₁ ≃ VFObject M₂ S₂)
    (hdeg : ∀ A, (fVF A).1 = A.1)
    (hcls : ∀ A, eVF (fieldClass M₁ S₁ A) = fieldClass M₂ S₂ (fVF A))
    (k : ℕ) :
    vfDimensionAtMost S₁ k ≃+ vfDimensionAtMost S₂ k := by
  have hmap : (vfDimensionAtMost S₁ k).map eVF.toAddMonoidHom = vfDimensionAtMost S₂ k := by
    unfold vfDimensionAtMost
    rw [AddMonoidHom.map_mclosure]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨fVF A, (hdeg A).symm ▸ hA, hcls A⟩
    · rintro ⟨B, hB, rfl⟩
      refine ⟨fieldClass M₁ S₁ (fVF.symm B), ⟨fVF.symm B, ?_, rfl⟩, ?_⟩
      · have hd := hdeg (fVF.symm B)
        rw [fVF.apply_symm_apply] at hd
        exact hd ▸ hB
      · change eVF (fieldClass M₁ S₁ (fVF.symm B)) = fieldClass M₂ S₂ B
        rw [hcls, fVF.apply_symm_apply]
  exact
    { toFun := fun x => ⟨eVF x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eVF.symm y.1, by
        have hy : y.1 ∈ (vfDimensionAtMost S₁ k).map eVF.toAddMonoidHom := hmap.symm ▸ y.2
        obtain ⟨x, hx, hxy⟩ := hy
        have : eVF.symm y.1 = x := by rw [← hxy]; exact eVF.symm_apply_apply x
        exact this ▸ hx⟩
      left_inv := fun x => Subtype.ext (eVF.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eVF.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (eVF.map_add x.1 y.1) }

omit [OrderTopology K₁] [OrderTopology K₂] in
theorem vfDimensionAtMostEquiv_coe
    {S₁ : SortedSubstructure M₁} {S₂ : SortedSubstructure M₂}
    (eVF : VFSemiring M₁ S₁ ≃+* VFSemiring M₂ S₂)
    (fVF : VFObject M₁ S₁ ≃ VFObject M₂ S₂)
    (hdeg : ∀ A, (fVF A).1 = A.1)
    (hcls : ∀ A, eVF (fieldClass M₁ S₁ A) = fieldClass M₂ S₂ (fVF A))
    (k : ℕ) (x : vfDimensionAtMost S₁ k) :
    ((vfDimensionAtMostEquiv eVF fVF hdeg hcls k x : vfDimensionAtMost S₂ k) : VFSemiring M₂ S₂) =
      eVF x.1 := rfl

/-- Transfer of the degree-`≤ k` RV filtration `rvDegreeAtMost` along an RV semiring equivalence
matching `objectClass` and preserving degree. -/
def rvDegreeAtMostEquiv
    {S₁ : SortedSubstructure M₁} {S₂ : SortedSubstructure M₂}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hdeg : ∀ U, (fRV U).1 = U.1)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (k : ℕ) :
    rvDegreeAtMost S₁ k ≃+ rvDegreeAtMost S₂ k := by
  have hmap : (rvDegreeAtMost S₁ k).map eRV.toAddMonoidHom = rvDegreeAtMost S₂ k := by
    unfold rvDegreeAtMost
    rw [AddMonoidHom.map_mclosure]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      exact ⟨fRV U, (hdeg U).symm ▸ hU, hcls U⟩
    · rintro ⟨V, hV, rfl⟩
      refine ⟨objectClass M₁ S₁ (fRV.symm V), ⟨fRV.symm V, ?_, rfl⟩, ?_⟩
      · have hd := hdeg (fRV.symm V)
        rw [fRV.apply_symm_apply] at hd
        exact hd ▸ hV
      · change eRV (objectClass M₁ S₁ (fRV.symm V)) = objectClass M₂ S₂ V
        rw [hcls, fRV.apply_symm_apply]
  exact
    { toFun := fun x => ⟨eRV x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eRV.symm y.1, by
        have hy : y.1 ∈ (rvDegreeAtMost S₁ k).map eRV.toAddMonoidHom := hmap.symm ▸ y.2
        obtain ⟨x, hx, hxy⟩ := hy
        have : eRV.symm y.1 = x := by rw [← hxy]; exact eRV.symm_apply_apply x
        exact this ▸ hx⟩
      left_inv := fun x => Subtype.ext (eRV.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eRV.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (eRV.map_add x.1 y.1) }

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
theorem rvDegreeAtMostEquiv_coe
    {S₁ : SortedSubstructure M₁} {S₂ : SortedSubstructure M₂}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hdeg : ∀ U, (fRV U).1 = U.1)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (k : ℕ) (x : rvDegreeAtMost S₁ k) :
    ((rvDegreeAtMostEquiv eRV fRV hdeg hcls k x : rvDegreeAtMost S₂ k) : RVSemiring M₂ S₂) =
      eRV x.1 := rfl

/-- Polymorphic helper avoiding typeclass search on concrete `RingCon.Quotient` types. -/
private theorem ringConGen_map_of_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) {r₁ : R → R → Prop} {r₂ : S → S → Prop}
    (h : ∀ a b, r₁ a b → r₂ (e a) (e b)) {x y : R}
    (hxy : ringConGen r₁ x y) : ringConGen r₂ (e x) (e y) := by
  induction hxy with
  | of a b hab => exact RingConGen.Rel.of _ _ (h a b hab)
  | refl a => exact (ringConGen r₂).refl (e a)
  | symm _ ih => exact (ringConGen r₂).symm ih
  | trans _ _ ih₁ ih₂ => exact (ringConGen r₂).trans ih₁ ih₂
  | add _ _ ih₁ ih₂ => rw [e.map_add, e.map_add]; exact (ringConGen r₂).add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => rw [e.map_mul, e.map_mul]; exact (ringConGen r₂).mul ih₁ ih₂

theorem ringEquiv_map_sum {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (s : Finset ι) (f : ι → R) :
    e (∑ i ∈ s, f i) = ∑ i ∈ s, e (f i) :=
  map_sum e f s

theorem ringEquiv_map_one_add_sub {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a b : R) :
    e (1 + a - b) = 1 + e a - e b := by
  rw [map_sub, map_add, map_one]

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
/-- Transfer of `gradedBlowupCongruence` along an RV semiring equivalence matching the residue
point and multiplier classes. -/
theorem gradedBlowupCongruence_iff_of_equiv
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (x y : RVSemiring M₁ S₁) :
    gradedBlowupCongruence O₁ hO₁ P₁ S₁ neg₁ x y ↔
      gradedBlowupCongruence O₂ hO₂ P₂ S₂ neg₂ (eRV x) (eRV y) := by
  rw [gradedBlowupCongruence_eq_generated, gradedBlowupCongruence_eq_generated]
  constructor
  · intro h
    exact ringConGen_map_of_ringEquiv eRV
      (fun a b ⟨ha, hb⟩ => ⟨ha ▸ hpt, hb ▸ by rw [eRV.map_add, eRV.map_one, hmul]⟩) h
  · intro h
    have hpt' : eRV.symm (residuePointClass O₂ hO₂ P₂ S₂) = residuePointClass O₁ hO₁ P₁ S₁ := by
      rw [← hpt, eRV.symm_apply_apply]
    have hmul' : eRV.symm (multiplierClass O₂ hO₂ P₂ S₂ neg₂) =
        multiplierClass O₁ hO₁ P₁ S₁ neg₁ := by
      rw [← hmul, eRV.symm_apply_apply]
    have hx : ringConGen
        (fun a b => a = residuePointClass O₁ hO₁ P₁ S₁ ∧ b = 1 + multiplierClass O₁ hO₁ P₁ S₁ neg₁)
        (eRV.symm (eRV x)) (eRV.symm (eRV y)) :=
      ringConGen_map_of_ringEquiv eRV.symm
        (fun a b (hab : a = _ ∧ b = _) =>
          ⟨hab.1 ▸ hpt', hab.2 ▸ by rw [eRV.symm.map_add, eRV.symm.map_one, hmul']⟩) h
    rw [eRV.symm_apply_apply, eRV.symm_apply_apply] at hx
    exact hx

/-- Induced semiring isomorphism on blowup quotients `K₊ RV[*]/isp`. -/
def blowupQuotientEquivOfEquiv
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂) :
    (gradedBlowupCongruence O₁ hO₁ P₁ S₁ neg₁).Quotient ≃+*
      (gradedBlowupCongruence O₂ hO₂ P₂ S₂ neg₂).Quotient := by
  let Q₁ := gradedBlowupCongruence O₁ hO₁ P₁ S₁ neg₁
  let Q₂ := gradedBlowupCongruence O₂ hO₂ P₂ S₂ neg₂
  let fwd : Q₁.Quotient →+* Q₂.Quotient :=
    Q₁.lift (Q₂.mk'.comp eRV.toRingHom) fun a b h =>
      Q₂.eq.mpr ((gradedBlowupCongruence_iff_of_equiv eRV hpt hmul a b).mp h)
  let bwd : Q₂.Quotient →+* Q₁.Quotient :=
    Q₂.lift (Q₁.mk'.comp eRV.symm.toRingHom) fun a b h =>
      Q₁.eq.mpr ((gradedBlowupCongruence_iff_of_equiv eRV hpt hmul (eRV.symm a) (eRV.symm b)).mpr
        (by rw [eRV.apply_symm_apply, eRV.apply_symm_apply]; exact h))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply RingHom.ext; intro y
    obtain ⟨b, rfl⟩ := Q₂.mk'_surjective y
    change Q₂.mk' (eRV (eRV.symm b)) = Q₂.mk' b
    rw [eRV.apply_symm_apply]
  · apply RingHom.ext; intro x
    obtain ⟨a, rfl⟩ := Q₁.mk'_surjective x
    change Q₁.mk' (eRV.symm (eRV a)) = Q₁.mk' a
    rw [eRV.symm_apply_apply]

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
theorem blowupQuotientEquivOfEquiv_mk
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (a : RVSemiring M₁ S₁) :
    blowupQuotientEquivOfEquiv eRV hpt hmul
        ((gradedBlowupCongruence O₁ hO₁ P₁ S₁ neg₁).mk' a) =
      (gradedBlowupCongruence O₂ hO₂ P₂ S₂ neg₂).mk' (eRV a) := rfl

/-- Induced additive equivalence on degree-`≤ k` blowup quotients `K₊ RV[≤k]/isp[k]`. -/
def rvAtMostModIspEquivOfEquiv
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hdeg : ∀ U, (fRV U).1 = U.1)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (k : ℕ) :
    RVAtMostModIsp S₁ neg₁ k ≃+ RVAtMostModIsp S₂ neg₂ k := by
  let eDeg := rvDegreeAtMostEquiv eRV fRV hdeg hcls k
  let C₁ := ispAtMost S₁ neg₁ k
  let C₂ := ispAtMost S₂ neg₂ k
  let fwd : RVAtMostModIsp S₁ neg₁ k →+ RVAtMostModIsp S₂ neg₂ k :=
    C₁.lift (C₂.mk'.comp eDeg.toAddMonoidHom) fun a b h => by
      change C₂.mk' (eDeg a) = C₂.mk' (eDeg b)
      apply C₂.eq.mpr
      rw [ispAtMost_iff] at h ⊢
      exact (gradedBlowupCongruence_iff_of_equiv eRV hpt hmul a.1 b.1).mp h
  let bwd : RVAtMostModIsp S₂ neg₂ k →+ RVAtMostModIsp S₁ neg₁ k :=
    C₂.lift (C₁.mk'.comp eDeg.symm.toAddMonoidHom) fun a b h => by
      change C₁.mk' (eDeg.symm a) = C₁.mk' (eDeg.symm b)
      apply C₁.eq.mpr
      rw [ispAtMost_iff] at h ⊢
      refine (gradedBlowupCongruence_iff_of_equiv eRV hpt hmul _ _).mpr ?_
      change gradedBlowupCongruence O₂ hO₂ P₂ S₂ neg₂ (eRV (eRV.symm a.1)) (eRV (eRV.symm b.1))
      rw [eRV.apply_symm_apply, eRV.apply_symm_apply]
      exact h
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        obtain ⟨a, rfl⟩ := C₁.mk'_surjective x
        change C₁.mk' (eDeg.symm (eDeg a)) = C₁.mk' a
        rw [eDeg.symm_apply_apply]
      right_inv := fun y => by
        obtain ⟨b, rfl⟩ := C₂.mk'_surjective y
        change C₂.mk' (eDeg (eDeg.symm b)) = C₂.mk' b
        rw [eDeg.apply_symm_apply]
      map_add' := fwd.map_add }

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
theorem rvAtMostModIspEquivOfEquiv_mk
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hdeg : ∀ U, (fRV U).1 = U.1)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (k : ℕ) (x : rvDegreeAtMost S₁ k) :
    rvAtMostModIspEquivOfEquiv eRV fRV hdeg hcls hpt hmul k (x : RVAtMostModIsp S₁ neg₁ k) =
      ((rvDegreeAtMostEquiv eRV fRV hdeg hcls k x : rvDegreeAtMost S₂ k) :
        RVAtMostModIsp S₂ neg₂ k) := rfl

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
theorem rvAtMostModIspEquivOfEquiv_inclusion
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hdeg : ∀ U, (fRV U).1 = U.1)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (k : ℕ) (x : RVAtMostModIsp S₁ neg₁ k) :
    rvAtMostInclusion S₂ neg₂ k (rvAtMostModIspEquivOfEquiv eRV fRV hdeg hcls hpt hmul k x) =
      blowupQuotientEquivOfEquiv eRV hpt hmul (rvAtMostInclusion S₁ neg₁ k x) := by
  obtain ⟨a, rfl⟩ := (ispAtMost S₁ neg₁ k).mk'_surjective x
  change rvAtMostInclusion S₂ neg₂ k (rvAtMostModIspEquivOfEquiv eRV fRV hdeg hcls hpt hmul k
      (a : RVAtMostModIsp S₁ neg₁ k)) =
    blowupQuotientEquivOfEquiv eRV hpt hmul (rvAtMostInclusion S₁ neg₁ k (a : RVAtMostModIsp S₁ neg₁ k))
  rw [rvAtMostModIspEquivOfEquiv_mk, rvAtMostInclusion_mk, rvAtMostInclusion_mk,
    blowupQuotientEquivOfEquiv_mk]
  rfl

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
/-- Mapping of `elementaryBlowupIdeal` under `groupifyRingEquiv eRV`. -/
theorem elementaryBlowupIdeal_map_of_equiv
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂) :
    (elementaryBlowupIdeal O₁ hO₁ P₁ S₁ neg₁).map (groupifyRingEquiv eRV).toRingHom =
      elementaryBlowupIdeal O₂ hO₂ P₂ S₂ neg₂ := by
  rw [elementaryBlowupIdeal_eq_span, elementaryBlowupIdeal_eq_span, Ideal.map_span,
    Set.image_singleton]
  have hgen : (groupifyRingEquiv eRV)
      (1 + SemiringGroupification.of _ (multiplierClass O₁ hO₁ P₁ S₁ neg₁) -
        SemiringGroupification.of _ (residuePointClass O₁ hO₁ P₁ S₁)) =
      1 + SemiringGroupification.of _ (multiplierClass O₂ hO₂ P₂ S₂ neg₂) -
        SemiringGroupification.of _ (residuePointClass O₂ hO₂ P₂ S₂) := by
    rw [ringEquiv_map_one_add_sub (groupifyRingEquiv eRV),
      groupifyRingEquiv_of, groupifyRingEquiv_of, hpt, hmul]
  change Ideal.span {(groupifyRingEquiv eRV) _} = _
  rw [hgen]

/-- Induced ring isomorphism on `K RV[*] / (1_K + [P])`. -/
def rvRingModBlowupEquivOfEquiv
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂) :
    (SemiringGroupification.Ring (RVSemiring M₁ S₁) ⧸ elementaryBlowupIdeal O₁ hO₁ P₁ S₁ neg₁) ≃+*
      (SemiringGroupification.Ring (RVSemiring M₂ S₂) ⧸ elementaryBlowupIdeal O₂ hO₂ P₂ S₂ neg₂) :=
  Ideal.quotientEquiv _ _ (groupifyRingEquiv eRV)
    (elementaryBlowupIdeal_map_of_equiv eRV hpt hmul).symm

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
theorem rvRingModBlowupEquivOfEquiv_mk
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (x : SemiringGroupification.Ring (RVSemiring M₁ S₁)) :
    rvRingModBlowupEquivOfEquiv eRV hpt hmul (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (groupifyRingEquiv eRV x) :=
  Ideal.quotientEquiv_mk _ _ _ _ x

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
/-- Compatibility of `rvRingModBlowupEquivOfEquiv` with `groupifiedBlowupQuotientEquiv`. -/
theorem rvRingModBlowupEquivOfEquiv_comm_groupified
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (x : SemiringGroupification.Ring (RVSemiring M₁ S₁) ⧸ elementaryBlowupIdeal O₁ hO₁ P₁ S₁ neg₁) :
    groupifiedBlowupQuotientEquiv O₂ hO₂ P₂ S₂ neg₂ (rvRingModBlowupEquivOfEquiv eRV hpt hmul x) =
      groupifyRingEquiv (blowupQuotientEquivOfEquiv eRV hpt hmul)
        (groupifiedBlowupQuotientEquiv O₁ hO₁ P₁ S₁ neg₁ x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  revert r
  intro r
  have hhom : ((groupifiedBlowupQuotientEquiv O₂ hO₂ P₂ S₂ neg₂).toRingHom.comp
        ((rvRingModBlowupEquivOfEquiv eRV hpt hmul).toRingHom.comp
          (Ideal.Quotient.mk (elementaryBlowupIdeal O₁ hO₁ P₁ S₁ neg₁)))) =
      ((groupifyRingEquiv (blowupQuotientEquivOfEquiv eRV hpt hmul)).toRingHom.comp
        ((groupifiedBlowupQuotientEquiv O₁ hO₁ P₁ S₁ neg₁).toRingHom.comp
          (Ideal.Quotient.mk (elementaryBlowupIdeal O₁ hO₁ P₁ S₁ neg₁)))) := by
    apply SemiringGroupification.hom_ext
    intro a
    change groupifiedBlowupQuotientEquiv O₂ hO₂ P₂ S₂ neg₂
        (rvRingModBlowupEquivOfEquiv eRV hpt hmul (Ideal.Quotient.mk _ (SemiringGroupification.of _ a))) =
      groupifyRingEquiv (blowupQuotientEquivOfEquiv eRV hpt hmul)
        (groupifiedBlowupQuotientEquiv O₁ hO₁ P₁ S₁ neg₁
          (Ideal.Quotient.mk _ (SemiringGroupification.of _ a)))
    rw [rvRingModBlowupEquivOfEquiv_mk, groupifyRingEquiv_of,
      groupifiedBlowupQuotientEquiv_mk, groupifiedBlowupQuotientEquiv_mk,
      groupifyRingEquiv_of, blowupQuotientEquivOfEquiv_mk]
  exact DFunLike.congr_fun hhom r

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
/-- Transfer of `ObjectIsp` and `ObjectIspAtMost` along a graded object bijection matching
`objectClass`, `residuePointClass`, and `multiplierClass`. -/
theorem objectIsp_iff_of_equiv
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (U V : RVTaggedObject M₁ S₁) :
    ObjectIsp O₁ hO₁ P₁ S₁ neg₁ U V ↔
      ObjectIsp O₂ hO₂ P₂ S₂ neg₂ ⟨U.1, fun l => fRV (U.2 l)⟩ ⟨V.1, fun l => fRV (V.2 l)⟩ := by
  rw [objectIsp_iff_congruence, objectIsp_iff_congruence,
    gradedBlowupCongruence_iff_of_equiv eRV hpt hmul]
  have htoClass (W : RVTaggedObject M₁ S₁) :
      eRV (RVTaggedObject.toClass W) =
        RVTaggedObject.toClass (M := M₂) (S := S₂) ⟨W.1, fun l => fRV (W.2 l)⟩ := by
    change eRV (∑ l, objectClass M₁ S₁ (W.2 l)) = ∑ l, objectClass M₂ S₂ (fRV (W.2 l))
    rw [ringEquiv_map_sum eRV]
    exact Finset.sum_congr rfl fun l _ => hcls (W.2 l)
  rw [htoClass U, htoClass V]

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
theorem objectIspAtMost_iff_of_equiv
    {S₁ : SortedSubstructure M₁} {neg₁ : rv O₁ (-1) ∈ S₁.carrier .rv}
    {S₂ : SortedSubstructure M₂} {neg₂ : rv O₂ (-1) ∈ S₂.carrier .rv}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hdeg : ∀ U, (fRV U).1 = U.1)
    (hne : ∀ U, (fRV U).2.carrier.Nonempty ↔ U.2.carrier.Nonempty)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (hpt : eRV (residuePointClass O₁ hO₁ P₁ S₁) = residuePointClass O₂ hO₂ P₂ S₂)
    (hmul : eRV (multiplierClass O₁ hO₁ P₁ S₁ neg₁) = multiplierClass O₂ hO₂ P₂ S₂ neg₂)
    (k : ℕ) (U V : RVTaggedObject M₁ S₁) :
    ObjectIspAtMost O₁ hO₁ P₁ S₁ neg₁ k U V ↔
      ObjectIspAtMost O₂ hO₂ P₂ S₂ neg₂ k
        ⟨U.1, fun l => fRV (U.2 l)⟩ ⟨V.1, fun l => fRV (V.2 l)⟩ := by
  have hdegT (W : RVTaggedObject M₁ S₁) :
      RVTaggedObject.DegreeAtMost (M := M₂) (S := S₂) k ⟨W.1, fun l => fRV (W.2 l)⟩ ↔
        RVTaggedObject.DegreeAtMost k W := by
    unfold RVTaggedObject.DegreeAtMost
    exact forall_congr' fun l => by rw [hne (W.2 l), hdeg (W.2 l)]
  unfold ObjectIspAtMost
  rw [hdegT U, hdegT V, objectIsp_iff_of_equiv eRV fRV hcls hpt hmul U V]

omit [OrderTopology K₁] [OrderTopology K₂] in
/-- Compatibility of `liftClassHom` with `eVF` and `eRV`. -/
theorem liftClassHom_comm_of_equiv
    {S₁ : SortedSubstructure M₁} {S₂ : SortedSubstructure M₂}
    (eVF : VFSemiring M₁ S₁ ≃+* VFSemiring M₂ S₂)
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (hlift : ∀ U, eVF (liftObjectClass U) = liftObjectClass (fRV U))
    (h₁ : LiftsRVIsomorphisms M₁ S₁) (h₂ : LiftsRVIsomorphisms M₂ S₂)
    (a : RVSemiring M₁ S₁) :
    eVF (liftClassHom h₁ a) = liftClassHom h₂ (eRV a) := by
  obtain ⟨p, rfl⟩ := (ringConGen (RVRelation M₁ S₁)).mk'_surjective a
  have hhom : (eVF.toRingHom.comp (liftClassHom h₁)).comp (ringConGen (RVRelation M₁ S₁)).mk' =
      ((liftClassHom h₂).comp eRV.toRingHom).comp (ringConGen (RVRelation M₁ S₁)).mk' := by
    apply MvPolynomial.ringHom_ext
    · intro n
      change eVF (liftClassHom h₁ ((ringConGen (RVRelation M₁ S₁)).mk' (MvPolynomial.C n))) =
        liftClassHom h₂ (eRV ((ringConGen (RVRelation M₁ S₁)).mk' (MvPolynomial.C n)))
      rw [show (MvPolynomial.C n : MvPolynomial (GradedObject M₁ S₁) ℕ) = (n : MvPolynomial _ ℕ) from rfl]
      simp only [map_natCast]
    · intro U
      change eVF (liftClassHom h₁ (objectClass M₁ S₁ U)) =
        liftClassHom h₂ (eRV (objectClass M₁ S₁ U))
      rw [liftClassHom_class, hcls, liftClassHom_class, hlift]
  exact DFunLike.congr_fun hhom p

omit [TopologicalSpace K₁] [OrderTopology K₁] [TopologicalSpace K₂] [OrderTopology K₂] in
/-- Compatibility of `includeResidue` with `eRES` and `eRV`. -/
theorem includeResidue_comm_of_equiv
    {S₁ : SortedSubstructure M₁} {S₂ : SortedSubstructure M₂}
    {Γ₁ Γ₂ : Type*} {v₁ : RV0 O₁ → Γ₁} {v₂ : RV0 O₂ → Γ₂}
    (eRV : RVSemiring M₁ S₁ ≃+* RVSemiring M₂ S₂)
    (eRES : ResidueSemiring M₁ S₁ v₁ ≃+* ResidueSemiring M₂ S₂ v₂)
    (fRV : GradedObject M₁ S₁ ≃ GradedObject M₂ S₂)
    (hcls : ∀ U, eRV (objectClass M₁ S₁ U) = objectClass M₂ S₂ (fRV U))
    (hres : ∀ {k} (U : RVObject M₁ S₁ k) (hu : U.IsResidue M₁ S₁ v₁),
      ∃ hu' : (fRV ⟨k, U⟩).2.IsResidue M₂ S₂ v₂,
        eRES (residueClass U hu) = residueClass (fRV ⟨k, U⟩).2 hu')
    (a : ResidueSemiring M₁ S₁ v₁) :
    eRV (includeResidue M₁ S₁ v₁ a) = includeResidue M₂ S₂ v₂ (eRES a) := by
  obtain ⟨p, rfl⟩ := (ringConGen (residueRelation M₁ S₁ v₁)).mk'_surjective a
  have hhom : (eRV.toRingHom.comp (includeResidue M₁ S₁ v₁)).comp
        (ringConGen (residueRelation M₁ S₁ v₁)).mk' =
      ((includeResidue M₂ S₂ v₂).comp eRES.toRingHom).comp
        (ringConGen (residueRelation M₁ S₁ v₁)).mk' := by
    apply MvPolynomial.ringHom_ext
    · intro n
      change eRV (includeResidue M₁ S₁ v₁ ((ringConGen _).mk' (MvPolynomial.C n))) =
        includeResidue M₂ S₂ v₂ (eRES ((ringConGen _).mk' (MvPolynomial.C n)))
      rw [show (MvPolynomial.C n : MvPolynomial (ResidueObject M₁ S₁ v₁) ℕ) = (n : MvPolynomial _ ℕ) from rfl]
      simp only [map_natCast]
    · rintro ⟨⟨k, U⟩, hu⟩
      obtain ⟨hu', he⟩ := hres U hu
      change eRV (includeResidue M₁ S₁ v₁ (residueClass U hu)) =
        includeResidue M₂ S₂ v₂ (eRES (residueClass U hu))
      rw [he, includeResidue_class, includeResidue_class, hcls]
  exact DFunLike.congr_fun hhom p

end AlgebraTransfer

/-! ### Part 4: Elementary model transfer between `d` and a saturated elementary extension `c`

Let `Md = canonicalStructure O hO P` and `Mc = canonicalStructure Oc hOc Pc` be two canonical
`L_T^RV`-structures (with ordered field terms `terms`), `Sd` a substructure of `Md`,
`e : SortedEmbedding Md Mc` an elementary embedding, and `B = (e.comp Sd.inclusion).rangeSubstructure`.
We prove:
* **4A**: Finite-variable universal/existential quantifier blocks `allOverVar` / `exOverVar`.
* **4B**: Bijection between `Sd`-definable sets in `Md` and `B`-definable sets in `Mc` (restriction
  `resSet` and extension `extSet`), uniqueness, trace on `e(Md)`, and compatibility with Boolean
  operations, products, relabelings, and `ObjectLift.carrier`.
* **4C**: Bijection between `Sd`-definable and `B`-definable functions and bijections (graphs) in
  `VF`, `RV`, and tagged `RVFamily` / `RVTaggedObject`.
* **4D**: Exact transfer of all object conditions (`vfDimension`, finite RV-fibers via weak
  o-minimality of `RV0 Oc`, `nonzero`, `IsResidue` / `HasFiniteValues`, `DegreeAtMost`).
* **4E**: Strict category equivalences `VFCat`, `VFTotalCat`, `RVCat`, `RVTotalCat`, `RVAtMostCat`,
  `RESGradedCat`, `RESCat`.
* **4F**: Semiring and ring isomorphisms for all Grothendieck semirings/rings, filtrations, blowup
  quotients, ideals, `ObjectIsp`, `LiftsRVIsomorphisms`, `MixedVFDimensionInvariant`, `includeResidue`,
  and `forgetDegree`. -/

section ElementaryTransfer

/-! #### 4A. Finite-variable quantifier blocks -/

section FiniteVarQuantifiers

variable {L : FirstOrder.Language.{0, 0}} {E : Type}
  {X : TCsort → Type 0} (M : SortedStructure L E X)

/-- Quantify universally over all variables in a finite two-sorted variable family `Var`, leaving a
parameter family `P` free. -/
def allOverVar {P Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    (φ : SortedFormula L E (fun s => P s ⊕ Var s)) : SortedFormula L E P :=
  let eVF : Fin (Nat.card (Var .vf)) ≃ Var .vf := (Finite.equivFin (Var .vf)).symm
  let eRV : Fin (Nat.card (Var .rv)) ≃ Var .rv := (Finite.equivFin (Var .rv)).symm
  let r : ∀ s, P s ⊕ Var s →
      AddSortedBlock (AddSortedBlock P .vf (Nat.card (Var .vf))) .rv (Nat.card (Var .rv)) s
    | .vf, .inl p => .inl (.inl p)
    | .vf, .inr v => .inl (.inr ⟨eVF.symm v, ⟨rfl⟩⟩)
    | .rv, .inl p => .inl (.inl p)
    | .rv, .inr v => .inr ⟨eRV.symm v, ⟨rfl⟩⟩
  ((φ.relabel r).allBlock .rv (Nat.card (Var .rv))).allBlock .vf (Nat.card (Var .vf))

theorem realize_allOverVar {P Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    (φ : SortedFormula L E (fun s => P s ⊕ Var s)) (u : ∀ s, P s → X s) :
    (allOverVar φ).realize M u ↔
      ∀ x : SortedAssignment X Var, φ.realize M (fun s => Sum.elim (u s) (x s)) := by
  let eVF : Fin (Nat.card (Var .vf)) ≃ Var .vf := (Finite.equivFin (Var .vf)).symm
  let eRV : Fin (Nat.card (Var .rv)) ≃ Var .rv := (Finite.equivFin (Var .rv)).symm
  unfold allOverVar
  rw [SortedFormula.realize_allBlock, forall_congr' (fun _ => SortedFormula.realize_allBlock _ _ _ _)]
  simp only [SortedFormula.realize_relabel]
  constructor
  · intro h x
    have hx := h (x .vf ∘ eVF) (x .rv ∘ eRV)
    convert hx using 1
    funext s i
    cases s <;> cases i with
    | inl p => rfl
    | inr v =>
      simp only [Function.comp_apply, Sum.elim_inr, appendSortedBlock]
      exact (congrArg (x _) (Equiv.apply_symm_apply _ v)).symm
  · intro h xVF xRV
    let x : SortedAssignment X Var
      | .vf => xVF ∘ eVF.symm
      | .rv => xRV ∘ eRV.symm
    have hx := h x
    convert hx using 1
    funext s i
    cases s <;> cases i with
    | inl p => rfl
    | inr v => rfl

/-- Quantify existentially over all variables in a finite two-sorted variable family `Var`, leaving
a parameter family `P` free. -/
def exOverVar {P Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    (φ : SortedFormula L E (fun s => P s ⊕ Var s)) : SortedFormula L E P :=
  (allOverVar φ.neg).neg

theorem realize_exOverVar {P Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    (φ : SortedFormula L E (fun s => P s ⊕ Var s)) (u : ∀ s, P s → X s) :
    (exOverVar φ).realize M u ↔
      ∃ x : SortedAssignment X Var, φ.realize M (fun s => Sum.elim (u s) (x s)) := by
  rw [exOverVar, SortedFormula.realize_neg, realize_allOverVar]
  simp only [SortedFormula.realize_neg, not_forall, not_not]

/-- Finite conjunction over a `Finset`. -/
def finsetConj {Var : TCsort → Type 0} {ι : Type*} (s : Finset ι)
    (f : ι → SortedFormula L E Var) : SortedFormula L E Var :=
  s.toList.foldr (fun i acc => (f i).conjunction acc) SortedFormula.falsum.neg

theorem realize_finsetConj {Var : TCsort → Type 0} {ι : Type*} (s : Finset ι)
    (f : ι → SortedFormula L E Var) (v : ∀ t, Var t → X t) :
    (finsetConj s f).realize M v ↔ ∀ i ∈ s, (f i).realize M v := by
  unfold finsetConj
  have hlist : ∀ (l : List ι),
      (l.foldr (fun i acc => (f i).conjunction acc) SortedFormula.falsum.neg).realize M v ↔
        ∀ i ∈ l, (f i).realize M v := by
    intro l
    induction l with
    | nil => simp [SortedFormula.realize_neg, SortedFormula.realize]
    | cons a t ih =>
      simp only [List.foldr_cons, SortedFormula.realize_conjunction, ih, List.mem_cons,
        forall_eq_or_imp]
  rw [hlist]
  simp only [Finset.mem_toList]

/-- Finite disjunction over a `Finset`. -/
def finsetDisj {Var : TCsort → Type 0} {ι : Type*} (s : Finset ι)
    (f : ι → SortedFormula L E Var) : SortedFormula L E Var :=
  s.toList.foldr (fun i acc => (f i).disjunction acc) SortedFormula.falsum

theorem realize_finsetDisj {Var : TCsort → Type 0} {ι : Type*} (s : Finset ι)
    (f : ι → SortedFormula L E Var) (v : ∀ t, Var t → X t) :
    (finsetDisj s f).realize M v ↔ ∃ i ∈ s, (f i).realize M v := by
  unfold finsetDisj
  have hlist : ∀ (l : List ι),
      (l.foldr (fun i acc => (f i).disjunction acc) SortedFormula.falsum).realize M v ↔
        ∃ i ∈ l, (f i).realize M v := by
    intro l
    induction l with
    | nil => simp [SortedFormula.realize]
    | cons a t ih =>
      simp only [List.foldr_cons, SortedFormula.realize_disjunction, ih, List.mem_cons,
        exists_eq_or_imp]
  rw [hlist]
  simp only [Finset.mem_toList]

end FiniteVarQuantifiers

/-! #### 4B. Restriction and extension of definable sets -/

section DefSetTransfer

variable {L : FirstOrder.Language.{0, 0}} {E : Type}
  {X Y : TCsort → Type 0}
  {Md : SortedStructure L E X} {Mc : SortedStructure L E Y}
  (Sd : SortedSubstructure Md)
  (e : SortedEmbedding Md Mc)

/-- The image of `Sd` under `e`, matching `generalized-Euler`'s `B = (e.comp base.inclusion).rangeSubstructure`. -/
abbrev imageBase : SortedSubstructure Mc :=
  (e.comp Sd.inclusion).rangeSubstructure

/-- Bijection between the parameter sets `Sd` and `B = e(Sd)`. -/
def baseEquiv (s : TCsort) : Sd.carrier s ≃ (imageBase Sd e).carrier s where
  toFun a := ⟨e.toEmbedding s a.val, ⟨a, rfl⟩⟩
  invFun b := Classical.choose b.property
  left_inv a := by
    apply Subtype.ext
    apply (e.toEmbedding s).injective
    exact Classical.choose_spec (⟨a, rfl⟩ : ∃ x : Sd.carrier s, e.toEmbedding s x.val = e.toEmbedding s a.val)
  right_inv b := Subtype.ext (Classical.choose_spec b.property)

@[simp]
theorem baseEquiv_val (s : TCsort) (a : Sd.carrier s) :
    (baseEquiv Sd e s a).val = e.toEmbedding s a.val := rfl

@[simp]
theorem baseEquiv_symm_val (s : TCsort) (b : (imageBase Sd e).carrier s) :
    e.toEmbedding s ((baseEquiv Sd e s).symm b).val = b.val :=
  Classical.choose_spec b.property

private theorem sumElim_comp_baseEquiv {Var : TCsort → Type 0} (y : SortedAssignment Y Var) :
    (fun s => Sum.elim Subtype.val (y s) ∘ Sum.map (baseEquiv Sd e s) id) =
      fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (y s) := by
  funext s u; cases u <;> rfl

/-- Transport a formula with parameters in `Sd` to a formula with parameters in `B = e(Sd)`. -/
def mapFormulaSdToB {Var : TCsort → Type 0}
    (φ : SortedFormula L E (fun s => Sd.carrier s ⊕ Var s)) :
    SortedFormula L E (fun s => (imageBase Sd e).carrier s ⊕ Var s) :=
  φ.relabel (fun s => Sum.map (baseEquiv Sd e s) id)

/-- Pull back a formula with parameters in `B = e(Sd)` to a formula with parameters in `Sd`. -/
def mapFormulaBToSd {Var : TCsort → Type 0}
    (ψ : SortedFormula L E (fun s => (imageBase Sd e).carrier s ⊕ Var s)) :
    SortedFormula L E (fun s => Sd.carrier s ⊕ Var s) :=
  ψ.relabel (fun s => Sum.map (baseEquiv Sd e s).symm id)

/-- Helper building a two-sorted assignment on `RVVariables I` from an RV tuple `I → Z .rv`. -/
def mkRVAssign {I : Type} {Z : TCsort → Type 0} (x : I → Z .rv) :
    SortedAssignment Z (RVVariables I)
  | .vf => PEmpty.elim
  | .rv => x

/-- Helper building a two-sorted assignment on `SumVariables V W` from two assignments. -/
def mkPairAssign {V W : TCsort → Type 0} {Z : TCsort → Type 0}
    (a : SortedAssignment Z V) (b : SortedAssignment Z W) :
    SortedAssignment Z (SumVariables V W) :=
  fun s => Sum.elim (a s) (b s)

theorem sortedDefinableOver_empty {Z : TCsort → Type 0} (M : SortedStructure L E Z)
    (A : ∀ s, Set (Z s)) {Var : TCsort → Type 0} :
    SortedDefinableOver M A (∅ : Set (SortedAssignment Z Var)) :=
  ⟨SortedFormula.falsum, fun _ => Iff.rfl⟩

/-- Restriction of a subset of assignments in `Mc` to `Md` along `e.mapAssignment`. -/
def resSet {Var : TCsort → Type 0} (D : Set (SortedAssignment Y Var)) :
    Set (SortedAssignment X Var) :=
  {x | e.mapAssignment x ∈ D}

/-- Restriction of a subset of RV tuples in `Mc` to `Md` along `e.toEmbedding .rv`. -/
def resRVSet {I : Type} (U : Set (I → Y .rv)) : Set (I → X .rv) :=
  {x | e.toEmbedding .rv ∘ x ∈ U}

/-- The canonical extension of a formula over `Sd` to `Mc` over `B = e(Sd)`. -/
def extSetOfFormula {Var : TCsort → Type 0}
    (φ : SortedFormula L E (fun s => Sd.carrier s ⊕ Var s)) :
    Set (SortedAssignment Y Var) :=
  {y | (mapFormulaSdToB Sd e φ).realize Mc (fun s => Sum.elim Subtype.val (y s))}

theorem extSetOfFormula_definable {Var : TCsort → Type 0}
    (φ : SortedFormula L E (fun s => Sd.carrier s ⊕ Var s)) :
    SortedDefinableOver Mc (imageBase Sd e).carrier (extSetOfFormula Sd e φ) :=
  ⟨mapFormulaSdToB Sd e φ, fun _ => Iff.rfl⟩

/-- The unique `B`-definable extension of an `Sd`-definable set `D` in `Md` to `Mc`. -/
def extSet {Var : TCsort → Type 0} {D : Set (SortedAssignment X Var)}
    (hD : SortedDefinableOver Md Sd.carrier D) : Set (SortedAssignment Y Var) :=
  extSetOfFormula Sd e (Classical.choose hD)

theorem extSet_definable {Var : TCsort → Type 0} {D : Set (SortedAssignment X Var)}
    (hD : SortedDefinableOver Md Sd.carrier D) :
    SortedDefinableOver Mc (imageBase Sd e).carrier (extSet Sd e hD) :=
  extSetOfFormula_definable Sd e (Classical.choose hD)

/-- The unique `B`-definable RV set in `Mc` extending an `Sd`-definable RV set `U` in `Md`. -/
def extRVSet {I : Type} {U : Set (I → X .rv)} (hU : isRVSet Md Sd U) : Set (I → Y .rv) :=
  {y | mkRVAssign y ∈ extSet Sd e hU}

theorem extRVSet_definable {I : Type} {U : Set (I → X .rv)} (hU : isRVSet Md Sd U) :
    isRVSet Mc (imageBase Sd e) (extRVSet Sd e hU) := by
  unfold isRVSet
  convert extSet_definable Sd e hU using 1
  ext b
  have hb : mkRVAssign (b .rv) = b := by
    funext s i; cases s with | vf => exact i.elim | rv => rfl
  change mkRVAssign (b .rv) ∈ extSet Sd e hU ↔ b ∈ extSet Sd e hU
  rw [hb]

/-- Extend a tagged `RVFamily` in `Md` over `Sd` to `Mc` over `B`. -/
def extRVFamily (A : RVFamily Md Sd) : RVFamily Mc (imageBase Sd e) where
  Tag := A.Tag
  finiteTag := A.finiteTag
  Coord := A.Coord
  finiteCoord := A.finiteCoord
  piece i := extRVSet Sd e (A.definable i)
  definable i := extRVSet_definable Sd e (A.definable i)

theorem mapAssignment_injective {Var : TCsort → Type 0} :
    Function.Injective (e.mapAssignment (Var := Var)) := by
  intro x₁ x₂ h
  funext s i
  exact (e.toEmbedding s).injective (congrFun (congrFun h s) i)

theorem resSet_empty {Var : TCsort → Type 0} :
    resSet e (∅ : Set (SortedAssignment Y Var)) = ∅ := rfl

theorem resSet_univ {Var : TCsort → Type 0} :
    resSet e (Set.univ : Set (SortedAssignment Y Var)) = Set.univ := rfl

theorem resSet_union {Var : TCsort → Type 0} (A B : Set (SortedAssignment Y Var)) :
    resSet e (A ∪ B) = resSet e A ∪ resSet e B := rfl

theorem resSet_inter {Var : TCsort → Type 0} (A B : Set (SortedAssignment Y Var)) :
    resSet e (A ∩ B) = resSet e A ∩ resSet e B := rfl

theorem resSet_compl {Var : TCsort → Type 0} (A : Set (SortedAssignment Y Var)) :
    resSet e Aᶜ = (resSet e A)ᶜ := rfl

theorem resSet_mono {Var : TCsort → Type 0} {A B : Set (SortedAssignment Y Var)} (h : A ⊆ B) :
    resSet e A ⊆ resSet e B := fun _ hx => h hx

theorem resSet_mixedProduct {n m d k : ℕ}
    (E₁ : Set (SortedAssignment Y (MixedVariables n (Fin m))))
    (E₂ : Set (SortedAssignment Y (MixedVariables d (Fin k)))) :
    resSet e (mixedProduct E₁ E₂) = mixedProduct (resSet e E₁) (resSet e E₂) := by
  ext a
  rfl

theorem resRVSet_eq_resSet {I : Type} (U : Set (I → Y .rv)) :
    {a : SortedAssignment X (RVVariables I) | a .rv ∈ resRVSet e U} =
      resSet e {b : SortedAssignment Y (RVVariables I) | b .rv ∈ U} := rfl

theorem resRVSet_productSet {I J : Type} (U : Set (I → Y .rv)) (V : Set (J → Y .rv)) :
    resRVSet e (productSet U V) = productSet (resRVSet e U) (resRVSet e V) := by
  ext x
  rfl

section WithElem

variable (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q) (v : ∀ s, Q s → X s),
  φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
include helem

theorem realize_mapFormulaSdToB_mapAssignment {Var : TCsort → Type 0}
    (φ : SortedFormula L E (fun s => Sd.carrier s ⊕ Var s))
    (x : SortedAssignment X Var) :
    (mapFormulaSdToB Sd e φ).realize Mc (fun s => Sum.elim Subtype.val (e.mapAssignment x s)) ↔
      φ.realize Md (fun s => Sum.elim Subtype.val (x s)) := by
  rw [mapFormulaSdToB, SortedFormula.realize_relabel]
  have h : (fun s => Sum.elim Subtype.val (e.mapAssignment x s) ∘ Sum.map (baseEquiv Sd e s) id) =
      e.mapAssignment (fun s => Sum.elim Subtype.val (x s)) := by
    funext s i; cases i <;> rfl
  rw [h]
  exact (helem φ _).symm

theorem realize_mapFormulaBToSd {Var : TCsort → Type 0}
    (ψ : SortedFormula L E (fun s => (imageBase Sd e).carrier s ⊕ Var s))
    (x : SortedAssignment X Var) :
    (mapFormulaBToSd Sd e ψ).realize Md (fun s => Sum.elim Subtype.val (x s)) ↔
      ψ.realize Mc (fun s => Sum.elim Subtype.val (e.mapAssignment x s)) := by
  rw [mapFormulaBToSd, SortedFormula.realize_relabel, helem]
  have h : e.mapAssignment (fun s => Sum.elim Subtype.val (x s) ∘ Sum.map (baseEquiv Sd e s).symm id) =
      fun s => Sum.elim Subtype.val (e.mapAssignment x s) := by
    funext s i
    cases i with
    | inl b => exact baseEquiv_symm_val Sd e s b
    | inr v => rfl
  rw [h]

theorem resSet_definable {Var : TCsort → Type 0} {D : Set (SortedAssignment Y Var)}
    (hD : SortedDefinableOver Mc (imageBase Sd e).carrier D) :
    SortedDefinableOver Md Sd.carrier (resSet e D) := by
  obtain ⟨ψ, hψ⟩ := hD
  refine ⟨mapFormulaBToSd Sd e ψ, fun x => ?_⟩
  rw [realize_mapFormulaBToSd Sd e helem ψ x]
  exact hψ (e.mapAssignment x)

/-- Uniqueness of `B`-definable extensions: two `B`-definable sets with the same restriction to
`Md` are equal in `Mc`. -/
theorem eq_of_resSet_eq {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {E₁ E₂ : Set (SortedAssignment Y Var)}
    (h₁ : SortedDefinableOver Mc (imageBase Sd e).carrier E₁)
    (h₂ : SortedDefinableOver Mc (imageBase Sd e).carrier E₂)
    (hres : resSet e E₁ = resSet e E₂) : E₁ = E₂ := by
  obtain ⟨ψ₁, hψ₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂⟩ := h₂
  let φ₁ := mapFormulaBToSd Sd e ψ₁
  let φ₂ := mapFormulaBToSd Sd e ψ₂
  let χ : SortedFormula L E (fun s => Sd.carrier s) :=
    allOverVar ((φ₁.imp φ₂).conjunction (φ₂.imp φ₁))
  have hMd : χ.realize Md (fun s => Subtype.val) := by
    rw [realize_allOverVar]
    intro x
    simp only [SortedFormula.realize_conjunction, SortedFormula.realize,
      φ₁, φ₂, realize_mapFormulaBToSd Sd e helem]
    have hx : x ∈ resSet e E₁ ↔ x ∈ resSet e E₂ := by rw [hres]
    rw [resSet, resSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hψ₁, hψ₂] at hx
    exact ⟨hx.mp, hx.mpr⟩
  have hMc := (helem χ (fun s => Subtype.val)).mp hMd
  rw [realize_allOverVar] at hMc
  ext y
  have hy := hMc y
  simp only [SortedFormula.realize_conjunction, SortedFormula.realize,
    φ₁, φ₂, mapFormulaBToSd, SortedFormula.realize_relabel] at hy
  have hsub :
      (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (y s) ∘
          Sum.map (baseEquiv Sd e s).symm id) =
        fun s => Sum.elim (fun b : (imageBase Sd e).carrier s => b.val) (y s) := by
    funext s i
    cases i with
    | inl b => exact baseEquiv_symm_val Sd e s b
    | inr v => rfl
  rw [hsub] at hy
  rw [hψ₁, hψ₂]
  exact ⟨hy.1, hy.2⟩

theorem resSet_extSet {Var : TCsort → Type 0} {D : Set (SortedAssignment X Var)}
    (hD : SortedDefinableOver Md Sd.carrier D) :
    resSet e (extSet Sd e hD) = D := by
  ext x
  change (mapFormulaSdToB Sd e (Classical.choose hD)).realize Mc
      (fun s => Sum.elim Subtype.val (e.mapAssignment x s)) ↔ x ∈ D
  rw [realize_mapFormulaSdToB_mapAssignment Sd e helem]
  exact (Classical.choose_spec hD x).symm

theorem extSet_resSet {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {E' : Set (SortedAssignment Y Var)}
    (hE : SortedDefinableOver Mc (imageBase Sd e).carrier E') :
    extSet Sd e (resSet_definable Sd e helem hE) = E' :=
  eq_of_resSet_eq Sd e helem (extSet_definable Sd e _) hE (resSet_extSet Sd e helem _)

theorem extSet_unique {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {D : Set (SortedAssignment X Var)} (hD : SortedDefinableOver Md Sd.carrier D)
    {E' : Set (SortedAssignment Y Var)}
    (hE : SortedDefinableOver Mc (imageBase Sd e).carrier E') :
    E' = extSet Sd e hD ↔ resSet e E' = D :=
  ⟨fun h => by rw [h, resSet_extSet Sd e helem hD],
   fun h => eq_of_resSet_eq Sd e helem hE (extSet_definable Sd e hD)
     (h.trans (resSet_extSet Sd e helem hD).symm)⟩

/-- Proof-irrelevance for `extSet`. -/
theorem extSet_proof_irrel {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {D : Set (SortedAssignment X Var)} (h₁ h₂ : SortedDefinableOver Md Sd.carrier D) :
    extSet Sd e h₁ = extSet Sd e h₂ :=
  eq_of_resSet_eq Sd e helem (extSet_definable Sd e h₁) (extSet_definable Sd e h₂)
    ((resSet_extSet Sd e helem h₁).trans (resSet_extSet Sd e helem h₂).symm)

/-- The trace of `extSet Sd e hD` on `e(Md)` is precisely `e.mapAssignment '' D`. -/
theorem extSet_trace {Var : TCsort → Type 0} {D : Set (SortedAssignment X Var)}
    (hD : SortedDefinableOver Md Sd.carrier D) :
    extSet Sd e hD ∩ Set.range e.mapAssignment = e.mapAssignment '' D := by
  ext y
  constructor
  · rintro ⟨hy, x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [← resSet_extSet Sd e helem hD]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, x, rfl⟩
    rw [← resSet_extSet Sd e helem hD] at hx
    exact hx

/-! Compatibility of `resSet` and `extSet` with Boolean operations, nonemptiness, singletons,
relabeling, and products. -/

theorem resSet_eq_empty_iff {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {E' : Set (SortedAssignment Y Var)}
    (hE : SortedDefinableOver Mc (imageBase Sd e).carrier E') :
    resSet e E' = ∅ ↔ E' = ∅ :=
  ⟨fun h => eq_of_resSet_eq Sd e helem hE
      (sortedDefinableOver_empty Mc (imageBase Sd e).carrier) h,
   fun h => by rw [h]; rfl⟩

theorem resSet_nonempty_iff {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {E' : Set (SortedAssignment Y Var)}
    (hE : SortedDefinableOver Mc (imageBase Sd e).carrier E') :
    (resSet e E').Nonempty ↔ E'.Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  exact resSet_eq_empty_iff Sd e helem hE

theorem resSet_subset_iff {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {E₁ E₂ : Set (SortedAssignment Y Var)}
    (h₁ : SortedDefinableOver Mc (imageBase Sd e).carrier E₁)
    (h₂ : SortedDefinableOver Mc (imageBase Sd e).carrier E₂) :
    resSet e E₁ ⊆ resSet e E₂ ↔ E₁ ⊆ E₂ := by
  constructor
  · intro hsub
    have hinter : resSet e (E₁ ∩ E₂) = resSet e E₁ := by
      rw [resSet_inter, Set.inter_eq_left.mpr hsub]
    have heq := eq_of_resSet_eq Sd e helem (h₁.inter h₂) h₁ hinter
    intro y hy
    have : y ∈ E₁ ∩ E₂ := heq.symm ▸ hy
    exact this.2
  · exact resSet_mono e

theorem resSet_disjoint_iff {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {E₁ E₂ : Set (SortedAssignment Y Var)}
    (h₁ : SortedDefinableOver Mc (imageBase Sd e).carrier E₁)
    (h₂ : SortedDefinableOver Mc (imageBase Sd e).carrier E₂) :
    Disjoint (resSet e E₁) (resSet e E₂) ↔ Disjoint E₁ E₂ := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty, ← resSet_inter]
  exact resSet_eq_empty_iff Sd e helem (h₁.inter h₂)

theorem resSet_singleton_iff {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {E' : Set (SortedAssignment Y Var)}
    (hE : SortedDefinableOver Mc (imageBase Sd e).carrier E') :
    (∃ a, resSet e E' = {a}) ↔ (∃ b, E' = {b}) := by
  letI : Fintype (Var .vf) := Fintype.ofFinite (Var .vf)
  letI : Fintype (Var .rv) := Fintype.ofFinite (Var .rv)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨e.mapAssignment a, ?_⟩
    have ha_mem : e.mapAssignment a ∈ E' := by
      have : a ∈ resSet e E' := ha ▸ Set.mem_singleton a
      exact this
    obtain ⟨ψ, hψ⟩ := hE
    let φ := mapFormulaBToSd Sd e ψ
    let W : TCsort → Type 0 := fun s => Var s ⊕ Var s
    let φ₁ : SortedFormula L E (fun s => Sd.carrier s ⊕ W s) :=
      φ.relabel (fun s => Sum.map id Sum.inl)
    let φ₂ : SortedFormula L E (fun s => Sd.carrier s ⊕ W s) :=
      φ.relabel (fun s => Sum.map id Sum.inr)
    let eqVF : SortedFormula L E (fun s => Sd.carrier s ⊕ W s) :=
      finsetConj (Finset.univ : Finset (Var .vf)) fun i =>
        .equal (.var (.inr (.inl i))) (.var (.inr (.inr i)))
    let eqRV : SortedFormula L E (fun s => Sd.carrier s ⊕ W s) :=
      finsetConj (Finset.univ : Finset (Var .rv)) fun i =>
        .equal (.var (.inr (.inl i))) (.var (.inr (.inr i)))
    let χ : SortedFormula L E (fun s => Sd.carrier s) :=
      allOverVar ((φ₁.conjunction φ₂).imp (eqVF.conjunction eqRV))
    have hMd : χ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]
      intro w
      simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
        φ₁, φ₂, SortedFormula.realize_relabel, eqVF, eqRV, realize_finsetConj]
      rintro ⟨h1, h2⟩
      have heq1 : (fun s => Sum.elim (fun p : Sd.carrier s => p.val) (w s) ∘ Sum.map id Sum.inl) =
          fun s => Sum.elim (fun p : Sd.carrier s => p.val) (fun i => w s (.inl i)) := by
        funext s x; cases x <;> rfl
      have heq2 : (fun s => Sum.elim (fun p : Sd.carrier s => p.val) (w s) ∘ Sum.map id Sum.inr) =
          fun s => Sum.elim (fun p : Sd.carrier s => p.val) (fun i => w s (.inr i)) := by
        funext s x; cases x <;> rfl
      rw [heq1] at h1
      rw [heq2] at h2
      dsimp only [φ] at h1 h2
      rw [realize_mapFormulaBToSd Sd e helem] at h1 h2
      have m1 : (fun s i => w s (.inl i)) ∈ resSet e E' := (hψ _).mpr h1
      have m2 : (fun s i => w s (.inr i)) ∈ resSet e E' := (hψ _).mpr h2
      rw [ha, Set.mem_singleton_iff] at m1 m2
      have eq12 : (fun s i => w s (.inl i)) = (fun s i => w s (.inr i)) := m1.trans m2.symm
      exact ⟨fun i _ => congrFun (congrFun eq12 .vf) i,
             fun i _ => congrFun (congrFun eq12 .rv) i⟩
    have hMc := (helem χ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    ext y
    constructor
    · intro hy
      let w : SortedAssignment Y W := fun s => Sum.elim (y s) (e.mapAssignment a s)
      have hw := hMc w
      simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
        φ₁, φ₂, φ, mapFormulaBToSd, SortedFormula.realize_relabel, eqVF, eqRV,
        realize_finsetConj] at hw
      have hsub (f : ∀ s, Var s → Y s) (g : ∀ s, Var s → W s)
          (hg : ∀ s i, w s (g s i) = f s i) :
          (fun s => (Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (w s) ∘
              Sum.map id (g s)) ∘ Sum.map (baseEquiv Sd e s).symm id) =
            fun s => Sum.elim (fun b : (imageBase Sd e).carrier s => b.val) (f s) := by
        funext s x
        cases x with
        | inl b => exact baseEquiv_symm_val Sd e s b
        | inr i => exact hg s i
      rw [hsub y (fun _ => Sum.inl) (fun _ _ => rfl),
          hsub (e.mapAssignment a) (fun _ => Sum.inr) (fun _ _ => rfl)] at hw
      obtain ⟨hvf, hrv⟩ := hw ⟨(hψ _).mp hy, (hψ _).mp ha_mem⟩
      apply Set.mem_singleton_iff.mpr
      funext s i
      cases s with
      | vf => exact hvf i (Finset.mem_univ i)
      | rv => exact hrv i (Finset.mem_univ i)
    · rintro rfl; exact ha_mem
  · rintro ⟨b, rfl⟩
    have hne : (resSet e ({b} : Set (SortedAssignment Y Var))).Nonempty :=
      (resSet_nonempty_iff Sd e helem hE).mpr ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, ?_⟩
    ext x
    change e.mapAssignment x = b ↔ x = a
    have hab : e.mapAssignment a = b := ha
    rw [← hab]
    exact ⟨fun h => mapAssignment_injective e h, fun h => h ▸ rfl⟩

theorem extSet_empty {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)] :
    extSet Sd e (sortedDefinableOver_empty Md Sd.carrier (Var := Var)) = ∅ :=
  (extSet_unique Sd e helem _ (sortedDefinableOver_empty Mc (imageBase Sd e).carrier)).mpr rfl |>.symm

theorem extSet_union {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {D₁ D₂ : Set (SortedAssignment X Var)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂) :
    extSet Sd e (h₁.union h₂) = extSet Sd e h₁ ∪ extSet Sd e h₂ :=
  ((extSet_unique Sd e helem (h₁.union h₂) ((extSet_definable Sd e h₁).union (extSet_definable Sd e h₂))).mpr
    (by rw [resSet_union, resSet_extSet Sd e helem h₁, resSet_extSet Sd e helem h₂])).symm

theorem extSet_inter {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {D₁ D₂ : Set (SortedAssignment X Var)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂) :
    extSet Sd e (h₁.inter h₂) = extSet Sd e h₁ ∩ extSet Sd e h₂ :=
  ((extSet_unique Sd e helem (h₁.inter h₂) ((extSet_definable Sd e h₁).inter (extSet_definable Sd e h₂))).mpr
    (by rw [resSet_inter, resSet_extSet Sd e helem h₁, resSet_extSet Sd e helem h₂])).symm

theorem extSet_disjoint_iff {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {D₁ D₂ : Set (SortedAssignment X Var)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂) :
    Disjoint (extSet Sd e h₁) (extSet Sd e h₂) ↔ Disjoint D₁ D₂ := by
  rw [← resSet_disjoint_iff Sd e helem (extSet_definable Sd e h₁) (extSet_definable Sd e h₂),
    resSet_extSet Sd e helem h₁, resSet_extSet Sd e helem h₂]

theorem extSet_nonempty_iff {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {D : Set (SortedAssignment X Var)} (hD : SortedDefinableOver Md Sd.carrier D) :
    (extSet Sd e hD).Nonempty ↔ D.Nonempty := by
  rw [← resSet_nonempty_iff Sd e helem (extSet_definable Sd e hD), resSet_extSet Sd e helem hD]

theorem extSet_singleton_iff {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
    {D : Set (SortedAssignment X Var)} (hD : SortedDefinableOver Md Sd.carrier D) :
    (∃ b, extSet Sd e hD = {b}) ↔ (∃ a, D = {a}) := by
  rw [← resSet_singleton_iff Sd e helem (extSet_definable Sd e hD), resSet_extSet Sd e helem hD]

theorem extSet_mixedProduct {n m d k : ℕ}
    {D₁ : Set (SortedAssignment X (MixedVariables n (Fin m)))}
    {D₂ : Set (SortedAssignment X (MixedVariables d (Fin k)))}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂) :
    extSet Sd e (MixedTaggedFamily.mixedProduct_definable h₁ h₂) =
      mixedProduct (extSet Sd e h₁) (extSet Sd e h₂) :=
  ((extSet_unique Sd e helem (MixedTaggedFamily.mixedProduct_definable h₁ h₂)
      (MixedTaggedFamily.mixedProduct_definable (extSet_definable Sd e h₁) (extSet_definable Sd e h₂))).mpr
    (by rw [resSet_mixedProduct, resSet_extSet Sd e helem h₁, resSet_extSet Sd e helem h₂])).symm

/-! Specializations to RV sets (`isRVSet`, `resRVSet`, `extRVSet`). -/

theorem resRVSet_definable {I : Type} {U : Set (I → Y .rv)}
    (hU : isRVSet Mc (imageBase Sd e) U) :
    isRVSet Md Sd (resRVSet e U) :=
  resSet_definable Sd e helem hU

theorem resRVSet_extRVSet {I : Type} {U : Set (I → X .rv)} (hU : isRVSet Md Sd U) :
    resRVSet e (extRVSet Sd e hU) = U := by
  ext x
  have hmap : mkRVAssign (e.toEmbedding .rv ∘ x) = e.mapAssignment (mkRVAssign x) := by
    funext s i; cases s with | vf => exact i.elim | rv => rfl
  change mkRVAssign (e.toEmbedding .rv ∘ x) ∈ extSet Sd e hU ↔ x ∈ U
  rw [hmap]
  have hr := congrFun (congrArg Membership.mem (resSet_extSet Sd e helem hU)) (mkRVAssign x)
  simpa only [resSet, Set.mem_ofPred_eq, mkRVAssign, eq_iff_iff] using hr

theorem eq_of_resRVSet_eq {I : Type} [Finite I] {U₁ U₂ : Set (I → Y .rv)}
    (h₁ : isRVSet Mc (imageBase Sd e) U₁) (h₂ : isRVSet Mc (imageBase Sd e) U₂)
    (hres : resRVSet e U₁ = resRVSet e U₂) : U₁ = U₂ := by
  have hS := eq_of_resSet_eq Sd e helem h₁ h₂ (by
    ext a
    change a .rv ∈ resRVSet e U₁ ↔ a .rv ∈ resRVSet e U₂
    rw [hres])
  ext y
  have hy := congrFun (congrArg Membership.mem hS) (mkRVAssign y)
  simpa only [Set.mem_ofPred_eq, mkRVAssign, eq_iff_iff] using hy

theorem extRVSet_resRVSet {I : Type} [Finite I] {U : Set (I → Y .rv)}
    (hU : isRVSet Mc (imageBase Sd e) U) :
    extRVSet Sd e (resRVSet_definable Sd e helem hU) = U :=
  eq_of_resRVSet_eq Sd e helem (extRVSet_definable Sd e _) hU (resRVSet_extRVSet Sd e helem _)

theorem extRVSet_unique {I : Type} [Finite I] {U : Set (I → X .rv)} (hU : isRVSet Md Sd U)
    {V : Set (I → Y .rv)} (hV : isRVSet Mc (imageBase Sd e) V) :
    V = extRVSet Sd e hU ↔ resRVSet e V = U :=
  ⟨fun h => by rw [h, resRVSet_extRVSet Sd e helem hU],
   fun h => eq_of_resRVSet_eq Sd e helem hV (extRVSet_definable Sd e hU)
     (h.trans (resRVSet_extRVSet Sd e helem hU).symm)⟩

theorem extRVSet_trace {I : Type} {U : Set (I → X .rv)} (hU : isRVSet Md Sd U) :
    extRVSet Sd e hU ∩ Set.range (fun x : I → X .rv => e.toEmbedding .rv ∘ x) =
      (fun x : I → X .rv => e.toEmbedding .rv ∘ x) '' U := by
  ext y
  constructor
  · rintro ⟨hy, x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [← resRVSet_extRVSet Sd e helem hU]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, x, rfl⟩
    rw [← resRVSet_extRVSet Sd e helem hU] at hx
    exact hx

theorem resRVSet_nonempty_iff {I : Type} [Finite I] {U : Set (I → Y .rv)}
    (hU : isRVSet Mc (imageBase Sd e) U) :
    (resRVSet e U).Nonempty ↔ U.Nonempty := by
  have h := resSet_nonempty_iff Sd e helem hU
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb⟩ := h.mp ⟨mkRVAssign x, hx⟩
    exact ⟨b .rv, hb⟩
  · rintro ⟨y, hy⟩
    obtain ⟨a, ha⟩ := h.mpr ⟨mkRVAssign y, hy⟩
    exact ⟨a .rv, ha⟩

theorem resRVSet_eq_empty_iff {I : Type} [Finite I] {U : Set (I → Y .rv)}
    (hU : isRVSet Mc (imageBase Sd e) U) :
    resRVSet e U = ∅ ↔ U = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty, not_iff_not]
  exact resRVSet_nonempty_iff Sd e helem hU

theorem resRVSet_singleton_iff {I : Type} [Finite I] {U : Set (I → Y .rv)}
    (hU : isRVSet Mc (imageBase Sd e) U) :
    (∃ a, resRVSet e U = {a}) ↔ (∃ b, U = {b}) := by
  have h := resSet_singleton_iff Sd e helem hU
  constructor
  · rintro ⟨a, ha⟩
    have hS : resSet e {b : SortedAssignment Y (RVVariables I) | b .rv ∈ U} =
        {mkRVAssign a} := by
      ext x
      change x .rv ∈ resRVSet e U ↔ x = mkRVAssign a
      rw [ha, Set.mem_singleton_iff]
      constructor
      · intro hx; funext s i; cases s with | vf => exact i.elim | rv => exact congrFun hx i
      · intro hx; rw [hx]; rfl
    obtain ⟨b, hb⟩ := h.mp ⟨mkRVAssign a, hS⟩
    refine ⟨b .rv, ?_⟩
    ext y
    have hy := congrFun (congrArg Membership.mem hb) (mkRVAssign y)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mkRVAssign, eq_iff_iff] at hy
    rw [hy]
    exact ⟨fun h => congrFun h .rv, fun h => by
      funext s i; cases s with | vf => exact i.elim | rv => exact congrFun h i⟩
  · rintro ⟨b, hb⟩
    have hS : {w : SortedAssignment Y (RVVariables I) | w .rv ∈ U} = {mkRVAssign b} := by
      ext w
      change w .rv ∈ U ↔ w = mkRVAssign b
      rw [hb, Set.mem_singleton_iff]
      constructor
      · intro hw; funext s i; cases s with | vf => exact i.elim | rv => exact congrFun hw i
      · intro hw; rw [hw]; rfl
    obtain ⟨a, ha⟩ := h.mpr ⟨mkRVAssign b, hS⟩
    refine ⟨a .rv, ?_⟩
    ext x
    have hx := congrFun (congrArg Membership.mem ha) (mkRVAssign x)
    simp only [resSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_iff_iff] at hx
    change e.toEmbedding .rv ∘ x ∈ U ↔ x = a .rv
    have hmap : e.mapAssignment (mkRVAssign x) .rv = e.toEmbedding .rv ∘ x := rfl
    rw [← hmap, hx]
    exact ⟨fun h => congrFun h .rv, fun h => by
      funext s i; cases s with | vf => exact i.elim | rv => exact congrFun h i⟩

theorem extRVSet_productSet {I J : Type} [Finite I] [Finite J]
    {U : Set (I → X .rv)} {V : Set (J → X .rv)}
    (hU : isRVSet Md Sd U) (hV : isRVSet Md Sd V) :
    extRVSet Sd e (rv_product_definable hU hV) =
      productSet (extRVSet Sd e hU) (extRVSet Sd e hV) :=
  ((extRVSet_unique Sd e helem (rv_product_definable hU hV)
      (rv_product_definable (extRVSet_definable Sd e hU) (extRVSet_definable Sd e hV))).mpr
    (by rw [resRVSet_productSet, resRVSet_extRVSet Sd e helem hU, resRVSet_extRVSet Sd e helem hV])).symm

/-! #### 4C. Restriction and extension of definable functions and bijections (graphs) -/

/-- Helper: given a `B`-definable relation `G` on `V × W` whose slices over `E₁` are singletons in
`E₂`, its restriction to `Md` also has unique witnesses in `Md`. -/
private theorem exists_unique_of_res_rel {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {G : Set (SortedAssignment Y (SumVariables V W))}
    (hG : SortedDefinableOver Mc (imageBase Sd e).carrier G)
    {a : SortedAssignment X V}
    (hex : ∃ b : SortedAssignment Y W, mkPairAssign (e.mapAssignment a) b ∈ G) :
    ∃ b : SortedAssignment X W, mkPairAssign (e.mapAssignment a) (e.mapAssignment b) ∈ G := by
  obtain ⟨ψ, hψ⟩ := hG
  let φ := mapFormulaBToSd Sd e ψ
  let re : ∀ s, Sd.carrier s ⊕ SumVariables V W s → (Sd.carrier s ⊕ V s) ⊕ W s
    | _, .inl p => .inl (.inl p)
    | _, .inr (.inl v) => .inl (.inr v)
    | _, .inr (.inr w) => .inr w
  let χ : SortedFormula L E (fun s => Sd.carrier s ⊕ V s) := exOverVar (φ.relabel re)
  have hMc : χ.realize Mc (e.mapAssignment (fun s => Sum.elim Subtype.val (a s))) := by
    rw [realize_exOverVar]
    obtain ⟨b, hb⟩ := hex
    refine ⟨b, ?_⟩
    dsimp only [φ]
    rw [SortedFormula.realize_relabel, mapFormulaBToSd, SortedFormula.realize_relabel]
    have hassign : (fun s => (Sum.elim (e.mapAssignment (fun t => Sum.elim (fun p : Sd.carrier t => p.val) (a t)) s) (b s) ∘
        re s) ∘ Sum.map (baseEquiv Sd e s).symm id) =
        fun s => Sum.elim Subtype.val (mkPairAssign (e.mapAssignment a) b s) := by
      funext s x
      rcases x with p | (v | w)
      · exact baseEquiv_symm_val Sd e s p
      · rfl
      · rfl
    rw [hassign]
    exact (hψ _).mp hb
  have hMd := (helem χ _).mpr hMc
  rw [realize_exOverVar] at hMd
  obtain ⟨b, hb⟩ := hMd
  refine ⟨b, ?_⟩
  rw [SortedFormula.realize_relabel] at hb
  have hassign : (fun s => Sum.elim (Sum.elim Subtype.val (a s)) (b s) ∘ re s) =
      fun s => Sum.elim Subtype.val (mkPairAssign a b s) := by
    funext s x; rcases x with p | (v | w) <;> rfl
  rw [hassign] at hb
  dsimp only [φ] at hb
  rw [realize_mapFormulaBToSd Sd e helem] at hb
  have hpair : e.mapAssignment (mkPairAssign a b) =
      mkPairAssign (e.mapAssignment a) (e.mapAssignment b) := by
    funext s x; rcases x with v | w <;> rfl
  rw [hpair] at hb
  exact (hψ _).mpr hb

/-- Helper: first-order transfer from `Md` to `Mc` of the five conditions stating that `G` is
the graph of a bijection between `D₁` and `D₂`. -/
private theorem ext_isBijectionGraph {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {D₁ : Set (SortedAssignment X V)} {D₂ : Set (SortedAssignment X W)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂)
    {G : Set (SortedAssignment X (SumVariables V W))}
    (hG : SortedDefinableOver Md Sd.carrier G)
    (hDom : ∀ a b, mkPairAssign a b ∈ G → a ∈ D₁ ∧ b ∈ D₂)
    (hTot : ∀ a ∈ D₁, ∃ b, mkPairAssign a b ∈ G)
    (hFun : ∀ a b₁ b₂, mkPairAssign a b₁ ∈ G → mkPairAssign a b₂ ∈ G → b₁ = b₂)
    (hSur : ∀ b ∈ D₂, ∃ a, mkPairAssign a b ∈ G)
    (hInj : ∀ a₁ a₂ b, mkPairAssign a₁ b ∈ G → mkPairAssign a₂ b ∈ G → a₁ = a₂) :
    (∀ a b, mkPairAssign a b ∈ extSet Sd e hG → a ∈ extSet Sd e h₁ ∧ b ∈ extSet Sd e h₂) ∧
    (∀ a ∈ extSet Sd e h₁, ∃ b, mkPairAssign a b ∈ extSet Sd e hG) ∧
    (∀ a b₁ b₂, mkPairAssign a b₁ ∈ extSet Sd e hG → mkPairAssign a b₂ ∈ extSet Sd e hG → b₁ = b₂) ∧
    (∀ b ∈ extSet Sd e h₂, ∃ a, mkPairAssign a b ∈ extSet Sd e hG) ∧
    (∀ a₁ a₂ b, mkPairAssign a₁ b ∈ extSet Sd e hG → mkPairAssign a₂ b ∈ extSet Sd e hG → a₁ = a₂) := by
  letI : Fintype (V .vf) := Fintype.ofFinite (V .vf)
  letI : Fintype (V .rv) := Fintype.ofFinite (V .rv)
  letI : Fintype (W .vf) := Fintype.ofFinite (W .vf)
  letI : Fintype (W .rv) := Fintype.ofFinite (W .rv)
  let φ₁ := Classical.choose h₁
  let hφ₁ := Classical.choose_spec h₁
  let φ₂ := Classical.choose h₂
  let hφ₂ := Classical.choose_spec h₂
  let φG := Classical.choose hG
  let hφG := Classical.choose_spec hG
  -- Helper: evaluate a formula `ψ` with parameters `Sd` on `Mc` via `mapFormulaSdToB`
  have hmem₁ (y : SortedAssignment Y V) :
      y ∈ extSet Sd e h₁ ↔ φ₁.realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (y s)) := by
    change (mapFormulaSdToB Sd e φ₁).realize Mc (fun s => Sum.elim Subtype.val (y s)) ↔ _
    rw [mapFormulaSdToB, SortedFormula.realize_relabel, sumElim_comp_baseEquiv Sd e]
  have hmem₂ (y : SortedAssignment Y W) :
      y ∈ extSet Sd e h₂ ↔ φ₂.realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (y s)) := by
    change (mapFormulaSdToB Sd e φ₂).realize Mc (fun s => Sum.elim Subtype.val (y s)) ↔ _
    rw [mapFormulaSdToB, SortedFormula.realize_relabel, sumElim_comp_baseEquiv Sd e]
  have hmemG (a : SortedAssignment Y V) (b : SortedAssignment Y W) :
      mkPairAssign a b ∈ extSet Sd e hG ↔
        φG.realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (mkPairAssign a b s)) := by
    change (mapFormulaSdToB Sd e φG).realize Mc (fun s => Sum.elim Subtype.val (mkPairAssign a b s)) ↔ _
    rw [mapFormulaSdToB, SortedFormula.realize_relabel, sumElim_comp_baseEquiv Sd e]
  -- 1. Domain/codomain inclusion
  have hcDom : ∀ a b, mkPairAssign a b ∈ extSet Sd e hG → a ∈ extSet Sd e h₁ ∧ b ∈ extSet Sd e h₂ := by
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := SumVariables V W)
      (φG.imp ((φ₁.relabel (fun s => Sum.map id Sum.inl)).conjunction
        (φ₂.relabel (fun s => Sum.map id Sum.inr))))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]
      intro ab
      simp only [SortedFormula.realize, SortedFormula.realize_conjunction, SortedFormula.realize_relabel]
      intro hab
      have hpair : ab = mkPairAssign (fun s i => ab s (.inl i)) (fun s j => ab s (.inr j)) := by
        funext s x; rcases x with i | j <;> rfl
      have h12 := hDom _ _ ((hφG ab).mpr hab |> fun h => hpair ▸ h)
      refine ⟨?_, ?_⟩
      · convert (hφ₁ _).mp h12.1 using 1; funext s x; cases x <;> rfl
      · convert (hφ₂ _).mp h12.2 using 1; funext s x; cases x <;> rfl
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro a b hab
    have h := hMc (mkPairAssign a b)
    simp only [SortedFormula.realize, SortedFormula.realize_conjunction, SortedFormula.realize_relabel] at h
    have h12 := h ((hmemG a b).mp hab)
    refine ⟨(hmem₁ a).mpr ?_, (hmem₂ b).mpr ?_⟩
    · convert h12.1 using 1; funext s x; cases x <;> rfl
    · convert h12.2 using 1; funext s x; cases x <;> rfl
  -- 2. Totality
  have hcTot : ∀ a ∈ extSet Sd e h₁, ∃ b, mkPairAssign a b ∈ extSet Sd e hG := by
    let re : ∀ s, Sd.carrier s ⊕ SumVariables V W s → (Sd.carrier s ⊕ V s) ⊕ W s
      | _, .inl p => .inl (.inl p)
      | _, .inr (.inl v) => .inl (.inr v)
      | _, .inr (.inr w) => .inr w
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := V) (φ₁.imp (exOverVar (φG.relabel re)))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]
      intro a ha
      rw [realize_exOverVar]
      obtain ⟨b, hb⟩ := hTot a ((hφ₁ a).mpr ha)
      refine ⟨b, ?_⟩
      rw [SortedFormula.realize_relabel]
      convert (hφG _).mp hb using 1
      funext s x; rcases x with p | (v | w) <;> rfl
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro a ha
    have h := hMc a ((hmem₁ a).mp ha)
    rw [realize_exOverVar] at h
    obtain ⟨b, hb⟩ := h
    rw [SortedFormula.realize_relabel] at hb
    refine ⟨b, (hmemG a b).mpr ?_⟩
    convert hb using 1
    funext s x; rcases x with p | (v | w) <;> rfl
  -- 3. Single-valuedness
  have hcFun : ∀ a b₁ b₂, mkPairAssign a b₁ ∈ extSet Sd e hG →
      mkPairAssign a b₂ ∈ extSet Sd e hG → b₁ = b₂ := by
    let U : TCsort → Type 0 := fun s => V s ⊕ (W s ⊕ W s)
    let r1 : ∀ s, Sd.carrier s ⊕ SumVariables V W s → Sd.carrier s ⊕ U s
      | _, .inl p => .inl p
      | _, .inr (.inl v) => .inr (.inl v)
      | _, .inr (.inr w) => .inr (.inr (.inl w))
    let r2 : ∀ s, Sd.carrier s ⊕ SumVariables V W s → Sd.carrier s ⊕ U s
      | _, .inl p => .inl p
      | _, .inr (.inl v) => .inr (.inl v)
      | _, .inr (.inr w) => .inr (.inr (.inr w))
    let eqVF : SortedFormula L E (fun s => Sd.carrier s ⊕ U s) :=
      finsetConj (Finset.univ : Finset (W .vf)) fun j =>
        .equal (.var (.inr (.inr (.inl j)))) (.var (.inr (.inr (.inr j))))
    let eqRV : SortedFormula L E (fun s => Sd.carrier s ⊕ U s) :=
      finsetConj (Finset.univ : Finset (W .rv)) fun j =>
        .equal (.var (.inr (.inr (.inl j)))) (.var (.inr (.inr (.inr j))))
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := U)
      (((φG.relabel r1).conjunction (φG.relabel r2)).imp (eqVF.conjunction eqRV))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]
      intro u
      simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
        SortedFormula.realize_relabel, eqVF, eqRV, realize_finsetConj]
      rintro ⟨hG1, hG2⟩
      let a : SortedAssignment X V := fun s v => u s (.inl v)
      let b₁ : SortedAssignment X W := fun s w => u s (.inr (.inl w))
      let b₂ : SortedAssignment X W := fun s w => u s (.inr (.inr w))
      have hb1 : mkPairAssign a b₁ ∈ G := (hφG _).mpr (by convert hG1 using 1; funext s x; rcases x with p | (v | w) <;> rfl)
      have hb2 : mkPairAssign a b₂ ∈ G := (hφG _).mpr (by convert hG2 using 1; funext s x; rcases x with p | (v | w) <;> rfl)
      have heq := hFun a b₁ b₂ hb1 hb2
      exact ⟨fun j _ => congrFun (congrFun heq .vf) j, fun j _ => congrFun (congrFun heq .rv) j⟩
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro a b₁ b₂ hb1 hb2
    let u : SortedAssignment Y U := fun s => Sum.elim (a s) (Sum.elim (b₁ s) (b₂ s))
    have hu := hMc u
    simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
      SortedFormula.realize_relabel, eqVF, eqRV, realize_finsetConj] at hu
    obtain ⟨hvf, hrv⟩ := hu ⟨by convert (hmemG a b₁).mp hb1 using 1; funext s x; rcases x with p | (v | w) <;> rfl,
                            by convert (hmemG a b₂).mp hb2 using 1; funext s x; rcases x with p | (v | w) <;> rfl⟩
    funext s j
    cases s with
    | vf => exact hvf j (Finset.mem_univ j)
    | rv => exact hrv j (Finset.mem_univ j)
  -- 4. Surjectivity
  have hcSur : ∀ b ∈ extSet Sd e h₂, ∃ a, mkPairAssign a b ∈ extSet Sd e hG := by
    let re : ∀ s, Sd.carrier s ⊕ SumVariables V W s → (Sd.carrier s ⊕ W s) ⊕ V s
      | _, .inl p => .inl (.inl p)
      | _, .inr (.inl v) => .inr v
      | _, .inr (.inr w) => .inl (.inr w)
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := W) (φ₂.imp (exOverVar (φG.relabel re)))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]
      intro b hb
      rw [realize_exOverVar]
      obtain ⟨a, ha⟩ := hSur b ((hφ₂ b).mpr hb)
      refine ⟨a, ?_⟩
      rw [SortedFormula.realize_relabel]
      convert (hφG _).mp ha using 1
      funext s x; rcases x with p | (v | w) <;> rfl
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro b hb
    have h := hMc b ((hmem₂ b).mp hb)
    rw [realize_exOverVar] at h
    obtain ⟨a, ha⟩ := h
    rw [SortedFormula.realize_relabel] at ha
    refine ⟨a, (hmemG a b).mpr ?_⟩
    convert ha using 1
    funext s x; rcases x with p | (v | w) <;> rfl
  -- 5. Injectivity
  have hcInj : ∀ a₁ a₂ b, mkPairAssign a₁ b ∈ extSet Sd e hG →
      mkPairAssign a₂ b ∈ extSet Sd e hG → a₁ = a₂ := by
    let U : TCsort → Type 0 := fun s => (V s ⊕ V s) ⊕ W s
    let r1 : ∀ s, Sd.carrier s ⊕ SumVariables V W s → Sd.carrier s ⊕ U s
      | _, .inl p => .inl p
      | _, .inr (.inl v) => .inr (.inl (.inl v))
      | _, .inr (.inr w) => .inr (.inr w)
    let r2 : ∀ s, Sd.carrier s ⊕ SumVariables V W s → Sd.carrier s ⊕ U s
      | _, .inl p => .inl p
      | _, .inr (.inl v) => .inr (.inl (.inr v))
      | _, .inr (.inr w) => .inr (.inr w)
    let eqVF : SortedFormula L E (fun s => Sd.carrier s ⊕ U s) :=
      finsetConj (Finset.univ : Finset (V .vf)) fun i =>
        .equal (.var (.inr (.inl (.inl i)))) (.var (.inr (.inl (.inr i))))
    let eqRV : SortedFormula L E (fun s => Sd.carrier s ⊕ U s) :=
      finsetConj (Finset.univ : Finset (V .rv)) fun i =>
        .equal (.var (.inr (.inl (.inl i)))) (.var (.inr (.inl (.inr i))))
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := U)
      (((φG.relabel r1).conjunction (φG.relabel r2)).imp (eqVF.conjunction eqRV))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]
      intro u
      simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
        SortedFormula.realize_relabel, eqVF, eqRV, realize_finsetConj]
      rintro ⟨hG1, hG2⟩
      let a₁ : SortedAssignment X V := fun s v => u s (.inl (.inl v))
      let a₂ : SortedAssignment X V := fun s v => u s (.inl (.inr v))
      let b : SortedAssignment X W := fun s w => u s (.inr w)
      have ha1 : mkPairAssign a₁ b ∈ G := (hφG _).mpr (by convert hG1 using 1; funext s x; rcases x with p | (v | w) <;> rfl)
      have ha2 : mkPairAssign a₂ b ∈ G := (hφG _).mpr (by convert hG2 using 1; funext s x; rcases x with p | (v | w) <;> rfl)
      have heq := hInj a₁ a₂ b ha1 ha2
      exact ⟨fun i _ => congrFun (congrFun heq .vf) i, fun i _ => congrFun (congrFun heq .rv) i⟩
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro a₁ a₂ b ha1 ha2
    let u : SortedAssignment Y U := fun s => Sum.elim (Sum.elim (a₁ s) (a₂ s)) (b s)
    have hu := hMc u
    simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
      SortedFormula.realize_relabel, eqVF, eqRV, realize_finsetConj] at hu
    obtain ⟨hvf, hrv⟩ := hu ⟨by convert (hmemG a₁ b).mp ha1 using 1; funext s x; rcases x with p | (v | w) <;> rfl,
                            by convert (hmemG a₂ b).mp ha2 using 1; funext s x; rcases x with p | (v | w) <;> rfl⟩
    funext s i
    cases s with
    | vf => exact hvf i (Finset.mem_univ i)
    | rv => exact hrv i (Finset.mem_univ i)
  exact ⟨hcDom, hcTot, hcFun, hcSur, hcInj⟩

private theorem resMixed_exists_fwd {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {E₁ : Set (SortedAssignment Y V)} {E₂ : Set (SortedAssignment Y W)}
    (f : MixedDefBij Mc (imageBase Sd e) E₁ E₂) (x : resSet e E₁) :
    ∃ y : SortedAssignment X W, e.mapAssignment y = (f.equiv ⟨e.mapAssignment x.val, x.property⟩).val := by
  obtain ⟨y, hy⟩ := exists_unique_of_res_rel Sd e helem f.graph
    ⟨(f.equiv ⟨e.mapAssignment x.val, x.property⟩).val, ⟨x.property, rfl⟩⟩
  obtain ⟨_, hyEq⟩ := hy
  exact ⟨y, hyEq.symm⟩

private theorem resMixed_exists_bwd {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {E₁ : Set (SortedAssignment Y V)} {E₂ : Set (SortedAssignment Y W)}
    (f : MixedDefBij Mc (imageBase Sd e) E₁ E₂) (y : resSet e E₂) :
    ∃ x : SortedAssignment X V, e.mapAssignment x = (f.equiv.symm ⟨e.mapAssignment y.val, y.property⟩).val := by
  obtain ⟨x, hx⟩ := exists_unique_of_res_rel Sd e helem (f.symm Mc (imageBase Sd e)).graph
    ⟨(f.equiv.symm ⟨e.mapAssignment y.val, y.property⟩).val, ⟨y.property, rfl⟩⟩
  obtain ⟨_, hxEq⟩ := hx
  exact ⟨x, hxEq.symm⟩

/-- Restrict a `B`-definable mixed bijection in `Mc` to an `Sd`-definable mixed bijection in `Md`. -/
def resMixedDefBij {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {E₁ : Set (SortedAssignment Y V)} {E₂ : Set (SortedAssignment Y W)}
    (f : MixedDefBij Mc (imageBase Sd e) E₁ E₂) :
    MixedDefBij Md Sd (resSet e E₁) (resSet e E₂) :=
  let toF (x : resSet e E₁) : resSet e E₂ :=
    ⟨Classical.choose (resMixed_exists_fwd Sd e helem f x), by
      change e.mapAssignment (Classical.choose (resMixed_exists_fwd Sd e helem f x)) ∈ E₂
      rw [Classical.choose_spec (resMixed_exists_fwd Sd e helem f x)]
      exact (f.equiv ⟨e.mapAssignment x.val, x.property⟩).property⟩
  let invF (y : resSet e E₂) : resSet e E₁ :=
    ⟨Classical.choose (resMixed_exists_bwd Sd e helem f y), by
      change e.mapAssignment (Classical.choose (resMixed_exists_bwd Sd e helem f y)) ∈ E₁
      rw [Classical.choose_spec (resMixed_exists_bwd Sd e helem f y)]
      exact (f.equiv.symm ⟨e.mapAssignment y.val, y.property⟩).property⟩
  { equiv :=
      { toFun := toF
        invFun := invF
        left_inv := fun x => Subtype.ext (mapAssignment_injective e (by
          have h1 : e.mapAssignment (invF (toF x)).val =
              (f.equiv.symm ⟨e.mapAssignment (toF x).val, (toF x).property⟩).val :=
            Classical.choose_spec (resMixed_exists_bwd Sd e helem f (toF x))
          have h2 : (⟨e.mapAssignment (toF x).val, (toF x).property⟩ : E₂) =
              f.equiv ⟨e.mapAssignment x.val, x.property⟩ :=
            Subtype.ext (Classical.choose_spec (resMixed_exists_fwd Sd e helem f x))
          rw [h1, h2, f.equiv.symm_apply_apply]))
        right_inv := fun y => Subtype.ext (mapAssignment_injective e (by
          have h1 : e.mapAssignment (toF (invF y)).val =
              (f.equiv ⟨e.mapAssignment (invF y).val, (invF y).property⟩).val :=
            Classical.choose_spec (resMixed_exists_fwd Sd e helem f (invF y))
          have h2 : (⟨e.mapAssignment (invF y).val, (invF y).property⟩ : E₁) =
              f.equiv.symm ⟨e.mapAssignment y.val, y.property⟩ :=
            Subtype.ext (Classical.choose_spec (resMixed_exists_bwd Sd e helem f y))
          rw [h1, h2, f.equiv.apply_symm_apply])) }
    graph := by
      unfold DefinableRelation
      convert resSet_definable Sd e helem f.graph using 1
      ext w
      change (∃ ha, Classical.choose (resMixed_exists_fwd Sd e helem f ⟨fun s => w s ∘ Sum.inl, ha⟩) =
          fun s => w s ∘ Sum.inr) ↔
        ∃ ha, (f.equiv ⟨e.mapAssignment (fun s => w s ∘ Sum.inl), ha⟩).val =
          e.mapAssignment (fun s => w s ∘ Sum.inr)
      constructor
      · rintro ⟨ha, h⟩
        refine ⟨ha, ?_⟩
        rw [← h]
        exact (Classical.choose_spec (resMixed_exists_fwd Sd e helem f ⟨fun s => w s ∘ Sum.inl, ha⟩)).symm
      · rintro ⟨ha, h⟩
        refine ⟨ha, mapAssignment_injective e ?_⟩
        rw [Classical.choose_spec (resMixed_exists_fwd Sd e helem f ⟨fun s => w s ∘ Sum.inl, ha⟩), h] }

theorem resMixedDefBij_apply {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {E₁ : Set (SortedAssignment Y V)} {E₂ : Set (SortedAssignment Y W)}
    (f : MixedDefBij Mc (imageBase Sd e) E₁ E₂) (x : resSet e E₁) :
    e.mapAssignment ((resMixedDefBij Sd e helem f).equiv x).val =
      (f.equiv ⟨e.mapAssignment x.val, x.property⟩).val :=
  Classical.choose_spec (resMixed_exists_fwd Sd e helem f x)

private theorem extMixed_isBijection {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {D₁ : Set (SortedAssignment X V)} {D₂ : Set (SortedAssignment X W)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂)
    (f : MixedDefBij Md Sd D₁ D₂) :
    (∀ a b, mkPairAssign a b ∈ extSet Sd e f.graph → a ∈ extSet Sd e h₁ ∧ b ∈ extSet Sd e h₂) ∧
    (∀ a ∈ extSet Sd e h₁, ∃ b, mkPairAssign a b ∈ extSet Sd e f.graph) ∧
    (∀ a b₁ b₂, mkPairAssign a b₁ ∈ extSet Sd e f.graph → mkPairAssign a b₂ ∈ extSet Sd e f.graph → b₁ = b₂) ∧
    (∀ b ∈ extSet Sd e h₂, ∃ a, mkPairAssign a b ∈ extSet Sd e f.graph) ∧
    (∀ a₁ a₂ b, mkPairAssign a₁ b ∈ extSet Sd e f.graph → mkPairAssign a₂ b ∈ extSet Sd e f.graph → a₁ = a₂) :=
  ext_isBijectionGraph Sd e helem h₁ h₂ f.graph
    (by
      rintro a b ⟨ha, h⟩
      change (f.equiv ⟨a, ha⟩).val = b at h
      exact ⟨ha, h ▸ (f.equiv ⟨a, ha⟩).property⟩)
    (by intro a ha; exact ⟨(f.equiv ⟨a, ha⟩).val, ha, rfl⟩)
    (by
      rintro a b₁ b₂ ⟨ha₁, h1⟩ ⟨ha₂, h2⟩
      change (f.equiv ⟨a, ha₁⟩).val = b₁ at h1
      change (f.equiv ⟨a, ha₂⟩).val = b₂ at h2
      exact h1.symm.trans h2)
    (by
      intro b hb
      exact ⟨(f.equiv.symm ⟨b, hb⟩).val, (f.equiv.symm ⟨b, hb⟩).property,
        congrArg Subtype.val (f.equiv.apply_symm_apply ⟨b, hb⟩)⟩)
    (by
      rintro a₁ a₂ b ⟨ha₁, h1⟩ ⟨ha₂, h2⟩
      change (f.equiv ⟨a₁, ha₁⟩).val = b at h1
      change (f.equiv ⟨a₂, ha₂⟩).val = b at h2
      have hEq : f.equiv ⟨a₁, ha₁⟩ = f.equiv ⟨a₂, ha₂⟩ := Subtype.ext (h1.trans h2.symm)
      exact congrArg Subtype.val (f.equiv.injective hEq))

/-- Extend an `Sd`-definable mixed bijection in `Md` to a `B`-definable mixed bijection in `Mc`. -/
def extMixedDefBij {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {D₁ : Set (SortedAssignment X V)} {D₂ : Set (SortedAssignment X W)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂)
    (f : MixedDefBij Md Sd D₁ D₂) :
    MixedDefBij Mc (imageBase Sd e) (extSet Sd e h₁) (extSet Sd e h₂) :=
  let hbij := extMixed_isBijection Sd e helem h₁ h₂ f
  let toF (a : extSet Sd e h₁) : extSet Sd e h₂ :=
    ⟨Classical.choose (hbij.2.1 a.val a.property),
      (hbij.1 a.val _ (Classical.choose_spec (hbij.2.1 a.val a.property))).2⟩
  let invF (b : extSet Sd e h₂) : extSet Sd e h₁ :=
    ⟨Classical.choose (hbij.2.2.2.1 b.val b.property),
      (hbij.1 _ b.val (Classical.choose_spec (hbij.2.2.2.1 b.val b.property))).1⟩
  { equiv :=
      { toFun := toF
        invFun := invF
        left_inv := fun a => Subtype.ext (hbij.2.2.2.2 _ a.val _
          (Classical.choose_spec (hbij.2.2.2.1 (toF a).val (toF a).property))
          (Classical.choose_spec (hbij.2.1 a.val a.property)))
        right_inv := fun b => Subtype.ext (hbij.2.2.1 _ _ b.val
          (Classical.choose_spec (hbij.2.1 (invF b).val (invF b).property))
          (Classical.choose_spec (hbij.2.2.2.1 b.val b.property))) }
    graph := by
      unfold DefinableRelation
      convert extSet_definable Sd e f.graph using 1
      ext w
      have hpair : w = mkPairAssign (fun s => w s ∘ Sum.inl) (fun s => w s ∘ Sum.inr) := by
        funext s x; rcases x with i | j <;> rfl
      change (∃ ha : (fun s => w s ∘ Sum.inl) ∈ extSet Sd e h₁,
          Classical.choose (hbij.2.1 (fun s => w s ∘ Sum.inl) ha) = fun s => w s ∘ Sum.inr) ↔
        w ∈ extSet Sd e f.graph
      constructor
      · rintro ⟨ha, h⟩
        rw [hpair, ← h]
        exact Classical.choose_spec (hbij.2.1 (fun s => w s ∘ Sum.inl) ha)
      · intro hw
        rw [hpair] at hw
        have ha : (fun s => w s ∘ Sum.inl) ∈ extSet Sd e h₁ := (hbij.1 _ _ hw).1
        exact ⟨ha, hbij.2.2.1 _ _ _ (Classical.choose_spec (hbij.2.1 (fun s => w s ∘ Sum.inl) ha)) hw⟩ }

theorem extMixedDefBij_apply_map {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {D₁ : Set (SortedAssignment X V)} {D₂ : Set (SortedAssignment X W)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂)
    (f : MixedDefBij Md Sd D₁ D₂) (a : D₁) :
    ((extMixedDefBij Sd e helem h₁ h₂ f).equiv
        ⟨e.mapAssignment a.val, show a.val ∈ resSet e (extSet Sd e h₁) from
          (resSet_extSet Sd e helem h₁).symm ▸ a.property⟩).val =
      e.mapAssignment (f.equiv a).val := by
  have ha : e.mapAssignment a.val ∈ extSet Sd e h₁ :=
    show a.val ∈ resSet e (extSet Sd e h₁) from (resSet_extSet Sd e helem h₁).symm ▸ a.property
  have hmem : mkPairAssign (e.mapAssignment a.val) (e.mapAssignment (f.equiv a).val) ∈
      extSet Sd e f.graph := by
    have hpair : mkPairAssign (e.mapAssignment a.val) (e.mapAssignment (f.equiv a).val) =
        e.mapAssignment (mkPairAssign a.val (f.equiv a).val) := by
      funext s x; rcases x with i | j <;> rfl
    rw [hpair]
    have hres : mkPairAssign a.val (f.equiv a).val ∈ resSet e (extSet Sd e f.graph) := by
      rw [resSet_extSet Sd e helem f.graph]
      exact ⟨a.property, rfl⟩
    exact hres
  have hbij := extMixed_isBijection Sd e helem h₁ h₂ f
  have hgraph : mkPairAssign (e.mapAssignment a.val)
      (((extMixedDefBij Sd e helem h₁ h₂ f).equiv ⟨e.mapAssignment a.val, ha⟩).val) ∈
      extSet Sd e f.graph :=
    Classical.choose_spec (hbij.2.1 (e.mapAssignment a.val) ha)
  exact hbij.2.2.1 _ _ _ hgraph hmem

theorem mixedDefinablyEquivalent_res_iff {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {E₁ : Set (SortedAssignment Y V)} {E₂ : Set (SortedAssignment Y W)}
    (h₁ : SortedDefinableOver Mc (imageBase Sd e).carrier E₁)
    (h₂ : SortedDefinableOver Mc (imageBase Sd e).carrier E₂) :
    MixedDefinablyEquivalent Md Sd (resSet e E₁) (resSet e E₂) ↔
      MixedDefinablyEquivalent Mc (imageBase Sd e) E₁ E₂ := by
  constructor
  · rintro ⟨eqv, hgraph⟩
    have f := extMixedDefBij Sd e helem (resSet_definable Sd e helem h₁)
      (resSet_definable Sd e helem h₂) ⟨eqv, hgraph⟩
    rw [extSet_resSet Sd e helem h₁, extSet_resSet Sd e helem h₂] at f
    exact ⟨f.equiv, f.graph⟩
  · rintro ⟨eqv, hgraph⟩
    have f := resMixedDefBij Sd e helem (E₁ := E₁) (E₂ := E₂) ⟨eqv, hgraph⟩
    exact ⟨f.equiv, f.graph⟩

/-- Convert an `RVDefBij` to a `MixedDefBij` on `RVVariables` (helper). -/
private def rvDefBijToMixed {I J : Type} {U : Set (I → Y .rv)} {V : Set (J → Y .rv)}
    (f : RVDefBij Mc (imageBase Sd e) U V) :
    MixedDefBij Mc (imageBase Sd e)
      {a : SortedAssignment Y (RVVariables I) | a .rv ∈ U}
      {b : SortedAssignment Y (RVVariables J) | b .rv ∈ V} where
  equiv :=
    { toFun := fun a => ⟨mkRVAssign (f.equiv ⟨a.val .rv, a.property⟩).val,
        (f.equiv ⟨a.val .rv, a.property⟩).property⟩
      invFun := fun b => ⟨mkRVAssign (f.equiv.symm ⟨b.val .rv, b.property⟩).val,
        (f.equiv.symm ⟨b.val .rv, b.property⟩).property⟩
      left_inv := fun a => Subtype.ext (by
        funext s i; cases s with
        | vf => exact i.elim
        | rv => exact congrFun (congrArg Subtype.val (f.equiv.symm_apply_apply ⟨a.val .rv, a.property⟩)) i)
      right_inv := fun b => Subtype.ext (by
        funext s i; cases s with
        | vf => exact i.elim
        | rv => exact congrFun (congrArg Subtype.val (f.equiv.apply_symm_apply ⟨b.val .rv, b.property⟩)) i) }
  graph := by
    unfold DefinableRelation
    let r : ∀ s, RVVariables (I ⊕ J) s → SumVariables (RVVariables I) (RVVariables J) s
      | .vf => PEmpty.elim
      | .rv => id
    convert f.graph.pullback_relabel r using 1
    ext w
    change (∃ ha : w .rv ∘ Sum.inl ∈ U,
        mkRVAssign (f.equiv ⟨w .rv ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr) ↔
      ∃ x : U, x.val = w .rv ∘ Sum.inl ∧ (f.equiv x).val = w .rv ∘ Sum.inr
    constructor
    · rintro ⟨ha, h⟩
      exact ⟨⟨w .rv ∘ Sum.inl, ha⟩, rfl, congrFun h .rv⟩
    · rintro ⟨x, hx, hy⟩
      refine ⟨hx ▸ x.property, ?_⟩
      funext s j
      cases s with
      | vf => exact j.elim
      | rv =>
        have hEq : (⟨w .rv ∘ Sum.inl, hx ▸ x.property⟩ : U) = x := Subtype.ext hx.symm
        rw [hEq]
        exact congrFun hy j

/-- Restrict a `B`-definable RV bijection in `Mc` to an `Sd`-definable RV bijection in `Md`. -/
def resRVDefBij {I J : Type} [Finite I] [Finite J]
    {U : Set (I → Y .rv)} {V : Set (J → Y .rv)}
    (f : RVDefBij Mc (imageBase Sd e) U V) :
    RVDefBij Md Sd (resRVSet e U) (resRVSet e V) := by
  let fm := resMixedDefBij Sd e helem (rvDefBijToMixed Sd e f)
  let eU : resRVSet e U ≃ resSet e {a : SortedAssignment Y (RVVariables I) | a .rv ∈ U} :=
    { toFun := fun x => ⟨mkRVAssign x.val, x.property⟩
      invFun := fun a => ⟨a.val .rv, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun a => Subtype.ext (by funext s i; cases s with | vf => exact i.elim | rv => rfl) }
  let eV : resSet e {b : SortedAssignment Y (RVVariables J) | b .rv ∈ V} ≃ resRVSet e V :=
    { toFun := fun b => ⟨b.val .rv, b.property⟩
      invFun := fun y => ⟨mkRVAssign y.val, y.property⟩
      left_inv := fun b => Subtype.ext (by funext s i; cases s with | vf => exact i.elim | rv => rfl)
      right_inv := fun _ => rfl }
  refine ⟨(eU.trans fm.equiv).trans eV, ?_⟩
  let r : ∀ s, SumVariables (RVVariables I) (RVVariables J) s → RVVariables (I ⊕ J) s
    | .vf => Sum.elim PEmpty.elim PEmpty.elim
    | .rv => id
  convert fm.graph.pullback_relabel r using 1
  ext w
  change (∃ x : resRVSet e U, x.val = w .rv ∘ Sum.inl ∧
      ((fm.equiv (eU x)).val .rv) = w .rv ∘ Sum.inr) ↔
    ∃ ha : (fun s => (w s ∘ r s) ∘ Sum.inl) ∈ resSet e {a : SortedAssignment Y (RVVariables I) | a .rv ∈ U},
      (fm.equiv ⟨fun s => (w s ∘ r s) ∘ Sum.inl, ha⟩).val = fun s => (w s ∘ r s) ∘ Sum.inr
  constructor
  · rintro ⟨x, hx, hy⟩
    have ha : (fun s => (w s ∘ r s) ∘ Sum.inl) ∈
        resSet e {a : SortedAssignment Y (RVVariables I) | a .rv ∈ U} := by
      change e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl) ∈ U
      exact hx ▸ x.property
    refine ⟨ha, ?_⟩
    have hEq : (⟨fun s => (w s ∘ r s) ∘ Sum.inl, ha⟩ :
        resSet e {a : SortedAssignment Y (RVVariables I) | a .rv ∈ U}) = eU x := by
      apply Subtype.ext; funext s i; cases s with | vf => exact i.elim | rv => exact (congrFun hx i).symm
    rw [hEq]
    funext s j; cases s with | vf => exact j.elim | rv => exact congrFun hy j
  · rintro ⟨ha, hy⟩
    refine ⟨⟨w .rv ∘ Sum.inl, ha⟩, rfl, ?_⟩
    have hEq : eU ⟨w .rv ∘ Sum.inl, ha⟩ =
        ⟨fun s => (w s ∘ r s) ∘ Sum.inl, ha⟩ := by
      apply Subtype.ext; funext s i; cases s with | vf => exact i.elim | rv => rfl
    rw [hEq, hy]
    rfl

theorem resRVDefBij_apply {I J : Type} [Finite I] [Finite J]
    {U : Set (I → Y .rv)} {V : Set (J → Y .rv)}
    (f : RVDefBij Mc (imageBase Sd e) U V) (x : resRVSet e U) :
    e.toEmbedding .rv ∘ ((resRVDefBij Sd e helem f).equiv x).val =
      (f.equiv ⟨e.toEmbedding .rv ∘ x.val, x.property⟩).val := by
  have h := resMixedDefBij_apply Sd e helem (rvDefBijToMixed Sd e f) ⟨mkRVAssign x.val, x.property⟩
  exact congrFun h .rv

private def rvDefBijToMixedMd {I J : Type} {U : Set (I → X .rv)} {V : Set (J → X .rv)}
    (f : RVDefBij Md Sd U V) :
    MixedDefBij Md Sd
      {a : SortedAssignment X (RVVariables I) | a .rv ∈ U}
      {b : SortedAssignment X (RVVariables J) | b .rv ∈ V} where
  equiv :=
    { toFun := fun a => ⟨mkRVAssign (f.equiv ⟨a.val .rv, a.property⟩).val,
        (f.equiv ⟨a.val .rv, a.property⟩).property⟩
      invFun := fun b => ⟨mkRVAssign (f.equiv.symm ⟨b.val .rv, b.property⟩).val,
        (f.equiv.symm ⟨b.val .rv, b.property⟩).property⟩
      left_inv := fun a => Subtype.ext (by
        funext s i; cases s with
        | vf => exact i.elim
        | rv => exact congrFun (congrArg Subtype.val (f.equiv.symm_apply_apply ⟨a.val .rv, a.property⟩)) i)
      right_inv := fun b => Subtype.ext (by
        funext s i; cases s with
        | vf => exact i.elim
        | rv => exact congrFun (congrArg Subtype.val (f.equiv.apply_symm_apply ⟨b.val .rv, b.property⟩)) i) }
  graph := by
    unfold DefinableRelation
    let r : ∀ s, RVVariables (I ⊕ J) s → SumVariables (RVVariables I) (RVVariables J) s
      | .vf => PEmpty.elim
      | .rv => id
    convert f.graph.pullback_relabel r using 1
    ext w
    change (∃ ha : w .rv ∘ Sum.inl ∈ U,
        mkRVAssign (f.equiv ⟨w .rv ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr) ↔
      ∃ x : U, x.val = w .rv ∘ Sum.inl ∧ (f.equiv x).val = w .rv ∘ Sum.inr
    constructor
    · rintro ⟨ha, h⟩; exact ⟨⟨w .rv ∘ Sum.inl, ha⟩, rfl, congrFun h .rv⟩
    · rintro ⟨x, hx, hy⟩
      refine ⟨hx ▸ x.property, ?_⟩
      funext s j; cases s with
      | vf => exact j.elim
      | rv =>
        have hEq : (⟨w .rv ∘ Sum.inl, hx ▸ x.property⟩ : U) = x := Subtype.ext hx.symm
        rw [hEq]; exact congrFun hy j

/-- Extend an `Sd`-definable RV bijection in `Md` to a `B`-definable RV bijection in `Mc`. -/
def extRVDefBij {I J : Type} [Finite I] [Finite J]
    {U : Set (I → X .rv)} {V : Set (J → X .rv)}
    (hU : isRVSet Md Sd U) (hV : isRVSet Md Sd V)
    (f : RVDefBij Md Sd U V) :
    RVDefBij Mc (imageBase Sd e) (extRVSet Sd e hU) (extRVSet Sd e hV) := by
  let fmMc := extMixedDefBij Sd e helem hU hV (rvDefBijToMixedMd Sd f)
  let eU : extRVSet Sd e hU ≃ extSet Sd e hU :=
    { toFun := fun x => ⟨mkRVAssign x.val, x.property⟩
      invFun := fun a => ⟨a.val .rv, by
        change mkRVAssign (a.val .rv) ∈ extSet Sd e hU
        have h : mkRVAssign (a.val .rv) = a.val := by
          funext s i; cases s with | vf => exact i.elim | rv => rfl
        exact h.symm ▸ a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun a => Subtype.ext (by funext s i; cases s with | vf => exact i.elim | rv => rfl) }
  let eV : extSet Sd e hV ≃ extRVSet Sd e hV :=
    { toFun := fun b => ⟨b.val .rv, by
        change mkRVAssign (b.val .rv) ∈ extSet Sd e hV
        have h : mkRVAssign (b.val .rv) = b.val := by
          funext s i; cases s with | vf => exact i.elim | rv => rfl
        exact h.symm ▸ b.property⟩
      invFun := fun y => ⟨mkRVAssign y.val, y.property⟩
      left_inv := fun b => Subtype.ext (by funext s i; cases s with | vf => exact i.elim | rv => rfl)
      right_inv := fun _ => rfl }
  refine ⟨(eU.trans fmMc.equiv).trans eV, ?_⟩
  let r : ∀ s, SumVariables (RVVariables I) (RVVariables J) s → RVVariables (I ⊕ J) s
    | .vf => Sum.elim PEmpty.elim PEmpty.elim
    | .rv => id
  convert fmMc.graph.pullback_relabel r using 1
  ext w
  change (∃ x : extRVSet Sd e hU, x.val = w .rv ∘ Sum.inl ∧
      ((fmMc.equiv (eU x)).val .rv) = w .rv ∘ Sum.inr) ↔
    ∃ ha : (fun s => (w s ∘ r s) ∘ Sum.inl) ∈ extSet Sd e hU,
      (fmMc.equiv ⟨fun s => (w s ∘ r s) ∘ Sum.inl, ha⟩).val = fun s => (w s ∘ r s) ∘ Sum.inr
  constructor
  · rintro ⟨x, hx, hy⟩
    have ha : (fun s => (w s ∘ r s) ∘ Sum.inl) ∈ extSet Sd e hU := by
      have h : (fun s => (w s ∘ r s) ∘ Sum.inl) = mkRVAssign x.val := by
        funext s i; cases s with | vf => exact i.elim | rv => exact (congrFun hx i).symm
      exact h ▸ x.property
    refine ⟨ha, ?_⟩
    have hEq : (⟨fun s => (w s ∘ r s) ∘ Sum.inl, ha⟩ : extSet Sd e hU) = eU x := by
      apply Subtype.ext; funext s i; cases s with | vf => exact i.elim | rv => exact (congrFun hx i).symm
    rw [hEq]
    funext s j; cases s with | vf => exact j.elim | rv => exact congrFun hy j
  · rintro ⟨ha, hy⟩
    have hx : w .rv ∘ Sum.inl ∈ extRVSet Sd e hU := by
      change mkRVAssign (w .rv ∘ Sum.inl) ∈ extSet Sd e hU
      have h : mkRVAssign (w .rv ∘ Sum.inl) = fun s => (w s ∘ r s) ∘ Sum.inl := by
        funext s i; cases s with | vf => exact i.elim | rv => rfl
      exact h ▸ ha
    refine ⟨⟨w .rv ∘ Sum.inl, hx⟩, rfl, ?_⟩
    have hEq : eU ⟨w .rv ∘ Sum.inl, hx⟩ = ⟨fun s => (w s ∘ r s) ∘ Sum.inl, ha⟩ := by
      apply Subtype.ext; funext s i; cases s with | vf => exact i.elim | rv => rfl
    rw [hEq, hy]; rfl

theorem extRVDefBij_apply_map {I J : Type} [Finite I] [Finite J]
    {U : Set (I → X .rv)} {V : Set (J → X .rv)}
    (hU : isRVSet Md Sd U) (hV : isRVSet Md Sd V)
    (f : RVDefBij Md Sd U V) (x : U) :
    ((extRVDefBij Sd e helem hU hV f).equiv
        ⟨e.toEmbedding .rv ∘ x.val, show x.val ∈ resRVSet e (extRVSet Sd e hU) from
          (resRVSet_extRVSet Sd e helem hU).symm ▸ x.property⟩).val =
      e.toEmbedding .rv ∘ (f.equiv x).val := by
  have h := extMixedDefBij_apply_map Sd e helem hU hV (rvDefBijToMixedMd Sd f) ⟨mkRVAssign x.val, x.property⟩
  have hArg : (⟨mkRVAssign (e.toEmbedding .rv ∘ x.val),
      show x.val ∈ resRVSet e (extRVSet Sd e hU) from (resRVSet_extRVSet Sd e helem hU).symm ▸ x.property⟩ :
      extSet Sd e hU) =
      ⟨e.mapAssignment (mkRVAssign x.val),
        show mkRVAssign x.val ∈ resSet e (extSet Sd e hU) from (resSet_extSet Sd e helem hU).symm ▸ x.property⟩ := by
    apply Subtype.ext; funext s i; cases s with | vf => exact i.elim | rv => rfl
  change ((extMixedDefBij Sd e helem hU hV (rvDefBijToMixedMd Sd f)).equiv
      ⟨mkRVAssign (e.toEmbedding .rv ∘ x.val), _⟩).val .rv = _
  rw [hArg]
  exact congrFun h .rv

theorem rvDefinablyEquivalent_res_iff {I J : Type} [Finite I] [Finite J]
    {U : Set (I → Y .rv)} {V : Set (J → Y .rv)}
    (hU : isRVSet Mc (imageBase Sd e) U) (hV : isRVSet Mc (imageBase Sd e) V) :
    RVDefinablyEquivalent Md Sd.carrier (resRVSet e U) (resRVSet e V) ↔
      RVDefinablyEquivalent Mc (imageBase Sd e).carrier U V := by
  constructor
  · rintro ⟨eqv, hgraph⟩
    have f := extRVDefBij Sd e helem (resRVSet_definable Sd e helem hU)
      (resRVSet_definable Sd e helem hV) ⟨eqv, hgraph⟩
    rw [extRVSet_resRVSet Sd e helem hU, extRVSet_resRVSet Sd e helem hV] at f
    exact ⟨f.equiv, f.graph⟩
  · rintro ⟨eqv, hgraph⟩
    have f := resRVDefBij Sd e helem (U := U) (V := V) ⟨eqv, hgraph⟩
    exact ⟨f.equiv, f.graph⟩

private theorem resRVMap_exists {I J : Type} [Finite I] [Finite J] {U : Set (I → Y .rv)}
    (label : U → J → Y .rv)
    (hgraph : SortedDefinableOver Mc (imageBase Sd e).carrier (rvGraph label))
    (x : resRVSet e U) :
    ∃ b : SortedAssignment X (RVVariables J),
      mkPairAssign (e.mapAssignment (mkRVAssign x.val)) (e.mapAssignment b) ∈
        {w : SortedAssignment Y (SumVariables (RVVariables I) (RVVariables J)) |
          ∃ u : U, u.val = w .rv ∘ Sum.inl ∧ label u = w .rv ∘ Sum.inr} := by
  let r : ∀ s, RVVariables (I ⊕ J) s → SumVariables (RVVariables I) (RVVariables J) s
    | .vf => PEmpty.elim
    | .rv => id
  have hRel : SortedDefinableOver Mc (imageBase Sd e).carrier
      {w : SortedAssignment Y (SumVariables (RVVariables I) (RVVariables J)) |
        ∃ u : U, u.val = w .rv ∘ Sum.inl ∧ label u = w .rv ∘ Sum.inr} :=
    hgraph.pullback_relabel r
  exact exists_unique_of_res_rel Sd e helem hRel
    ⟨mkRVAssign (label ⟨e.toEmbedding .rv ∘ x.val, x.property⟩),
      ⟨⟨e.toEmbedding .rv ∘ x.val, x.property⟩, rfl, rfl⟩⟩

/-- Restrict a `B`-definable total RV map `label : U → (J → Y .rv)` to `resRVSet e U → (J → X .rv)`. -/
def resRVMap {I J : Type} [Finite I] [Finite J] {U : Set (I → Y .rv)}
    (label : U → J → Y .rv)
    (hgraph : SortedDefinableOver Mc (imageBase Sd e).carrier (rvGraph label)) :
    resRVSet e U → J → X .rv := fun x =>
  (Classical.choose (resRVMap_exists Sd e helem label hgraph x)) .rv

theorem resRVMap_spec {I J : Type} [Finite I] [Finite J] {U : Set (I → Y .rv)}
    (label : U → J → Y .rv)
    (hgraph : SortedDefinableOver Mc (imageBase Sd e).carrier (rvGraph label))
    (x : resRVSet e U) :
    e.toEmbedding .rv ∘ resRVMap Sd e helem label hgraph x =
      label ⟨e.toEmbedding .rv ∘ x.val, x.property⟩ := by
  obtain ⟨u, hu, hlab⟩ := Classical.choose_spec (resRVMap_exists Sd e helem label hgraph x)
  have hEq : u = ⟨e.toEmbedding .rv ∘ x.val, x.property⟩ := Subtype.ext hu
  rw [hEq] at hlab
  exact hlab.symm

theorem rvGraph_resRVMap_eq {I J : Type} [Finite I] [Finite J] {U : Set (I → Y .rv)}
    (label : U → J → Y .rv)
    (hgraph : SortedDefinableOver Mc (imageBase Sd e).carrier (rvGraph label)) :
    rvGraph (resRVMap Sd e helem label hgraph) = resSet e (rvGraph label) := by
  ext a
  change (∃ x : resRVSet e U, x.val = a .rv ∘ Sum.inl ∧
      resRVMap Sd e helem label hgraph x = a .rv ∘ Sum.inr) ↔
    ∃ u : U, u.val = e.toEmbedding .rv ∘ (a .rv ∘ Sum.inl) ∧
      label u = e.toEmbedding .rv ∘ (a .rv ∘ Sum.inr)
  constructor
  · rintro ⟨x, hx, hlab⟩
    refine ⟨⟨e.toEmbedding .rv ∘ x.val, x.property⟩, congrArg (e.toEmbedding .rv ∘ ·) hx, ?_⟩
    rw [← resRVMap_spec Sd e helem label hgraph x, hlab]
  · rintro ⟨u, hu, hlab⟩
    have hx : a .rv ∘ Sum.inl ∈ resRVSet e U := by
      change e.toEmbedding .rv ∘ (a .rv ∘ Sum.inl) ∈ U
      rw [← hu]; exact u.property
    refine ⟨⟨a .rv ∘ Sum.inl, hx⟩, rfl, ?_⟩
    funext j
    apply (e.toEmbedding .rv).injective
    change (e.toEmbedding .rv ∘ resRVMap Sd e helem label hgraph ⟨a .rv ∘ Sum.inl, hx⟩) j = _
    rw [resRVMap_spec Sd e helem label hgraph]
    have hEq : (⟨e.toEmbedding .rv ∘ (a .rv ∘ Sum.inl), hx⟩ : U) = u := Subtype.ext hu.symm
    rw [hEq, hlab]; rfl

theorem resRVMap_graph_definable {I J : Type} [Finite I] [Finite J] {U : Set (I → Y .rv)}
    (label : U → J → Y .rv)
    (hgraph : SortedDefinableOver Mc (imageBase Sd e).carrier (rvGraph label)) :
    SortedDefinableOver Md Sd.carrier (rvGraph (resRVMap Sd e helem label hgraph)) := by
  rw [rvGraph_resRVMap_eq Sd e helem label hgraph]
  exact resSet_definable Sd e helem hgraph

private theorem extRVMap_exists {I J : Type} [Finite I] [Finite J] {U : Set (I → X .rv)}
    (hU : isRVSet Md Sd U) (label : U → J → X .rv)
    (hgraph : SortedDefinableOver Md Sd.carrier (rvGraph label))
    (y : extRVSet Sd e hU) :
    ∃ z : J → Y .rv, mkRVAssign (Sum.elim y.val z) ∈ extSet Sd e hgraph := by
  let V := RVVariables I
  let W := RVVariables J
  let φU := Classical.choose hU
  let hφU := Classical.choose_spec hU
  let φG := Classical.choose hgraph
  let hφG := Classical.choose_spec hgraph
  let re : ∀ s, Sd.carrier s ⊕ RVVariables (I ⊕ J) s → (Sd.carrier s ⊕ V s) ⊕ W s
    | .vf, .inl p => .inl (.inl p)
    | .vf, .inr v => v.elim
    | .rv, .inl p => .inl (.inl p)
    | .rv, .inr (.inl i) => .inl (.inr i)
    | .rv, .inr (.inr j) => .inr j
  let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := V) (φU.imp (exOverVar (φG.relabel re)))
  have hMd : ψ.realize Md (fun s => Subtype.val) := by
    rw [realize_allOverVar]; intro a ha
    rw [realize_exOverVar]
    have hx : a .rv ∈ U := (hφU a).mpr ha
    refine ⟨mkRVAssign (label ⟨a .rv, hx⟩), ?_⟩
    rw [SortedFormula.realize_relabel]
    convert (hφG (mkRVAssign (Sum.elim (a .rv) (label ⟨a .rv, hx⟩)))).mp ⟨⟨a .rv, hx⟩, rfl, rfl⟩ using 1
    funext s u
    cases s with
    | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
    | rv => rcases u with p | (i | j) <;> rfl
  have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
  rw [realize_allOverVar] at hMc
  have hy : φU.realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (mkRVAssign y.val s)) := by
    have hm : (mapFormulaSdToB Sd e φU).realize Mc (fun s => Sum.elim Subtype.val (mkRVAssign y.val s)) := y.property
    rw [mapFormulaSdToB, SortedFormula.realize_relabel, sumElim_comp_baseEquiv Sd e] at hm
    exact hm
  have h := hMc (mkRVAssign y.val) hy
  rw [realize_exOverVar] at h
  obtain ⟨b, hb⟩ := h
  rw [SortedFormula.realize_relabel] at hb
  refine ⟨b .rv, ?_⟩
  change (mapFormulaSdToB Sd e φG).realize Mc
    (fun s => Sum.elim Subtype.val (mkRVAssign (Sum.elim y.val (b .rv)) s))
  rw [mapFormulaSdToB, SortedFormula.realize_relabel]
  convert hb using 1
  funext s u
  cases s with
  | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
  | rv => rcases u with p | (i | j) <;> rfl

/-- Extend an `Sd`-definable total RV map `label : U → (J → X .rv)` to `extRVSet Sd e hU → (J → Y .rv)`. -/
def extRVMap {I J : Type} [Finite I] [Finite J] {U : Set (I → X .rv)}
    (hU : isRVSet Md Sd U) (label : U → J → X .rv)
    (hgraph : SortedDefinableOver Md Sd.carrier (rvGraph label)) :
    extRVSet Sd e hU → J → Y .rv := fun y =>
  Classical.choose (extRVMap_exists Sd e helem hU label hgraph y)

theorem extRVMap_graph_eq {I J : Type} [Finite I] [Finite J] {U : Set (I → X .rv)}
    (hU : isRVSet Md Sd U) (label : U → J → X .rv)
    (hgraph : SortedDefinableOver Md Sd.carrier (rvGraph label)) :
    rvGraph (extRVMap Sd e helem hU label hgraph) = extSet Sd e hgraph := by
  letI : Fintype J := Fintype.ofFinite J
  let φU := Classical.choose hU
  let hφU := Classical.choose_spec hU
  let φG := Classical.choose hgraph
  let hφG := Classical.choose_spec hgraph
  have hDom : ∀ w : SortedAssignment Y (RVVariables (I ⊕ J)),
      w ∈ extSet Sd e hgraph → w .rv ∘ Sum.inl ∈ extRVSet Sd e hU := by
    let rL : ∀ s, Sd.carrier s ⊕ RVVariables I s → Sd.carrier s ⊕ RVVariables (I ⊕ J) s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr i => .inr (.inl i)
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := RVVariables (I ⊕ J))
      (φG.imp (φU.relabel rL))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro w hw
      rw [SortedFormula.realize_relabel]
      obtain ⟨x, hx, _⟩ := (hφG w).mpr hw
      have hm : w .rv ∘ Sum.inl ∈ U := hx ▸ x.property
      convert (hφU (mkRVAssign (w .rv ∘ Sum.inl))).mp hm using 1
      funext s u
      cases s with
      | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
      | rv => cases u <;> rfl
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro w hw
    have hm : φG.realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (w s)) := by
      rw [extSet, extSetOfFormula, Set.mem_ofPred_eq, mapFormulaSdToB, SortedFormula.realize_relabel,
        sumElim_comp_baseEquiv Sd e] at hw
      exact hw
    have h := hMc w hm
    rw [SortedFormula.realize_relabel] at h
    change (mapFormulaSdToB Sd e φU).realize Mc (fun s => Sum.elim Subtype.val (mkRVAssign (w .rv ∘ Sum.inl) s))
    rw [mapFormulaSdToB, SortedFormula.realize_relabel]
    convert h using 1
    funext s u
    cases s with
    | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
    | rv => cases u <;> rfl
  have hFun : ∀ (x : I → Y .rv) (z₁ z₂ : J → Y .rv),
      mkRVAssign (Sum.elim x z₁) ∈ extSet Sd e hgraph →
      mkRVAssign (Sum.elim x z₂) ∈ extSet Sd e hgraph → z₁ = z₂ := by
    let T := RVVariables (I ⊕ (J ⊕ J))
    let r1 : ∀ s, Sd.carrier s ⊕ RVVariables (I ⊕ J) s → Sd.carrier s ⊕ T s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl i) => .inr (.inl i)
      | .rv, .inr (.inr j) => .inr (.inr (.inl j))
    let r2 : ∀ s, Sd.carrier s ⊕ RVVariables (I ⊕ J) s → Sd.carrier s ⊕ T s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl i) => .inr (.inl i)
      | .rv, .inr (.inr j) => .inr (.inr (.inr j))
    let eqRV : SortedFormula L E (fun s => Sd.carrier s ⊕ T s) :=
      finsetConj (Finset.univ : Finset J) fun j =>
        .equal (.var (s := .rv) (.inr (.inr (.inl j)))) (.var (s := .rv) (.inr (.inr (.inr j))))
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := T)
      (((φG.relabel r1).conjunction (φG.relabel r2)).imp eqRV)
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro u
      simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
        SortedFormula.realize_relabel, eqRV, realize_finsetConj]
      rintro ⟨h1, h2⟩
      obtain ⟨x₁, hx₁, hl₁⟩ := (hφG (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl) (u .rv ∘ Sum.inr ∘ Sum.inl)))).mpr
        (by convert h1 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (i | j) <;> rfl)
      obtain ⟨x₂, hx₂, hl₂⟩ := (hφG (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl) (u .rv ∘ Sum.inr ∘ Sum.inr)))).mpr
        (by convert h2 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (i | j) <;> rfl)
      have hEq : x₁ = x₂ := Subtype.ext (hx₁.trans hx₂.symm)
      subst hEq
      intro j _
      exact (congrFun hl₁ j).symm.trans (congrFun hl₂ j)
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro x z₁ z₂ hz1 hz2
    have hu := hMc (mkRVAssign (Sum.elim x (Sum.elim z₁ z₂)))
    simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
      SortedFormula.realize_relabel, eqRV, realize_finsetConj] at hu
    have h1 : φG.realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s)
        (mkRVAssign (Sum.elim x z₁) s)) := by
      rw [extSet, extSetOfFormula, Set.mem_ofPred_eq, mapFormulaSdToB, SortedFormula.realize_relabel,
        sumElim_comp_baseEquiv Sd e] at hz1
      exact hz1
    have h2 : φG.realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s)
        (mkRVAssign (Sum.elim x z₂) s)) := by
      rw [extSet, extSetOfFormula, Set.mem_ofPred_eq, mapFormulaSdToB, SortedFormula.realize_relabel,
        sumElim_comp_baseEquiv Sd e] at hz2
      exact hz2
    have hrv := hu ⟨by convert h1 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (i | j) <;> rfl,
      by convert h2 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (i | j) <;> rfl⟩
    funext j; exact hrv j (Finset.mem_univ j)
  ext w
  have hw_eq : mkRVAssign (Sum.elim (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)) = w := by
    funext s u; cases s with | vf => exact u.elim | rv => cases u <;> rfl
  change (∃ y : extRVSet Sd e hU, y.val = w .rv ∘ Sum.inl ∧
      extRVMap Sd e helem hU label hgraph y = w .rv ∘ Sum.inr) ↔ w ∈ extSet Sd e hgraph
  constructor
  · rintro ⟨y, hy, hlab⟩
    have hspec := Classical.choose_spec (extRVMap_exists Sd e helem hU label hgraph y)
    change mkRVAssign (Sum.elim y.val (extRVMap Sd e helem hU label hgraph y)) ∈ extSet Sd e hgraph at hspec
    rw [hy, hlab, hw_eq] at hspec
    exact hspec
  · intro hw
    have hy : w .rv ∘ Sum.inl ∈ extRVSet Sd e hU := hDom w hw
    refine ⟨⟨w .rv ∘ Sum.inl, hy⟩, rfl, ?_⟩
    have hspec := Classical.choose_spec (extRVMap_exists Sd e helem hU label hgraph ⟨w .rv ∘ Sum.inl, hy⟩)
    exact hFun (w .rv ∘ Sum.inl) _ (w .rv ∘ Sum.inr) hspec (hw_eq.symm ▸ hw)

theorem extRVMap_graph_definable {I J : Type} [Finite I] [Finite J] {U : Set (I → X .rv)}
    (hU : isRVSet Md Sd U) (label : U → J → X .rv)
    (hgraph : SortedDefinableOver Md Sd.carrier (rvGraph label)) :
    SortedDefinableOver Mc (imageBase Sd e).carrier (rvGraph (extRVMap Sd e helem hU label hgraph)) := by
  rw [extRVMap_graph_eq Sd e helem hU label hgraph]
  exact extSet_definable Sd e hgraph

theorem extRVMap_apply_map {I J : Type} [Finite I] [Finite J] {U : Set (I → X .rv)}
    (hU : isRVSet Md Sd U) (label : U → J → X .rv)
    (hgraph : SortedDefinableOver Md Sd.carrier (rvGraph label)) (x : U) :
    extRVMap Sd e helem hU label hgraph
        ⟨e.toEmbedding .rv ∘ x.val, show x.val ∈ resRVSet e (extRVSet Sd e hU) from
          (resRVSet_extRVSet Sd e helem hU).symm ▸ x.property⟩ =
      e.toEmbedding .rv ∘ label x := by
  let w : SortedAssignment X (RVVariables (I ⊕ J)) := mkRVAssign (Sum.elim x.val (label x))
  have hw : e.mapAssignment w ∈ rvGraph (extRVMap Sd e helem hU label hgraph) := by
    rw [extRVMap_graph_eq Sd e helem hU label hgraph]
    have hres : w ∈ resSet e (extSet Sd e hgraph) := by
      rw [resSet_extSet Sd e helem hgraph]
      exact ⟨x, rfl, rfl⟩
    exact hres
  obtain ⟨y, hy, hlab⟩ := hw
  have hEq : y = ⟨e.toEmbedding .rv ∘ x.val, show x.val ∈ resRVSet e (extRVSet Sd e hU) from
      (resRVSet_extRVSet Sd e helem hU).symm ▸ x.property⟩ :=
    Subtype.ext hy
  rw [hEq] at hlab
  exact hlab

/-! Restriction and extension of tagged RV families (`RVFamily` and `RVFamilyDefBij`). -/

/-- Restrict a tagged `RVFamily` in `Mc` over `B` to `Md` over `Sd`. -/
def resRVFamily (A : RVFamily Mc (imageBase Sd e)) : RVFamily Md Sd where
  Tag := A.Tag
  finiteTag := A.finiteTag
  Coord := A.Coord
  finiteCoord := A.finiteCoord
  piece i := resRVSet e (A.piece i)
  definable i := resRVSet_definable Sd e helem (A.definable i)

private theorem resRVFamily_exists_fwd {A B : RVFamily Mc (imageBase Sd e)}
    (f : RVFamilyDefBij Mc (imageBase Sd e) A B)
    (p : (resRVFamily Sd e helem A).Points) :
    ∃ q : (resRVFamily Sd e helem B).Points,
      (⟨q.1, ⟨e.toEmbedding .rv ∘ q.2.val, q.2.property⟩⟩ : B.Points) =
        f.equiv ⟨p.1, ⟨e.toEmbedding .rv ∘ p.2.val, p.2.property⟩⟩ := by
  haveI := A.finiteCoord; haveI := B.finiteCoord
  let eAp : A.Points := ⟨p.1, ⟨e.toEmbedding .rv ∘ p.2.val, p.2.property⟩⟩
  let j := (f.equiv eAp).1
  let r : ∀ s, RVVariables (A.Coord p.1 ⊕ B.Coord j) s →
      SumVariables (RVVariables (A.Coord p.1)) (RVVariables (B.Coord j)) s
    | .vf => PEmpty.elim
    | .rv => id
  have hRel := (f.graph p.1 j).pullback_relabel r
  have hmem : mkPairAssign (e.mapAssignment (mkRVAssign p.2.val)) (mkRVAssign (f.equiv eAp).2.val) ∈
      {x : SortedAssignment Y (SumVariables (RVVariables (A.Coord p.1)) (RVVariables (B.Coord j))) |
        (fun s => x s ∘ r s) ∈ {a | a .rv ∈ RVFamily.graphPiece A B f.equiv p.1 j}} := by
    refine ⟨eAp.2, (f.equiv eAp).2, rfl, rfl, ?_⟩
    exact (Sigma.eta (f.equiv eAp)).symm
  obtain ⟨b, hb⟩ := exists_unique_of_res_rel Sd e helem hRel ⟨mkRVAssign (f.equiv eAp).2.val, hmem⟩
  obtain ⟨x', y', hx', hy', hfeq⟩ := hb
  have hxEq : x' = eAp.2 := Subtype.ext hx'
  subst hxEq
  have hfeq' : f.equiv eAp = ⟨j, y'⟩ := hfeq
  have hy'' : y'.val = e.toEmbedding .rv ∘ b .rv := hy'
  have hbmem : b .rv ∈ resRVSet e (B.piece j) := by
    change e.toEmbedding .rv ∘ b .rv ∈ B.piece j
    rw [← hy'']; exact y'.property
  refine ⟨⟨j, ⟨b .rv, hbmem⟩⟩, ?_⟩
  rw [hfeq']
  congr 1; exact Subtype.ext hy''.symm

private theorem resRVFamily_exists_bwd {A B : RVFamily Mc (imageBase Sd e)}
    (f : RVFamilyDefBij Mc (imageBase Sd e) A B)
    (q : (resRVFamily Sd e helem B).Points) :
    ∃ p : (resRVFamily Sd e helem A).Points,
      (⟨p.1, ⟨e.toEmbedding .rv ∘ p.2.val, p.2.property⟩⟩ : A.Points) =
        f.equiv.symm ⟨q.1, ⟨e.toEmbedding .rv ∘ q.2.val, q.2.property⟩⟩ :=
  resRVFamily_exists_fwd Sd e helem (f.symm Mc (imageBase Sd e)) q

/-- Restrict a `B`-definable `RVFamilyDefBij` to an `Sd`-definable `RVFamilyDefBij`. -/
def resRVFamilyDefBij {A B : RVFamily Mc (imageBase Sd e)}
    (f : RVFamilyDefBij Mc (imageBase Sd e) A B) :
    RVFamilyDefBij Md Sd (resRVFamily Sd e helem A) (resRVFamily Sd e helem B) := by
  haveI := A.finiteTag; haveI := B.finiteTag
  haveI := A.finiteCoord; haveI := B.finiteCoord
  let eA (p : (resRVFamily Sd e helem A).Points) : A.Points :=
    ⟨p.1, ⟨e.toEmbedding .rv ∘ p.2.val, p.2.property⟩⟩
  let eB (q : (resRVFamily Sd e helem B).Points) : B.Points :=
    ⟨q.1, ⟨e.toEmbedding .rv ∘ q.2.val, q.2.property⟩⟩
  have heA_inj : Function.Injective eA := by
    rintro ⟨i₁, ⟨v₁, hv₁⟩⟩ ⟨i₂, ⟨v₂, hv₂⟩⟩ h
    have hi : i₁ = i₂ := congrArg Sigma.fst h
    subst hi
    have hval : (⟨e.toEmbedding .rv ∘ v₁, hv₁⟩ : A.piece i₁) = ⟨e.toEmbedding .rv ∘ v₂, hv₂⟩ :=
      eq_of_heq (Sigma.mk.inj h).2
    congr 1; apply Subtype.ext; funext k
    exact (e.toEmbedding .rv).injective (congrFun (congrArg Subtype.val hval) k)
  have heB_inj : Function.Injective eB := by
    rintro ⟨j₁, ⟨w₁, hw₁⟩⟩ ⟨j₂, ⟨w₂, hw₂⟩⟩ h
    have hj : j₁ = j₂ := congrArg Sigma.fst h
    subst hj
    have hval : (⟨e.toEmbedding .rv ∘ w₁, hw₁⟩ : B.piece j₁) = ⟨e.toEmbedding .rv ∘ w₂, hw₂⟩ :=
      eq_of_heq (Sigma.mk.inj h).2
    congr 1; apply Subtype.ext; funext k
    exact (e.toEmbedding .rv).injective (congrFun (congrArg Subtype.val hval) k)
  let toF (p : (resRVFamily Sd e helem A).Points) : (resRVFamily Sd e helem B).Points :=
    Classical.choose (resRVFamily_exists_fwd Sd e helem f p)
  let invF (q : (resRVFamily Sd e helem B).Points) : (resRVFamily Sd e helem A).Points :=
    Classical.choose (resRVFamily_exists_bwd Sd e helem f q)
  let eqv : (resRVFamily Sd e helem A).Points ≃ (resRVFamily Sd e helem B).Points :=
    { toFun := toF
      invFun := invF
      left_inv := fun p => heA_inj (by
        have h1 : eA (invF (toF p)) = f.equiv.symm (eB (toF p)) :=
          Classical.choose_spec (resRVFamily_exists_bwd Sd e helem f (toF p))
        have h2 : eB (toF p) = f.equiv (eA p) :=
          Classical.choose_spec (resRVFamily_exists_fwd Sd e helem f p)
        rw [h1, h2, f.equiv.symm_apply_apply])
      right_inv := fun q => heB_inj (by
        have h1 : eB (toF (invF q)) = f.equiv (eA (invF q)) :=
          Classical.choose_spec (resRVFamily_exists_fwd Sd e helem f (invF q))
        have h2 : eA (invF q) = f.equiv.symm (eB q) :=
          Classical.choose_spec (resRVFamily_exists_bwd Sd e helem f q)
        rw [h1, h2, f.equiv.apply_symm_apply]) }
  refine ⟨eqv, fun i j => ?_⟩
  have hpiece : RVFamily.graphPiece (resRVFamily Sd e helem A) (resRVFamily Sd e helem B) eqv i j =
      resRVSet e (RVFamily.graphPiece A B f.equiv i j) := by
    ext w
    constructor
    · rintro ⟨x, y, hx, hy, hfeq⟩
      refine ⟨⟨e.toEmbedding .rv ∘ x.val, x.property⟩, ⟨e.toEmbedding .rv ∘ y.val, y.property⟩,
        congrArg (e.toEmbedding .rv ∘ ·) hx, congrArg (e.toEmbedding .rv ∘ ·) hy, ?_⟩
      have hspec := Classical.choose_spec (resRVFamily_exists_fwd Sd e helem f ⟨i, x⟩)
      change eB (eqv ⟨i, x⟩) = f.equiv (eA ⟨i, x⟩) at hspec
      rw [← hspec, hfeq]
    · rintro ⟨x, y, hx, hy, hfeq⟩
      have hx' : x.val = e.toEmbedding .rv ∘ (w ∘ Sum.inl) := hx
      have hy' : y.val = e.toEmbedding .rv ∘ (w ∘ Sum.inr) := hy
      have hwx : w ∘ Sum.inl ∈ resRVSet e (A.piece i) := by
        change e.toEmbedding .rv ∘ (w ∘ Sum.inl) ∈ A.piece i
        rw [← hx']; exact x.property
      have hwy : w ∘ Sum.inr ∈ resRVSet e (B.piece j) := by
        change e.toEmbedding .rv ∘ (w ∘ Sum.inr) ∈ B.piece j
        rw [← hy']; exact y.property
      refine ⟨⟨w ∘ Sum.inl, hwx⟩, ⟨w ∘ Sum.inr, hwy⟩, rfl, rfl, ?_⟩
      apply heB_inj
      have hspec := Classical.choose_spec (resRVFamily_exists_fwd Sd e helem f ⟨i, ⟨w ∘ Sum.inl, hwx⟩⟩)
      change eB (eqv ⟨i, ⟨w ∘ Sum.inl, hwx⟩⟩) = f.equiv ⟨i, ⟨e.toEmbedding .rv ∘ (w ∘ Sum.inl), hwx⟩⟩ at hspec
      rw [hspec]
      have hxEq : (⟨e.toEmbedding .rv ∘ (w ∘ Sum.inl), hwx⟩ : A.piece i) = x := Subtype.ext hx'.symm
      have hyEq : (⟨e.toEmbedding .rv ∘ (w ∘ Sum.inr), hwy⟩ : B.piece j) = y := Subtype.ext hy'.symm
      rw [hxEq, hfeq]
      change (⟨j, y⟩ : B.Points) = ⟨j, ⟨e.toEmbedding .rv ∘ (w ∘ Sum.inr), hwy⟩⟩
      rw [hyEq]
  rw [hpiece]
  exact resRVSet_definable Sd e helem (f.graph i j)

theorem resRVFamilyDefBij_apply {A B : RVFamily Mc (imageBase Sd e)}
    (f : RVFamilyDefBij Mc (imageBase Sd e) A B)
    (p : (resRVFamily Sd e helem A).Points) :
    (⟨((resRVFamilyDefBij Sd e helem f).equiv p).1,
      ⟨e.toEmbedding .rv ∘ ((resRVFamilyDefBij Sd e helem f).equiv p).2.val,
        ((resRVFamilyDefBij Sd e helem f).equiv p).2.property⟩⟩ : B.Points) =
      f.equiv ⟨p.1, ⟨e.toEmbedding .rv ∘ p.2.val, p.2.property⟩⟩ :=
  Classical.choose_spec (resRVFamily_exists_fwd Sd e helem f p)

private theorem extRVFamily_bijection_props {A B : RVFamily Md Sd}
    (f : RVFamilyDefBij Md Sd A B) :
    let G (i : A.Tag) (j : B.Tag) := extRVSet Sd e (f.graph i j)
    (∀ i j x y, Sum.elim x y ∈ G i j →
      x ∈ (extRVFamily Sd e A).piece i ∧ y ∈ (extRVFamily Sd e B).piece j) ∧
    (∀ p : (extRVFamily Sd e A).Points, ∃ q : (extRVFamily Sd e B).Points,
      Sum.elim p.2.val q.2.val ∈ G p.1 q.1) ∧
    (∀ (p : (extRVFamily Sd e A).Points) (q₁ q₂ : (extRVFamily Sd e B).Points),
      Sum.elim p.2.val q₁.2.val ∈ G p.1 q₁.1 → Sum.elim p.2.val q₂.2.val ∈ G p.1 q₂.1 → q₁ = q₂) ∧
    (∀ q : (extRVFamily Sd e B).Points, ∃ p : (extRVFamily Sd e A).Points,
      Sum.elim p.2.val q.2.val ∈ G p.1 q.1) ∧
    (∀ (p₁ p₂ : (extRVFamily Sd e A).Points) (q : (extRVFamily Sd e B).Points),
      Sum.elim p₁.2.val q.2.val ∈ G p₁.1 q.1 → Sum.elim p₂.2.val q.2.val ∈ G p₂.1 q.1 → p₁ = p₂) := by
  haveI := A.finiteTag; haveI := B.finiteTag
  haveI := A.finiteCoord; haveI := B.finiteCoord
  letI : Fintype A.Tag := Fintype.ofFinite A.Tag
  letI : Fintype B.Tag := Fintype.ofFinite B.Tag
  let G (i : A.Tag) (j : B.Tag) := extRVSet Sd e (f.graph i j)
  let φA (i : A.Tag) := Classical.choose (A.definable i)
  let hφA (i : A.Tag) := Classical.choose_spec (A.definable i)
  let φB (j : B.Tag) := Classical.choose (B.definable j)
  let hφB (j : B.Tag) := Classical.choose_spec (B.definable j)
  let φG (i : A.Tag) (j : B.Tag) := Classical.choose (f.graph i j)
  let hφG (i : A.Tag) (j : B.Tag) := Classical.choose_spec (f.graph i j)
  have hmemA (i : A.Tag) (x : A.Coord i → Y .rv) :
      x ∈ (extRVFamily Sd e A).piece i ↔
        (φA i).realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (mkRVAssign x s)) := by
    change (mapFormulaSdToB Sd e (φA i)).realize Mc (fun s => Sum.elim Subtype.val (mkRVAssign x s)) ↔ _
    rw [mapFormulaSdToB, SortedFormula.realize_relabel, sumElim_comp_baseEquiv Sd e]
  have hmemB (j : B.Tag) (y : B.Coord j → Y .rv) :
      y ∈ (extRVFamily Sd e B).piece j ↔
        (φB j).realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (mkRVAssign y s)) := by
    change (mapFormulaSdToB Sd e (φB j)).realize Mc (fun s => Sum.elim Subtype.val (mkRVAssign y s)) ↔ _
    rw [mapFormulaSdToB, SortedFormula.realize_relabel, sumElim_comp_baseEquiv Sd e]
  have hmemG (i : A.Tag) (j : B.Tag) (x : A.Coord i → Y .rv) (y : B.Coord j → Y .rv) :
      Sum.elim x y ∈ G i j ↔
        (φG i j).realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s)
          (mkRVAssign (Sum.elim x y) s)) := by
    change (mapFormulaSdToB Sd e (φG i j)).realize Mc
      (fun s => Sum.elim Subtype.val (mkRVAssign (Sum.elim x y) s)) ↔ _
    rw [mapFormulaSdToB, SortedFormula.realize_relabel, sumElim_comp_baseEquiv Sd e]
  -- 1. Domain/codomain inclusion
  have hcDom (i : A.Tag) (j : B.Tag) (x : A.Coord i → Y .rv) (y : B.Coord j → Y .rv)
      (h : Sum.elim x y ∈ G i j) :
      x ∈ (extRVFamily Sd e A).piece i ∧ y ∈ (extRVFamily Sd e B).piece j := by
    let rL : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i) s → Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j) s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr a => .inr (.inl a)
    let rR : ∀ s, Sd.carrier s ⊕ RVVariables (B.Coord j) s → Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j) s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr b => .inr (.inr b)
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := RVVariables (A.Coord i ⊕ B.Coord j))
      ((φG i j).imp (((φA i).relabel rL).conjunction ((φB j).relabel rR)))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro w hw
      simp only [SortedFormula.realize_conjunction, SortedFormula.realize_relabel]
      obtain ⟨ax, by_, hax, hby, _⟩ := (hφG i j w).mpr hw
      have ha : w .rv ∘ Sum.inl ∈ A.piece i := hax ▸ ax.property
      have hb : w .rv ∘ Sum.inr ∈ B.piece j := hby ▸ by_.property
      refine ⟨?_, ?_⟩
      · convert (hφA i (mkRVAssign (w .rv ∘ Sum.inl))).mp ha using 1
        funext s u; cases s with
        | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
        | rv => cases u <;> rfl
      · convert (hφB j (mkRVAssign (w .rv ∘ Sum.inr))).mp hb using 1
        funext s u; cases s with
        | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
        | rv => cases u <;> rfl
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    have h12 := hMc (mkRVAssign (Sum.elim x y)) ((hmemG i j x y).mp h)
    simp only [SortedFormula.realize_conjunction, SortedFormula.realize_relabel] at h12
    refine ⟨(hmemA i x).mpr ?_, (hmemB j y).mpr ?_⟩
    · convert h12.1 using 1
      funext s u; cases s with
      | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
      | rv => cases u <;> rfl
    · convert h12.2 using 1
      funext s u; cases s with
      | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
      | rv => cases u <;> rfl
  -- 2. Totality
  have hcTot (i : A.Tag) (x : A.Coord i → Y .rv) (hx : x ∈ (extRVFamily Sd e A).piece i) :
      ∃ (j : B.Tag) (y : B.Coord j → Y .rv), Sum.elim x y ∈ G i j := by
    let re (j : B.Tag) : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j) s →
        (Sd.carrier s ⊕ RVVariables (A.Coord i) s) ⊕ RVVariables (B.Coord j) s
      | .vf, .inl p => .inl (.inl p)
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl (.inl p)
      | .rv, .inr (.inl v) => .inl (.inr v)
      | .rv, .inr (.inr w) => .inr w
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := RVVariables (A.Coord i))
      ((φA i).imp (finsetDisj Finset.univ fun j : B.Tag => exOverVar ((φG i j).relabel (re j))))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro a ha
      rw [realize_finsetDisj]
      have hxa : a .rv ∈ A.piece i := (hφA i a).mpr ha
      let q := f.equiv ⟨i, ⟨a .rv, hxa⟩⟩
      refine ⟨q.1, Finset.mem_univ _, ?_⟩
      rw [realize_exOverVar]
      refine ⟨mkRVAssign q.2.val, ?_⟩
      rw [SortedFormula.realize_relabel]
      have hmem : Sum.elim (a .rv) q.2.val ∈ RVFamily.graphPiece A B f.equiv i q.1 :=
        ⟨⟨a .rv, hxa⟩, q.2, rfl, rfl, (Sigma.eta q).symm⟩
      convert (hφG i q.1 (mkRVAssign (Sum.elim (a .rv) q.2.val))).mp hmem using 1
      funext s u; cases s with
      | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
      | rv => rcases u with p | (v | w) <;> rfl
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    have h := hMc (mkRVAssign x) ((hmemA i x).mp hx)
    rw [realize_finsetDisj] at h
    obtain ⟨j, _, hj⟩ := h
    rw [realize_exOverVar] at hj
    obtain ⟨b, hb⟩ := hj
    rw [SortedFormula.realize_relabel] at hb
    refine ⟨j, b .rv, (hmemG i j x (b .rv)).mpr ?_⟩
    convert hb using 1
    funext s u; cases s with
    | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
    | rv => rcases u with p | (v | w) <;> rfl
  -- 3. Disjointness across distinct target tags j₁ ≠ j₂
  have hcFunTag (i : A.Tag) (j₁ j₂ : B.Tag) (hne : j₁ ≠ j₂)
      (x : A.Coord i → Y .rv) (y₁ : B.Coord j₁ → Y .rv) (y₂ : B.Coord j₂ → Y .rv) :
      Sum.elim x y₁ ∈ G i j₁ → Sum.elim x y₂ ∈ G i j₂ → False := by
    let U : TCsort → Type 0 := RVVariables (A.Coord i ⊕ (B.Coord j₁ ⊕ B.Coord j₂))
    let r1 : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j₁) s → Sd.carrier s ⊕ U s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl v) => .inr (.inl v)
      | .rv, .inr (.inr w) => .inr (.inr (.inl w))
    let r2 : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j₂) s → Sd.carrier s ⊕ U s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl v) => .inr (.inl v)
      | .rv, .inr (.inr w) => .inr (.inr (.inr w))
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := U)
      ((((φG i j₁).relabel r1).conjunction ((φG i j₂).relabel r2)).neg)
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro u
      simp only [SortedFormula.realize_neg, SortedFormula.realize_conjunction, SortedFormula.realize_relabel]
      rintro ⟨h1, h2⟩
      obtain ⟨x₁, y₁', hx₁, _, hf1⟩ := (hφG i j₁ (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl) (u .rv ∘ Sum.inr ∘ Sum.inl)))).mpr
        (by convert h1 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (v | w) <;> rfl)
      obtain ⟨x₂, y₂', hx₂, _, hf2⟩ := (hφG i j₂ (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl) (u .rv ∘ Sum.inr ∘ Sum.inr)))).mpr
        (by convert h2 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (v | w) <;> rfl)
      have hxEq : x₁ = x₂ := Subtype.ext (hx₁.trans hx₂.symm)
      subst hxEq
      exact hne (congrArg Sigma.fst (hf1.symm.trans hf2))
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro h1 h2
    have hu := hMc (mkRVAssign (Sum.elim x (Sum.elim y₁ y₂)))
    simp only [SortedFormula.realize_neg, SortedFormula.realize_conjunction, SortedFormula.realize_relabel] at hu
    exact hu ⟨by convert (hmemG i j₁ x y₁).mp h1 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (v | w) <;> rfl,
      by convert (hmemG i j₂ x y₂).mp h2 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (v | w) <;> rfl⟩
  -- 4. Single-valuedness within the same (i, j)
  have hcFunSame (i : A.Tag) (j : B.Tag) (x : A.Coord i → Y .rv) (y₁ y₂ : B.Coord j → Y .rv) :
      Sum.elim x y₁ ∈ G i j → Sum.elim x y₂ ∈ G i j → y₁ = y₂ := by
    let U : TCsort → Type 0 := RVVariables (A.Coord i ⊕ (B.Coord j ⊕ B.Coord j))
    let r1 : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j) s → Sd.carrier s ⊕ U s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl v) => .inr (.inl v)
      | .rv, .inr (.inr w) => .inr (.inr (.inl w))
    let r2 : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j) s → Sd.carrier s ⊕ U s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl v) => .inr (.inl v)
      | .rv, .inr (.inr w) => .inr (.inr (.inr w))
    letI : Fintype (B.Coord j) := Fintype.ofFinite (B.Coord j)
    let eqRV : SortedFormula L E (fun s => Sd.carrier s ⊕ U s) :=
      finsetConj Finset.univ fun k : B.Coord j =>
        .equal (.var (s := .rv) (.inr (.inr (.inl k)))) (.var (s := .rv) (.inr (.inr (.inr k))))
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := U)
      ((((φG i j).relabel r1).conjunction ((φG i j).relabel r2)).imp eqRV)
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro u
      simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
        SortedFormula.realize_relabel, eqRV, realize_finsetConj]
      rintro ⟨h1, h2⟩
      obtain ⟨x₁, y₁', hx₁, hy₁, hf1⟩ := (hφG i j (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl) (u .rv ∘ Sum.inr ∘ Sum.inl)))).mpr
        (by convert h1 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (v | w) <;> rfl)
      obtain ⟨x₂, y₂', hx₂, hy₂, hf2⟩ := (hφG i j (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl) (u .rv ∘ Sum.inr ∘ Sum.inr)))).mpr
        (by convert h2 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (v | w) <;> rfl)
      have hxEq : x₁ = x₂ := Subtype.ext (hx₁.trans hx₂.symm)
      subst hxEq
      have hyEq : y₁' = y₂' := eq_of_heq (Sigma.mk.inj (hf1.symm.trans hf2)).2
      intro k _
      exact (congrFun hy₁ k).symm.trans ((congrFun (congrArg Subtype.val hyEq) k).trans (congrFun hy₂ k))
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro h1 h2
    have hu := hMc (mkRVAssign (Sum.elim x (Sum.elim y₁ y₂)))
    simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
      SortedFormula.realize_relabel, eqRV, realize_finsetConj] at hu
    have hrv := hu ⟨by convert (hmemG i j x y₁).mp h1 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (v | w) <;> rfl,
      by convert (hmemG i j x y₂).mp h2 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (v | w) <;> rfl⟩
    funext k; exact hrv k (Finset.mem_univ k)
  -- 5. Surjectivity
  have hcSur (j : B.Tag) (y : B.Coord j → Y .rv) (hy : y ∈ (extRVFamily Sd e B).piece j) :
      ∃ (i : A.Tag) (x : A.Coord i → Y .rv), Sum.elim x y ∈ G i j := by
    let re (i : A.Tag) : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j) s →
        (Sd.carrier s ⊕ RVVariables (B.Coord j) s) ⊕ RVVariables (A.Coord i) s
      | .vf, .inl p => .inl (.inl p)
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl (.inl p)
      | .rv, .inr (.inl v) => .inr v
      | .rv, .inr (.inr w) => .inl (.inr w)
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := RVVariables (B.Coord j))
      ((φB j).imp (finsetDisj Finset.univ fun i : A.Tag => exOverVar ((φG i j).relabel (re i))))
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro b hb
      rw [realize_finsetDisj]
      have hyb : b .rv ∈ B.piece j := (hφB j b).mpr hb
      let p := f.equiv.symm ⟨j, ⟨b .rv, hyb⟩⟩
      refine ⟨p.1, Finset.mem_univ _, ?_⟩
      rw [realize_exOverVar]
      refine ⟨mkRVAssign p.2.val, ?_⟩
      rw [SortedFormula.realize_relabel]
      have hmem : Sum.elim p.2.val (b .rv) ∈ RVFamily.graphPiece A B f.equiv p.1 j :=
        ⟨p.2, ⟨b .rv, hyb⟩, rfl, rfl, by
          have : (⟨p.1, p.2⟩ : A.Points) = p := Sigma.eta p
          rw [this]; exact f.equiv.apply_symm_apply ⟨j, ⟨b .rv, hyb⟩⟩⟩
      convert (hφG p.1 j (mkRVAssign (Sum.elim p.2.val (b .rv)))).mp hmem using 1
      funext s u; cases s with
      | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
      | rv => rcases u with p | (v | w) <;> rfl
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    have h := hMc (mkRVAssign y) ((hmemB j y).mp hy)
    rw [realize_finsetDisj] at h
    obtain ⟨i, _, hi⟩ := h
    rw [realize_exOverVar] at hi
    obtain ⟨a, ha⟩ := hi
    rw [SortedFormula.realize_relabel] at ha
    refine ⟨i, a .rv, (hmemG i j (a .rv) y).mpr ?_⟩
    convert ha using 1
    funext s u; cases s with
    | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
    | rv => rcases u with p | (v | w) <;> rfl
  -- 6. Injectivity across distinct source tags i₁ ≠ i₂
  have hcInjTag (i₁ i₂ : A.Tag) (j : B.Tag) (hne : i₁ ≠ i₂)
      (x₁ : A.Coord i₁ → Y .rv) (x₂ : A.Coord i₂ → Y .rv) (y : B.Coord j → Y .rv) :
      Sum.elim x₁ y ∈ G i₁ j → Sum.elim x₂ y ∈ G i₂ j → False := by
    let U : TCsort → Type 0 := RVVariables ((A.Coord i₁ ⊕ A.Coord i₂) ⊕ B.Coord j)
    let r1 : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i₁ ⊕ B.Coord j) s → Sd.carrier s ⊕ U s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl v) => .inr (.inl (.inl v))
      | .rv, .inr (.inr w) => .inr (.inr w)
    let r2 : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i₂ ⊕ B.Coord j) s → Sd.carrier s ⊕ U s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl v) => .inr (.inl (.inr v))
      | .rv, .inr (.inr w) => .inr (.inr w)
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := U)
      ((((φG i₁ j).relabel r1).conjunction ((φG i₂ j).relabel r2)).neg)
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro u
      simp only [SortedFormula.realize_neg, SortedFormula.realize_conjunction, SortedFormula.realize_relabel]
      rintro ⟨h1, h2⟩
      obtain ⟨x₁', y₁', _, hy₁, hf1⟩ := (hφG i₁ j (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl ∘ Sum.inl) (u .rv ∘ Sum.inr)))).mpr
        (by convert h1 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (v | w) <;> rfl)
      obtain ⟨x₂', y₂', _, hy₂, hf2⟩ := (hφG i₂ j (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl ∘ Sum.inr) (u .rv ∘ Sum.inr)))).mpr
        (by convert h2 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (v | w) <;> rfl)
      have hyEq : y₁' = y₂' := Subtype.ext (hy₁.trans hy₂.symm)
      subst hyEq
      exact hne (congrArg Sigma.fst (f.equiv.injective (hf1.trans hf2.symm)))
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro h1 h2
    have hu := hMc (mkRVAssign (Sum.elim (Sum.elim x₁ x₂) y))
    simp only [SortedFormula.realize_neg, SortedFormula.realize_conjunction, SortedFormula.realize_relabel] at hu
    exact hu ⟨by convert (hmemG i₁ j x₁ y).mp h1 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (v | w) <;> rfl,
      by convert (hmemG i₂ j x₂ y).mp h2 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (v | w) <;> rfl⟩
  -- 7. Injectivity within the same (i, j)
  have hcInjSame (i : A.Tag) (j : B.Tag) (x₁ x₂ : A.Coord i → Y .rv) (y : B.Coord j → Y .rv) :
      Sum.elim x₁ y ∈ G i j → Sum.elim x₂ y ∈ G i j → x₁ = x₂ := by
    let U : TCsort → Type 0 := RVVariables ((A.Coord i ⊕ A.Coord i) ⊕ B.Coord j)
    let r1 : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j) s → Sd.carrier s ⊕ U s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl v) => .inr (.inl (.inl v))
      | .rv, .inr (.inr w) => .inr (.inr w)
    let r2 : ∀ s, Sd.carrier s ⊕ RVVariables (A.Coord i ⊕ B.Coord j) s → Sd.carrier s ⊕ U s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl p
      | .rv, .inr (.inl v) => .inr (.inl (.inr v))
      | .rv, .inr (.inr w) => .inr (.inr w)
    letI : Fintype (A.Coord i) := Fintype.ofFinite (A.Coord i)
    let eqRV : SortedFormula L E (fun s => Sd.carrier s ⊕ U s) :=
      finsetConj Finset.univ fun k : A.Coord i =>
        .equal (.var (s := .rv) (.inr (.inl (.inl k)))) (.var (s := .rv) (.inr (.inl (.inr k))))
    let ψ := allOverVar (P := fun s => Sd.carrier s) (Var := U)
      ((((φG i j).relabel r1).conjunction ((φG i j).relabel r2)).imp eqRV)
    have hMd : ψ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro u
      simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
        SortedFormula.realize_relabel, eqRV, realize_finsetConj]
      rintro ⟨h1, h2⟩
      obtain ⟨x₁', y₁', hx₁, hy₁, hf1⟩ := (hφG i j (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl ∘ Sum.inl) (u .rv ∘ Sum.inr)))).mpr
        (by convert h1 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (v | w) <;> rfl)
      obtain ⟨x₂', y₂', hx₂, hy₂, hf2⟩ := (hφG i j (mkRVAssign (Sum.elim (u .rv ∘ Sum.inl ∘ Sum.inr) (u .rv ∘ Sum.inr)))).mpr
        (by convert h2 using 1; funext s a; cases s with
          | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
          | rv => rcases a with p | (v | w) <;> rfl)
      have hyEq : y₁' = y₂' := Subtype.ext (hy₁.trans hy₂.symm)
      subst hyEq
      have hxEq : x₁' = x₂' := eq_of_heq (Sigma.mk.inj (f.equiv.injective (hf1.trans hf2.symm))).2
      intro k _
      exact (congrFun hx₁ k).symm.trans ((congrFun (congrArg Subtype.val hxEq) k).trans (congrFun hx₂ k))
    have hMc := (helem ψ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro h1 h2
    have hu := hMc (mkRVAssign (Sum.elim (Sum.elim x₁ x₂) y))
    simp only [SortedFormula.realize, SortedFormula.realize_conjunction,
      SortedFormula.realize_relabel, eqRV, realize_finsetConj] at hu
    have hrv := hu ⟨by convert (hmemG i j x₁ y).mp h1 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (v | w) <;> rfl,
      by convert (hmemG i j x₂ y).mp h2 using 1; funext s a; cases s with
        | vf => rcases a with p | v <;> (first | rfl | exact v.elim)
        | rv => rcases a with p | (v | w) <;> rfl⟩
    funext k; exact hrv k (Finset.mem_univ k)
  refine ⟨hcDom, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨j, y, hy⟩ := hcTot p.1 p.2.val p.2.property
    exact ⟨⟨j, ⟨y, (hcDom p.1 j p.2.val y hy).2⟩⟩, hy⟩
  · intro p q₁ q₂ h1 h2
    rcases q₁ with ⟨j₁, ⟨y₁, hy₁⟩⟩; rcases q₂ with ⟨j₂, ⟨y₂, hy₂⟩⟩
    by_cases hjj : j₁ = j₂
    · subst hjj; congr 1; exact Subtype.ext (hcFunSame p.1 j₁ p.2.val y₁ y₂ h1 h2)
    · exact (hcFunTag p.1 j₁ j₂ hjj p.2.val y₁ y₂ h1 h2).elim
  · intro q
    obtain ⟨i, x, hx⟩ := hcSur q.1 q.2.val q.2.property
    exact ⟨⟨i, ⟨x, (hcDom i q.1 x q.2.val hx).1⟩⟩, hx⟩
  · intro p₁ p₂ q h1 h2
    rcases p₁ with ⟨i₁, ⟨x₁, hx₁⟩⟩; rcases p₂ with ⟨i₂, ⟨x₂, hx₂⟩⟩
    by_cases hii : i₁ = i₂
    · subst hii; congr 1; exact Subtype.ext (hcInjSame i₁ q.1 x₁ x₂ q.2.val h1 h2)
    · exact (hcInjTag i₁ i₂ q.1 hii x₁ x₂ q.2.val h1 h2).elim

/-- Extend an `Sd`-definable `RVFamilyDefBij` in `Md` to a `B`-definable `RVFamilyDefBij` in `Mc`. -/
def extRVFamilyDefBij {A B : RVFamily Md Sd}
    (f : RVFamilyDefBij Md Sd A B) :
    RVFamilyDefBij Mc (imageBase Sd e) (extRVFamily Sd e A) (extRVFamily Sd e B) := by
  have hbij := extRVFamily_bijection_props Sd e helem f
  let eqv : (extRVFamily Sd e A).Points ≃ (extRVFamily Sd e B).Points :=
    { toFun := fun p => Classical.choose (hbij.2.1 p)
      invFun := fun q => Classical.choose (hbij.2.2.2.1 q)
      left_inv := fun p => hbij.2.2.2.2 _ p (Classical.choose (hbij.2.1 p))
        (Classical.choose_spec (hbij.2.2.2.1 _)) (Classical.choose_spec (hbij.2.1 p))
      right_inv := fun q => hbij.2.2.1 (Classical.choose (hbij.2.2.2.1 q)) _ q
        (Classical.choose_spec (hbij.2.1 _)) (Classical.choose_spec (hbij.2.2.2.1 q)) }
  refine ⟨eqv, fun i j => ?_⟩
  have hpiece : RVFamily.graphPiece (extRVFamily Sd e A) (extRVFamily Sd e B) eqv i j =
      extRVSet Sd e (f.graph i j) := by
    ext w
    have hsplit : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by funext x; cases x <;> rfl
    constructor
    · rintro ⟨x, y, hx, hy, hfeq⟩
      have hspec := Classical.choose_spec (hbij.2.1 ⟨i, x⟩)
      change Sum.elim x.val (eqv ⟨i, x⟩).2.val ∈ extRVSet Sd e (f.graph i (eqv ⟨i, x⟩).1) at hspec
      rw [hfeq] at hspec
      rw [hsplit, ← hx, ← hy]
      exact hspec
    · intro hw
      rw [hsplit] at hw
      obtain ⟨hx, hy⟩ := hbij.1 i j (w ∘ Sum.inl) (w ∘ Sum.inr) hw
      let p : (extRVFamily Sd e A).Points := ⟨i, ⟨w ∘ Sum.inl, hx⟩⟩
      let q : (extRVFamily Sd e B).Points := ⟨j, ⟨w ∘ Sum.inr, hy⟩⟩
      have hEq : eqv p = q := hbij.2.2.1 p (eqv p) q (Classical.choose_spec (hbij.2.1 p)) hw
      exact ⟨⟨w ∘ Sum.inl, hx⟩, ⟨w ∘ Sum.inr, hy⟩, rfl, rfl, hEq⟩
  rw [hpiece]
  exact extRVSet_definable Sd e (f.graph i j)

theorem extRVFamilyDefBij_graphPiece {A B : RVFamily Md Sd}
    (f : RVFamilyDefBij Md Sd A B) (i : A.Tag) (j : B.Tag) :
    RVFamily.graphPiece (extRVFamily Sd e A) (extRVFamily Sd e B)
      (extRVFamilyDefBij Sd e helem f).equiv i j = extRVSet Sd e (f.graph i j) := by
  have hbij := extRVFamily_bijection_props Sd e helem f
  ext w
  have hsplit : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by funext x; cases x <;> rfl
  constructor
  · rintro ⟨x, y, hx, hy, hfeq⟩
    have hspec := Classical.choose_spec (hbij.2.1 ⟨i, x⟩)
    change Sum.elim x.val ((extRVFamilyDefBij Sd e helem f).equiv ⟨i, x⟩).2.val ∈
      extRVSet Sd e (f.graph i ((extRVFamilyDefBij Sd e helem f).equiv ⟨i, x⟩).1) at hspec
    rw [hfeq] at hspec
    rw [hsplit, ← hx, ← hy]
    exact hspec
  · intro hw
    rw [hsplit] at hw
    obtain ⟨hx, hy⟩ := hbij.1 i j (w ∘ Sum.inl) (w ∘ Sum.inr) hw
    let p : (extRVFamily Sd e A).Points := ⟨i, ⟨w ∘ Sum.inl, hx⟩⟩
    let q : (extRVFamily Sd e B).Points := ⟨j, ⟨w ∘ Sum.inr, hy⟩⟩
    have hEq : (extRVFamilyDefBij Sd e helem f).equiv p = q :=
      hbij.2.2.1 p ((extRVFamilyDefBij Sd e helem f).equiv p) q
        (Classical.choose_spec (hbij.2.1 p)) hw
    exact ⟨⟨w ∘ Sum.inl, hx⟩, ⟨w ∘ Sum.inr, hy⟩, rfl, rfl, hEq⟩

theorem extRVFamilyDefBij_apply_map {A B : RVFamily Md Sd}
    (f : RVFamilyDefBij Md Sd A B) (x : A.Points) :
    (extRVFamilyDefBij Sd e helem f).equiv
        ⟨x.1, ⟨e.toEmbedding .rv ∘ x.2.val, show x.2.val ∈ resRVSet e (extRVSet Sd e (A.definable x.1)) from
          (resRVSet_extRVSet Sd e helem (A.definable x.1)).symm ▸ x.2.property⟩⟩ =
      ⟨(f.equiv x).1, ⟨e.toEmbedding .rv ∘ (f.equiv x).2.val,
        show (f.equiv x).2.val ∈ resRVSet e (extRVSet Sd e (B.definable (f.equiv x).1)) from
          (resRVSet_extRVSet Sd e helem (B.definable (f.equiv x).1)).symm ▸ (f.equiv x).2.property⟩⟩ := by
  have hg := extRVFamilyDefBij_graphPiece Sd e helem f x.1 (f.equiv x).1
  have hmem : Sum.elim (e.toEmbedding .rv ∘ x.2.val) (e.toEmbedding .rv ∘ (f.equiv x).2.val) ∈
      RVFamily.graphPiece (extRVFamily Sd e A) (extRVFamily Sd e B)
        (extRVFamilyDefBij Sd e helem f).equiv x.1 (f.equiv x).1 := by
    rw [hg]
    have hsplit : Sum.elim (e.toEmbedding .rv ∘ x.2.val) (e.toEmbedding .rv ∘ (f.equiv x).2.val) =
        e.toEmbedding .rv ∘ Sum.elim x.2.val (f.equiv x).2.val := by funext t; cases t <;> rfl
    rw [hsplit]
    have hr : Sum.elim x.2.val (f.equiv x).2.val ∈ resRVSet e (extRVSet Sd e (f.graph x.1 (f.equiv x).1)) := by
      rw [resRVSet_extRVSet Sd e helem (f.graph x.1 (f.equiv x).1)]
      exact ⟨x.2, (f.equiv x).2, rfl, rfl, (Sigma.eta (f.equiv x)).symm⟩
    exact hr
  obtain ⟨ax, by_, hax, hby, hfeq⟩ := hmem
  have haxEq : ax = ⟨e.toEmbedding .rv ∘ x.2.val, show x.2.val ∈ resRVSet e (extRVSet Sd e (A.definable x.1)) from
      (resRVSet_extRVSet Sd e helem (A.definable x.1)).symm ▸ x.2.property⟩ := Subtype.ext hax
  have hbyEq : by_ = ⟨e.toEmbedding .rv ∘ (f.equiv x).2.val,
      show (f.equiv x).2.val ∈ resRVSet e (extRVSet Sd e (B.definable (f.equiv x).1)) from
        (resRVSet_extRVSet Sd e helem (B.definable (f.equiv x).1)).symm ▸ (f.equiv x).2.property⟩ := Subtype.ext hby
  rw [← haxEq, ← hbyEq]
  exact hfeq

end WithElem

end DefSetTransfer

/-! #### Part 4D: Transfer of object conditions (`vfDimension`, finite RV fibers, nonzero,
`IsResidue`/`HasFiniteValues`, `residuePointObject`, `multiplierObject`, `ObjectLift`) -/

section ObjectConditionHelpers

private def unaryArgs {Z : TCsort → Type*} {s : TCsort} (x : Z s) : SortedArgs Z [s]
  | ⟨0, _⟩ => x

private def pairRVArgs {Z : TCsort → Type*} (x y : Z .rv) : SortedArgs Z [.rv, .rv]
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

private def mkMixedAssign {n m : ℕ} {Z : TCsort → Type 0}
    (x : Fin n → Z .vf) (y : Fin m → Z .rv) :
    SortedAssignment Z (MixedVariables n (Fin m))
  | .vf => x
  | .rv => y

private theorem mem_mixedTuple_iff {n m : ℕ} {Z : TCsort → Type 0}
    {D : Set (SortedAssignment Z (MixedVariables n (Fin m)))}
    {x : Fin n → Z .vf} {y : Fin m → Z .rv} :
    (x, y) ∈ mixedTuple '' D ↔ mkMixedAssign x y ∈ D := by
  constructor
  · rintro ⟨a, ha, h⟩
    have ha' : mkMixedAssign x y = a := by
      funext s i; cases s with
      | vf => exact (congrFun (congrArg Prod.fst h) i).symm
      | rv => exact (congrFun (congrArg Prod.snd h) i).symm
    exact ha' ▸ ha
  · intro h; exact ⟨mkMixedAssign x y, h, rfl⟩

/-- The full substructure containing all elements of both sorts. -/
def topSubstructure {L : FirstOrder.Language.{0, 0}} {E : Type 0} {Z : TCsort → Type 0}
    (M : SortedStructure L E Z) : SortedSubstructure M where
  carrier _ := Set.univ
  closed _ _ _ := trivial

/-- In a densely ordered linear order, every nonempty open interval is infinite. -/
private theorem infinite_Ioo_of_denselyOrdered {α : Type*} [LinearOrder α] [DenselyOrdered α]
    {u v : α} (huv : u < v) : (Set.Ioo u v).Infinite := by
  intro hfin
  let s : Finset α := hfin.toFinset
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm : m ∈ Set.Ioo u v := hfin.mem_toFinset.mp (Finset.min'_mem s hs)
    obtain ⟨w, huw, hwm⟩ := exists_between hm.1
    have hw_mem : w ∈ s := hfin.mem_toFinset.mpr ⟨huw, hwm.trans hm.2⟩
    exact (Finset.min'_le s w hw_mem).not_gt hwm
  · obtain ⟨w, huw, hwv⟩ := exists_between huv
    exact hs ⟨w, hfin.mem_toFinset.mpr ⟨huw, hwv⟩⟩

/-- In any ordered field with the order topology, a subset of `F^k` has nonempty interior
if and only if it contains a nonempty open coordinate box. -/
private theorem nonempty_interior_iff_exists_openBox {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]
    {k : ℕ} (S : Set (Fin k → F)) :
    (interior S).Nonempty ↔
      ∃ a b : Fin k → F, (∀ i, a i < b i) ∧
        ∀ z : Fin k → F, (∀ i, a i < z i ∧ z i < b i) → z ∈ S := by
  constructor
  · rintro ⟨x, hx⟩
    have hnhds : S ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, hsub⟩ := hnhds
    have hbox : ∀ i : Fin k, ∃ a b : F, a < x i ∧ x i < b ∧ Set.Ioo a b ⊆ t i := by
      intro i
      obtain ⟨a, b, hab, hti⟩ := (mem_nhds_iff_exists_Ioo_subset'
        (⟨x i - 1, sub_one_lt (x i)⟩) (⟨x i + 1, lt_add_one (x i)⟩)).mp (ht i)
      exact ⟨a, b, hab.1, hab.2, hti⟩
    choose a b hax hxb hsub_i using hbox
    refine ⟨a, b, fun i => (hax i).trans (hxb i), fun z hz => hsub (fun i _ => hsub_i i (hz i))⟩
  · rintro ⟨a, b, hab, hbox⟩
    let U : Set (Fin k → F) := Set.pi Set.univ (fun i => Set.Ioo (a i) (b i))
    have hopen : IsOpen U := isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
    have hsub : U ⊆ S := fun z hz => hbox z (fun i => hz i (Set.mem_univ i))
    have h2 : (0 : F) < 2 := zero_lt_two
    have hmid : (fun i => (a i + b i) / 2) ∈ U := fun i _ =>
      ⟨(lt_div_iff₀ h2).mpr (by linarith [hab i]), (div_lt_iff₀ h2).mpr (by linarith [hab i])⟩
    exact ⟨fun i => (a i + b i) / 2, interior_maximal hsub hopen hmid⟩

private def rvLEFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0} {Var : TCsort → Type 0}
    (u v : SortedTerm L E Var .rv) : SortedFormula L E Var :=
  .rel .rvLE (pairRVArgs u v)

private def rvLTFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0} {Var : TCsort → Type 0}
    (u v : SortedTerm L E Var .rv) : SortedFormula L E Var :=
  (rvLEFormula u v).conjunction (SortedFormula.equal u v).neg

private def vfLEFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0} {Var : TCsort → Type 0}
    (terms : OrderedFieldTerms L) (u v : SortedTerm L E Var .vf) : SortedFormula L E Var :=
  .rel (.vf terms.le) (expandHomogeneousArgs (X := SortedTerm L E Var) (s := .vf) ![u, v])

private def vfLTFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0} {Var : TCsort → Type 0}
    (terms : OrderedFieldTerms L) (u v : SortedTerm L E Var .vf) : SortedFormula L E Var :=
  (vfLEFormula terms u v).conjunction (SortedFormula.equal u v).neg

/-- Quantifier-free formula expressing equality of `signedLabel O hO`. -/
def rvSameSignedLabelFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0} {Var : TCsort → Type 0}
    (x y : SortedTerm L E Var .rv) : SortedFormula L E Var :=
  (rvSameSignedValueFormula x y).disjunction
    (((SortedFormula.equal x rvZeroTerm).disjunction (rvSameSignedValueFormula x rvOneTerm)).conjunction
      ((SortedFormula.equal y rvZeroTerm).disjunction (rvSameSignedValueFormula y rvOneTerm)))

private theorem realize_rvLEFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0}
    {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
    (P : E → RV0 O → RV0 O) {Var : TCsort → Type 0}
    (u v : SortedTerm L E Var .rv) (a : SortedAssignment (CanonicalSort O) Var) :
    (rvLEFormula u v).realize (canonicalStructure (L := L) O hO P) a ↔
      (rvLinearOrder O hO).le (u.realize (canonicalStructure (L := L) O hO P) a)
        (v.realize (canonicalStructure (L := L) O hO P) a) := Iff.rfl

private theorem realize_rvLTFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0}
    {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
    (P : E → RV0 O → RV0 O) {Var : TCsort → Type 0}
    (u v : SortedTerm L E Var .rv) (a : SortedAssignment (CanonicalSort O) Var) :
    (rvLTFormula u v).realize (canonicalStructure (L := L) O hO P) a ↔
      (rvLinearOrder O hO).lt (u.realize (canonicalStructure (L := L) O hO P) a)
        (v.realize (canonicalStructure (L := L) O hO P) a) := by
  letI := rvLinearOrder O hO
  rw [rvLTFormula, SortedFormula.realize_conjunction, SortedFormula.realize_neg,
    realize_rvLEFormula]
  exact lt_iff_le_and_ne.symm

private theorem realize_vfLEFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0}
    {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
    (P : E → RV0 O → RV0 O) (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    {Var : TCsort → Type 0} (u v : SortedTerm L E Var .vf)
    (a : SortedAssignment (CanonicalSort O) Var) :
    (vfLEFormula terms u v).realize (canonicalStructure (L := L) O hO P) a ↔
      u.realize (canonicalStructure (L := L) O hO P) a ≤
        v.realize (canonicalStructure (L := L) O hO P) a := by
  change Structure.RelMap terms.le
      (homogeneousArgs (fun i => SortedTerm.realize (canonicalStructure (L := L) O hO P) a
        (expandHomogeneousArgs (X := SortedTerm L E Var) ![u, v] i))) ↔ _
  rw [expandHomogeneousArgs_map (f := fun t (tm : SortedTerm L E Var t) =>
      tm.realize (canonicalStructure (L := L) O hO P) a),
    homogeneousArgs_expand, hK.le]
  rfl

private theorem realize_vfLTFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0}
    {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
    (P : E → RV0 O → RV0 O) (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    {Var : TCsort → Type 0} (u v : SortedTerm L E Var .vf)
    (a : SortedAssignment (CanonicalSort O) Var) :
    (vfLTFormula terms u v).realize (canonicalStructure (L := L) O hO P) a ↔
      u.realize (canonicalStructure (L := L) O hO P) a <
        v.realize (canonicalStructure (L := L) O hO P) a := by
  rw [vfLTFormula, SortedFormula.realize_conjunction, SortedFormula.realize_neg,
    realize_vfLEFormula O hO P terms hK]
  exact lt_iff_le_and_ne.symm

theorem realize_rvSameSignedLabelFormula {L : FirstOrder.Language.{0, 0}} {E : Type 0}
    {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
    (P : E → RV0 O → RV0 O) {Var : TCsort → Type 0}
    (x y : SortedTerm L E Var .rv) (a : SortedAssignment (CanonicalSort O) Var) :
    (rvSameSignedLabelFormula x y).realize (canonicalStructure (L := L) O hO P) a ↔
      signedLabel O hO (x.realize (canonicalStructure (L := L) O hO P) a) =
        signedLabel O hO (y.realize (canonicalStructure (L := L) O hO P) a) := by
  simp only [rvSameSignedLabelFormula, SortedFormula.realize_disjunction,
    SortedFormula.realize_conjunction, SortedFormula.realize]
  have hxy : (rvSameSignedValueFormula x y).realize (canonicalStructure (L := L) O hO P) a ↔
      signedValue O hO (x.realize (canonicalStructure (L := L) O hO P) a) =
        signedValue O hO (y.realize (canonicalStructure (L := L) O hO P) a) :=
    realize_rvSameSignedValueFormula O hO P x y a
  have hx1 : (rvSameSignedValueFormula x rvOneTerm).realize (canonicalStructure (L := L) O hO P) a ↔
      signedValue O hO (x.realize (canonicalStructure (L := L) O hO P) a) =
        signedValue O hO ((rvOneTerm : SortedTerm L E Var .rv).realize (canonicalStructure (L := L) O hO P) a) :=
    realize_rvSameSignedValueFormula O hO P x rvOneTerm a
  have hy1 : (rvSameSignedValueFormula y rvOneTerm).realize (canonicalStructure (L := L) O hO P) a ↔
      signedValue O hO (y.realize (canonicalStructure (L := L) O hO P) a) =
        signedValue O hO ((rvOneTerm : SortedTerm L E Var .rv).realize (canonicalStructure (L := L) O hO P) a) :=
    realize_rvSameSignedValueFormula O hO P y rvOneTerm a
  rw [hxy, hx1, hy1, realize_rvZeroTerm O hO P]
  have hone : (rvOneTerm : SortedTerm L E Var .rv).realize (canonicalStructure (L := L) O hO P) a = 1 := rfl
  rw [hone, map_one (signedValue O hO)]
  generalize hx : x.realize (canonicalStructure (L := L) O hO P) a = s
  generalize hy : y.realize (canonicalStructure (L := L) O hO P) a = t
  have hcases : ∀ z : RV0 O, z = 0 ∨ ∃ u : RV O, z = WithZero.coe u
    | none => Or.inl rfl
    | some u => Or.inr ⟨u, rfl⟩
  rcases hcases s with rfl | ⟨s', rfl⟩
  · rcases hcases t with rfl | ⟨t', rfl⟩
    · simp only [iff_true]; exact Or.inl trivial
    · simp only [signedLabel, map_zero, WithZero.unzeroD_zero, signedValue, WithZero.map'_coe,
        WithZero.unzeroD_coe, WithZero.zero_ne_coe, WithZero.coe_ne_zero, false_or, true_or,
        true_and]
      change (WithZero.coe (signedValueUnit O hO t') = (1 : WithZero (SignedValueGroup O))) ↔
        (1 : SignedValueGroup O) = signedValueUnit O hO t'
      rw [show (1 : WithZero (SignedValueGroup O)) = WithZero.coe 1 from rfl, WithZero.coe_inj,
        eq_comm]
  · rcases hcases t with rfl | ⟨t', rfl⟩
    · simp only [signedLabel, map_zero, WithZero.unzeroD_zero, signedValue, WithZero.map'_coe,
        WithZero.unzeroD_coe, WithZero.coe_ne_zero, false_or, true_or, and_true]
      change (WithZero.coe (signedValueUnit O hO s') = (1 : WithZero (SignedValueGroup O))) ↔
        signedValueUnit O hO s' = 1
      rw [show (1 : WithZero (SignedValueGroup O)) = WithZero.coe 1 from rfl, WithZero.coe_inj]
    · simp only [signedLabel, signedValue, WithZero.map'_coe, WithZero.unzeroD_coe,
        WithZero.coe_ne_zero, false_or, WithZero.coe_inj]
      rw [show (1 : WithZero (SignedValueGroup O)) = WithZero.coe 1 from rfl,
        WithZero.coe_inj, WithZero.coe_inj]
      constructor
      · rintro (h | ⟨hs, ht⟩)
        · exact h
        · exact hs.trans ht.symm
      · intro h; exact Or.inl h

end ObjectConditionHelpers

section ElemCanonicalMaps

variable {L : FirstOrder.Language.{0, 0}} {E : Type 0}
variable {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
  {O : ValuationSubring K} [L.Structure (Residue O)] {hO : IsOrderConvex O}
  {P : E → RV0 O → RV0 O}
variable {A : Type 0} [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A]
  {Oc : ValuationSubring A} [L.Structure (Residue Oc)] {hOc : IsOrderConvex Oc}
  {Pc : E → RV0 Oc → RV0 Oc}

local notation "Md" => canonicalStructure (L := L) O hO P
local notation "Mc" => canonicalStructure (L := L) Oc hOc Pc

private theorem map_vfTerm (e : SortedEmbedding Md Mc) {α : Type*} (t : L.Term α) (v : α → K) :
    e.toEmbedding .vf (t.realize v) = t.realize (e.toEmbedding .vf ∘ v) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.realize_func]
    have h := e.map_fun (.vf f)
      (expandHomogeneousArgs (X := CanonicalSort O) (fun i => (ts i).realize v))
    let g : ∀ t, CanonicalSort O t → CanonicalSort Oc t := fun t x => e.toEmbedding t x
    change e.toEmbedding .vf (Structure.funMap f
        (homogeneousArgs (expandHomogeneousArgs (X := CanonicalSort O) (fun i => (ts i).realize v)))) =
      Structure.funMap f
        (homogeneousArgs (fun i => g _
          (expandHomogeneousArgs (X := CanonicalSort O) (fun i => (ts i).realize v) i))) at h
    rw [homogeneousArgs_expand, expandHomogeneousArgs_map (f := g), homogeneousArgs_expand] at h
    rw [h]
    congr 1; funext i; exact ih i

theorem e_map_vf_zero (e : SortedEmbedding Md Mc) (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms) :
    e.toEmbedding .vf 0 = 0 := by
  rw [← hK.zero, map_vfTerm e terms.zero Empty.elim]
  have h : (e.toEmbedding .vf ∘ (Empty.elim : Empty → K)) = Empty.elim := by
    funext x; exact x.elim
  rw [h, hA.zero]

theorem e_map_vf_one (e : SortedEmbedding Md Mc) (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms) :
    e.toEmbedding .vf 1 = 1 := by
  rw [← hK.one, map_vfTerm e terms.one Empty.elim]
  have h : (e.toEmbedding .vf ∘ (Empty.elim : Empty → K)) = Empty.elim := by
    funext x; exact x.elim
  rw [h, hA.one]

theorem e_map_vf_sub (e : SortedEmbedding Md Mc) (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms) (x y : K) :
    e.toEmbedding .vf (x - y) = e.toEmbedding .vf x - e.toEmbedding .vf y := by
  have h1 : x - y = terms.sub.realize ![x, y] := (hK.sub ![x, y]).symm
  rw [h1, map_vfTerm e terms.sub ![x, y], hA.sub]
  rfl

theorem e_map_vf_neg_one (e : SortedEmbedding Md Mc) (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms) :
    e.toEmbedding .vf (-1) = -1 := by
  rw [← zero_sub, e_map_vf_sub e terms hK hA, e_map_vf_zero e terms hK hA,
    e_map_vf_one e terms hK hA, zero_sub]

theorem e_map_rv (e : SortedEmbedding Md Mc) (x : K) :
    e.toEmbedding .rv (rv O x) = rv Oc (e.toEmbedding .vf x) :=
  e.map_fun .rv (unaryArgs (Z := CanonicalSort O) (s := .vf) x)

theorem e_map_rv_neg_one (e : SortedEmbedding Md Mc) (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms) :
    e.toEmbedding .rv (rv O (-1)) = rv Oc (-1) := by
  rw [e_map_rv, e_map_vf_neg_one e terms hK hA]

theorem e_map_rv_zero (e : SortedEmbedding Md Mc) :
    e.toEmbedding .rv 0 = 0 :=
  e.map_fun .rvZero (fun i => i.elim0)

theorem e_map_rv_one (e : SortedEmbedding Md Mc) :
    e.toEmbedding .rv 1 = 1 :=
  e.map_fun .rvOne (fun i => i.elim0)

theorem e_map_rvLE (e : SortedEmbedding Md Mc) (s t : RV0 O) :
    (rvLinearOrder O hO).le s t ↔
      (rvLinearOrder Oc hOc).le (e.toEmbedding .rv s) (e.toEmbedding .rv t) :=
  (e.map_rel .rvLE (pairRVArgs (Z := CanonicalSort O) s t)).symm

theorem e_map_unsignedValue_eq_one (e : SortedEmbedding Md Mc) (t : RV0 O) :
    unsignedValue O t = 1 ↔ unsignedValue Oc (e.toEmbedding .rv t) = 1 :=
  (e.map_rel .residueNonzero (unaryArgs (Z := CanonicalSort O) (s := .rv) t)).symm

theorem e_map_small_multiplier (e : SortedEmbedding Md Mc) (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms) (t : RV0 O) :
    (unsignedValue O t < 1 ∧ t ≠ 0) ↔
      (unsignedValue Oc (e.toEmbedding .rv t) < 1 ∧ e.toEmbedding .rv t ≠ 0) := by
  letI := rvLinearOrder O hO
  letI := rvLinearOrder Oc hOc
  rw [small_multiplier_iff_signed_bounds O hO, small_multiplier_iff_signed_bounds Oc hOc]
  have h1 : (rvLinearOrder O hO).le (rv O (-1)) t ↔
      (rvLinearOrder Oc hOc).le (rv Oc (-1)) (e.toEmbedding .rv t) := by
    rw [← e_map_rv_neg_one e terms hK hA]; exact e_map_rvLE e _ _
  have h2 : (rvLinearOrder O hO).le t 1 ↔
      (rvLinearOrder Oc hOc).le (e.toEmbedding .rv t) 1 := by
    rw [← e_map_rv_one e]; exact e_map_rvLE e _ _
  have h3 : unsignedValue O t ≠ 1 ↔ unsignedValue Oc (e.toEmbedding .rv t) ≠ 1 :=
    not_congr (e_map_unsignedValue_eq_one e t)
  have h4 : t ≠ 0 ↔ e.toEmbedding .rv t ≠ 0 := by
    rw [← e_map_rv_zero e]; exact not_congr (e.toEmbedding .rv).injective.eq_iff.symm
  exact and_congr (and_congr (and_congr h1 h2) h3) h4

theorem imageBase_neg (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms)
    (neg : rv O (-1) ∈ Sd.carrier .rv) :
    rv Oc (-1) ∈ (imageBase Sd e).carrier .rv :=
  ⟨⟨rv O (-1), neg⟩, e_map_rv_neg_one e terms hK hA⟩

theorem resRVSet_residuePointObject (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc) :
    resRVSet e (residuePointObject Oc hOc Pc (imageBase Sd e)).carrier =
      (residuePointObject O hO P Sd).carrier := by
  ext x
  change e.toEmbedding .rv ∘ x = 1 ↔ x = 1
  constructor
  · intro h; funext i
    apply (e.toEmbedding .rv).injective
    change e.toEmbedding .rv (x i) = e.toEmbedding .rv 1
    rw [e_map_rv_one e]; exact congrFun h i
  · rintro rfl; funext i; exact e_map_rv_one e

theorem resRVSet_multiplierObject (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms)
    (neg : rv O (-1) ∈ Sd.carrier .rv) (negB : rv Oc (-1) ∈ (imageBase Sd e).carrier .rv) :
    resRVSet e (multiplierObject Oc hOc Pc (imageBase Sd e) negB).carrier =
      (multiplierObject O hO P Sd neg).carrier := by
  show resRVSet e {x : Fin 1 → RV0 Oc | unsignedValue Oc (x 0) < 1 ∧ x 0 ≠ 0} =
    {x : Fin 1 → RV0 O | unsignedValue O (x 0) < 1 ∧ x 0 ≠ 0}
  ext x
  change (unsignedValue Oc (e.toEmbedding .rv (x 0)) < 1 ∧ e.toEmbedding .rv (x 0) ≠ 0) ↔
    (unsignedValue O (x 0) < 1 ∧ x 0 ≠ 0)
  exact (e_map_small_multiplier e terms hK hA (x 0)).symm

theorem e_signedLabel_eq_iff (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    (t u : RV0 O) :
    signedLabel O hO t = signedLabel O hO u ↔
      signedLabel Oc hOc (e.toEmbedding .rv t) = signedLabel Oc hOc (e.toEmbedding .rv u) := by
  let Q := RVVariables (Fin 2)
  let φ : SortedFormula L E Q :=
    rvSameSignedLabelFormula (.var (s := .rv) (0 : Fin 2)) (.var (s := .rv) (1 : Fin 2))
  have h := helem φ (mkRVAssign ![t, u])
  rw [realize_rvSameSignedLabelFormula O hO P, realize_rvSameSignedLabelFormula Oc hOc Pc] at h
  exact h

theorem resRVSet_finite_signedLabel_iff (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    {I : Type} [Finite I] {U : Set (I → RV0 Oc)} (hU : isRVSet Mc (imageBase Sd e) U) :
    (Set.range fun x : resRVSet e U => signedLabel O hO ∘ x.val).Finite ↔
      (Set.range fun y : U => signedLabel Oc hOc ∘ y.val).Finite := by
  letI : Fintype I := Fintype.ofFinite I
  constructor
  · intro hfin
    let F : Finset (I → SignedValueGroup O) := hfin.toFinset
    have hrep : ∀ γ : F, ∃ x : resRVSet e U, signedLabel O hO ∘ x.val = γ.val := fun γ =>
      hfin.mem_toFinset.mp γ.property
    choose a ha using hrep
    obtain ⟨ψ, hψ⟩ := hU
    let φ := mapFormulaBToSd Sd e ψ
    let P' : TCsort → Type 0
      | .vf => Sd.carrier .vf
      | .rv => Sd.carrier .rv ⊕ (F × I)
    let inclP : ∀ s, Sd.carrier s ⊕ RVVariables I s → P' s ⊕ RVVariables I s
      | .vf, .inl p => .inl p
      | .vf, .inr v => v.elim
      | .rv, .inl p => .inl (.inl p)
      | .rv, .inr i => .inr i
    let cover : SortedFormula L E (fun s => P' s ⊕ RVVariables I s) :=
      finsetDisj (Finset.univ : Finset F) fun γ =>
        finsetConj (Finset.univ : Finset I) fun i =>
          rvSameSignedLabelFormula (.var (s := .rv) (.inr i)) (.var (s := .rv) (.inl (.inr (γ, i))))
    let χ : SortedFormula L E P' :=
      allOverVar (P := P') (Var := RVVariables I) ((φ.relabel inclP).imp cover)
    let v_d : SortedAssignment (CanonicalSort O) P'
      | .vf => Subtype.val
      | .rv => Sum.elim Subtype.val (fun p => (a p.1).val p.2)
    have hMd : χ.realize Md v_d := by
      rw [realize_allOverVar]; intro x hx
      rw [SortedFormula.realize_relabel] at hx
      have hassign : (fun s => Sum.elim (v_d s) (x s) ∘ inclP s) =
          fun s => Sum.elim Subtype.val (x s) := by
        funext s u; cases s with
        | vf => rcases u with p | v <;> (first | rfl | exact v.elim)
        | rv => cases u <;> rfl
      rw [hassign] at hx
      dsimp only [φ] at hx
      rw [realize_mapFormulaBToSd Sd e helem] at hx
      have hxU : x .rv ∈ resRVSet e U := (hψ (e.mapAssignment x)).mpr hx
      let γ : F := ⟨signedLabel O hO ∘ x .rv,
        hfin.mem_toFinset.mpr ⟨⟨x .rv, hxU⟩, rfl⟩⟩
      rw [realize_finsetDisj]
      refine ⟨γ, Finset.mem_univ γ, ?_⟩
      rw [realize_finsetConj]
      intro i _
      rw [realize_rvSameSignedLabelFormula O hO P]
      change signedLabel O hO (x .rv i) = signedLabel O hO ((a γ).val i)
      exact (congrFun (ha γ) i).symm
    have hMc := (helem χ v_d).mp hMd
    rw [realize_allOverVar] at hMc
    apply (Finset.finite_toSet (Finset.univ.image
      (fun γ : F => signedLabel Oc hOc ∘ (e.toEmbedding .rv ∘ (a γ).val)))).subset
    rintro _ ⟨y, rfl⟩
    have hy_rel : (φ.relabel inclP).realize Mc
        (fun s => Sum.elim (e.mapAssignment v_d s) (mkRVAssign y.val s)) := by
      rw [SortedFormula.realize_relabel]
      dsimp only [φ]
      rw [mapFormulaBToSd, SortedFormula.realize_relabel]
      have hassign : (fun s => (Sum.elim (e.mapAssignment v_d s) (mkRVAssign y.val s) ∘ inclP s) ∘
          Sum.map (baseEquiv Sd e s).symm id) =
          fun s => Sum.elim Subtype.val (mkRVAssign y.val s) := by
        funext s u
        cases s with
        | vf =>
          rcases u with b | v
          · exact baseEquiv_symm_val Sd e .vf b
          · exact v.elim
        | rv =>
          rcases u with b | i
          · exact baseEquiv_symm_val Sd e .rv b
          · rfl
      rw [hassign]
      exact (hψ (mkRVAssign y.val)).mp y.property
    have hcov := hMc (mkRVAssign y.val) hy_rel
    rw [realize_finsetDisj] at hcov
    obtain ⟨γ, _, hγ⟩ := hcov
    rw [realize_finsetConj] at hγ
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨γ, ?_⟩
    funext i
    have hi := hγ i (Finset.mem_univ i)
    rw [realize_rvSameSignedLabelFormula Oc hOc Pc] at hi
    exact hi.symm
  · intro hfin
    haveI : Finite (Set.range fun y : U => signedLabel Oc hOc ∘ y.val) := hfin.to_subtype
    let f : (Set.range fun x : resRVSet e U => signedLabel O hO ∘ x.val) →
        (Set.range fun y : U => signedLabel Oc hOc ∘ y.val) := fun γ =>
      let x := Classical.choose γ.property
      ⟨signedLabel Oc hOc ∘ (e.toEmbedding .rv ∘ x.val),
        ⟨⟨e.toEmbedding .rv ∘ x.val, x.property⟩, rfl⟩⟩
    have hf_inj : Function.Injective f := by
      intro γ₁ γ₂ h
      have hval := congrArg Subtype.val h
      apply Subtype.ext
      rw [← Classical.choose_spec γ₁.property, ← Classical.choose_spec γ₂.property]
      funext i
      exact (e_signedLabel_eq_iff e helem _ _).mpr (congrFun hval i)
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

theorem extRVSet_finite_signedLabel_iff (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    {I : Type} [Finite I] {U : Set (I → RV0 O)} (hU : isRVSet Md Sd U) :
    (Set.range fun y : extRVSet Sd e hU => signedLabel Oc hOc ∘ y.val).Finite ↔
      (Set.range fun x : U => signedLabel O hO ∘ x.val).Finite := by
  have h := resRVSet_finite_signedLabel_iff Sd e helem (extRVSet_definable Sd e hU)
  rw [resRVSet_extRVSet Sd e helem hU] at h
  exact h.symm

theorem rvObject_nonzero_res_iff (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    {m k : ℕ} {U : Set (Fin m → RV0 Oc)}
    (label : U → Fin k → RV0 Oc)
    (hgraph : SortedDefinableOver Mc (imageBase Sd e).carrier (rvGraph label)) :
    (∀ (x : resRVSet e U) (j : Fin k), resRVMap Sd e helem label hgraph x j ≠ 0) ↔
      ∀ (y : U) (j : Fin k), label y j ≠ 0 := by
  constructor
  · intro hd
    let ψ := Classical.choose hgraph
    let hψ := Classical.choose_spec hgraph
    let φ := mapFormulaBToSd Sd e ψ
    let nzF : SortedFormula L E (fun s => Sd.carrier s ⊕ RVVariables (Fin m ⊕ Fin k) s) :=
      finsetConj (Finset.univ : Finset (Fin k)) fun j =>
        (SortedFormula.equal (.var (s := .rv) (.inr (.inr j))) rvZeroTerm).neg
    let χ : SortedFormula L E (fun s => Sd.carrier s) :=
      allOverVar (P := fun s => Sd.carrier s) (Var := RVVariables (Fin m ⊕ Fin k)) (φ.imp nzF)
    have hMd : χ.realize Md (fun s => Subtype.val) := by
      rw [realize_allOverVar]; intro w hw
      dsimp only [φ] at hw
      rw [realize_mapFormulaBToSd Sd e helem] at hw
      have hmem : e.mapAssignment w ∈ rvGraph label := (hψ _).mpr hw
      obtain ⟨u, hu, hlab⟩ := hmem
      have hu' : u.val = e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl) := hu
      have hx : w .rv ∘ Sum.inl ∈ resRVSet e U := by
        change e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl) ∈ U
        rw [← hu']; exact u.property
      have huEq : (⟨e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl), hx⟩ : U) = u := Subtype.ext hu'.symm
      rw [realize_finsetConj]; intro j _
      rw [SortedFormula.realize_neg, SortedFormula.realize, realize_rvZeroTerm O hO P]
      intro hzero
      apply hd ⟨w .rv ∘ Sum.inl, hx⟩ j
      apply (e.toEmbedding .rv).injective
      change (e.toEmbedding .rv ∘ resRVMap Sd e helem label hgraph ⟨w .rv ∘ Sum.inl, hx⟩) j = _
      rw [resRVMap_spec Sd e helem label hgraph, huEq, hlab, e_map_rv_zero e]
      exact congrArg (e.toEmbedding .rv) hzero |>.trans (e_map_rv_zero e)
    have hMc := (helem χ (fun s => Subtype.val)).mp hMd
    rw [realize_allOverVar] at hMc
    intro y j
    let w : SortedAssignment (CanonicalSort Oc) (RVVariables (Fin m ⊕ Fin k)) :=
      mkRVAssign (Sum.elim y.val (label y))
    have hw : φ.realize Mc (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (w s)) := by
      dsimp only [φ]
      rw [mapFormulaBToSd, SortedFormula.realize_relabel]
      have hsub : (fun s => Sum.elim (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s) (w s) ∘
          Sum.map (baseEquiv Sd e s).symm id) = fun s => Sum.elim Subtype.val (w s) := by
        funext s u; cases u with
        | inl b => exact baseEquiv_symm_val Sd e s b
        | inr v => rfl
      rw [hsub]
      exact (hψ w).mp ⟨y, rfl, rfl⟩
    have hj := (realize_finsetConj _ _ _ _).mp (hMc w hw) j (Finset.mem_univ j)
    rw [SortedFormula.realize_neg, SortedFormula.realize, realize_rvZeroTerm Oc hOc Pc] at hj
    exact hj
  · intro hc x j h0
    apply hc ⟨e.toEmbedding .rv ∘ x.val, x.property⟩ j
    rw [← resRVMap_spec Sd e helem label hgraph x]
    change e.toEmbedding .rv (resRVMap Sd e helem label hgraph x j) = 0
    rw [h0, e_map_rv_zero e]

theorem resSet_objectLift_carrier_eq (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    {k : ℕ} (U : RVObject Mc (imageBase Sd e) k) :
    resSet e (ObjectLift.carrier U) =
      {a : SortedAssignment (CanonicalSort O) (MixedVariables k (Fin U.arity)) |
        ∃ u : resRVSet e U.carrier, u.val = a .rv ∧
          resRVMap Sd e helem U.label U.graph u = rv O ∘ a .vf} := by
  ext a
  change (∃ u : U.carrier, u.val = e.toEmbedding .rv ∘ a .rv ∧
      U.label u = rv Oc ∘ (e.toEmbedding .vf ∘ a .vf)) ↔ _
  constructor
  · rintro ⟨u, hu, hlab⟩
    have ha : a .rv ∈ resRVSet e U.carrier := by
      change e.toEmbedding .rv ∘ a .rv ∈ U.carrier
      rw [← hu]; exact u.property
    refine ⟨⟨a .rv, ha⟩, rfl, ?_⟩
    funext i
    apply (e.toEmbedding .rv).injective
    change (e.toEmbedding .rv ∘ resRVMap Sd e helem U.label U.graph ⟨a .rv, ha⟩) i = _
    rw [resRVMap_spec Sd e helem U.label U.graph]
    have huEq : (⟨e.toEmbedding .rv ∘ a .rv, ha⟩ : U.carrier) = u := Subtype.ext hu.symm
    rw [huEq, hlab]
    exact (e_map_rv e (a .vf i)).symm
  · rintro ⟨u, hu, hlab⟩
    refine ⟨⟨e.toEmbedding .rv ∘ u.val, u.property⟩, congrArg (e.toEmbedding .rv ∘ ·) hu, ?_⟩
    rw [← resRVMap_spec Sd e helem U.label U.graph u, hlab]
    funext i
    exact e_map_rv e (a .vf i)

end ElemCanonicalMaps

section VFDimTransfer

variable {L : FirstOrder.Language.{0, 0}} {E : Type 0}
variable {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.Structure K]
  {O : ValuationSubring K} [L.Structure (Residue O)] {hO : IsOrderConvex O}
  {P : E → RV0 O → RV0 O}
variable {A : Type 0} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
  [TopologicalSpace A] [OrderTopology A] [L.Structure A]
  {Oc : ValuationSubring A} [L.Structure (Residue Oc)] {hOc : IsOrderConvex Oc}
  {Pc : E → RV0 Oc → RV0 Oc}

local notation "Md" => canonicalStructure (L := L) O hO P
local notation "Mc" => canonicalStructure (L := L) Oc hOc Pc

private theorem hasInteriorProjection_fiber_res_iff
    (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms)
    {n m k : ℕ} (p : Fin k ↪ Fin n)
    {E' : Set (SortedAssignment (CanonicalSort Oc) (MixedVariables n (Fin m)))}
    (hE : SortedDefinableOver Mc (imageBase Sd e).carrier E') :
    (∃ y : Fin m → RV0 O,
      (interior (coordinateProjection p '' sortedFiber (mixedTuple '' resSet e E') y)).Nonempty) ↔
    (∃ y : Fin m → RV0 Oc,
      (interior (coordinateProjection p '' sortedFiber (mixedTuple '' E') y)).Nonempty) := by
  obtain ⟨ψ, hψ⟩ := hE
  let φ := mapFormulaBToSd Sd e ψ
  let VarYAB : TCsort → Type 0
    | .vf => Fin k ⊕ Fin k
    | .rv => Fin m
  let VarZ : TCsort → Type 0
    | .vf => Fin k
    | .rv => PEmpty
  let VarX : TCsort → Type 0
    | .vf => Fin n
    | .rv => PEmpty
  let P1 : TCsort → Type 0 := fun s => Sd.carrier s ⊕ VarYAB s
  let P2 : TCsort → Type 0 := fun s => P1 s ⊕ VarZ s
  let P3 : TCsort → Type 0 := fun s => P2 s ⊕ VarX s
  let reD : ∀ s, Sd.carrier s ⊕ MixedVariables n (Fin m) s → P3 s
    | .vf, .inl q => .inl (.inl (.inl q))
    | .vf, .inr j => .inr j
    | .rv, .inl q => .inl (.inl (.inl q))
    | .rv, .inr j => .inl (.inl (.inr j))
  let termA (i : Fin k) : SortedTerm L E P1 .vf := .var (.inr (.inl i))
  let termB (i : Fin k) : SortedTerm L E P1 .vf := .var (.inr (.inr i))
  let termA2 (i : Fin k) : SortedTerm L E P2 .vf := .var (.inl (.inr (.inl i)))
  let termB2 (i : Fin k) : SortedTerm L E P2 .vf := .var (.inl (.inr (.inr i)))
  let termZ2 (i : Fin k) : SortedTerm L E P2 .vf := .var (.inr i)
  let termZ3 (i : Fin k) : SortedTerm L E P3 .vf := .var (.inl (.inr i))
  let termX3 (j : Fin n) : SortedTerm L E P3 .vf := .var (.inr j)
  let condAB : SortedFormula L E P1 :=
    finsetConj (Finset.univ : Finset (Fin k)) fun i => vfLTFormula terms (termA i) (termB i)
  let condZ : SortedFormula L E P2 :=
    finsetConj (Finset.univ : Finset (Fin k)) fun i =>
      (vfLTFormula terms (termA2 i) (termZ2 i)).conjunction (vfLTFormula terms (termZ2 i) (termB2 i))
  let condX : SortedFormula L E P3 :=
    (finsetConj (Finset.univ : Finset (Fin k)) fun i =>
      SortedFormula.equal (termX3 (p i)) (termZ3 i)).conjunction (φ.relabel reD)
  let χ : SortedFormula L E (fun s => Sd.carrier s) :=
    exOverVar (P := fun s => Sd.carrier s) (Var := VarYAB)
      (condAB.conjunction (allOverVar (P := P1) (Var := VarZ)
        (condZ.imp (exOverVar (P := P2) (Var := VarX) condX))))
  have hMd_iff : χ.realize Md (fun s => Subtype.val) ↔
      ∃ y : Fin m → RV0 O,
        (interior (coordinateProjection p '' sortedFiber (mixedTuple '' resSet e E') y)).Nonempty := by
    simp only [χ, realize_exOverVar, SortedFormula.realize_conjunction, realize_allOverVar,
      SortedFormula.realize, condAB, condZ, condX, realize_finsetConj,
      realize_vfLTFormula O hO P terms hK, SortedFormula.realize_relabel,
      nonempty_interior_iff_exists_openBox]
    constructor
    · rintro ⟨yab, hab, hbox⟩
      refine ⟨yab .rv, fun i => yab .vf (.inl i), fun i => yab .vf (.inr i),
        fun i => hab i (Finset.mem_univ i), fun z hz => ?_⟩
      let vz : SortedAssignment (CanonicalSort O) VarZ
        | .vf => z
        | .rv => PEmpty.elim
      obtain ⟨vx, hproj, hmem⟩ := hbox vz (fun i _ => hz i)
      refine ⟨vx .vf, ?_, funext fun i => hproj i (Finset.mem_univ i)⟩
      change (vx .vf, yab .rv) ∈ mixedTuple '' resSet e E'
      rw [mem_mixedTuple_iff]
      have hassign : (fun s => Sum.elim (Sum.elim (Sum.elim Subtype.val (yab s)) (vz s)) (vx s) ∘ reD s) =
          fun s => Sum.elim Subtype.val (mkMixedAssign (vx .vf) (yab .rv) s) := by
        funext s u; cases s with
        | vf => cases u <;> rfl
        | rv => cases u <;> rfl
      rw [hassign] at hmem
      dsimp only [φ] at hmem
      rw [realize_mapFormulaBToSd Sd e helem] at hmem
      exact (hψ _).mpr hmem
    · rintro ⟨y, a, b, hab, hbox⟩
      let yab : SortedAssignment (CanonicalSort O) VarYAB
        | .vf => Sum.elim a b
        | .rv => y
      refine ⟨yab, fun i _ => hab i, fun vz hz => ?_⟩
      obtain ⟨x, hx, hpx⟩ := hbox (vz .vf) (fun i => hz i (Finset.mem_univ i))
      change (x, y) ∈ mixedTuple '' resSet e E' at hx
      rw [mem_mixedTuple_iff] at hx
      let vx : SortedAssignment (CanonicalSort O) VarX
        | .vf => x
        | .rv => PEmpty.elim
      refine ⟨vx, fun i _ => congrFun hpx i, ?_⟩
      have hassign : (fun s => Sum.elim (Sum.elim (Sum.elim Subtype.val (yab s)) (vz s)) (vx s) ∘ reD s) =
          fun s => Sum.elim Subtype.val (mkMixedAssign x y s) := by
        funext s u; cases s with
        | vf => cases u <;> rfl
        | rv => cases u <;> rfl
      rw [hassign]
      dsimp only [φ]
      rw [realize_mapFormulaBToSd Sd e helem]
      exact (hψ _).mp hx
  have hMc_iff : χ.realize Mc (e.mapAssignment (fun s => Subtype.val)) ↔
      ∃ y : Fin m → RV0 Oc,
        (interior (coordinateProjection p '' sortedFiber (mixedTuple '' E') y)).Nonempty := by
    simp only [χ, realize_exOverVar, SortedFormula.realize_conjunction, realize_allOverVar,
      SortedFormula.realize, condAB, condZ, condX, realize_finsetConj,
      realize_vfLTFormula Oc hOc Pc terms hA, SortedFormula.realize_relabel,
      nonempty_interior_iff_exists_openBox]
    constructor
    · rintro ⟨yab, hab, hbox⟩
      refine ⟨yab .rv, fun i => yab .vf (.inl i), fun i => yab .vf (.inr i),
        fun i => hab i (Finset.mem_univ i), fun z hz => ?_⟩
      let vz : SortedAssignment (CanonicalSort Oc) VarZ
        | .vf => z
        | .rv => PEmpty.elim
      obtain ⟨vx, hproj, hmem⟩ := hbox vz (fun i _ => hz i)
      refine ⟨vx .vf, ?_, funext fun i => hproj i (Finset.mem_univ i)⟩
      change (vx .vf, yab .rv) ∈ mixedTuple '' E'
      rw [mem_mixedTuple_iff]
      dsimp only [φ] at hmem
      rw [mapFormulaBToSd, SortedFormula.realize_relabel] at hmem
      have hassign : (fun s => (Sum.elim (Sum.elim (Sum.elim
          (e.mapAssignment (fun t (q : Sd.carrier t) => q.val) s) (yab s)) (vz s)) (vx s) ∘ reD s) ∘
          Sum.map (baseEquiv Sd e s).symm id) =
          fun s => Sum.elim Subtype.val (mkMixedAssign (vx .vf) (yab .rv) s) := by
        funext s u; cases s with
        | vf => cases u with
          | inl q => exact baseEquiv_symm_val Sd e .vf q
          | inr j => rfl
        | rv => cases u with
          | inl q => exact baseEquiv_symm_val Sd e .rv q
          | inr j => rfl
      rw [hassign] at hmem
      exact (hψ _).mpr hmem
    · rintro ⟨y, a, b, hab, hbox⟩
      let yab : SortedAssignment (CanonicalSort Oc) VarYAB
        | .vf => Sum.elim a b
        | .rv => y
      refine ⟨yab, fun i _ => hab i, fun vz hz => ?_⟩
      obtain ⟨x, hx, hpx⟩ := hbox (vz .vf) (fun i => hz i (Finset.mem_univ i))
      change (x, y) ∈ mixedTuple '' E' at hx
      rw [mem_mixedTuple_iff] at hx
      let vx : SortedAssignment (CanonicalSort Oc) VarX
        | .vf => x
        | .rv => PEmpty.elim
      refine ⟨vx, fun i _ => congrFun hpx i, ?_⟩
      dsimp only [φ]
      rw [mapFormulaBToSd, SortedFormula.realize_relabel]
      have hassign : (fun s => (Sum.elim (Sum.elim (Sum.elim
          (e.mapAssignment (fun t (q : Sd.carrier t) => q.val) s) (yab s)) (vz s)) (vx s) ∘ reD s) ∘
          Sum.map (baseEquiv Sd e s).symm id) =
          fun s => Sum.elim Subtype.val (mkMixedAssign x y s) := by
        funext s u; cases s with
        | vf => cases u with
          | inl q => exact baseEquiv_symm_val Sd e .vf q
          | inr j => rfl
        | rv => cases u with
          | inl q => exact baseEquiv_symm_val Sd e .rv q
          | inr j => rfl
      rw [hassign]
      exact (hψ _).mp hx
  exact hMd_iff.symm.trans ((helem χ (fun s => Subtype.val)).trans hMc_iff)

/-- Exact transfer of `vfDimension` under restriction along an elementary embedding. -/
theorem vfDimension_resSet_eq
    (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms)
    {n m : ℕ}
    {E' : Set (SortedAssignment (CanonicalSort Oc) (MixedVariables n (Fin m)))}
    (hE : SortedDefinableOver Mc (imageBase Sd e).carrier E') :
    vfDimension (mixedTuple '' resSet e E') = vfDimension (mixedTuple '' E') := by
  classical
  unfold vfDimension
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨y, p, hp⟩
    obtain ⟨y', hp'⟩ := (hasInteriorProjection_fiber_res_iff Sd e helem terms hK hA p hE).mp ⟨y, hp⟩
    exact ⟨y', p, hp'⟩
  · rintro ⟨y, p, hp⟩
    obtain ⟨y', hp'⟩ := (hasInteriorProjection_fiber_res_iff Sd e helem terms hK hA p hE).mpr ⟨y, hp⟩
    exact ⟨y', p, hp'⟩

/-- Exact transfer of `vfDimension` under extension along an elementary embedding. -/
theorem vfDimension_extSet_eq
    (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    (terms : OrderedFieldTerms L)
    (hK : InterpretsOrderedFieldTerms (A := K) terms)
    (hA : InterpretsOrderedFieldTerms (A := A) terms)
    {n m : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))}
    (hD : SortedDefinableOver Md Sd.carrier D) :
    vfDimension (mixedTuple '' extSet Sd e hD) = vfDimension (mixedTuple '' D) := by
  have h := vfDimension_resSet_eq Sd e helem terms hK hA (extSet_definable Sd e hD)
  rw [resSet_extSet Sd e helem hD] at h
  exact h.symm

end VFDimTransfer

section FiniteFibersTransfer

variable {L : FirstOrder.Language.{0, 0}} {E : Type 0}
variable {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
  {O : ValuationSubring K} [L.Structure (Residue O)] {hO : IsOrderConvex O}
  {P : E → RV0 O → RV0 O}
variable {A : Type 0} [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A]
  {Oc : ValuationSubring A} [L.Structure (Residue Oc)] {hOc : IsOrderConvex Oc}
  {Pc : E → RV0 Oc → RV0 Oc}

local notation "Md" => canonicalStructure (L := L) O hO P
local notation "Mc" => canonicalStructure (L := L) Oc hOc Pc

/-- General transfer of finiteness of all RV fibers of a `B`-definable relation, using weak
o-minimality of the RV sort in `Mc` and density of the RV order in `Md`. -/
theorem finite_rv_fibers_res_iff
    (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    (weakRV : ∀ U : Set (RV0 Oc),
      SortedDefinableOver Mc (topSubstructure Mc).carrier
        {x : labelAssignment 1 (CanonicalSort Oc) | x .rv 0 ∈ U} →
      letI := rvLinearOrder Oc hOc
      FiniteConvexUnion U)
    {Base : TCsort → Type 0} [Finite (Base .vf)] [Finite (Base .rv)]
    {I : Type} [Finite I]
    {R : Set (SortedAssignment (CanonicalSort Oc) (SumVariables Base (RVVariables I)))}
    (hR : SortedDefinableOver Mc (imageBase Sd e).carrier R) :
    (∀ q : SortedAssignment (CanonicalSort O) Base,
      {r : I → RV0 O | mkPairAssign q (mkRVAssign r) ∈ resSet e R}.Finite) ↔
    (∀ q : SortedAssignment (CanonicalSort Oc) Base,
      {r : I → RV0 Oc | mkPairAssign q (mkRVAssign r) ∈ R}.Finite) := by
  letI : Fintype I := Fintype.ofFinite I
  constructor
  · intro hMdFin q
    by_contra hInf
    let F : Set (I → RV0 Oc) := {r | mkPairAssign q (mkRVAssign r) ∈ R}
    have hProjInf : ∃ j : I, ((fun r : I → RV0 Oc => r j) '' F).Infinite := by
      by_contra hall
      push Not at hall
      have hpi : (Set.univ.pi (fun j : I => (fun r : I → RV0 Oc => r j) '' F)).Finite :=
        Set.Finite.pi hall
      exact hInf (hpi.subset fun r hr j _ => ⟨r, hr, rfl⟩)
    obtain ⟨j, hjInf⟩ := hProjInf
    let S : Set (RV0 Oc) := (fun r : I → RV0 Oc => r j) '' F
    obtain ⟨ψ, hψ⟩ := hR
    let φ := mapFormulaBToSd Sd e ψ
    -- Show S is definable in Mc with all parameters in topSubstructure Mc
    have hSdef : SortedDefinableOver Mc (topSubstructure Mc).carrier
        {x : labelAssignment 1 (CanonicalSort Oc) | x .rv 0 ∈ S} := by
      let W : TCsort → Type 0 := fun s => (topSubstructure Mc).carrier s ⊕ RVVariables (Fin 1) s
      let reTop : ∀ s, (imageBase Sd e).carrier s ⊕ SumVariables Base (RVVariables I) s →
          W s ⊕ RVVariables I s
        | s, .inl b => .inl (.inl ⟨b.val, trivial⟩)
        | s, .inr (.inl v) => .inl (.inl ⟨q s v, trivial⟩)
        | .vf, .inr (.inr v) => v.elim
        | .rv, .inr (.inr i) => .inr i
      let ψS : SortedFormula L E W :=
        exOverVar (P := W) (Var := RVVariables I)
          ((ψ.relabel reTop).conjunction
            (SortedFormula.equal (.var (s := .rv) (.inr j)) (.var (s := .rv) (.inl (.inr 0)))))
      refine ⟨ψS, fun a => ?_⟩
      simp only [ψS, realize_exOverVar, SortedFormula.realize_conjunction,
        SortedFormula.realize_relabel, SortedFormula.realize]
      constructor
      · rintro ⟨r, hr, hrej⟩
        refine ⟨mkRVAssign r, ?_, hrej⟩
        have hassign : (fun s => Sum.elim (Sum.elim Subtype.val (a s)) (mkRVAssign r s) ∘ reTop s) =
            fun s => Sum.elim Subtype.val (mkPairAssign q (mkRVAssign r) s) := by
          funext s u; cases s with
          | vf => rcases u with b | (v | i) <;> (first | rfl | exact i.elim)
          | rv => rcases u with b | (v | i) <;> rfl
        rw [hassign]
        exact (hψ _).mp hr
      · rintro ⟨b, hb, hbj⟩
        have hassign : (fun s => Sum.elim (Sum.elim Subtype.val (a s)) (b s) ∘ reTop s) =
            fun s => Sum.elim Subtype.val (mkPairAssign q (mkRVAssign (b .rv)) s) := by
          funext s u; cases s with
          | vf => rcases u with b' | (v | i) <;> (first | rfl | exact i.elim)
          | rv => rcases u with b' | (v | i) <;> rfl
        rw [hassign] at hb
        exact ⟨b .rv, (hψ _).mpr hb, hbj⟩
    -- Apply weak o-minimality of RV in Mc
    letI := rvLinearOrder Oc hOc
    obtain ⟨N, C, hC, hS_eq⟩ := weakRV S hSdef
    have hexInf : ∃ idx : Fin N, (C idx).Infinite := by
      by_contra hall
      push Not at hall
      exact hjInf (show S.Finite by rw [hS_eq]; exact Set.finite_iUnion hall)
    obtain ⟨idx, hCinf⟩ := hexInf
    have hnotSub : ¬ (C idx).Subsingleton := fun hsub => hCinf hsub.finite
    rw [Set.not_subsingleton_iff] at hnotSub
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hnotSub
    obtain ⟨u, v, huv, hIoo⟩ : ∃ u v : RV0 Oc, u < v ∧ Set.Ioo u v ⊆ S := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨u₁, u₂, hlt, fun t ht => ?_⟩
        rw [hS_eq]; exact Set.mem_iUnion.mpr ⟨idx, (hC idx).out hu₁ hu₂ ⟨ht.1.le, ht.2.le⟩⟩
      · refine ⟨u₂, u₁, hgt, fun t ht => ?_⟩
        rw [hS_eq]; exact Set.mem_iUnion.mpr ⟨idx, (hC idx).out hu₂ hu₁ ⟨ht.1.le, ht.2.le⟩⟩
    -- Transfer existence of an open RV interval inside a fiber down to Md
    let VarQUV : TCsort → Type 0 := SumVariables Base (RVVariables (Fin 2))
    let VarT : TCsort → Type 0 := RVVariables (Fin 1)
    let P1 : TCsort → Type 0 := fun s => Sd.carrier s ⊕ VarQUV s
    let P2 : TCsort → Type 0 := fun s => P1 s ⊕ VarT s
    let P3 : TCsort → Type 0 := fun s => P2 s ⊕ RVVariables I s
    let reR : ∀ s, Sd.carrier s ⊕ SumVariables Base (RVVariables I) s → P3 s
      | s, .inl b => .inl (.inl (.inl b))
      | s, .inr (.inl v) => .inl (.inl (.inr (.inl v)))
      | .vf, .inr (.inr v) => v.elim
      | .rv, .inr (.inr i) => .inr i
    let termU1 : SortedTerm L E P1 .rv := .var (s := .rv) (.inr (.inr (0 : Fin 2)))
    let termV1 : SortedTerm L E P1 .rv := .var (s := .rv) (.inr (.inr (1 : Fin 2)))
    let termU2 : SortedTerm L E P2 .rv := .var (s := .rv) (.inl (.inr (.inr (0 : Fin 2))))
    let termV2 : SortedTerm L E P2 .rv := .var (s := .rv) (.inl (.inr (.inr (1 : Fin 2))))
    let termT2 : SortedTerm L E P2 .rv := .var (s := .rv) (.inr (0 : Fin 1))
    let termT3 : SortedTerm L E P3 .rv := .var (s := .rv) (.inl (.inr (0 : Fin 1)))
    let termRj : SortedTerm L E P3 .rv := .var (s := .rv) (.inr j)
    let χ : SortedFormula L E (fun s => Sd.carrier s) :=
      exOverVar (P := fun s => Sd.carrier s) (Var := VarQUV)
        ((rvLTFormula termU1 termV1).conjunction
          (allOverVar (P := P1) (Var := VarT)
            (((rvLTFormula termU2 termT2).conjunction (rvLTFormula termT2 termV2)).imp
              (exOverVar (P := P2) (Var := RVVariables I)
                ((φ.relabel reR).conjunction (SortedFormula.equal termRj termT3))))))
    have hMc : χ.realize Mc (e.mapAssignment (fun s => Subtype.val)) := by
      simp only [χ, realize_exOverVar, SortedFormula.realize_conjunction, realize_allOverVar,
        SortedFormula.realize, realize_rvLTFormula Oc hOc Pc, SortedFormula.realize_relabel]
      refine ⟨mkPairAssign q (mkRVAssign ![u, v]), huv, fun vt ht => ?_⟩
      obtain ⟨r, hr, hrj⟩ := hIoo ⟨ht.1, ht.2⟩
      refine ⟨mkRVAssign r, ?_, hrj⟩
      dsimp only [φ]
      rw [mapFormulaBToSd, SortedFormula.realize_relabel]
      have hassign : (fun s => (Sum.elim (Sum.elim (Sum.elim
          (e.mapAssignment (fun t (p : Sd.carrier t) => p.val) s)
          (mkPairAssign q (mkRVAssign ![u, v]) s)) (vt s)) (mkRVAssign r s) ∘ reR s) ∘
          Sum.map (baseEquiv Sd e s).symm id) =
          fun s => Sum.elim Subtype.val (mkPairAssign q (mkRVAssign r) s) := by
        funext s x; cases s with
        | vf =>
          rcases x with b | (v | i)
          · exact baseEquiv_symm_val Sd e .vf b
          · rfl
          · exact i.elim
        | rv =>
          rcases x with b | (v | i)
          · exact baseEquiv_symm_val Sd e .rv b
          · rfl
          · rfl
      rw [hassign]
      exact (hψ _).mp hr
    have hMd := (helem χ (fun s => Subtype.val)).mpr hMc
    simp only [χ, realize_exOverVar, SortedFormula.realize_conjunction, realize_allOverVar,
      SortedFormula.realize, realize_rvLTFormula O hO P, SortedFormula.realize_relabel] at hMd
    obtain ⟨quv, huv_d, hbox_d⟩ := hMd
    let q_d : SortedAssignment (CanonicalSort O) Base := fun s v => quv s (.inl v)
    let u_d : RV0 O := quv .rv (.inr 0)
    let v_d : RV0 O := quv .rv (.inr 1)
    letI : LinearOrder (RV0 O) := rvLinearOrder O hO
    haveI : DenselyOrdered (RV0 O) := rv_denselyOrdered O hO
    have hIoo_sub : Set.Ioo u_d v_d ⊆
        (fun r : I → RV0 O => r j) '' {r | mkPairAssign q_d (mkRVAssign r) ∈ resSet e R} := by
      intro t ht
      obtain ⟨vr, hmem, hrj⟩ := hbox_d (mkRVAssign ![t]) ⟨ht.1, ht.2⟩
      have hassign : (fun s => Sum.elim (Sum.elim (Sum.elim Subtype.val (quv s))
          (mkRVAssign ![t] s)) (vr s) ∘ reR s) =
          fun s => Sum.elim Subtype.val (mkPairAssign q_d (mkRVAssign (vr .rv)) s) := by
        funext s x; cases s with
        | vf => rcases x with b | (v | i) <;> (first | rfl | exact i.elim)
        | rv => rcases x with b | (v | i) <;> rfl
      rw [hassign] at hmem
      dsimp only [φ] at hmem
      rw [realize_mapFormulaBToSd Sd e helem] at hmem
      exact ⟨vr .rv, (hψ _).mpr hmem, hrj⟩
    exact (infinite_Ioo_of_denselyOrdered huv_d)
      (((hMdFin q_d).image (fun r : I → RV0 O => r j)).subset hIoo_sub)
  · intro hMcFin q
    have hinj : Function.Injective (fun r : I → RV0 O => e.toEmbedding .rv ∘ r) := by
      intro r₁ r₂ h; funext i; exact (e.toEmbedding .rv).injective (congrFun h i)
    have hsub : (fun r : I → RV0 O => e.toEmbedding .rv ∘ r) ''
        {r : I → RV0 O | mkPairAssign q (mkRVAssign r) ∈ resSet e R} ⊆
        {r : I → RV0 Oc | mkPairAssign (e.mapAssignment q) (mkRVAssign r) ∈ R} := by
      rintro _ ⟨r, hr, rfl⟩
      have hpair : mkPairAssign (e.mapAssignment q) (mkRVAssign (e.toEmbedding .rv ∘ r)) =
          e.mapAssignment (mkPairAssign q (mkRVAssign r)) := by
        funext s x; cases s with
        | vf => rcases x with v | i <;> (first | rfl | exact i.elim)
        | rv => cases x <;> rfl
      change mkPairAssign (e.mapAssignment q) (mkRVAssign (e.toEmbedding .rv ∘ r)) ∈ R
      rw [hpair]; exact hr
    exact Set.Finite.of_finite_image ((hMcFin (e.mapAssignment q)).subset hsub) hinj.injOn

/-- Transfer of `FieldObject.finiteFibers` under restriction. -/
theorem fieldObject_finiteFibers_res_iff
    (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    (weakRV : ∀ U : Set (RV0 Oc),
      SortedDefinableOver Mc (topSubstructure Mc).carrier
        {x : labelAssignment 1 (CanonicalSort Oc) | x .rv 0 ∈ U} →
      letI := rvLinearOrder Oc hOc
      FiniteConvexUnion U)
    {n m : ℕ}
    {E' : Set (SortedAssignment (CanonicalSort Oc) (MixedVariables n (Fin m)))}
    (hE : SortedDefinableOver Mc (imageBase Sd e).carrier E') :
    (∀ b : Fin n → K, {r : Fin m → RV0 O | (b, r) ∈ mixedTuple '' resSet e E'}.Finite) ↔
    (∀ b : Fin n → A, {r : Fin m → RV0 Oc | (b, r) ∈ mixedTuple '' E'}.Finite) := by
  let Base : TCsort → Type 0
    | .vf => Fin n
    | .rv => PEmpty
  let r : ∀ s, MixedVariables n (Fin m) s → SumVariables Base (RVVariables (Fin m)) s
    | .vf => Sum.inl
    | .rv => Sum.inr
  let R : Set (SortedAssignment (CanonicalSort Oc) (SumVariables Base (RVVariables (Fin m)))) :=
    {w | (fun s => w s ∘ r s) ∈ E'}
  have hR : SortedDefinableOver Mc (imageBase Sd e).carrier R := hE.pullback_relabel r
  have h := finite_rv_fibers_res_iff Sd e helem weakRV hR
  constructor
  · intro hd b
    let q : SortedAssignment (CanonicalSort Oc) Base
      | .vf => b
      | .rv => PEmpty.elim
    have hMd : ∀ q' : SortedAssignment (CanonicalSort O) Base,
        {t : Fin m → RV0 O | mkPairAssign q' (mkRVAssign t) ∈ resSet e R}.Finite := by
      intro q'
      convert hd (q' .vf) using 1
      ext t
      change (fun s => e.mapAssignment (mkPairAssign q' (mkRVAssign t)) s ∘ r s) ∈ E' ↔
        (q' .vf, t) ∈ mixedTuple '' resSet e E'
      rw [mem_mixedTuple_iff]
      have hEq : (fun s => e.mapAssignment (mkPairAssign q' (mkRVAssign t)) s ∘ r s) =
          e.mapAssignment (mkMixedAssign (q' .vf) t) := by
        funext s i; cases s <;> rfl
      rw [hEq]; rfl
    convert h.mp hMd q using 1
    ext t
    change (b, t) ∈ mixedTuple '' E' ↔ (fun s => mkPairAssign q (mkRVAssign t) s ∘ r s) ∈ E'
    rw [mem_mixedTuple_iff]
    have hEq : (fun s => mkPairAssign q (mkRVAssign t) s ∘ r s) = mkMixedAssign b t := by
      funext s i; cases s <;> rfl
    rw [hEq]
  · intro hc b
    let q : SortedAssignment (CanonicalSort O) Base
      | .vf => b
      | .rv => PEmpty.elim
    have hMc : ∀ q' : SortedAssignment (CanonicalSort Oc) Base,
        {t : Fin m → RV0 Oc | mkPairAssign q' (mkRVAssign t) ∈ R}.Finite := by
      intro q'
      convert hc (q' .vf) using 1
      ext t
      change (fun s => mkPairAssign q' (mkRVAssign t) s ∘ r s) ∈ E' ↔
        (q' .vf, t) ∈ mixedTuple '' E'
      rw [mem_mixedTuple_iff]
      have hEq : (fun s => mkPairAssign q' (mkRVAssign t) s ∘ r s) = mkMixedAssign (q' .vf) t := by
        funext s i; cases s <;> rfl
      rw [hEq]
    convert h.mpr hMc q using 1
    ext t
    change (b, t) ∈ mixedTuple '' resSet e E' ↔
      (fun s => e.mapAssignment (mkPairAssign q (mkRVAssign t)) s ∘ r s) ∈ E'
    rw [mem_mixedTuple_iff]
    have hEq : (fun s => e.mapAssignment (mkPairAssign q (mkRVAssign t)) s ∘ r s) =
        e.mapAssignment (mkMixedAssign b t) := by
      funext s i; cases s <;> rfl
    rw [hEq]; rfl

/-- Transfer of `RVObject.finiteFibers` under restriction. -/
theorem rvObject_finiteFibers_res_iff
    (Sd : SortedSubstructure Md) (e : SortedEmbedding Md Mc)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
      (v : SortedAssignment (CanonicalSort O) Q),
      φ.realize Md v ↔ φ.realize Mc (e.mapAssignment v))
    (weakRV : ∀ U : Set (RV0 Oc),
      SortedDefinableOver Mc (topSubstructure Mc).carrier
        {x : labelAssignment 1 (CanonicalSort Oc) | x .rv 0 ∈ U} →
      letI := rvLinearOrder Oc hOc
      FiniteConvexUnion U)
    {m k : ℕ} {U : Set (Fin m → RV0 Oc)}
    (label : U → Fin k → RV0 Oc)
    (hgraph : SortedDefinableOver Mc (imageBase Sd e).carrier (rvGraph label)) :
    (∀ y : Fin k → RV0 O, (resRVMap Sd e helem label hgraph ⁻¹' {y}).Finite) ↔
    (∀ y : Fin k → RV0 Oc, (label ⁻¹' {y}).Finite) := by
  let r : ∀ s, RVVariables (Fin m ⊕ Fin k) s →
      SumVariables (RVVariables (Fin k)) (RVVariables (Fin m)) s
    | .vf => PEmpty.elim
    | .rv => Sum.swap
  let R : Set (SortedAssignment (CanonicalSort Oc)
      (SumVariables (RVVariables (Fin k)) (RVVariables (Fin m)))) :=
    {w | (fun s => w s ∘ r s) ∈ rvGraph label}
  have hR : SortedDefinableOver Mc (imageBase Sd e).carrier R := hgraph.pullback_relabel r
  have h := finite_rv_fibers_res_iff Sd e helem weakRV hR
  have hMdFib (y : Fin k → RV0 O) :
      {t : Fin m → RV0 O | mkPairAssign (mkRVAssign y) (mkRVAssign t) ∈ resSet e R} =
        Subtype.val '' (resRVMap Sd e helem label hgraph ⁻¹' {y}) := by
    ext t
    have hEq : (fun s => e.mapAssignment (mkPairAssign (mkRVAssign y) (mkRVAssign t)) s ∘ r s) =
        e.mapAssignment (mkRVAssign (Sum.elim t y)) := by
      funext s x; cases s with
      | vf => exact x.elim
      | rv => cases x <;> rfl
    change (fun s => e.mapAssignment (mkPairAssign (mkRVAssign y) (mkRVAssign t)) s ∘ r s) ∈
        rvGraph label ↔ _
    rw [hEq]
    constructor
    · rintro ⟨u, hu, hlab⟩
      have hu' : u.val = e.toEmbedding .rv ∘ t := hu
      have ht : t ∈ resRVSet e U := by
        change e.toEmbedding .rv ∘ t ∈ U
        rw [← hu']; exact u.property
      refine ⟨⟨t, ht⟩, ?_, rfl⟩
      change resRVMap Sd e helem label hgraph ⟨t, ht⟩ = y
      funext j
      apply (e.toEmbedding .rv).injective
      change (e.toEmbedding .rv ∘ resRVMap Sd e helem label hgraph ⟨t, ht⟩) j = _
      rw [resRVMap_spec Sd e helem label hgraph]
      have huEq : (⟨e.toEmbedding .rv ∘ t, ht⟩ : U) = u := Subtype.ext hu'.symm
      rw [huEq, hlab]; rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨e.toEmbedding .rv ∘ x.val, x.property⟩, rfl, ?_⟩
      rw [← resRVMap_spec Sd e helem label hgraph x, show resRVMap Sd e helem label hgraph x = y from hx]
      rfl
  have hMcFib (y : Fin k → RV0 Oc) :
      {t : Fin m → RV0 Oc | mkPairAssign (mkRVAssign y) (mkRVAssign t) ∈ R} =
        Subtype.val '' (label ⁻¹' {y}) := by
    ext t
    have hEq : (fun s => mkPairAssign (mkRVAssign (Z := CanonicalSort Oc) y)
        (mkRVAssign (Z := CanonicalSort Oc) t) s ∘ r s) =
        mkRVAssign (Z := CanonicalSort Oc) (Sum.elim t y) := by
      funext s x; cases s with
      | vf => exact x.elim
      | rv => cases x <;> rfl
    change (fun s => mkPairAssign (mkRVAssign (Z := CanonicalSort Oc) y)
        (mkRVAssign (Z := CanonicalSort Oc) t) s ∘ r s) ∈ rvGraph label ↔ _
    rw [hEq]
    constructor
    · rintro ⟨u, hu, hlab⟩
      exact ⟨u, hlab, hu⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, rfl, hu⟩
  constructor
  · intro hd y
    have hMd : ∀ q : SortedAssignment (CanonicalSort O) (RVVariables (Fin k)),
        {t : Fin m → RV0 O | mkPairAssign q (mkRVAssign t) ∈ resSet e R}.Finite := by
      intro q
      have hq : q = mkRVAssign (q .rv) := by
        funext s i; cases s with | vf => exact i.elim | rv => rfl
      rw [hq, hMdFib]
      exact (hd (q .rv)).image Subtype.val
    have hMc := h.mp hMd (mkRVAssign y)
    rw [hMcFib] at hMc
    exact hMc.of_finite_image Subtype.val_injective.injOn
  · intro hc y
    have hMc : ∀ q : SortedAssignment (CanonicalSort Oc) (RVVariables (Fin k)),
        {t : Fin m → RV0 Oc | mkPairAssign q (mkRVAssign t) ∈ R}.Finite := by
      intro q
      have hq : q = mkRVAssign (q .rv) := by
        funext s i; cases s with | vf => exact i.elim | rv => rfl
      rw [hq, hMcFib]
      exact (hc (q .rv)).image Subtype.val
    have hMd := h.mpr hMc (mkRVAssign y)
    rw [hMdFib] at hMd
    exact hMd.of_finite_image Subtype.val_injective.injOn

end FiniteFibersTransfer

/-! #### Part 4E: Object bijections, morphism functoriality, and all 7 category equivalences
between `(Md, Sd)` and `(Mc, B)` -/

section ElementaryCategories

variable {L : FirstOrder.Language.{0, 0}} {E : Type 0}
variable {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.Structure K]
  {O : ValuationSubring K} [L.Structure (Residue O)] {hO : IsOrderConvex O}
  {P : E → RV0 O → RV0 O}
variable {A : Type 0} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
  [TopologicalSpace A] [OrderTopology A] [L.Structure A]
  {Oc : ValuationSubring A} [L.Structure (Residue Oc)] {hOc : IsOrderConvex Oc}
  {Pc : E → RV0 Oc → RV0 Oc}

local notation "Md" => canonicalStructure (L := L) O hO P
local notation "Mc" => canonicalStructure (L := L) Oc hOc Pc

/-! ##### Helper set-congruence bijections and morphism functoriality -/

private def setOfEq {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun x := ⟨x.val, h.symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def mixedDefBijSetCongr {Z : TCsort → Type 0}
    (M : SortedStructure L E Z) (S : SortedSubstructure M)
    {V : TCsort → Type 0} [Finite (V .vf)] [Finite (V .rv)]
    {D₁ D₂ : Set (SortedAssignment Z V)}
    (hD₁ : SortedDefinableOver M S.carrier D₁) (hEq : D₁ = D₂) :
    MixedDefBij M S D₁ D₂ where
  equiv := setOfEq hEq
  graph := by subst hEq; exact (MixedDefBij.refl M S hD₁).graph

private def rvDefBijSetCongr {Z : TCsort → Type 0}
    (M : SortedStructure L E Z) (S : SortedSubstructure M)
    {I : Type} [Finite I] {U₁ U₂ : Set (I → Z .rv)}
    (hU₁ : isRVSet M S U₁) (hEq : U₁ = U₂) :
    RVDefBij M S U₁ U₂ where
  equiv := setOfEq hEq
  graph := by subst hEq; exact (RVDefBij.refl M S hU₁).graph

section MorphismLaws

variable (Sd : SortedSubstructure (canonicalStructure (L := L) O hO P))
  (e : SortedEmbedding (canonicalStructure (L := L) O hO P) (canonicalStructure (L := L) Oc hOc Pc))
variable (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
  (v : SortedAssignment (CanonicalSort O) Q),
  φ.realize (canonicalStructure (L := L) O hO P) v ↔
    φ.realize (canonicalStructure (L := L) Oc hOc Pc) (e.mapAssignment v))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resMixedDefBij_injective {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {E₁ : Set (SortedAssignment (CanonicalSort Oc) V)}
    {E₂ : Set (SortedAssignment (CanonicalSort Oc) W)}
    {f g : MixedDefBij Mc (imageBase Sd e) E₁ E₂}
    (h : resMixedDefBij Sd e helem f = resMixedDefBij Sd e helem g) : f = g := by
  have hres : resSet e {w : SortedAssignment (CanonicalSort Oc) (SumVariables V W) |
      ∃ ha : (fun s => w s ∘ Sum.inl) ∈ E₁,
        (f.equiv ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr} =
      resSet e {w : SortedAssignment (CanonicalSort Oc) (SumVariables V W) |
      ∃ ha : (fun s => w s ∘ Sum.inl) ∈ E₁,
        (g.equiv ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr} := by
    ext w
    change (∃ ha : (fun s => w s ∘ Sum.inl) ∈ resSet e E₁,
        (f.equiv ⟨e.mapAssignment (fun s => w s ∘ Sum.inl), ha⟩).val =
          e.mapAssignment (fun s => w s ∘ Sum.inr)) ↔
      ∃ ha : (fun s => w s ∘ Sum.inl) ∈ resSet e E₁,
        (g.equiv ⟨e.mapAssignment (fun s => w s ∘ Sum.inl), ha⟩).val =
          e.mapAssignment (fun s => w s ∘ Sum.inr)
    constructor
    · rintro ⟨ha, hf⟩
      refine ⟨ha, ?_⟩
      have h1 := resMixedDefBij_apply Sd e helem f ⟨fun s => w s ∘ Sum.inl, ha⟩
      have h2 := resMixedDefBij_apply Sd e helem g ⟨fun s => w s ∘ Sum.inl, ha⟩
      rw [h] at h1
      exact h2.symm.trans (h1.trans hf)
    · rintro ⟨ha, hg⟩
      refine ⟨ha, ?_⟩
      have h1 := resMixedDefBij_apply Sd e helem f ⟨fun s => w s ∘ Sum.inl, ha⟩
      have h2 := resMixedDefBij_apply Sd e helem g ⟨fun s => w s ∘ Sum.inl, ha⟩
      rw [h] at h1
      exact h1.symm.trans (h2.trans hg)
  have hG := eq_of_resSet_eq Sd e helem f.graph g.graph hres
  apply MixedDefBij.ext; intro x
  have hx : mkPairAssign x.val (f.equiv x).val ∈
      {w : SortedAssignment (CanonicalSort Oc) (SumVariables V W) |
        ∃ ha : (fun s => w s ∘ Sum.inl) ∈ E₁,
          (g.equiv ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr} := by
    rw [← hG]
    exact ⟨x.property, rfl⟩
  obtain ⟨_, hgx⟩ := hx
  exact Subtype.ext hgx.symm

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resMixedDefBij_id {V : TCsort → Type 0} [Finite (V .vf)] [Finite (V .rv)]
    {E₁ : Set (SortedAssignment (CanonicalSort Oc) V)}
    (h₁ : SortedDefinableOver Mc (imageBase Sd e).carrier E₁) :
    resMixedDefBij Sd e helem (MixedDefBij.refl Mc (imageBase Sd e) h₁) =
      MixedDefBij.refl Md Sd (resSet_definable Sd e helem h₁) := by
  apply MixedDefBij.ext; intro x
  apply Subtype.ext; apply mapAssignment_injective e
  exact resMixedDefBij_apply Sd e helem (MixedDefBij.refl Mc (imageBase Sd e) h₁) x

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resMixedDefBij_comp {V W U : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    [Finite (U .vf)] [Finite (U .rv)]
    {E₁ : Set (SortedAssignment (CanonicalSort Oc) V)}
    {E₂ : Set (SortedAssignment (CanonicalSort Oc) W)}
    {E₃ : Set (SortedAssignment (CanonicalSort Oc) U)}
    (f : MixedDefBij Mc (imageBase Sd e) E₁ E₂)
    (g : MixedDefBij Mc (imageBase Sd e) E₂ E₃) :
    resMixedDefBij Sd e helem (f.trans Mc (imageBase Sd e) g) =
      (resMixedDefBij Sd e helem f).trans Md Sd (resMixedDefBij Sd e helem g) := by
  apply MixedDefBij.ext; intro x
  apply Subtype.ext; apply mapAssignment_injective e
  rw [resMixedDefBij_apply Sd e helem (f.trans Mc (imageBase Sd e) g) x]
  change (g.equiv (f.equiv ⟨e.mapAssignment x.val, x.property⟩)).val =
    e.mapAssignment ((resMixedDefBij Sd e helem g).equiv ((resMixedDefBij Sd e helem f).equiv x)).val
  rw [resMixedDefBij_apply Sd e helem g]
  congr 1; congr 1; apply Subtype.ext
  exact (resMixedDefBij_apply Sd e helem f x).symm

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resMixedDefBij_extMixedDefBij_val {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {D₁ : Set (SortedAssignment (CanonicalSort O) V)}
    {D₂ : Set (SortedAssignment (CanonicalSort O) W)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) (h₂ : SortedDefinableOver Md Sd.carrier D₂)
    (f : MixedDefBij Md Sd D₁ D₂) (x : resSet e (extSet Sd e h₁)) :
    ((resMixedDefBij Sd e helem (extMixedDefBij Sd e helem h₁ h₂ f)).equiv x).val =
      (f.equiv (setOfEq (resSet_extSet Sd e helem h₁) x)).val := by
  apply mapAssignment_injective e
  rw [resMixedDefBij_apply Sd e helem]
  exact extMixedDefBij_apply_map Sd e helem h₁ h₂ f
    (setOfEq (resSet_extSet Sd e helem h₁) x)

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem extMixedDefBij_id {V : TCsort → Type 0} [Finite (V .vf)] [Finite (V .rv)]
    {D₁ : Set (SortedAssignment (CanonicalSort O) V)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁) :
    extMixedDefBij Sd e helem h₁ h₁ (MixedDefBij.refl Md Sd h₁) =
      MixedDefBij.refl Mc (imageBase Sd e) (extSet_definable Sd e h₁) := by
  apply resMixedDefBij_injective Sd e helem
  rw [resMixedDefBij_id Sd e helem]
  apply MixedDefBij.ext; intro x
  apply Subtype.ext
  exact resMixedDefBij_extMixedDefBij_val Sd e helem h₁ h₁ (MixedDefBij.refl Md Sd h₁) x

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem extMixedDefBij_comp {V W U : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    [Finite (U .vf)] [Finite (U .rv)]
    {D₁ : Set (SortedAssignment (CanonicalSort O) V)}
    {D₂ : Set (SortedAssignment (CanonicalSort O) W)}
    {D₃ : Set (SortedAssignment (CanonicalSort O) U)}
    (h₁ : SortedDefinableOver Md Sd.carrier D₁)
    (h₂ : SortedDefinableOver Md Sd.carrier D₂)
    (h₃ : SortedDefinableOver Md Sd.carrier D₃)
    (f : MixedDefBij Md Sd D₁ D₂) (g : MixedDefBij Md Sd D₂ D₃) :
    extMixedDefBij Sd e helem h₁ h₃ (f.trans Md Sd g) =
      (extMixedDefBij Sd e helem h₁ h₂ f).trans Mc (imageBase Sd e)
        (extMixedDefBij Sd e helem h₂ h₃ g) := by
  apply resMixedDefBij_injective Sd e helem
  rw [resMixedDefBij_comp Sd e helem]
  apply MixedDefBij.ext; intro x
  apply Subtype.ext
  rw [resMixedDefBij_extMixedDefBij_val Sd e helem h₁ h₃ (f.trans Md Sd g) x]
  change (g.equiv (f.equiv (setOfEq (resSet_extSet Sd e helem h₁) x))).val =
    ((resMixedDefBij Sd e helem (extMixedDefBij Sd e helem h₂ h₃ g)).equiv
      ((resMixedDefBij Sd e helem (extMixedDefBij Sd e helem h₁ h₂ f)).equiv x)).val
  rw [resMixedDefBij_extMixedDefBij_val Sd e helem h₂ h₃ g]
  congr 1; congr 1; apply Subtype.ext
  exact (resMixedDefBij_extMixedDefBij_val Sd e helem h₁ h₂ f x).symm

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resRVDefBij_injective {I J : Type} [Finite I] [Finite J]
    {U : Set (I → RV0 Oc)} {V : Set (J → RV0 Oc)}
    {f g : RVDefBij Mc (imageBase Sd e) U V}
    (h : resRVDefBij Sd e helem f = resRVDefBij Sd e helem g) : f = g := by
  have hres : resSet e (rvGraph (fun x => (f.equiv x).val)) =
      resSet e (rvGraph (fun x => (g.equiv x).val)) := by
    ext w
    change (∃ x : U, x.val = e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl) ∧
        (f.equiv x).val = e.toEmbedding .rv ∘ (w .rv ∘ Sum.inr)) ↔
      ∃ x : U, x.val = e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl) ∧
        (g.equiv x).val = e.toEmbedding .rv ∘ (w .rv ∘ Sum.inr)
    constructor
    · rintro ⟨x, hx, hfx⟩
      have hmem : w .rv ∘ Sum.inl ∈ resRVSet e U := by
        change e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl) ∈ U
        rw [← hx]; exact x.property
      have hxEq : (⟨e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl), hmem⟩ : U) = x := Subtype.ext hx.symm
      refine ⟨x, hx, ?_⟩
      have h1 := resRVDefBij_apply Sd e helem f ⟨w .rv ∘ Sum.inl, hmem⟩
      have h2 := resRVDefBij_apply Sd e helem g ⟨w .rv ∘ Sum.inl, hmem⟩
      rw [h] at h1
      rw [← hxEq, ← h2, h1, hxEq, hfx]
    · rintro ⟨x, hx, hgx⟩
      have hmem : w .rv ∘ Sum.inl ∈ resRVSet e U := by
        change e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl) ∈ U
        rw [← hx]; exact x.property
      have hxEq : (⟨e.toEmbedding .rv ∘ (w .rv ∘ Sum.inl), hmem⟩ : U) = x := Subtype.ext hx.symm
      refine ⟨x, hx, ?_⟩
      have h1 := resRVDefBij_apply Sd e helem f ⟨w .rv ∘ Sum.inl, hmem⟩
      have h2 := resRVDefBij_apply Sd e helem g ⟨w .rv ∘ Sum.inl, hmem⟩
      rw [h] at h1
      rw [← hxEq, ← h1, h2, hxEq, hgx]
  have hG := eq_of_resSet_eq Sd e helem f.graph g.graph hres
  apply RVDefBij.ext; intro x
  have hx : mkRVAssign (Z := CanonicalSort Oc) (Sum.elim x.val (f.equiv x).val) ∈
      rvGraph (fun y => (g.equiv y).val) := by
    rw [← hG]
    exact ⟨x, rfl, rfl⟩
  obtain ⟨y, hy, hgy⟩ := hx
  have hyEq : y = x := Subtype.ext hy
  rw [hyEq] at hgy
  exact Subtype.ext hgy.symm

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resRVDefBij_id {I : Type} [Finite I] {U : Set (I → RV0 Oc)}
    (hU : isRVSet Mc (imageBase Sd e) U) :
    resRVDefBij Sd e helem (RVDefBij.refl Mc (imageBase Sd e) hU) =
      RVDefBij.refl Md Sd (resRVSet_definable Sd e helem hU) := by
  apply RVDefBij.ext; intro x
  apply Subtype.ext; funext i
  apply (e.toEmbedding .rv).injective
  exact congrFun (resRVDefBij_apply Sd e helem (RVDefBij.refl Mc (imageBase Sd e) hU) x) i

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resRVDefBij_comp {I J K' : Type} [Finite I] [Finite J] [Finite K']
    {U : Set (I → RV0 Oc)} {V : Set (J → RV0 Oc)} {W : Set (K' → RV0 Oc)}
    (f : RVDefBij Mc (imageBase Sd e) U V) (g : RVDefBij Mc (imageBase Sd e) V W) :
    resRVDefBij Sd e helem (f.trans Mc (imageBase Sd e) g) =
      (resRVDefBij Sd e helem f).trans Md Sd (resRVDefBij Sd e helem g) := by
  apply RVDefBij.ext; intro x
  apply Subtype.ext; funext i
  apply (e.toEmbedding .rv).injective
  have h1 := resRVDefBij_apply Sd e helem (f.trans Mc (imageBase Sd e) g) x
  have h2 := resRVDefBij_apply Sd e helem g ((resRVDefBij Sd e helem f).equiv x)
  have h3 := resRVDefBij_apply Sd e helem f x
  have hArg : (⟨e.toEmbedding .rv ∘ ((resRVDefBij Sd e helem f).equiv x).val,
      ((resRVDefBij Sd e helem f).equiv x).property⟩ : V) =
      f.equiv ⟨e.toEmbedding .rv ∘ x.val, x.property⟩ := Subtype.ext h3
  rw [hArg] at h2
  exact congrFun (h1.trans h2.symm) i

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resRVDefBij_extRVDefBij_val {I J : Type} [Finite I] [Finite J]
    {U : Set (I → RV0 O)} {V : Set (J → RV0 O)}
    (hU : isRVSet Md Sd U) (hV : isRVSet Md Sd V)
    (f : RVDefBij Md Sd U V) (x : resRVSet e (extRVSet Sd e hU)) :
    ((resRVDefBij Sd e helem (extRVDefBij Sd e helem hU hV f)).equiv x).val =
      (f.equiv (setOfEq (resRVSet_extRVSet Sd e helem hU) x)).val := by
  funext i; apply (e.toEmbedding .rv).injective
  have h1 := resRVDefBij_apply Sd e helem (extRVDefBij Sd e helem hU hV f) x
  have h2 := extRVDefBij_apply_map Sd e helem hU hV f
    (setOfEq (resRVSet_extRVSet Sd e helem hU) x)
  exact congrFun (h1.trans h2) i

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem extRVDefBij_id {I : Type} [Finite I] {U : Set (I → RV0 O)}
    (hU : isRVSet Md Sd U) :
    extRVDefBij Sd e helem hU hU (RVDefBij.refl Md Sd hU) =
      RVDefBij.refl Mc (imageBase Sd e) (extRVSet_definable Sd e hU) := by
  apply resRVDefBij_injective Sd e helem
  rw [resRVDefBij_id Sd e helem]
  apply RVDefBij.ext; intro x
  apply Subtype.ext
  exact resRVDefBij_extRVDefBij_val Sd e helem hU hU (RVDefBij.refl Md Sd hU) x

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem extRVDefBij_comp {I J K' : Type} [Finite I] [Finite J] [Finite K']
    {U : Set (I → RV0 O)} {V : Set (J → RV0 O)} {W : Set (K' → RV0 O)}
    (hU : isRVSet Md Sd U) (hV : isRVSet Md Sd V) (hW : isRVSet Md Sd W)
    (f : RVDefBij Md Sd U V) (g : RVDefBij Md Sd V W) :
    extRVDefBij Sd e helem hU hW (f.trans Md Sd g) =
      (extRVDefBij Sd e helem hU hV f).trans Mc (imageBase Sd e)
        (extRVDefBij Sd e helem hV hW g) := by
  apply resRVDefBij_injective Sd e helem
  rw [resRVDefBij_comp Sd e helem]
  apply RVDefBij.ext; intro x
  apply Subtype.ext
  rw [resRVDefBij_extRVDefBij_val Sd e helem hU hW (f.trans Md Sd g) x]
  change (g.equiv (f.equiv (setOfEq (resRVSet_extRVSet Sd e helem hU) x))).val =
    ((resRVDefBij Sd e helem (extRVDefBij Sd e helem hV hW g)).equiv
      ((resRVDefBij Sd e helem (extRVDefBij Sd e helem hU hV f)).equiv x)).val
  rw [resRVDefBij_extRVDefBij_val Sd e helem hV hW g]
  congr 1; congr 1; apply Subtype.ext
  exact (resRVDefBij_extRVDefBij_val Sd e helem hU hV f x).symm

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resRVFamilyDefBij_injective {F₁ F₂ : RVFamily Mc (imageBase Sd e)}
    {f g : RVFamilyDefBij Mc (imageBase Sd e) F₁ F₂}
    (h : resRVFamilyDefBij Sd e helem f = resRVFamilyDefBij Sd e helem g) : f = g := by
  haveI := F₁.finiteCoord; haveI := F₂.finiteCoord
  have hpiece : ∀ i j, RVFamily.graphPiece F₁ F₂ f.equiv i j =
      RVFamily.graphPiece F₁ F₂ g.equiv i j := by
    intro i j
    apply eq_of_resRVSet_eq Sd e helem (f.graph i j) (g.graph i j)
    ext w
    constructor
    · rintro ⟨x, y, hx, hy, hfeq⟩
      have hx' : x.val = e.toEmbedding .rv ∘ (w ∘ Sum.inl) := hx
      have hy' : y.val = e.toEmbedding .rv ∘ (w ∘ Sum.inr) := hy
      have hwx : w ∘ Sum.inl ∈ resRVSet e (F₁.piece i) := by
        change e.toEmbedding .rv ∘ (w ∘ Sum.inl) ∈ F₁.piece i
        rw [← hx']; exact x.property
      have hxEq : (⟨e.toEmbedding .rv ∘ (w ∘ Sum.inl), hwx⟩ : F₁.piece i) = x := Subtype.ext hx'.symm
      have h1 := resRVFamilyDefBij_apply Sd e helem f ⟨i, ⟨w ∘ Sum.inl, hwx⟩⟩
      have h2 := resRVFamilyDefBij_apply Sd e helem g ⟨i, ⟨w ∘ Sum.inl, hwx⟩⟩
      rw [h] at h1
      refine ⟨x, y, hx, hy, ?_⟩
      rw [← hxEq, ← h2, h1, hxEq, hfeq]
    · rintro ⟨x, y, hx, hy, hgeq⟩
      have hx' : x.val = e.toEmbedding .rv ∘ (w ∘ Sum.inl) := hx
      have hy' : y.val = e.toEmbedding .rv ∘ (w ∘ Sum.inr) := hy
      have hwx : w ∘ Sum.inl ∈ resRVSet e (F₁.piece i) := by
        change e.toEmbedding .rv ∘ (w ∘ Sum.inl) ∈ F₁.piece i
        rw [← hx']; exact x.property
      have hxEq : (⟨e.toEmbedding .rv ∘ (w ∘ Sum.inl), hwx⟩ : F₁.piece i) = x := Subtype.ext hx'.symm
      have h1 := resRVFamilyDefBij_apply Sd e helem f ⟨i, ⟨w ∘ Sum.inl, hwx⟩⟩
      have h2 := resRVFamilyDefBij_apply Sd e helem g ⟨i, ⟨w ∘ Sum.inl, hwx⟩⟩
      rw [h] at h1
      refine ⟨x, y, hx, hy, ?_⟩
      rw [← hxEq, ← h1, h2, hxEq, hgeq]
  apply RVFamilyDefBij.ext; rintro ⟨i, x⟩
  have hmem : Sum.elim x.val (f.equiv ⟨i, x⟩).2.val ∈
      RVFamily.graphPiece F₁ F₂ g.equiv i (f.equiv ⟨i, x⟩).1 := by
    rw [← hpiece i (f.equiv ⟨i, x⟩).1]
    exact ⟨x, (f.equiv ⟨i, x⟩).2, rfl, rfl, (Sigma.eta (f.equiv ⟨i, x⟩)).symm⟩
  obtain ⟨x', y', hx', hy', hgeq⟩ := hmem
  have hxEq : x' = x := Subtype.ext hx'
  have hyEq : y' = (f.equiv ⟨i, x⟩).2 := Subtype.ext hy'
  rw [hxEq, hyEq] at hgeq
  exact (Sigma.eta (f.equiv ⟨i, x⟩)).symm.trans hgeq.symm

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resRVFamilyDefBij_id (F : RVFamily Mc (imageBase Sd e)) :
    resRVFamilyDefBij Sd e helem (RVFamilyDefBij.refl Mc (imageBase Sd e) F) =
      RVFamilyDefBij.refl Md Sd (resRVFamily Sd e helem F) := by
  apply RVFamilyDefBij.ext; rintro ⟨i, x⟩
  have h := resRVFamilyDefBij_apply Sd e helem (RVFamilyDefBij.refl Mc (imageBase Sd e) F) ⟨i, x⟩
  change (⟨((resRVFamilyDefBij Sd e helem (RVFamilyDefBij.refl Mc (imageBase Sd e) F)).equiv ⟨i, x⟩).1,
      ⟨e.toEmbedding .rv ∘ ((resRVFamilyDefBij Sd e helem (RVFamilyDefBij.refl Mc (imageBase Sd e) F)).equiv ⟨i, x⟩).2.val, _⟩⟩ :
      F.Points) = ⟨i, ⟨e.toEmbedding .rv ∘ x.val, x.property⟩⟩ at h
  change (resRVFamilyDefBij Sd e helem (RVFamilyDefBij.refl Mc (imageBase Sd e) F)).equiv ⟨i, x⟩ = ⟨i, x⟩
  rcases hq : (resRVFamilyDefBij Sd e helem (RVFamilyDefBij.refl Mc (imageBase Sd e) F)).equiv ⟨i, x⟩ with ⟨j, y⟩
  rw [hq] at h
  dsimp only at h
  have hfst : j = i := congrArg (Sigma.fst : F.Points → F.Tag) h
  subst hfst
  have hy : (⟨e.toEmbedding .rv ∘ y.val, y.property⟩ : F.piece j) = ⟨e.toEmbedding .rv ∘ x.val, x.property⟩ :=
    eq_of_heq (Sigma.mk.inj h).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun k =>
    (e.toEmbedding .rv).injective (congrFun (congrArg Subtype.val hy) k))))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resRVFamilyDefBij_comp {F₁ F₂ F₃ : RVFamily Mc (imageBase Sd e)}
    (f : RVFamilyDefBij Mc (imageBase Sd e) F₁ F₂)
    (g : RVFamilyDefBij Mc (imageBase Sd e) F₂ F₃) :
    resRVFamilyDefBij Sd e helem (f.trans Mc (imageBase Sd e) g) =
      (resRVFamilyDefBij Sd e helem f).trans Md Sd (resRVFamilyDefBij Sd e helem g) := by
  apply RVFamilyDefBij.ext; intro p
  have h1 := resRVFamilyDefBij_apply Sd e helem (f.trans Mc (imageBase Sd e) g) p
  have h2 := resRVFamilyDefBij_apply Sd e helem g ((resRVFamilyDefBij Sd e helem f).equiv p)
  have h3 := resRVFamilyDefBij_apply Sd e helem f p
  rw [h3] at h2
  have hEq : (⟨((resRVFamilyDefBij Sd e helem (f.trans Mc (imageBase Sd e) g)).equiv p).1,
      ⟨e.toEmbedding .rv ∘ ((resRVFamilyDefBij Sd e helem (f.trans Mc (imageBase Sd e) g)).equiv p).2.val, _⟩⟩ :
      F₃.Points) =
      ⟨((resRVFamilyDefBij Sd e helem g).equiv ((resRVFamilyDefBij Sd e helem f).equiv p)).1,
      ⟨e.toEmbedding .rv ∘ ((resRVFamilyDefBij Sd e helem g).equiv ((resRVFamilyDefBij Sd e helem f).equiv p)).2.val, _⟩⟩ :=
    h1.trans h2.symm
  change (resRVFamilyDefBij Sd e helem (f.trans Mc (imageBase Sd e) g)).equiv p =
    (resRVFamilyDefBij Sd e helem g).equiv ((resRVFamilyDefBij Sd e helem f).equiv p)
  rcases hq1 : (resRVFamilyDefBij Sd e helem (f.trans Mc (imageBase Sd e) g)).equiv p with ⟨k₁, z₁⟩
  rcases hq2 : (resRVFamilyDefBij Sd e helem g).equiv ((resRVFamilyDefBij Sd e helem f).equiv p) with ⟨k₂, z₂⟩
  rw [hq1, hq2] at hEq
  dsimp only at hEq
  have hk : k₁ = k₂ := congrArg (Sigma.fst : F₃.Points → F₃.Tag) hEq
  subst hk
  have hz : (⟨e.toEmbedding .rv ∘ z₁.val, z₁.property⟩ : F₃.piece k₁) =
      ⟨e.toEmbedding .rv ∘ z₂.val, z₂.property⟩ := eq_of_heq (Sigma.mk.inj hEq).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i =>
    (e.toEmbedding .rv).injective (congrFun (congrArg Subtype.val hz) i))))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem resRVFamilyDefBij_extRVFamilyDefBij_spec {F₁ F₂ : RVFamily Md Sd}
    (f : RVFamilyDefBij Md Sd F₁ F₂) (p : (resRVFamily Sd e helem (extRVFamily Sd e F₁)).Points) :
    let p' : F₁.Points := ⟨p.1, setOfEq (resRVSet_extRVSet Sd e helem (F₁.definable p.1)) p.2⟩
    let q := (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem f)).equiv p
    q.1 = (f.equiv p').1 ∧
      HEq q.2.val (f.equiv p').2.val := by
  intro p' q
  have h1 := resRVFamilyDefBij_apply Sd e helem (extRVFamilyDefBij Sd e helem f) p
  have h2 := extRVFamilyDefBij_apply_map Sd e helem f p'
  have hEq : (⟨q.1, ⟨e.toEmbedding .rv ∘ q.2.val, q.2.property⟩⟩ : (extRVFamily Sd e F₂).Points) =
      ⟨(f.equiv p').1, ⟨e.toEmbedding .rv ∘ (f.equiv p').2.val,
        (setOfEq (resRVSet_extRVSet Sd e helem (F₂.definable (f.equiv p').1)).symm (f.equiv p').2).property⟩⟩ :=
    h1.trans h2
  have hfst : q.1 = (f.equiv p').1 := congrArg Sigma.fst hEq
  refine ⟨hfst, ?_⟩
  rcases hq : q with ⟨j, y⟩
  rcases hf : f.equiv p' with ⟨j', z⟩
  rw [hq, hf] at hfst hEq
  dsimp only at hfst hEq
  subst hfst
  have hyz : (⟨e.toEmbedding .rv ∘ y.val, y.property⟩ : (extRVFamily Sd e F₂).piece j) =
      ⟨e.toEmbedding .rv ∘ z.val, _⟩ := eq_of_heq (Sigma.mk.inj hEq).2
  exact heq_of_eq (funext fun k =>
    (e.toEmbedding .rv).injective (congrFun (congrArg Subtype.val hyz) k))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem extRVFamilyDefBij_id (F : RVFamily Md Sd) :
    extRVFamilyDefBij Sd e helem (RVFamilyDefBij.refl Md Sd F) =
      RVFamilyDefBij.refl Mc (imageBase Sd e) (extRVFamily Sd e F) := by
  apply resRVFamilyDefBij_injective Sd e helem
  rw [resRVFamilyDefBij_id Sd e helem]
  apply RVFamilyDefBij.ext; rintro ⟨i, x⟩
  obtain ⟨hfst, hval⟩ := resRVFamilyDefBij_extRVFamilyDefBij_spec Sd e helem
    (RVFamilyDefBij.refl Md Sd F) ⟨i, x⟩
  change (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem (RVFamilyDefBij.refl Md Sd F))).equiv ⟨i, x⟩ = ⟨i, x⟩
  rcases hq : (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem (RVFamilyDefBij.refl Md Sd F))).equiv ⟨i, x⟩ with ⟨j, y⟩
  rw [hq] at hfst hval
  dsimp only at hfst hval
  subst hfst
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hval)))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem extRVFamilyDefBij_comp {F₁ F₂ F₃ : RVFamily Md Sd}
    (f : RVFamilyDefBij Md Sd F₁ F₂) (g : RVFamilyDefBij Md Sd F₂ F₃) :
    extRVFamilyDefBij Sd e helem (f.trans Md Sd g) =
      (extRVFamilyDefBij Sd e helem f).trans Mc (imageBase Sd e)
        (extRVFamilyDefBij Sd e helem g) := by
  apply resRVFamilyDefBij_injective Sd e helem
  rw [resRVFamilyDefBij_comp Sd e helem]
  apply RVFamilyDefBij.ext; intro p
  let p' : F₁.Points := ⟨p.1, setOfEq (resRVSet_extRVSet Sd e helem (F₁.definable p.1)) p.2⟩
  obtain ⟨h1fst, h1val⟩ := resRVFamilyDefBij_extRVFamilyDefBij_spec Sd e helem (f.trans Md Sd g) p
  obtain ⟨hffst, hfval⟩ := resRVFamilyDefBij_extRVFamilyDefBij_spec Sd e helem f p
  set r := (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem f)).equiv p
  obtain ⟨hgfst, hgval⟩ := resRVFamilyDefBij_extRVFamilyDefBij_spec Sd e helem g r
  have hrEq : (⟨r.1, setOfEq (resRVSet_extRVSet Sd e helem (F₂.definable r.1)) r.2⟩ : F₂.Points) =
      f.equiv p' := by
    have h1 : r.1 = (f.equiv p').1 := hffst
    have h2 : HEq r.2.val (f.equiv p').2.val := hfval
    rcases hr : r with ⟨j, y⟩
    rcases hfp : f.equiv p' with ⟨j', z⟩
    rw [hr, hfp] at h1 h2
    dsimp only at h1 h2
    subst h1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq h2)))
  rw [hrEq] at hgfst hgval
  change (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem (f.trans Md Sd g))).equiv p =
    (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem g)).equiv r
  rcases hL : (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem (f.trans Md Sd g))).equiv p with ⟨k₁, z₁⟩
  rcases hR : (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem g)).equiv r with ⟨k₂, z₂⟩
  rw [hL] at h1fst h1val
  rw [hR] at hgfst hgval
  dsimp only at h1fst h1val hgfst hgval
  have hk : k₁ = k₂ := h1fst.trans hgfst.symm
  subst hk
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (h1val.trans hgval.symm))))

end MorphismLaws

/-! ##### Object restriction/extension and all 7 `CategoryTheory.Equivalence`s -/

section CatEquiv

variable (Sd : SortedSubstructure (canonicalStructure (L := L) O hO P))
  (e : SortedEmbedding (canonicalStructure (L := L) O hO P) (canonicalStructure (L := L) Oc hOc Pc))
variable (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula L E Q)
  (v : SortedAssignment (CanonicalSort O) Q),
  φ.realize (canonicalStructure (L := L) O hO P) v ↔
    φ.realize (canonicalStructure (L := L) Oc hOc Pc) (e.mapAssignment v))
variable (terms : OrderedFieldTerms L)
variable (hK : InterpretsOrderedFieldTerms (A := K) terms)
variable (hA : InterpretsOrderedFieldTerms (A := A) terms)
variable (weakRV : ∀ U : Set (RV0 Oc),
  SortedDefinableOver (canonicalStructure (L := L) Oc hOc Pc)
    (topSubstructure (canonicalStructure (L := L) Oc hOc Pc)).carrier
    {x : labelAssignment 1 (CanonicalSort Oc) | x .rv 0 ∈ U} →
  letI := rvLinearOrder Oc hOc
  FiniteConvexUnion U)

/-- Restrict a `FieldObject` over `B` in `Mc` to a `FieldObject` over `Sd` in `Md`. -/
def resFieldObj {k : ℕ} (X : FieldObject Mc (imageBase Sd e) k) : FieldObject Md Sd k where
  vfArity := X.vfArity
  rvArity := X.rvArity
  carrier := resSet e X.carrier
  definable := resSet_definable Sd e helem X.definable
  dimension := by
    rw [vfDimension_resSet_eq Sd e helem terms hK hA X.definable]
    exact X.dimension
  finiteFibers := (fieldObject_finiteFibers_res_iff Sd e helem weakRV X.definable).mpr X.finiteFibers

/-- Extend a `FieldObject` over `Sd` in `Md` to a `FieldObject` over `B` in `Mc`. -/
def extFieldObj {k : ℕ} (X : FieldObject Md Sd k) : FieldObject Mc (imageBase Sd e) k where
  vfArity := X.vfArity
  rvArity := X.rvArity
  carrier := extSet Sd e X.definable
  definable := extSet_definable Sd e X.definable
  dimension := by
    rw [vfDimension_extSet_eq Sd e helem terms hK hA X.definable]
    exact X.dimension
  finiteFibers := (fieldObject_finiteFibers_res_iff Sd e helem weakRV (extSet_definable Sd e X.definable)).mp
    (by rw [resSet_extSet Sd e helem X.definable]; exact X.finiteFibers)

theorem resFieldObj_extFieldObj {k : ℕ} (X : FieldObject Md Sd k) :
    resFieldObj Sd e helem terms hK hA weakRV (extFieldObj Sd e helem terms hK hA weakRV X) = X := by
  cases X
  simp only [resFieldObj, extFieldObj, resSet_extSet Sd e helem]

theorem extFieldObj_resFieldObj {k : ℕ} (X : FieldObject Mc (imageBase Sd e) k) :
    extFieldObj Sd e helem terms hK hA weakRV (resFieldObj Sd e helem terms hK hA weakRV X) = X := by
  rcases X with ⟨vf, rv, car, hdef, hdim, hfin⟩
  dsimp only [resFieldObj, extFieldObj]
  congr 1
  exact extSet_resSet Sd e helem hdef

/-- Bijection `FieldObject Md Sd k ≃ FieldObject Mc B k`. -/
def elemFieldObjEquiv (k : ℕ) : FieldObject Md Sd k ≃ FieldObject Mc (imageBase Sd e) k where
  toFun := extFieldObj Sd e helem terms hK hA weakRV
  invFun := resFieldObj Sd e helem terms hK hA weakRV
  left_inv := resFieldObj_extFieldObj Sd e helem terms hK hA weakRV
  right_inv := extFieldObj_resFieldObj Sd e helem terms hK hA weakRV

/-- Degree-preserving bijection `VFObject Md Sd ≃ VFObject Mc B`. -/
def elemVFObjEquiv : VFObject Md Sd ≃ VFObject Mc (imageBase Sd e) where
  toFun X := ⟨X.1, extFieldObj Sd e helem terms hK hA weakRV X.2⟩
  invFun X := ⟨X.1, resFieldObj Sd e helem terms hK hA weakRV X.2⟩
  left_inv X := Sigma.ext rfl (heq_of_eq (resFieldObj_extFieldObj Sd e helem terms hK hA weakRV X.2))
  right_inv X := Sigma.ext rfl (heq_of_eq (extFieldObj_resFieldObj Sd e helem terms hK hA weakRV X.2))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem extRVMap_res_spec {m k : ℕ} {U : Set (Fin m → RV0 O)}
    (hU : isRVSet Md Sd U) (label : U → Fin k → RV0 O)
    (hgraph : SortedDefinableOver Md Sd.carrier (rvGraph label))
    (x : resRVSet e (extRVSet Sd e hU)) :
    resRVMap Sd e helem (extRVMap Sd e helem hU label hgraph)
      ((extRVMap_graph_eq Sd e helem hU label hgraph).symm ▸ extSet_definable Sd e hgraph) x =
      label (setOfEq (resRVSet_extRVSet Sd e helem hU) x) := by
  let hgrExt : SortedDefinableOver Mc (imageBase Sd e).carrier
      (rvGraph (extRVMap Sd e helem hU label hgraph)) :=
    (extRVMap_graph_eq Sd e helem hU label hgraph).symm ▸ extSet_definable Sd e hgraph
  let y := resRVMap Sd e helem (extRVMap Sd e helem hU label hgraph) hgrExt x
  have hmem : e.mapAssignment (mkRVAssign (Sum.elim x.val y)) ∈ extSet Sd e hgraph := by
    rw [← extRVMap_graph_eq Sd e helem hU label hgraph]
    refine ⟨⟨e.toEmbedding .rv ∘ x.val, x.property⟩, rfl, ?_⟩
    rw [← resRVMap_spec Sd e helem (extRVMap Sd e helem hU label hgraph) hgrExt x]
    rfl
  have hres : mkRVAssign (Sum.elim x.val y) ∈ rvGraph label := by
    rw [← resSet_extSet Sd e helem hgraph]; exact hmem
  obtain ⟨u, hu, hlab⟩ := hres
  have huEq : u = setOfEq (resRVSet_extRVSet Sd e helem hU) x := Subtype.ext hu
  rw [huEq] at hlab
  exact hlab.symm

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Restrict an `RVObject` over `B` in `Mc` to an `RVObject` over `Sd` in `Md`. -/
def resRVObj {k : ℕ} (U : RVObject Mc (imageBase Sd e) k) : RVObject Md Sd k where
  arity := U.arity
  carrier := resRVSet e U.carrier
  definable := resRVSet_definable Sd e helem U.definable
  label := resRVMap Sd e helem U.label U.graph
  graph := resRVMap_graph_definable Sd e helem U.label U.graph
  nonzero := (rvObject_nonzero_res_iff Sd e helem U.label U.graph).mpr U.nonzero
  finiteFibers := (rvObject_finiteFibers_res_iff Sd e helem weakRV U.label U.graph).mpr U.finiteFibers

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Extend an `RVObject` over `Sd` in `Md` to an `RVObject` over `B` in `Mc`. -/
def extRVObj {k : ℕ} (U : RVObject Md Sd k) : RVObject Mc (imageBase Sd e) k where
  arity := U.arity
  carrier := extRVSet Sd e U.definable
  definable := extRVSet_definable Sd e U.definable
  label := extRVMap Sd e helem U.definable U.label U.graph
  graph := (extRVMap_graph_eq Sd e helem U.definable U.label U.graph).symm ▸
    extSet_definable Sd e U.graph
  nonzero := (rvObject_nonzero_res_iff Sd e helem
    (extRVMap Sd e helem U.definable U.label U.graph)
    ((extRVMap_graph_eq Sd e helem U.definable U.label U.graph).symm ▸
      extSet_definable Sd e U.graph)).mp (fun x j => by
    rw [extRVMap_res_spec Sd e helem U.definable U.label U.graph x]
    exact U.nonzero _ j)
  finiteFibers := (rvObject_finiteFibers_res_iff Sd e helem weakRV
    (extRVMap Sd e helem U.definable U.label U.graph)
    ((extRVMap_graph_eq Sd e helem U.definable U.label U.graph).symm ▸
      extSet_definable Sd e U.graph)).mp (fun y => by
    let eqv : resRVSet e (extRVSet Sd e U.definable) ≃ U.carrier :=
      setOfEq (resRVSet_extRVSet Sd e helem U.definable)
    have hpre : resRVMap Sd e helem (extRVMap Sd e helem U.definable U.label U.graph)
        ((extRVMap_graph_eq Sd e helem U.definable U.label U.graph).symm ▸
          extSet_definable Sd e U.graph) ⁻¹' {y} =
        eqv ⁻¹' (U.label ⁻¹' {y}) := by
      ext x
      change resRVMap Sd e helem _ _ x = y ↔ U.label (eqv x) = y
      rw [extRVMap_res_spec Sd e helem U.definable U.label U.graph x]
    rw [hpre]
    exact (U.finiteFibers y).preimage eqv.injective.injOn)

private theorem rvObject_ext {Z : TCsort → Type 0} {M : SortedStructure L E Z}
    {S : SortedSubstructure M} {k : ℕ} {U V : RVObject M S k}
    (ha : U.arity = V.arity) (hc : HEq U.carrier V.carrier) (hl : HEq U.label V.label) :
    U = V := by
  cases U; cases V; dsimp only at ha hc hl
  subst ha
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hl
  rfl

private theorem subtype_val_eq_of_heq {α : Type*} {s t : Set α} (h : s = t)
    {x : s} {y : t} (hxy : HEq x y) : x.val = y.val := by
  subst h
  exact congrArg Subtype.val (eq_of_heq hxy)

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem resRVObj_extRVObj {k : ℕ} (U : RVObject Md Sd k) :
    resRVObj Sd e helem weakRV (extRVObj Sd e helem weakRV U) = U := by
  rcases U with ⟨arity, carrier, hdef, label, hgraph, hnz, hfin⟩
  have hcar : resRVSet e (extRVSet Sd e hdef) = carrier := resRVSet_extRVSet Sd e helem hdef
  have hlab : HEq (resRVMap Sd e helem (extRVMap Sd e helem hdef label hgraph)
      ((extRVMap_graph_eq Sd e helem hdef label hgraph).symm ▸ extSet_definable Sd e hgraph))
      label := by
    refine Function.hfunext (congrArg Set.Elem hcar) fun x y hxy => ?_
    rw [extRVMap_res_spec Sd e helem hdef label hgraph x]
    have hEq : setOfEq hcar x = y := Subtype.ext (subtype_val_eq_of_heq hcar hxy)
    rw [hEq]
  exact rvObject_ext rfl (heq_of_eq hcar) hlab

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem extRVObj_resRVObj {k : ℕ} (U : RVObject Mc (imageBase Sd e) k) :
    extRVObj Sd e helem weakRV (resRVObj Sd e helem weakRV U) = U := by
  rcases U with ⟨arity, carrier, hdef, label, hgraph, hnz, hfin⟩
  have hcar : extRVSet Sd e (resRVSet_definable Sd e helem hdef) = carrier :=
    extRVSet_resRVSet Sd e helem hdef
  have hgrEq : rvGraph (extRVMap Sd e helem (resRVSet_definable Sd e helem hdef)
        (resRVMap Sd e helem label hgraph) (resRVMap_graph_definable Sd e helem label hgraph)) =
      rvGraph label := by
    rw [extRVMap_graph_eq Sd e helem]
    apply eq_of_resSet_eq Sd e helem (extSet_definable Sd e _) hgraph
    rw [resSet_extSet Sd e helem, rvGraph_resRVMap_eq Sd e helem]
  have hlab : HEq (extRVMap Sd e helem (resRVSet_definable Sd e helem hdef)
      (resRVMap Sd e helem label hgraph) (resRVMap_graph_definable Sd e helem label hgraph))
      label := by
    refine Function.hfunext (congrArg Set.Elem hcar) fun x y hxy => ?_
    have hmem : mkRVAssign (Z := CanonicalSort Oc)
        (Sum.elim x.val (extRVMap Sd e helem (resRVSet_definable Sd e helem hdef)
          (resRVMap Sd e helem label hgraph) (resRVMap_graph_definable Sd e helem label hgraph) x)) ∈
        rvGraph label := by
      rw [← hgrEq]
      exact ⟨x, rfl, rfl⟩
    obtain ⟨u, hu, hlu⟩ := hmem
    have huEq : u = y := Subtype.ext (hu.trans (subtype_val_eq_of_heq hcar hxy))
    rw [huEq] at hlu
    exact heq_of_eq hlu.symm
  exact rvObject_ext rfl (heq_of_eq hcar) hlab

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Bijection `RVObject Md Sd k ≃ RVObject Mc B k`. -/
def elemRVObjEquiv (k : ℕ) : RVObject Md Sd k ≃ RVObject Mc (imageBase Sd e) k where
  toFun := extRVObj Sd e helem weakRV
  invFun := resRVObj Sd e helem weakRV
  left_inv := resRVObj_extRVObj Sd e helem weakRV
  right_inv := extRVObj_resRVObj Sd e helem weakRV

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Degree-preserving bijection `GradedObject Md Sd ≃ GradedObject Mc B`. -/
def elemGradedObjEquiv : GradedObject Md Sd ≃ GradedObject Mc (imageBase Sd e) where
  toFun U := ⟨U.1, extRVObj Sd e helem weakRV U.2⟩
  invFun U := ⟨U.1, resRVObj Sd e helem weakRV U.2⟩
  left_inv U := Sigma.ext rfl (heq_of_eq (resRVObj_extRVObj Sd e helem weakRV U.2))
  right_inv U := Sigma.ext rfl (heq_of_eq (extRVObj_resRVObj Sd e helem weakRV U.2))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Bijection `ResidueObject Md Sd (signedLabel O hO) ≃ ResidueObject Mc B (signedLabel Oc hOc)`. -/
def elemResidueObjEquiv :
    ResidueObject Md Sd (signedLabel O hO) ≃
      ResidueObject Mc (imageBase Sd e) (signedLabel Oc hOc) where
  toFun U := ⟨elemGradedObjEquiv Sd e helem weakRV U.1,
    (extRVSet_finite_signedLabel_iff Sd e helem U.1.2.definable).mpr U.2⟩
  invFun U := ⟨(elemGradedObjEquiv Sd e helem weakRV).symm U.1,
    (resRVSet_finite_signedLabel_iff Sd e helem U.1.2.definable).mpr U.2⟩
  left_inv U := Subtype.ext ((elemGradedObjEquiv Sd e helem weakRV).symm_apply_apply U.1)
  right_inv U := Subtype.ext ((elemGradedObjEquiv Sd e helem weakRV).apply_symm_apply U.1)

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Extend an `RVTaggedObject` from `(Md, Sd)` to `(Mc, B)`. -/
def extTaggedObj (U : RVTaggedObject Md Sd) : RVTaggedObject Mc (imageBase Sd e) :=
  ⟨U.1, fun l => elemGradedObjEquiv Sd e helem weakRV (U.2 l)⟩

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Restrict an `RVTaggedObject` from `(Mc, B)` to `(Md, Sd)`. -/
def resTaggedObj (U : RVTaggedObject Mc (imageBase Sd e)) : RVTaggedObject Md Sd :=
  ⟨U.1, fun l => (elemGradedObjEquiv Sd e helem weakRV).symm (U.2 l)⟩

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem extTaggedObj_degreeAtMost_iff (k : ℕ) (U : RVTaggedObject Md Sd) :
    (extTaggedObj Sd e helem weakRV U).DegreeAtMost k ↔ U.DegreeAtMost k := by
  unfold RVTaggedObject.DegreeAtMost
  refine forall_congr' fun l => ?_
  have hne : (extRVSet Sd e (U.2 l).2.definable).Nonempty ↔ (U.2 l).2.carrier.Nonempty := by
    rw [← resRVSet_nonempty_iff Sd e helem (extRVSet_definable Sd e (U.2 l).2.definable),
      resRVSet_extRVSet Sd e helem (U.2 l).2.definable]
  exact imp_congr_left hne

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem resTaggedObj_degreeAtMost_iff (k : ℕ) (U : RVTaggedObject Mc (imageBase Sd e)) :
    (resTaggedObj Sd e helem weakRV U).DegreeAtMost k ↔ U.DegreeAtMost k := by
  unfold RVTaggedObject.DegreeAtMost
  refine forall_congr' fun l => ?_
  exact imp_congr_left (resRVSet_nonempty_iff Sd e helem (U.2 l).2.definable)

include helem in
omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem extRVFamily_hasFiniteValues_iff (F : RVFamily Md Sd) :
    (extRVFamily Sd e F).HasFiniteValues Mc (imageBase Sd e) (signedLabel Oc hOc) ↔
      F.HasFiniteValues Md Sd (signedLabel O hO) := by
  haveI := F.finiteCoord
  unfold RVFamily.HasFiniteValues
  exact forall_congr' fun i => extRVSet_finite_signedLabel_iff Sd e helem (F.definable i)

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem resRVFamily_hasFiniteValues_iff (F : RVFamily Mc (imageBase Sd e)) :
    (resRVFamily Sd e helem F).HasFiniteValues Md Sd (signedLabel O hO) ↔
      F.HasFiniteValues Mc (imageBase Sd e) (signedLabel Oc hOc) := by
  haveI := F.finiteCoord
  unfold RVFamily.HasFiniteValues
  exact forall_congr' fun i => resRVSet_finite_signedLabel_iff Sd e helem (F.definable i)

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Extend a degree-preserving `RVTaggedDefBij` from `(Md, Sd)` to `(Mc, B)`. -/
def extRVTaggedDefBij {U V : RVTaggedObject Md Sd}
    (f : RVTaggedDefBij Md Sd U V) :
    RVTaggedDefBij Mc (imageBase Sd e)
      (extTaggedObj Sd e helem weakRV U) (extTaggedObj Sd e helem weakRV V) where
  toRVFamilyDefBij := extRVFamilyDefBij Sd e helem f.toRVFamilyDefBij
  preserve_deg x := by
    let y := (extRVFamilyDefBij Sd e helem f.toRVFamilyDefBij).equiv x
    have hmem : Sum.elim x.2.val y.2.val ∈
        RVFamily.graphPiece (extRVFamily Sd e (taggedGradedFamily Md Sd U.2))
          (extRVFamily Sd e (taggedGradedFamily Md Sd V.2))
          (extRVFamilyDefBij Sd e helem f.toRVFamilyDefBij).equiv x.1 y.1 :=
      ⟨x.2, y.2, rfl, rfl, (Sigma.eta y).symm⟩
    rw [extRVFamilyDefBij_graphPiece Sd e helem f.toRVFamilyDefBij] at hmem
    have hne : (RVFamily.graphPiece (taggedGradedFamily Md Sd U.2)
        (taggedGradedFamily Md Sd V.2) f.equiv x.1 y.1).Nonempty := by
      rw [← resRVSet_extRVSet Sd e helem (f.graph x.1 y.1)]
      exact (resRVSet_nonempty_iff Sd e helem (extRVSet_definable Sd e (f.graph x.1 y.1))).mpr ⟨_, hmem⟩
    obtain ⟨_, a, b, _, _, hfeq⟩ := hne
    have hdeg := f.preserve_deg ⟨x.1, a⟩
    rw [hfeq] at hdeg
    exact hdeg

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Restrict a degree-preserving `RVTaggedDefBij` from `(Mc, B)` to `(Md, Sd)`. -/
def resRVTaggedDefBij {U V : RVTaggedObject Mc (imageBase Sd e)}
    (f : RVTaggedDefBij Mc (imageBase Sd e) U V) :
    RVTaggedDefBij Md Sd
      (resTaggedObj Sd e helem weakRV U) (resTaggedObj Sd e helem weakRV V) where
  toRVFamilyDefBij := resRVFamilyDefBij Sd e helem f.toRVFamilyDefBij
  preserve_deg x := by
    have hspec := resRVFamilyDefBij_apply Sd e helem f.toRVFamilyDefBij x
    have hfst : ((resRVFamilyDefBij Sd e helem f.toRVFamilyDefBij).equiv x).1 =
        (f.equiv ⟨x.1, ⟨e.toEmbedding .rv ∘ x.2.val, x.2.property⟩⟩).1 :=
      congrArg Sigma.fst hspec
    change (V.2 ((resRVFamilyDefBij Sd e helem f.toRVFamilyDefBij).equiv x).1).1 = (U.2 x.1).1
    rw [hfst]
    exact f.preserve_deg ⟨x.1, ⟨e.toEmbedding .rv ∘ x.2.val, x.2.property⟩⟩

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem mixedCounit_naturality {V W : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
    {E₁ : Set (SortedAssignment (CanonicalSort Oc) V)}
    {E₂ : Set (SortedAssignment (CanonicalSort Oc) W)}
    (h₁ : SortedDefinableOver Mc (imageBase Sd e).carrier E₁)
    (h₂ : SortedDefinableOver Mc (imageBase Sd e).carrier E₂)
    (g : MixedDefBij Mc (imageBase Sd e) E₁ E₂) :
    (extMixedDefBij Sd e helem (resSet_definable Sd e helem h₁) (resSet_definable Sd e helem h₂)
        (resMixedDefBij Sd e helem g)).trans Mc (imageBase Sd e)
        (mixedDefBijSetCongr Mc (imageBase Sd e)
          (extSet_definable Sd e (resSet_definable Sd e helem h₂))
          (extSet_resSet Sd e helem h₂)) =
      (mixedDefBijSetCongr Mc (imageBase Sd e)
        (extSet_definable Sd e (resSet_definable Sd e helem h₁))
        (extSet_resSet Sd e helem h₁)).trans Mc (imageBase Sd e) g := by
  apply resMixedDefBij_injective Sd e helem
  rw [resMixedDefBij_comp Sd e helem, resMixedDefBij_comp Sd e helem]
  apply MixedDefBij.ext; intro x; apply Subtype.ext; apply mapAssignment_injective e
  have hL1 := resMixedDefBij_apply Sd e helem
    (mixedDefBijSetCongr Mc (imageBase Sd e)
      (extSet_definable Sd e (resSet_definable Sd e helem h₂))
      (extSet_resSet Sd e helem h₂))
    ((resMixedDefBij Sd e helem (extMixedDefBij Sd e helem
      (resSet_definable Sd e helem h₁) (resSet_definable Sd e helem h₂)
      (resMixedDefBij Sd e helem g))).equiv x)
  have hL2 := resMixedDefBij_extMixedDefBij_val Sd e helem
    (resSet_definable Sd e helem h₁) (resSet_definable Sd e helem h₂)
    (resMixedDefBij Sd e helem g) x
  have hL3 := resMixedDefBij_apply Sd e helem g
    (setOfEq (resSet_extSet Sd e helem (resSet_definable Sd e helem h₁)) x)
  have hR1 := resMixedDefBij_apply Sd e helem g
    ((resMixedDefBij Sd e helem (mixedDefBijSetCongr Mc (imageBase Sd e)
      (extSet_definable Sd e (resSet_definable Sd e helem h₁))
      (extSet_resSet Sd e helem h₁))).equiv x)
  have hR2 := resMixedDefBij_apply Sd e helem
    (mixedDefBijSetCongr Mc (imageBase Sd e)
      (extSet_definable Sd e (resSet_definable Sd e helem h₁))
      (extSet_resSet Sd e helem h₁)) x
  have hSub : (⟨e.mapAssignment ((resMixedDefBij Sd e helem (mixedDefBijSetCongr Mc (imageBase Sd e)
      (extSet_definable Sd e (resSet_definable Sd e helem h₁))
      (extSet_resSet Sd e helem h₁))).equiv x).val,
      ((resMixedDefBij Sd e helem (mixedDefBijSetCongr Mc (imageBase Sd e)
        (extSet_definable Sd e (resSet_definable Sd e helem h₁))
        (extSet_resSet Sd e helem h₁))).equiv x).property⟩ : E₁) =
      ⟨e.mapAssignment x.val,
        (setOfEq (resSet_extSet Sd e helem (resSet_definable Sd e helem h₁)) x).property⟩ :=
    Subtype.ext hR2
  change e.mapAssignment ((resMixedDefBij Sd e helem _).equiv _).val =
    e.mapAssignment ((resMixedDefBij Sd e helem g).equiv _).val
  rw [hL1, hR1]
  change e.mapAssignment ((resMixedDefBij Sd e helem (extMixedDefBij Sd e helem _ _ _)).equiv x).val = _
  rw [hL2, hL3]
  exact congrArg (fun u => (g.equiv u).val) hSub.symm

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem mixed_functor_unitIso_comp {V : TCsort → Type 0}
    [Finite (V .vf)] [Finite (V .rv)]
    {D : Set (SortedAssignment (CanonicalSort O) V)}
    (hD : SortedDefinableOver Md Sd.carrier D) :
    (extMixedDefBij Sd e helem hD
        (resSet_definable Sd e helem (extSet_definable Sd e hD))
        (mixedDefBijSetCongr Md Sd hD (resSet_extSet Sd e helem hD).symm)).trans Mc (imageBase Sd e)
        (mixedDefBijSetCongr Mc (imageBase Sd e)
          (extSet_definable Sd e (resSet_definable Sd e helem (extSet_definable Sd e hD)))
          (extSet_resSet Sd e helem (extSet_definable Sd e hD))) =
      MixedDefBij.refl Mc (imageBase Sd e) (extSet_definable Sd e hD) := by
  apply resMixedDefBij_injective Sd e helem
  rw [resMixedDefBij_comp Sd e helem, resMixedDefBij_id Sd e helem]
  apply MixedDefBij.ext; intro x; apply Subtype.ext; apply mapAssignment_injective e
  have h1 := resMixedDefBij_apply Sd e helem
    (mixedDefBijSetCongr Mc (imageBase Sd e)
      (extSet_definable Sd e (resSet_definable Sd e helem (extSet_definable Sd e hD)))
      (extSet_resSet Sd e helem (extSet_definable Sd e hD)))
    ((resMixedDefBij Sd e helem (extMixedDefBij Sd e helem hD
      (resSet_definable Sd e helem (extSet_definable Sd e hD))
      (mixedDefBijSetCongr Md Sd hD (resSet_extSet Sd e helem hD).symm))).equiv x)
  have h2 := resMixedDefBij_extMixedDefBij_val Sd e helem hD
    (resSet_definable Sd e helem (extSet_definable Sd e hD))
    (mixedDefBijSetCongr Md Sd hD (resSet_extSet Sd e helem hD).symm) x
  change e.mapAssignment ((resMixedDefBij Sd e helem _).equiv _).val = e.mapAssignment x.val
  rw [h1]
  change e.mapAssignment ((resMixedDefBij Sd e helem (extMixedDefBij Sd e helem _ _ _)).equiv x).val =
    e.mapAssignment x.val
  rw [h2]
  rfl

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem rvCounit_naturality {I J : Type} [Finite I] [Finite J]
    {U : Set (I → RV0 Oc)} {V : Set (J → RV0 Oc)}
    (hU : isRVSet Mc (imageBase Sd e) U) (hV : isRVSet Mc (imageBase Sd e) V)
    (g : RVDefBij Mc (imageBase Sd e) U V) :
    (extRVDefBij Sd e helem (resRVSet_definable Sd e helem hU) (resRVSet_definable Sd e helem hV)
        (resRVDefBij Sd e helem g)).trans Mc (imageBase Sd e)
        (rvDefBijSetCongr Mc (imageBase Sd e)
          (extRVSet_definable Sd e (resRVSet_definable Sd e helem hV))
          (extRVSet_resRVSet Sd e helem hV)) =
      (rvDefBijSetCongr Mc (imageBase Sd e)
        (extRVSet_definable Sd e (resRVSet_definable Sd e helem hU))
        (extRVSet_resRVSet Sd e helem hU)).trans Mc (imageBase Sd e) g := by
  apply resRVDefBij_injective Sd e helem
  rw [resRVDefBij_comp Sd e helem, resRVDefBij_comp Sd e helem]
  apply RVDefBij.ext; intro x; apply Subtype.ext; funext i
  apply (e.toEmbedding .rv).injective
  have hL1 := resRVDefBij_apply Sd e helem
    (rvDefBijSetCongr Mc (imageBase Sd e)
      (extRVSet_definable Sd e (resRVSet_definable Sd e helem hV))
      (extRVSet_resRVSet Sd e helem hV))
    ((resRVDefBij Sd e helem (extRVDefBij Sd e helem
      (resRVSet_definable Sd e helem hU) (resRVSet_definable Sd e helem hV)
      (resRVDefBij Sd e helem g))).equiv x)
  have hL2 := resRVDefBij_extRVDefBij_val Sd e helem
    (resRVSet_definable Sd e helem hU) (resRVSet_definable Sd e helem hV)
    (resRVDefBij Sd e helem g) x
  have hL3 := resRVDefBij_apply Sd e helem g
    (setOfEq (resRVSet_extRVSet Sd e helem (resRVSet_definable Sd e helem hU)) x)
  have hR1 := resRVDefBij_apply Sd e helem g
    ((resRVDefBij Sd e helem (rvDefBijSetCongr Mc (imageBase Sd e)
      (extRVSet_definable Sd e (resRVSet_definable Sd e helem hU))
      (extRVSet_resRVSet Sd e helem hU))).equiv x)
  have hR2 := resRVDefBij_apply Sd e helem
    (rvDefBijSetCongr Mc (imageBase Sd e)
      (extRVSet_definable Sd e (resRVSet_definable Sd e helem hU))
      (extRVSet_resRVSet Sd e helem hU)) x
  have hSub : (⟨e.toEmbedding .rv ∘ ((resRVDefBij Sd e helem (rvDefBijSetCongr Mc (imageBase Sd e)
      (extRVSet_definable Sd e (resRVSet_definable Sd e helem hU))
      (extRVSet_resRVSet Sd e helem hU))).equiv x).val,
      ((resRVDefBij Sd e helem (rvDefBijSetCongr Mc (imageBase Sd e)
        (extRVSet_definable Sd e (resRVSet_definable Sd e helem hU))
        (extRVSet_resRVSet Sd e helem hU))).equiv x).property⟩ : U) =
      ⟨e.toEmbedding .rv ∘ x.val,
        (setOfEq (resRVSet_extRVSet Sd e helem (resRVSet_definable Sd e helem hU)) x).property⟩ :=
    Subtype.ext hR2
  change (e.toEmbedding .rv ∘ ((resRVDefBij Sd e helem _).equiv _).val) i =
    (e.toEmbedding .rv ∘ ((resRVDefBij Sd e helem g).equiv _).val) i
  rw [hL1, hR1]
  change (e.toEmbedding .rv ∘ ((resRVDefBij Sd e helem (extRVDefBij Sd e helem _ _ _)).equiv x).val) i = _
  rw [hL2, hL3]
  exact congrFun (congrArg (fun u => (g.equiv u).val) hSub.symm) i

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem rv_functor_unitIso_comp {I : Type} [Finite I]
    {U : Set (I → RV0 O)} (hU : isRVSet Md Sd U) :
    (extRVDefBij Sd e helem hU
        (resRVSet_definable Sd e helem (extRVSet_definable Sd e hU))
        (rvDefBijSetCongr Md Sd hU (resRVSet_extRVSet Sd e helem hU).symm)).trans Mc (imageBase Sd e)
        (rvDefBijSetCongr Mc (imageBase Sd e)
          (extRVSet_definable Sd e (resRVSet_definable Sd e helem (extRVSet_definable Sd e hU)))
          (extRVSet_resRVSet Sd e helem (extRVSet_definable Sd e hU))) =
      RVDefBij.refl Mc (imageBase Sd e) (extRVSet_definable Sd e hU) := by
  apply resRVDefBij_injective Sd e helem
  rw [resRVDefBij_comp Sd e helem, resRVDefBij_id Sd e helem]
  apply RVDefBij.ext; intro x; apply Subtype.ext; funext i
  apply (e.toEmbedding .rv).injective
  have h1 := congrFun (resRVDefBij_apply Sd e helem
    (rvDefBijSetCongr Mc (imageBase Sd e)
      (extRVSet_definable Sd e (resRVSet_definable Sd e helem (extRVSet_definable Sd e hU)))
      (extRVSet_resRVSet Sd e helem (extRVSet_definable Sd e hU)))
    ((resRVDefBij Sd e helem (extRVDefBij Sd e helem hU
      (resRVSet_definable Sd e helem (extRVSet_definable Sd e hU))
      (rvDefBijSetCongr Md Sd hU (resRVSet_extRVSet Sd e helem hU).symm))).equiv x)) i
  have h2 := congrFun (resRVDefBij_extRVDefBij_val Sd e helem hU
    (resRVSet_definable Sd e helem (extRVSet_definable Sd e hU))
    (rvDefBijSetCongr Md Sd hU (resRVSet_extRVSet Sd e helem hU).symm) x) i
  exact h1.trans (congrArg (e.toEmbedding .rv) h2)

/-- **Category equivalence 1**: `VFCat Md Sd k ≌ VFCat Mc B k`. -/
def elemVFCatEquiv (k : ℕ) :
    VFCat Md Sd k ≌ VFCat Mc (imageBase Sd e) k where
  functor :=
    { obj := fun X => ⟨extFieldObj Sd e helem terms hK hA weakRV X.obj⟩
      map := fun {X Y} f => extMixedDefBij Sd e helem X.obj.definable Y.obj.definable f
      map_id := fun X => extMixedDefBij_id Sd e helem X.obj.definable
      map_comp := fun {X Y Z} f g =>
        extMixedDefBij_comp Sd e helem X.obj.definable Y.obj.definable Z.obj.definable f g }
  inverse :=
    { obj := fun X => ⟨resFieldObj Sd e helem terms hK hA weakRV X.obj⟩
      map := fun f => resMixedDefBij Sd e helem f
      map_id := fun X => resMixedDefBij_id Sd e helem X.obj.definable
      map_comp := fun f g => resMixedDefBij_comp Sd e helem f g }
  unitIso := NatIso.ofComponents
    (fun X =>
      { hom := mixedDefBijSetCongr Md Sd X.obj.definable (resSet_extSet Sd e helem X.obj.definable).symm
        inv := mixedDefBijSetCongr Md Sd (resSet_definable Sd e helem (extSet_definable Sd e X.obj.definable))
          (resSet_extSet Sd e helem X.obj.definable)
        hom_inv_id := MixedDefBij.ext Md Sd (fun _ => rfl)
        inv_hom_id := MixedDefBij.ext Md Sd (fun _ => rfl) })
    (fun {X Y} f => by
      apply MixedDefBij.ext; intro x; apply Subtype.ext
      exact (resMixedDefBij_extMixedDefBij_val Sd e helem X.obj.definable Y.obj.definable f
        (setOfEq (resSet_extSet Sd e helem X.obj.definable).symm x)).symm)
  counitIso := NatIso.ofComponents
    (fun Y =>
      { hom := mixedDefBijSetCongr Mc (imageBase Sd e)
          (extSet_definable Sd e (resSet_definable Sd e helem Y.obj.definable))
          (extSet_resSet Sd e helem Y.obj.definable)
        inv := mixedDefBijSetCongr Mc (imageBase Sd e) Y.obj.definable
          (extSet_resSet Sd e helem Y.obj.definable).symm
        hom_inv_id := MixedDefBij.ext Mc (imageBase Sd e) (fun _ => rfl)
        inv_hom_id := MixedDefBij.ext Mc (imageBase Sd e) (fun _ => rfl) })
    (fun {X Y} g => mixedCounit_naturality Sd e helem X.obj.definable Y.obj.definable g)
  functor_unitIso_comp X := mixed_functor_unitIso_comp Sd e helem X.obj.definable

/-- **Category equivalence 2**: `VFTotalCat Md Sd ≌ VFTotalCat Mc B`. -/
def elemVFTotalCatEquiv :
    VFTotalCat Md Sd ≌ VFTotalCat Mc (imageBase Sd e) where
  functor :=
    { obj := fun X => ⟨elemVFObjEquiv Sd e helem terms hK hA weakRV X.obj⟩
      map := fun {X Y} f => extMixedDefBij Sd e helem X.obj.2.definable Y.obj.2.definable f
      map_id := fun X => extMixedDefBij_id Sd e helem X.obj.2.definable
      map_comp := fun {X Y Z} f g =>
        extMixedDefBij_comp Sd e helem X.obj.2.definable Y.obj.2.definable Z.obj.2.definable f g }
  inverse :=
    { obj := fun X => ⟨(elemVFObjEquiv Sd e helem terms hK hA weakRV).symm X.obj⟩
      map := fun f => resMixedDefBij Sd e helem f
      map_id := fun X => resMixedDefBij_id Sd e helem X.obj.2.definable
      map_comp := fun f g => resMixedDefBij_comp Sd e helem f g }
  unitIso := NatIso.ofComponents
    (fun X =>
      { hom := mixedDefBijSetCongr Md Sd X.obj.2.definable (resSet_extSet Sd e helem X.obj.2.definable).symm
        inv := mixedDefBijSetCongr Md Sd (resSet_definable Sd e helem (extSet_definable Sd e X.obj.2.definable))
          (resSet_extSet Sd e helem X.obj.2.definable)
        hom_inv_id := MixedDefBij.ext Md Sd (fun _ => rfl)
        inv_hom_id := MixedDefBij.ext Md Sd (fun _ => rfl) })
    (fun {X Y} f => by
      apply MixedDefBij.ext; intro x; apply Subtype.ext
      exact (resMixedDefBij_extMixedDefBij_val Sd e helem X.obj.2.definable Y.obj.2.definable f
        (setOfEq (resSet_extSet Sd e helem X.obj.2.definable).symm x)).symm)
  counitIso := NatIso.ofComponents
    (fun Y =>
      { hom := mixedDefBijSetCongr Mc (imageBase Sd e)
          (extSet_definable Sd e (resSet_definable Sd e helem Y.obj.2.definable))
          (extSet_resSet Sd e helem Y.obj.2.definable)
        inv := mixedDefBijSetCongr Mc (imageBase Sd e) Y.obj.2.definable
          (extSet_resSet Sd e helem Y.obj.2.definable).symm
        hom_inv_id := MixedDefBij.ext Mc (imageBase Sd e) (fun _ => rfl)
        inv_hom_id := MixedDefBij.ext Mc (imageBase Sd e) (fun _ => rfl) })
    (fun {X Y} g => mixedCounit_naturality Sd e helem X.obj.2.definable Y.obj.2.definable g)
  functor_unitIso_comp X := mixed_functor_unitIso_comp Sd e helem X.obj.2.definable

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- **Category equivalence 3**: `RVCat Md Sd k ≌ RVCat Mc B k`. -/
def elemRVCatEquiv (k : ℕ) :
    RVCat Md Sd k ≌ RVCat Mc (imageBase Sd e) k where
  functor :=
    { obj := fun U => ⟨extRVObj Sd e helem weakRV U.obj⟩
      map := fun {U V} f => extRVDefBij Sd e helem U.obj.definable V.obj.definable f
      map_id := fun U => extRVDefBij_id Sd e helem U.obj.definable
      map_comp := fun {U V W} f g =>
        extRVDefBij_comp Sd e helem U.obj.definable V.obj.definable W.obj.definable f g }
  inverse :=
    { obj := fun U => ⟨resRVObj Sd e helem weakRV U.obj⟩
      map := fun f => resRVDefBij Sd e helem f
      map_id := fun U => resRVDefBij_id Sd e helem U.obj.definable
      map_comp := fun f g => resRVDefBij_comp Sd e helem f g }
  unitIso := NatIso.ofComponents
    (fun U =>
      { hom := rvDefBijSetCongr Md Sd U.obj.definable (resRVSet_extRVSet Sd e helem U.obj.definable).symm
        inv := rvDefBijSetCongr Md Sd (resRVSet_definable Sd e helem (extRVSet_definable Sd e U.obj.definable))
          (resRVSet_extRVSet Sd e helem U.obj.definable)
        hom_inv_id := RVDefBij.ext Md Sd (fun _ => rfl)
        inv_hom_id := RVDefBij.ext Md Sd (fun _ => rfl) })
    (fun {U V} f => by
      apply RVDefBij.ext; intro x; apply Subtype.ext
      exact (resRVDefBij_extRVDefBij_val Sd e helem U.obj.definable V.obj.definable f
        (setOfEq (resRVSet_extRVSet Sd e helem U.obj.definable).symm x)).symm)
  counitIso := NatIso.ofComponents
    (fun V =>
      { hom := rvDefBijSetCongr Mc (imageBase Sd e)
          (extRVSet_definable Sd e (resRVSet_definable Sd e helem V.obj.definable))
          (extRVSet_resRVSet Sd e helem V.obj.definable)
        inv := rvDefBijSetCongr Mc (imageBase Sd e) V.obj.definable
          (extRVSet_resRVSet Sd e helem V.obj.definable).symm
        hom_inv_id := RVDefBij.ext Mc (imageBase Sd e) (fun _ => rfl)
        inv_hom_id := RVDefBij.ext Mc (imageBase Sd e) (fun _ => rfl) })
    (fun {U V} g => rvCounit_naturality Sd e helem U.obj.definable V.obj.definable g)
  functor_unitIso_comp U := rv_functor_unitIso_comp Sd e helem U.obj.definable

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- **Category equivalence 4**: `RESGradedCat Md Sd (signedLabel O hO) k ≌ RESGradedCat Mc B (signedLabel Oc hOc) k`. -/
def elemRESGradedCatEquiv (k : ℕ) :
    RESGradedCat Md Sd (signedLabel O hO) k ≌
      RESGradedCat Mc (imageBase Sd e) (signedLabel Oc hOc) k where
  functor :=
    { obj := fun U => ⟨extRVObj Sd e helem weakRV U.obj,
        (extRVSet_finite_signedLabel_iff Sd e helem U.obj.definable).mpr U.isResidue⟩
      map := fun {U V} f => extRVDefBij Sd e helem U.obj.definable V.obj.definable f
      map_id := fun U => extRVDefBij_id Sd e helem U.obj.definable
      map_comp := fun {U V W} f g =>
        extRVDefBij_comp Sd e helem U.obj.definable V.obj.definable W.obj.definable f g }
  inverse :=
    { obj := fun U => ⟨resRVObj Sd e helem weakRV U.obj,
        (resRVSet_finite_signedLabel_iff Sd e helem U.obj.definable).mpr U.isResidue⟩
      map := fun f => resRVDefBij Sd e helem f
      map_id := fun U => resRVDefBij_id Sd e helem U.obj.definable
      map_comp := fun f g => resRVDefBij_comp Sd e helem f g }
  unitIso := NatIso.ofComponents
    (fun U =>
      { hom := rvDefBijSetCongr Md Sd U.obj.definable (resRVSet_extRVSet Sd e helem U.obj.definable).symm
        inv := rvDefBijSetCongr Md Sd (resRVSet_definable Sd e helem (extRVSet_definable Sd e U.obj.definable))
          (resRVSet_extRVSet Sd e helem U.obj.definable)
        hom_inv_id := RVDefBij.ext Md Sd (fun _ => rfl)
        inv_hom_id := RVDefBij.ext Md Sd (fun _ => rfl) })
    (fun {U V} f => (elemRVCatEquiv Sd e helem weakRV k).unitIso.hom.naturality (X := ⟨U.obj⟩) (Y := ⟨V.obj⟩) f)
  counitIso := NatIso.ofComponents
    (fun V =>
      { hom := rvDefBijSetCongr Mc (imageBase Sd e)
          (extRVSet_definable Sd e (resRVSet_definable Sd e helem V.obj.definable))
          (extRVSet_resRVSet Sd e helem V.obj.definable)
        inv := rvDefBijSetCongr Mc (imageBase Sd e) V.obj.definable
          (extRVSet_resRVSet Sd e helem V.obj.definable).symm
        hom_inv_id := RVDefBij.ext Mc (imageBase Sd e) (fun _ => rfl)
        inv_hom_id := RVDefBij.ext Mc (imageBase Sd e) (fun _ => rfl) })
    (fun {U V} g => (elemRVCatEquiv Sd e helem weakRV k).counitIso.hom.naturality (X := ⟨U.obj⟩) (Y := ⟨V.obj⟩) g)
  functor_unitIso_comp U := (elemRVCatEquiv Sd e helem weakRV k).functor_unitIso_comp ⟨U.obj⟩

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private def familyUnitHom (F : RVFamily Md Sd) :
    RVFamilyDefBij Md Sd F (resRVFamily Sd e helem (extRVFamily Sd e F)) where
  equiv := Equiv.sigmaCongrRight fun i => setOfEq (resRVSet_extRVSet Sd e helem (F.definable i)).symm
  graph i j := by
    haveI := F.finiteCoord
    obtain ⟨φ, hφ⟩ := (RVFamilyDefBij.refl Md Sd F).graph i j
    refine ⟨φ, fun a => Iff.trans ?_ (hφ a)⟩
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      refine ⟨x, setOfEq (resRVSet_extRVSet Sd e helem (F.definable j)) y, hx, hy, ?_⟩
      have hfst : i = j := congrArg Sigma.fst h
      subst hfst
      have hval : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval))
    · rintro ⟨x, y, hx, hy, h⟩
      refine ⟨x, setOfEq (resRVSet_extRVSet Sd e helem (F.definable j)).symm y, hx, hy, ?_⟩
      have hfst : i = j := congrArg Sigma.fst h
      subst hfst
      have hval : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private def familyCounitHom (F : RVFamily Mc (imageBase Sd e)) :
    RVFamilyDefBij Mc (imageBase Sd e) (extRVFamily Sd e (resRVFamily Sd e helem F)) F where
  equiv := Equiv.sigmaCongrRight fun i => by
    haveI := F.finiteCoord
    exact setOfEq (extRVSet_resRVSet Sd e helem (F.definable i))
  graph i j := by
    haveI := F.finiteCoord
    obtain ⟨φ, hφ⟩ := (RVFamilyDefBij.refl Mc (imageBase Sd e) F).graph i j
    refine ⟨φ, fun a => Iff.trans ?_ (hφ a)⟩
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      refine ⟨setOfEq (extRVSet_resRVSet Sd e helem (F.definable i)) x, y, hx, hy, ?_⟩
      have hfst : i = j := congrArg Sigma.fst h
      subst hfst
      have hval : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval))
    · rintro ⟨x, y, hx, hy, h⟩
      refine ⟨setOfEq (extRVSet_resRVSet Sd e helem (F.definable i)).symm x, y, hx, hy, ?_⟩
      have hfst : i = j := congrArg Sigma.fst h
      subst hfst
      have hval : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem familyUnit_naturality {F₁ F₂ : RVFamily Md Sd} (f : RVFamilyDefBij Md Sd F₁ F₂) :
    f.trans Md Sd (familyUnitHom Sd e helem F₂) =
      (familyUnitHom Sd e helem F₁).trans Md Sd
        (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem f)) := by
  apply RVFamilyDefBij.ext; intro p
  let q := (familyUnitHom Sd e helem F₁).equiv p
  obtain ⟨hfst, hval⟩ := resRVFamilyDefBij_extRVFamilyDefBij_spec Sd e helem f q
  have hq' : (⟨q.1, setOfEq (resRVSet_extRVSet Sd e helem (F₁.definable q.1)) q.2⟩ : F₁.Points) = p :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))
  rw [hq'] at hfst hval
  change (familyUnitHom Sd e helem F₂).equiv (f.equiv p) =
    (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem f)).equiv q
  rcases hR : (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem f)).equiv q with ⟨j, y⟩
  rcases hL : f.equiv p with ⟨j', z⟩
  rw [hR, hL] at hfst hval
  dsimp only at hfst hval
  change (⟨j', setOfEq (resRVSet_extRVSet Sd e helem (F₂.definable j')).symm z⟩ :
    (resRVFamily Sd e helem (extRVFamily Sd e F₂)).Points) = ⟨j, y⟩
  subst hfst
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hval).symm))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem familyCounit_naturality {F₁ F₂ : RVFamily Mc (imageBase Sd e)}
    (g : RVFamilyDefBij Mc (imageBase Sd e) F₁ F₂) :
    (extRVFamilyDefBij Sd e helem (resRVFamilyDefBij Sd e helem g)).trans Mc (imageBase Sd e)
        (familyCounitHom Sd e helem F₂) =
      (familyCounitHom Sd e helem F₁).trans Mc (imageBase Sd e) g := by
  haveI := F₁.finiteCoord; haveI := F₂.finiteCoord
  apply resRVFamilyDefBij_injective Sd e helem
  rw [resRVFamilyDefBij_comp Sd e helem, resRVFamilyDefBij_comp Sd e helem]
  apply RVFamilyDefBij.ext; intro p
  let q1 := (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem (resRVFamilyDefBij Sd e helem g))).equiv p
  let q2 := (resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem F₁)).equiv p
  have h1 := resRVFamilyDefBij_apply Sd e helem (familyCounitHom Sd e helem F₂) q1
  have h2 := resRVFamilyDefBij_apply Sd e helem g q2
  have h3 := resRVFamilyDefBij_apply Sd e helem (familyCounitHom Sd e helem F₁) p
  obtain ⟨h4fst, h4val⟩ := resRVFamilyDefBij_extRVFamilyDefBij_spec Sd e helem (resRVFamilyDefBij Sd e helem g) p
  let pRes : (resRVFamily Sd e helem F₁).Points :=
    ⟨p.1, setOfEq (resRVSet_extRVSet Sd e helem (resRVSet_definable Sd e helem (F₁.definable p.1))) p.2⟩
  have hp_arg : (⟨q2.1, ⟨e.toEmbedding .rv ∘ q2.2.val, q2.2.property⟩⟩ : F₁.Points) =
      ⟨p.1, ⟨e.toEmbedding .rv ∘ p.2.val, pRes.2.property⟩⟩ := h3
  rw [hp_arg] at h2
  have h5 := resRVFamilyDefBij_apply Sd e helem g pRes
  have hEq : (⟨((resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem F₂)).equiv q1).1,
      ⟨e.toEmbedding .rv ∘ ((resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem F₂)).equiv q1).2.val,
        ((resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem F₂)).equiv q1).2.property⟩⟩ :
      F₂.Points) =
      ⟨((resRVFamilyDefBij Sd e helem g).equiv q2).1,
      ⟨e.toEmbedding .rv ∘ ((resRVFamilyDefBij Sd e helem g).equiv q2).2.val,
        ((resRVFamilyDefBij Sd e helem g).equiv q2).2.property⟩⟩ := by
    rw [h1, h2]
    refine Eq.trans ?_ h5
    have h4f : q1.1 = ((resRVFamilyDefBij Sd e helem g).equiv pRes).1 := h4fst
    have h4v : HEq q1.2.val ((resRVFamilyDefBij Sd e helem g).equiv pRes).2.val := h4val
    rcases hq1 : q1 with ⟨j, y⟩
    rcases hr : (resRVFamilyDefBij Sd e helem g).equiv pRes with ⟨j', z⟩
    rw [hq1, hr] at h4f h4v
    dsimp only at h4f h4v
    subst h4f
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg (e.toEmbedding .rv ∘ ·) (eq_of_heq h4v))))
  change (resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem F₂)).equiv q1 =
    (resRVFamilyDefBij Sd e helem g).equiv q2
  rcases hL : (resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem F₂)).equiv q1 with ⟨j₁, y₁⟩
  rcases hR : (resRVFamilyDefBij Sd e helem g).equiv q2 with ⟨j₂, y₂⟩
  rw [hL, hR] at hEq
  dsimp only at hEq
  have hj : j₁ = j₂ := congrArg (Sigma.fst : F₂.Points → F₂.Tag) hEq
  subst hj
  have hy : (⟨e.toEmbedding .rv ∘ y₁.val, y₁.property⟩ : F₂.piece j₁) =
      ⟨e.toEmbedding .rv ∘ y₂.val, y₂.property⟩ := eq_of_heq (Sigma.mk.inj hEq).2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun k =>
    (e.toEmbedding .rv).injective (congrFun (congrArg Subtype.val hy) k))))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem family_functor_unitIso_comp (F : RVFamily Md Sd) :
    (extRVFamilyDefBij Sd e helem (familyUnitHom Sd e helem F)).trans Mc (imageBase Sd e)
        (familyCounitHom Sd e helem (extRVFamily Sd e F)) =
      RVFamilyDefBij.refl Mc (imageBase Sd e) (extRVFamily Sd e F) := by
  haveI := F.finiteCoord
  apply resRVFamilyDefBij_injective Sd e helem
  rw [resRVFamilyDefBij_comp Sd e helem, resRVFamilyDefBij_id Sd e helem]
  apply RVFamilyDefBij.ext; intro p
  let q := (resRVFamilyDefBij Sd e helem (extRVFamilyDefBij Sd e helem (familyUnitHom Sd e helem F))).equiv p
  have h1 := resRVFamilyDefBij_apply Sd e helem (familyCounitHom Sd e helem (extRVFamily Sd e F)) q
  obtain ⟨hfst, hval⟩ := resRVFamilyDefBij_extRVFamilyDefBij_spec Sd e helem (familyUnitHom Sd e helem F) p
  have hEq : (⟨((resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem (extRVFamily Sd e F))).equiv q).1,
      ⟨e.toEmbedding .rv ∘ ((resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem (extRVFamily Sd e F))).equiv q).2.val,
        ((resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem (extRVFamily Sd e F))).equiv q).2.property⟩⟩ :
      (extRVFamily Sd e F).Points) =
      ⟨p.1, ⟨e.toEmbedding .rv ∘ p.2.val, p.2.property⟩⟩ := by
    rw [h1]
    change (⟨q.1, ⟨e.toEmbedding .rv ∘ q.2.val,
      (setOfEq (extRVSet_resRVSet Sd e helem ((extRVFamily Sd e F).definable q.1))
        ⟨e.toEmbedding .rv ∘ q.2.val, q.2.property⟩).property⟩⟩ : (extRVFamily Sd e F).Points) = _
    have hqf : q.1 = p.1 := hfst
    have hqv : HEq q.2.val p.2.val := hval
    rcases hq : q with ⟨j, y⟩
    rw [hq] at hqf hqv
    dsimp only at hqf hqv
    cases p with
    | mk i x =>
      dsimp only at hqf hqv
      subst hqf
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg (e.toEmbedding .rv ∘ ·) (eq_of_heq hqv))))
  change (resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem (extRVFamily Sd e F))).equiv q = p
  rcases hL : (resRVFamilyDefBij Sd e helem (familyCounitHom Sd e helem (extRVFamily Sd e F))).equiv q with ⟨j, y⟩
  rw [hL] at hEq
  dsimp only at hEq
  cases p with
  | mk i x =>
    dsimp only at hEq
    have hj : j = i := congrArg (Sigma.fst : (extRVFamily Sd e F).Points → F.Tag) hEq
    subst hj
    have hy : (⟨e.toEmbedding .rv ∘ y.val, y.property⟩ : (extRVFamily Sd e F).piece j) =
        ⟨e.toEmbedding .rv ∘ x.val, x.property⟩ := eq_of_heq (Sigma.mk.inj hEq).2
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun k =>
      (e.toEmbedding .rv).injective (congrFun (congrArg Subtype.val hy) k))))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- **Category equivalence 5**: `RESCat Md Sd (signedLabel O hO) ≌ RESCat Mc B (signedLabel Oc hOc)`. -/
def elemRESCatEquiv :
    RESCat Md Sd (signedLabel O hO) ≌
      RESCat Mc (imageBase Sd e) (signedLabel Oc hOc) where
  functor :=
    { obj := fun F => ⟨extRVFamily Sd e F.obj,
        (extRVFamily_hasFiniteValues_iff Sd e helem F.obj).mpr F.hasFiniteValues⟩
      map := fun f => extRVFamilyDefBij Sd e helem f
      map_id := fun F => extRVFamilyDefBij_id Sd e helem F.obj
      map_comp := fun f g => extRVFamilyDefBij_comp Sd e helem f g }
  inverse :=
    { obj := fun F => ⟨resRVFamily Sd e helem F.obj,
        (resRVFamily_hasFiniteValues_iff Sd e helem F.obj).mpr F.hasFiniteValues⟩
      map := fun f => resRVFamilyDefBij Sd e helem f
      map_id := fun F => resRVFamilyDefBij_id Sd e helem F.obj
      map_comp := fun f g => resRVFamilyDefBij_comp Sd e helem f g }
  unitIso := NatIso.ofComponents
    (fun F =>
      { hom := familyUnitHom Sd e helem F.obj
        inv := (familyUnitHom Sd e helem F.obj).symm Md Sd
        hom_inv_id := RVFamilyDefBij.ext Md Sd (fun x => (familyUnitHom Sd e helem F.obj).equiv.symm_apply_apply x)
        inv_hom_id := RVFamilyDefBij.ext Md Sd (fun y => (familyUnitHom Sd e helem F.obj).equiv.apply_symm_apply y) })
    (fun f => familyUnit_naturality Sd e helem f)
  counitIso := NatIso.ofComponents
    (fun F =>
      { hom := familyCounitHom Sd e helem F.obj
        inv := (familyCounitHom Sd e helem F.obj).symm Mc (imageBase Sd e)
        hom_inv_id := RVFamilyDefBij.ext Mc (imageBase Sd e)
          (fun x => (familyCounitHom Sd e helem F.obj).equiv.symm_apply_apply x)
        inv_hom_id := RVFamilyDefBij.ext Mc (imageBase Sd e)
          (fun y => (familyCounitHom Sd e helem F.obj).equiv.apply_symm_apply y) })
    (fun g => familyCounit_naturality Sd e helem g)
  functor_unitIso_comp F := family_functor_unitIso_comp Sd e helem F.obj

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- **Category equivalence 6**: `RVTotalCat Md Sd ≌ RVTotalCat Mc B`. -/
def elemRVTotalCatEquiv :
    RVTotalCat Md Sd ≌ RVTotalCat Mc (imageBase Sd e) where
  functor :=
    { obj := fun U => ⟨extTaggedObj Sd e helem weakRV U.obj⟩
      map := fun f => extRVTaggedDefBij Sd e helem weakRV f
      map_id := fun U => RVTaggedDefBij.ext Mc (imageBase Sd e)
        (fun x => congrArg (fun g : RVFamilyDefBij Mc (imageBase Sd e) _ _ => g.equiv x)
          (extRVFamilyDefBij_id Sd e helem (taggedGradedFamily Md Sd U.obj.2)))
      map_comp := fun f g => RVTaggedDefBij.ext Mc (imageBase Sd e)
        (fun x => congrArg (fun h : RVFamilyDefBij Mc (imageBase Sd e) _ _ => h.equiv x)
          (extRVFamilyDefBij_comp Sd e helem f.toRVFamilyDefBij g.toRVFamilyDefBij)) }
  inverse :=
    { obj := fun U => ⟨resTaggedObj Sd e helem weakRV U.obj⟩
      map := fun f => resRVTaggedDefBij Sd e helem weakRV f
      map_id := fun U => RVTaggedDefBij.ext Md Sd
        (fun x => congrArg (fun g : RVFamilyDefBij Md Sd _ _ => g.equiv x)
          (resRVFamilyDefBij_id Sd e helem (taggedGradedFamily Mc (imageBase Sd e) U.obj.2)))
      map_comp := fun f g => RVTaggedDefBij.ext Md Sd
        (fun x => congrArg (fun h : RVFamilyDefBij Md Sd _ _ => h.equiv x)
          (resRVFamilyDefBij_comp Sd e helem f.toRVFamilyDefBij g.toRVFamilyDefBij)) }
  unitIso := NatIso.ofComponents
    (fun U =>
      { hom := ⟨familyUnitHom Sd e helem (taggedGradedFamily Md Sd U.obj.2), fun _ => rfl⟩
        inv := ⟨(familyUnitHom Sd e helem (taggedGradedFamily Md Sd U.obj.2)).symm Md Sd, fun _ => rfl⟩
        hom_inv_id := RVTaggedDefBij.ext Md Sd
          (fun x => (familyUnitHom Sd e helem (taggedGradedFamily Md Sd U.obj.2)).equiv.symm_apply_apply x)
        inv_hom_id := RVTaggedDefBij.ext Md Sd
          (fun y => (familyUnitHom Sd e helem (taggedGradedFamily Md Sd U.obj.2)).equiv.apply_symm_apply y) })
    (fun f => RVTaggedDefBij.ext Md Sd (fun x =>
      congrArg (fun h : RVFamilyDefBij Md Sd _ _ => h.equiv x)
        (familyUnit_naturality Sd e helem f.toRVFamilyDefBij)))
  counitIso := NatIso.ofComponents
    (fun U =>
      { hom := ⟨familyCounitHom Sd e helem (taggedGradedFamily Mc (imageBase Sd e) U.obj.2), fun _ => rfl⟩
        inv := ⟨(familyCounitHom Sd e helem (taggedGradedFamily Mc (imageBase Sd e) U.obj.2)).symm Mc (imageBase Sd e), fun _ => rfl⟩
        hom_inv_id := RVTaggedDefBij.ext Mc (imageBase Sd e)
          (fun x => (familyCounitHom Sd e helem (taggedGradedFamily Mc (imageBase Sd e) U.obj.2)).equiv.symm_apply_apply x)
        inv_hom_id := RVTaggedDefBij.ext Mc (imageBase Sd e)
          (fun y => (familyCounitHom Sd e helem (taggedGradedFamily Mc (imageBase Sd e) U.obj.2)).equiv.apply_symm_apply y) })
    (fun g => RVTaggedDefBij.ext Mc (imageBase Sd e) (fun x =>
      congrArg (fun h : RVFamilyDefBij Mc (imageBase Sd e) _ _ => h.equiv x)
        (familyCounit_naturality Sd e helem g.toRVFamilyDefBij)))
  functor_unitIso_comp U := RVTaggedDefBij.ext Mc (imageBase Sd e) (fun x =>
    congrArg (fun h : RVFamilyDefBij Mc (imageBase Sd e) _ _ => h.equiv x)
      (family_functor_unitIso_comp Sd e helem (taggedGradedFamily Md Sd U.obj.2)))

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- **Category equivalence 7**: `RVAtMostCat Md Sd k ≌ RVAtMostCat Mc B k`. -/
def elemRVAtMostCatEquiv (k : ℕ) :
    RVAtMostCat Md Sd k ≌ RVAtMostCat Mc (imageBase Sd e) k where
  functor :=
    { obj := fun U => ⟨extTaggedObj Sd e helem weakRV U.obj,
        (extTaggedObj_degreeAtMost_iff Sd e helem weakRV k U.obj).mpr U.degreeAtMost⟩
      map := fun f => extRVTaggedDefBij Sd e helem weakRV f
      map_id := fun U => (elemRVTotalCatEquiv Sd e helem weakRV).functor.map_id ⟨U.obj⟩
      map_comp := fun {U V W} f g =>
        (elemRVTotalCatEquiv Sd e helem weakRV).functor.map_comp (X := ⟨U.obj⟩) (Y := ⟨V.obj⟩) (Z := ⟨W.obj⟩) f g }
  inverse :=
    { obj := fun U => ⟨resTaggedObj Sd e helem weakRV U.obj,
        (resTaggedObj_degreeAtMost_iff Sd e helem weakRV k U.obj).mpr U.degreeAtMost⟩
      map := fun f => resRVTaggedDefBij Sd e helem weakRV f
      map_id := fun U => (elemRVTotalCatEquiv Sd e helem weakRV).inverse.map_id ⟨U.obj⟩
      map_comp := fun {U V W} f g =>
        (elemRVTotalCatEquiv Sd e helem weakRV).inverse.map_comp (X := ⟨U.obj⟩) (Y := ⟨V.obj⟩) (Z := ⟨W.obj⟩) f g }
  unitIso := NatIso.ofComponents
    (fun U =>
      { hom := (elemRVTotalCatEquiv Sd e helem weakRV).unitIso.hom.app ⟨U.obj⟩
        inv := (elemRVTotalCatEquiv Sd e helem weakRV).unitIso.inv.app ⟨U.obj⟩
        hom_inv_id := (elemRVTotalCatEquiv Sd e helem weakRV).unitIso.hom_inv_id_app ⟨U.obj⟩
        inv_hom_id := (elemRVTotalCatEquiv Sd e helem weakRV).unitIso.inv_hom_id_app ⟨U.obj⟩ })
    (fun {U V} f => (elemRVTotalCatEquiv Sd e helem weakRV).unitIso.hom.naturality (X := ⟨U.obj⟩) (Y := ⟨V.obj⟩) f)
  counitIso := NatIso.ofComponents
    (fun U =>
      { hom := (elemRVTotalCatEquiv Sd e helem weakRV).counitIso.hom.app ⟨U.obj⟩
        inv := (elemRVTotalCatEquiv Sd e helem weakRV).counitIso.inv.app ⟨U.obj⟩
        hom_inv_id := (elemRVTotalCatEquiv Sd e helem weakRV).counitIso.hom_inv_id_app ⟨U.obj⟩
        inv_hom_id := (elemRVTotalCatEquiv Sd e helem weakRV).counitIso.inv_hom_id_app ⟨U.obj⟩ })
    (fun {U V} g => (elemRVTotalCatEquiv Sd e helem weakRV).counitIso.hom.naturality (X := ⟨U.obj⟩) (Y := ⟨V.obj⟩) g)
  functor_unitIso_comp U := (elemRVTotalCatEquiv Sd e helem weakRV).functor_unitIso_comp ⟨U.obj⟩

/-! #### Part 4F: Grothendieck semiring and ring isomorphisms along elementary embedding -/

private theorem elem_vfRelation_fwd
    {a b : VFExpression Md Sd} (h : VFRelation Md Sd a b) :
    VFRelation Mc (imageBase Sd e)
      (MvPolynomial.rename (elemVFObjEquiv Sd e helem terms hK hA weakRV) a)
      (MvPolynomial.rename (elemVFObjEquiv Sd e helem terms hK hA weakRV) b) := by
  cases h with
  | iso X Y hEq =>
    simp only [MvPolynomial.rename_X]
    refine .iso (elemVFObjEquiv Sd e helem terms hK hA weakRV X)
      (elemVFObjEquiv Sd e helem terms hK hA weakRV Y) ?_
    exact (mixedDefinablyEquivalent_res_iff Sd e helem
      (extSet_definable Sd e X.2.definable) (extSet_definable Sd e Y.2.definable)).mp
      (by rw [resSet_extSet Sd e helem, resSet_extSet Sd e helem]; exact hEq)
  | zero X hEmp =>
    simp only [MvPolynomial.rename_X, map_zero]
    refine .zero (elemVFObjEquiv Sd e helem terms hK hA weakRV X) ?_
    exact (resSet_eq_empty_iff Sd e helem (extSet_definable Sd e X.2.definable)).mp
      (by rw [resSet_extSet Sd e helem]; exact hEmp)
  | one X hSing =>
    simp only [MvPolynomial.rename_X, map_one]
    refine .one (elemVFObjEquiv Sd e helem terms hK hA weakRV X) ?_
    exact (extSet_singleton_iff Sd e helem X.2.definable).mpr hSing
  | cut X Y Z D E' hD hE disj cover iY iZ =>
    simp only [MvPolynomial.rename_X, map_add]
    refine .cut (elemVFObjEquiv Sd e helem terms hK hA weakRV X)
      (elemVFObjEquiv Sd e helem terms hK hA weakRV Y)
      (elemVFObjEquiv Sd e helem terms hK hA weakRV Z)
      (extSet Sd e hD) (extSet Sd e hE)
      (extSet_definable Sd e hD) (extSet_definable Sd e hE)
      ((extSet_disjoint_iff Sd e helem hD hE).mpr disj)
      (by
        change extSet Sd e hD ∪ extSet Sd e hE = extSet Sd e X.2.definable
        rw [← extSet_union Sd e helem hD hE]
        exact eq_of_resSet_eq Sd e helem (extSet_definable Sd e _) (extSet_definable Sd e _)
          (by rw [resSet_extSet Sd e helem, resSet_extSet Sd e helem]; exact cover))
      ((mixedDefinablyEquivalent_res_iff Sd e helem (extSet_definable Sd e hD)
        (extSet_definable Sd e Y.2.definable)).mp
        (by rw [resSet_extSet Sd e helem, resSet_extSet Sd e helem]; exact iY))
      ((mixedDefinablyEquivalent_res_iff Sd e helem (extSet_definable Sd e hE)
        (extSet_definable Sd e Z.2.definable)).mp
        (by rw [resSet_extSet Sd e helem, resSet_extSet Sd e helem]; exact iZ))
  | product X Y Z hProd =>
    simp only [MvPolynomial.rename_X, map_mul]
    refine .product (elemVFObjEquiv Sd e helem terms hK hA weakRV X)
      (elemVFObjEquiv Sd e helem terms hK hA weakRV Y)
      (elemVFObjEquiv Sd e helem terms hK hA weakRV Z) ?_
    change MixedDefinablyEquivalent Mc (imageBase Sd e)
      (mixedProduct (extSet Sd e X.2.definable) (extSet Sd e Y.2.definable))
      (extSet Sd e Z.2.definable)
    rw [← extSet_mixedProduct Sd e helem X.2.definable Y.2.definable]
    exact (mixedDefinablyEquivalent_res_iff Sd e helem
      (extSet_definable Sd e _) (extSet_definable Sd e Z.2.definable)).mp
      (by rw [resSet_extSet Sd e helem, resSet_extSet Sd e helem]; exact hProd)

private theorem elem_vfRelation_bwd
    {a b : VFExpression Mc (imageBase Sd e)} (h : VFRelation Mc (imageBase Sd e) a b) :
    VFRelation Md Sd
      (MvPolynomial.rename (elemVFObjEquiv Sd e helem terms hK hA weakRV).symm a)
      (MvPolynomial.rename (elemVFObjEquiv Sd e helem terms hK hA weakRV).symm b) := by
  cases h with
  | iso X Y hEq =>
    simp only [MvPolynomial.rename_X]
    exact .iso _ _ ((mixedDefinablyEquivalent_res_iff Sd e helem X.2.definable Y.2.definable).mpr hEq)
  | zero X hEmp =>
    simp only [MvPolynomial.rename_X, map_zero]
    exact .zero _ ((resSet_eq_empty_iff Sd e helem X.2.definable).mpr hEmp)
  | one X hSing =>
    simp only [MvPolynomial.rename_X, map_one]
    exact .one _ ((resSet_singleton_iff Sd e helem X.2.definable).mpr hSing)
  | cut X Y Z D E' hD hE disj cover iY iZ =>
    simp only [MvPolynomial.rename_X, map_add]
    exact .cut _ _ _ (resSet e D) (resSet e E')
      (resSet_definable Sd e helem hD) (resSet_definable Sd e helem hE)
      ((resSet_disjoint_iff Sd e helem hD hE).mpr disj)
      (by change resSet e D ∪ resSet e E' = resSet e X.2.carrier; rw [← resSet_union, cover])
      ((mixedDefinablyEquivalent_res_iff Sd e helem hD Y.2.definable).mpr iY)
      ((mixedDefinablyEquivalent_res_iff Sd e helem hE Z.2.definable).mpr iZ)
  | product X Y Z hProd =>
    simp only [MvPolynomial.rename_X, map_mul]
    refine .product _ _ _ ?_
    change MixedDefinablyEquivalent Md Sd
      (mixedProduct (resSet e X.2.carrier) (resSet e Y.2.carrier))
      (resSet e Z.2.carrier)
    rw [← resSet_mixedProduct]
    exact (mixedDefinablyEquivalent_res_iff Sd e helem
      (MixedTaggedFamily.mixedProduct_definable X.2.definable Y.2.definable) Z.2.definable).mpr hProd

/-- Semiring isomorphism `VFSemiring Md Sd ≃+* VFSemiring Mc B`. -/
def elemVFSemiringEquiv :
    VFSemiring Md Sd ≃+* VFSemiring Mc (imageBase Sd e) := by
  let eObj := elemVFObjEquiv Sd e helem terms hK hA weakRV
  let fwdPoly := MvPolynomial.rename (R := ℕ) eObj
  let bwdPoly := MvPolynomial.rename (R := ℕ) eObj.symm
  let fwd : VFSemiring Md Sd →+* VFSemiring Mc (imageBase Sd e) :=
    (ringConGen (VFRelation Md Sd)).lift
      (((ringConGen (VFRelation Mc (imageBase Sd e))).mk').comp fwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun _ _ h =>
        field_scissors_sound Mc (imageBase Sd e) (elem_vfRelation_fwd Sd e helem terms hK hA weakRV h))
  let bwd : VFSemiring Mc (imageBase Sd e) →+* VFSemiring Md Sd :=
    (ringConGen (VFRelation Mc (imageBase Sd e))).lift
      (((ringConGen (VFRelation Md Sd)).mk').comp bwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun _ _ h =>
        field_scissors_sound Md Sd (elem_vfRelation_bwd Sd e helem terms hK hA weakRV h))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen (VFRelation Mc (imageBase Sd e))).mk'_surjective x
    change (ringConGen _).mk' (fwdPoly (bwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename,
      show (eObj ∘ eObj.symm) = id from funext fun y => eObj.apply_symm_apply y,
      MvPolynomial.rename_id]
    rfl
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen (VFRelation Md Sd)).mk'_surjective x
    change (ringConGen _).mk' (bwdPoly (fwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename,
      show (eObj.symm ∘ eObj) = id from funext fun y => eObj.symm_apply_apply y,
      MvPolynomial.rename_id]
    rfl

theorem elemVFSemiringEquiv_fieldClass (X : VFObject Md Sd) :
    elemVFSemiringEquiv Sd e helem terms hK hA weakRV (fieldClass Md Sd X) =
      fieldClass Mc (imageBase Sd e) (elemVFObjEquiv Sd e helem terms hK hA weakRV X) := by
  change (ringConGen _).mk' (MvPolynomial.rename _ (MvPolynomial.X X)) = _
  rw [MvPolynomial.rename_X]; rfl

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem elem_rvRelation_fwd
    {a b : RVExpression Md Sd} (h : RVRelation Md Sd a b) :
    RVRelation Mc (imageBase Sd e)
      (MvPolynomial.rename (elemGradedObjEquiv Sd e helem weakRV) a)
      (MvPolynomial.rename (elemGradedObjEquiv Sd e helem weakRV) b) := by
  cases h with
  | iso U V hEq =>
    simp only [MvPolynomial.rename_X]
    refine .iso (extRVObj Sd e helem weakRV U) (extRVObj Sd e helem weakRV V) ?_
    exact (rvDefinablyEquivalent_res_iff Sd e helem
      (extRVSet_definable Sd e U.definable) (extRVSet_definable Sd e V.definable)).mp
      (by rw [resRVSet_extRVSet Sd e helem, resRVSet_extRVSet Sd e helem]; exact hEq)
  | zero U hEmp =>
    simp only [MvPolynomial.rename_X, map_zero]
    refine .zero (extRVObj Sd e helem weakRV U) ?_
    exact (resRVSet_eq_empty_iff Sd e helem (extRVSet_definable Sd e U.definable)).mp
      (by rw [resRVSet_extRVSet Sd e helem]; exact hEmp)
  | one U hSing =>
    simp only [MvPolynomial.rename_X, map_one]
    refine .one (extRVObj Sd e helem weakRV U) ?_
    exact (resRVSet_singleton_iff Sd e helem (extRVSet_definable Sd e U.definable)).mp
      (by rw [resRVSet_extRVSet Sd e helem]; exact hSing)
  | cut U V W A' B' hA' hB' disj cover ea eb =>
    simp only [MvPolynomial.rename_X, map_add]
    refine .cut (extRVObj Sd e helem weakRV U) (extRVObj Sd e helem weakRV V)
      (extRVObj Sd e helem weakRV W)
      (extRVSet Sd e hA') (extRVSet Sd e hB')
      (extRVSet_definable Sd e hA') (extRVSet_definable Sd e hB')
      (by
        rw [Set.disjoint_iff_inter_eq_empty]
        apply eq_of_resRVSet_eq Sd e helem
          (isRVSet_inter (extRVSet_definable Sd e hA') (extRVSet_definable Sd e hB'))
          ⟨.falsum, fun _ => Iff.rfl⟩
        ext x
        change (x ∈ resRVSet e (extRVSet Sd e hA') ∧ x ∈ resRVSet e (extRVSet Sd e hB')) ↔ False
        rw [resRVSet_extRVSet Sd e helem, resRVSet_extRVSet Sd e helem]
        exact ⟨fun ⟨ha, hb⟩ => Set.disjoint_left.mp disj ha hb, False.elim⟩)
      (by
        have hUn : isRVSet Mc (imageBase Sd e) (extRVSet Sd e hA' ∪ extRVSet Sd e hB') :=
          (extRVSet_definable Sd e hA').union (extRVSet_definable Sd e hB')
        apply eq_of_resRVSet_eq Sd e helem hUn (extRVSet_definable Sd e U.definable)
        ext x
        change (x ∈ resRVSet e (extRVSet Sd e hA') ∨ x ∈ resRVSet e (extRVSet Sd e hB')) ↔
          x ∈ resRVSet e (extRVSet Sd e U.definable)
        rw [resRVSet_extRVSet Sd e helem, resRVSet_extRVSet Sd e helem, resRVSet_extRVSet Sd e helem]
        exact congrFun (congrArg Membership.mem cover) x |> eq_iff_iff.mp)
      ((rvDefinablyEquivalent_res_iff Sd e helem (extRVSet_definable Sd e hA')
        (extRVSet_definable Sd e V.definable)).mp
        (by rw [resRVSet_extRVSet Sd e helem, resRVSet_extRVSet Sd e helem]; exact ea))
      ((rvDefinablyEquivalent_res_iff Sd e helem (extRVSet_definable Sd e hB')
        (extRVSet_definable Sd e W.definable)).mp
        (by rw [resRVSet_extRVSet Sd e helem, resRVSet_extRVSet Sd e helem]; exact eb))
  | prod U V W hProd =>
    simp only [MvPolynomial.rename_X, map_mul]
    refine .prod (extRVObj Sd e helem weakRV U) (extRVObj Sd e helem weakRV V)
      (extRVObj Sd e helem weakRV W) ?_
    change RVDefinablyEquivalent Mc (imageBase Sd e).carrier
      (productSet (extRVSet Sd e U.definable) (extRVSet Sd e V.definable))
      (extRVSet Sd e W.definable)
    rw [← extRVSet_productSet Sd e helem U.definable V.definable]
    exact (rvDefinablyEquivalent_res_iff Sd e helem
      (extRVSet_definable Sd e _) (extRVSet_definable Sd e W.definable)).mp
      (by rw [resRVSet_extRVSet Sd e helem, resRVSet_extRVSet Sd e helem]; exact hProd)

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
private theorem elem_rvRelation_bwd
    {a b : RVExpression Mc (imageBase Sd e)} (h : RVRelation Mc (imageBase Sd e) a b) :
    RVRelation Md Sd
      (MvPolynomial.rename (elemGradedObjEquiv Sd e helem weakRV).symm a)
      (MvPolynomial.rename (elemGradedObjEquiv Sd e helem weakRV).symm b) := by
  cases h with
  | iso U V hEq =>
    simp only [MvPolynomial.rename_X]
    exact .iso (resRVObj Sd e helem weakRV U) (resRVObj Sd e helem weakRV V)
      ((rvDefinablyEquivalent_res_iff Sd e helem U.definable V.definable).mpr hEq)
  | zero U hEmp =>
    simp only [MvPolynomial.rename_X, map_zero]
    exact .zero (resRVObj Sd e helem weakRV U)
      ((resRVSet_eq_empty_iff Sd e helem U.definable).mpr hEmp)
  | one U hSing =>
    simp only [MvPolynomial.rename_X, map_one]
    exact .one (resRVObj Sd e helem weakRV U)
      ((resRVSet_singleton_iff Sd e helem U.definable).mpr hSing)
  | cut U V W A' B' hA' hB' disj cover ea eb =>
    simp only [MvPolynomial.rename_X, map_add]
    exact .cut (resRVObj Sd e helem weakRV U) (resRVObj Sd e helem weakRV V)
      (resRVObj Sd e helem weakRV W) (resRVSet e A') (resRVSet e B')
      (resRVSet_definable Sd e helem hA') (resRVSet_definable Sd e helem hB')
      (Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp disj ha hb)
      (by ext x; change e.toEmbedding .rv ∘ x ∈ A' ∨ e.toEmbedding .rv ∘ x ∈ B' ↔
            e.toEmbedding .rv ∘ x ∈ U.carrier
          rw [← cover]; rfl)
      ((rvDefinablyEquivalent_res_iff Sd e helem hA' V.definable).mpr ea)
      ((rvDefinablyEquivalent_res_iff Sd e helem hB' W.definable).mpr eb)
  | prod U V W hProd =>
    simp only [MvPolynomial.rename_X, map_mul]
    refine .prod (resRVObj Sd e helem weakRV U) (resRVObj Sd e helem weakRV V)
      (resRVObj Sd e helem weakRV W) ?_
    change RVDefinablyEquivalent Md Sd.carrier
      (productSet (resRVSet e U.carrier) (resRVSet e V.carrier))
      (resRVSet e W.carrier)
    have hprod : productSet (resRVSet e U.carrier) (resRVSet e V.carrier) =
        resRVSet e (productSet U.carrier V.carrier) := by
      ext x; rfl
    rw [hprod]
    exact (rvDefinablyEquivalent_res_iff Sd e helem
      (rv_product_definable U.definable V.definable) W.definable).mpr hProd

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Semiring isomorphism `RVSemiring Md Sd ≃+* RVSemiring Mc B`. -/
def elemRVSemiringEquiv :
    RVSemiring Md Sd ≃+* RVSemiring Mc (imageBase Sd e) := by
  let eObj := elemGradedObjEquiv Sd e helem weakRV
  let fwdPoly := MvPolynomial.rename (R := ℕ) eObj
  let bwdPoly := MvPolynomial.rename (R := ℕ) eObj.symm
  let fwd : RVSemiring Md Sd →+* RVSemiring Mc (imageBase Sd e) :=
    (ringConGen (RVRelation Md Sd)).lift
      (((ringConGen (RVRelation Mc (imageBase Sd e))).mk').comp fwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun _ _ h =>
        scissors_sound Mc (imageBase Sd e) (elem_rvRelation_fwd Sd e helem weakRV h))
  let bwd : RVSemiring Mc (imageBase Sd e) →+* RVSemiring Md Sd :=
    (ringConGen (RVRelation Mc (imageBase Sd e))).lift
      (((ringConGen (RVRelation Md Sd)).mk').comp bwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun _ _ h =>
        scissors_sound Md Sd (elem_rvRelation_bwd Sd e helem weakRV h))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen (RVRelation Mc (imageBase Sd e))).mk'_surjective x
    change (ringConGen _).mk' (fwdPoly (bwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename,
      show (eObj ∘ eObj.symm) = id from funext fun y => eObj.apply_symm_apply y,
      MvPolynomial.rename_id]
    rfl
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen (RVRelation Md Sd)).mk'_surjective x
    change (ringConGen _).mk' (bwdPoly (fwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename,
      show (eObj.symm ∘ eObj) = id from funext fun y => eObj.symm_apply_apply y,
      MvPolynomial.rename_id]
    rfl

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem elemRVSemiringEquiv_objectClass (U : GradedObject Md Sd) :
    elemRVSemiringEquiv Sd e helem weakRV (objectClass Md Sd U) =
      objectClass Mc (imageBase Sd e) (elemGradedObjEquiv Sd e helem weakRV U) := by
  change (ringConGen _).mk' (MvPolynomial.rename _ (MvPolynomial.X U)) = _
  rw [MvPolynomial.rename_X]; rfl

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Semiring isomorphism `ResidueSemiring Md Sd (signedLabel O hO) ≃+* ResidueSemiring Mc B (signedLabel Oc hOc)`. -/
def elemResidueSemiringEquiv :
    ResidueSemiring Md Sd (signedLabel O hO) ≃+*
      ResidueSemiring Mc (imageBase Sd e) (signedLabel Oc hOc) := by
  let eObj := elemResidueObjEquiv Sd e helem weakRV
  let fwdPoly := MvPolynomial.rename (R := ℕ) eObj
  let bwdPoly := MvPolynomial.rename (R := ℕ) eObj.symm
  have hRelFwd (a b : MvPolynomial (ResidueObject Md Sd (signedLabel O hO)) ℕ)
      (h : residueRelation Md Sd (signedLabel O hO) a b) :
      residueRelation Mc (imageBase Sd e) (signedLabel Oc hOc) (fwdPoly a) (fwdPoly b) := by
    unfold residueRelation at h ⊢
    have hcomp (p : MvPolynomial (ResidueObject Md Sd (signedLabel O hO)) ℕ) :
        MvPolynomial.rename Subtype.val (fwdPoly p) =
          MvPolynomial.rename (elemGradedObjEquiv Sd e helem weakRV) (MvPolynomial.rename Subtype.val p) := by
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
    rw [hcomp a, hcomp b]
    exact elem_rvRelation_fwd Sd e helem weakRV h
  have hRelBwd (a b : MvPolynomial (ResidueObject Mc (imageBase Sd e) (signedLabel Oc hOc)) ℕ)
      (h : residueRelation Mc (imageBase Sd e) (signedLabel Oc hOc) a b) :
      residueRelation Md Sd (signedLabel O hO) (bwdPoly a) (bwdPoly b) := by
    unfold residueRelation at h ⊢
    have hcomp (p : MvPolynomial (ResidueObject Mc (imageBase Sd e) (signedLabel Oc hOc)) ℕ) :
        MvPolynomial.rename Subtype.val (bwdPoly p) =
          MvPolynomial.rename (elemGradedObjEquiv Sd e helem weakRV).symm (MvPolynomial.rename Subtype.val p) := by
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl
    rw [hcomp a, hcomp b]
    exact elem_rvRelation_bwd Sd e helem weakRV h
  let fwd : ResidueSemiring Md Sd (signedLabel O hO) →+*
      ResidueSemiring Mc (imageBase Sd e) (signedLabel Oc hOc) :=
    (ringConGen _).lift (((ringConGen _).mk').comp fwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun a b h => Quotient.sound (RingConGen.Rel.of _ _ (hRelFwd a b h)))
  let bwd : ResidueSemiring Mc (imageBase Sd e) (signedLabel Oc hOc) →+*
      ResidueSemiring Md Sd (signedLabel O hO) :=
    (ringConGen _).lift (((ringConGen _).mk').comp bwdPoly.toRingHom)
      (RingCon.ringConGen_le.mpr fun a b h => Quotient.sound (RingConGen.Rel.of _ _ (hRelBwd a b h)))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen _).mk'_surjective x
    change (ringConGen _).mk' (fwdPoly (bwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename,
      show (eObj ∘ eObj.symm) = id from funext fun y => eObj.apply_symm_apply y,
      MvPolynomial.rename_id]
    rfl
  · apply RingHom.ext; intro x
    obtain ⟨p, rfl⟩ := (ringConGen _).mk'_surjective x
    change (ringConGen _).mk' (bwdPoly (fwdPoly p)) = (ringConGen _).mk' p
    rw [MvPolynomial.rename_rename,
      show (eObj.symm ∘ eObj) = id from funext fun y => eObj.symm_apply_apply y,
      MvPolynomial.rename_id]
    rfl

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem elemResidueSemiringEquiv_residueClass {k : ℕ} (U : RVObject Md Sd k)
    (hu : U.IsResidue Md Sd (signedLabel O hO)) :
    elemResidueSemiringEquiv Sd e helem weakRV (residueClass U hu) =
      residueClass (extRVObj Sd e helem weakRV U)
        ((extRVSet_finite_signedLabel_iff Sd e helem U.definable).mpr hu) := by
  change (ringConGen _).mk' (MvPolynomial.rename _ (MvPolynomial.X _)) = _
  rw [MvPolynomial.rename_X]; rfl

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Semiring isomorphism `RVFamily.Classes Md Sd ≃+* RVFamily.Classes Mc B`. -/
def elemRVFamilyClassesEquiv :
    RVFamily.Classes Md Sd ≃+* RVFamily.Classes Mc (imageBase Sd e) := by
  let fwdFun : RVFamily.Classes Md Sd → RVFamily.Classes Mc (imageBase Sd e) :=
    Quotient.lift (fun F => RVFamily.cls (extRVFamily Sd e F)) (fun F₁ F₂ ⟨f, hf⟩ =>
      Quotient.sound ⟨(extRVFamilyDefBij Sd e helem ⟨f, hf⟩).equiv,
        (extRVFamilyDefBij Sd e helem ⟨f, hf⟩).graph⟩)
  let bwdFun : RVFamily.Classes Mc (imageBase Sd e) → RVFamily.Classes Md Sd :=
    Quotient.lift (fun F => RVFamily.cls (resRVFamily Sd e helem F)) (fun F₁ F₂ ⟨f, hf⟩ =>
      Quotient.sound ⟨(resRVFamilyDefBij Sd e helem ⟨f, hf⟩).equiv,
        (resRVFamilyDefBij Sd e helem ⟨f, hf⟩).graph⟩)
  exact
    { toFun := fwdFun
      invFun := bwdFun
      left_inv := by
        rintro ⟨F⟩
        apply Quotient.sound
        haveI := F.finiteCoord
        refine RVFamily.iso_retag _ _ (Equiv.refl _) fun i => ?_
        have hEq : (resRVFamily Sd e helem (extRVFamily Sd e F)).piece i = F.piece i :=
          resRVSet_extRVSet Sd e helem (F.definable i)
        rw [hEq]
        exact rv_reindex_equivalent Md Sd (Equiv.refl _) _ (F.definable i)
      right_inv := by
        rintro ⟨F⟩
        apply Quotient.sound
        haveI := F.finiteCoord
        refine RVFamily.iso_retag _ _ (Equiv.refl _) fun i => ?_
        have hEq : (extRVFamily Sd e (resRVFamily Sd e helem F)).piece i = F.piece i :=
          extRVSet_resRVSet Sd e helem (F.definable i)
        rw [hEq]
        exact rv_reindex_equivalent Mc (imageBase Sd e) (Equiv.refl _) _ (F.definable i)
      map_mul' := by
        rintro ⟨F₁⟩ ⟨F₂⟩
        apply Quotient.sound
        haveI := F₁.finiteCoord; haveI := F₂.finiteCoord
        refine RVFamily.iso_retag _ _ (Equiv.refl _) fun ⟨i, j⟩ => ?_
        have hEq : (extRVFamily Sd e (F₁.product F₂)).piece (i, j) =
            ((extRVFamily Sd e F₁).product (extRVFamily Sd e F₂)).piece (i, j) :=
          extRVSet_productSet Sd e helem (F₁.definable i) (F₂.definable j)
        rw [hEq]
        exact rv_reindex_equivalent Mc (imageBase Sd e) (Equiv.refl _) _
          (((extRVFamily Sd e F₁).product (extRVFamily Sd e F₂)).definable (i, j))
      map_add' := by
        rintro ⟨F₁⟩ ⟨F₂⟩
        apply Quotient.sound
        haveI := F₁.finiteCoord; haveI := F₂.finiteCoord
        refine RVFamily.iso_retag _ _ (Equiv.refl _) fun i => ?_
        rcases i with i | j
        · exact rv_reindex_equivalent Mc (imageBase Sd e) (Equiv.refl _) _
            ((extRVFamily Sd e F₁).definable i)
        · exact rv_reindex_equivalent Mc (imageBase Sd e) (Equiv.refl _) _
            ((extRVFamily Sd e F₂).definable j) }

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
/-- Semiring isomorphism `K₊ RES` (`finiteValueFamilies`): `(Md, Sd) ≃+* (Mc, B)`. -/
def elemFiniteValueFamiliesEquiv :
    finiteValueFamilies Md Sd (signedLabel O hO) ≃+*
      finiteValueFamilies Mc (imageBase Sd e) (signedLabel Oc hOc) where
  toFun x := ⟨elemRVFamilyClassesEquiv Sd e helem x.1, by
    obtain ⟨F, hF, hx⟩ := x.2
    exact ⟨extRVFamily Sd e F, (extRVFamily_hasFiniteValues_iff Sd e helem F).mpr hF,
      by rw [← hx]; rfl⟩⟩
  invFun y := ⟨(elemRVFamilyClassesEquiv Sd e helem).symm y.1, by
    obtain ⟨F, hF, hy⟩ := y.2
    exact ⟨resRVFamily Sd e helem F, (resRVFamily_hasFiniteValues_iff Sd e helem F).mpr hF,
      by rw [← hy]; rfl⟩⟩
  left_inv x := Subtype.ext ((elemRVFamilyClassesEquiv Sd e helem).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((elemRVFamilyClassesEquiv Sd e helem).apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul (elemRVFamilyClassesEquiv Sd e helem) _ _)
  map_add' _ _ := Subtype.ext (map_add (elemRVFamilyClassesEquiv Sd e helem) _ _)

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem elemFiniteValueFamiliesEquiv_forgetDegree (a : ResidueSemiring Md Sd (signedLabel O hO)) :
    elemFiniteValueFamiliesEquiv Sd e helem (forgetDegree Md Sd (signedLabel O hO) a) =
      forgetDegree Mc (imageBase Sd e) (signedLabel Oc hOc)
        (elemResidueSemiringEquiv Sd e helem weakRV a) := by
  obtain ⟨p, rfl⟩ := (ringConGen (residueRelation Md Sd (signedLabel O hO))).mk'_surjective a
  have hhom : ((elemFiniteValueFamiliesEquiv Sd e helem).toRingHom.comp
        (forgetDegree Md Sd (signedLabel O hO))).comp
        (ringConGen (residueRelation Md Sd (signedLabel O hO))).mk' =
      ((forgetDegree Mc (imageBase Sd e) (signedLabel Oc hOc)).comp
        (elemResidueSemiringEquiv Sd e helem weakRV).toRingHom).comp
        (ringConGen (residueRelation Md Sd (signedLabel O hO))).mk' := by
    apply MvPolynomial.ringHom_ext
    · intro n
      change elemFiniteValueFamiliesEquiv Sd e helem
          (forgetDegree Md Sd (signedLabel O hO) ((ringConGen _).mk' (MvPolynomial.C n))) =
        forgetDegree Mc (imageBase Sd e) (signedLabel Oc hOc)
          (elemResidueSemiringEquiv Sd e helem weakRV ((ringConGen _).mk' (MvPolynomial.C n)))
      rw [show (MvPolynomial.C n : MvPolynomial _ ℕ) = (n : MvPolynomial _ ℕ) from rfl]
      simp only [map_natCast]
    · rintro ⟨⟨k, U⟩, hu⟩
      apply Subtype.ext
      change elemRVFamilyClassesEquiv Sd e helem
          ((forgetDegree Md Sd (signedLabel O hO) (residueClass U hu) : RVFamily.Classes Md Sd)) =
        (forgetDegree Mc (imageBase Sd e) (signedLabel Oc hOc)
          (elemResidueSemiringEquiv Sd e helem weakRV (residueClass U hu)) :
            RVFamily.Classes Mc (imageBase Sd e))
      rw [forgetDegree_class, elemResidueSemiringEquiv_residueClass, forgetDegree_class]
      exact Quotient.sound (RVFamily.iso_refl _)
  exact DFunLike.congr_fun hhom p

/-! ##### Compatibility with distinguished classes, lifting, and dimension invariance -/

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem elemRVSemiringEquiv_residuePoint :
    elemRVSemiringEquiv Sd e helem weakRV (residuePointClass O hO P Sd) =
      residuePointClass Oc hOc Pc (imageBase Sd e) := by
  change elemRVSemiringEquiv Sd e helem weakRV (objectClass Md Sd _) =
    objectClass Mc (imageBase Sd e) _
  rw [elemRVSemiringEquiv_objectClass]
  apply scissors_sound Mc (imageBase Sd e)
  apply RVRelation.iso
  have hcar : (extRVObj Sd e helem weakRV (residuePointObject O hO P Sd)).carrier =
      (residuePointObject Oc hOc Pc (imageBase Sd e)).carrier := by
    apply eq_of_resRVSet_eq Sd e helem (extRVSet_definable Sd e _)
      (residuePointObject Oc hOc Pc (imageBase Sd e)).definable
    rw [resRVSet_extRVSet Sd e helem, resRVSet_residuePointObject Sd e]
  change RVDefinablyEquivalent Mc (imageBase Sd e).carrier
    (extRVObj Sd e helem weakRV (residuePointObject O hO P Sd)).carrier
    (residuePointObject Oc hOc Pc (imageBase Sd e)).carrier
  rw [hcar]
  exact rv_reindex_equivalent Mc (imageBase Sd e) (Equiv.refl _) _
    (residuePointObject Oc hOc Pc (imageBase Sd e)).definable

include terms hK hA in
omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem elemRVSemiringEquiv_multiplier
    (neg : rv O (-1) ∈ Sd.carrier .rv) (negB : rv Oc (-1) ∈ (imageBase Sd e).carrier .rv) :
    elemRVSemiringEquiv Sd e helem weakRV (multiplierClass O hO P Sd neg) =
      multiplierClass Oc hOc Pc (imageBase Sd e) negB := by
  change elemRVSemiringEquiv Sd e helem weakRV (objectClass Md Sd _) =
    objectClass Mc (imageBase Sd e) _
  rw [elemRVSemiringEquiv_objectClass]
  apply scissors_sound Mc (imageBase Sd e)
  apply RVRelation.iso
  have hcar : (extRVObj Sd e helem weakRV (multiplierObject O hO P Sd neg)).carrier =
      (multiplierObject Oc hOc Pc (imageBase Sd e) negB).carrier := by
    apply eq_of_resRVSet_eq Sd e helem (extRVSet_definable Sd e _)
      (multiplierObject Oc hOc Pc (imageBase Sd e) negB).definable
    rw [resRVSet_extRVSet Sd e helem, resRVSet_multiplierObject Sd e terms hK hA neg negB]
  change RVDefinablyEquivalent Mc (imageBase Sd e).carrier
    (extRVObj Sd e helem weakRV (multiplierObject O hO P Sd neg)).carrier
    (multiplierObject Oc hOc Pc (imageBase Sd e) negB).carrier
  rw [hcar]
  exact rv_reindex_equivalent Mc (imageBase Sd e) (Equiv.refl _) _
    (multiplierObject Oc hOc Pc (imageBase Sd e) negB).definable

omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem resSet_objectLift_extRVObj {k : ℕ} (U : RVObject Md Sd k) :
    resSet e (ObjectLift.carrier (extRVObj Sd e helem weakRV U)) = ObjectLift.carrier U := by
  rw [resSet_objectLift_carrier_eq Sd e helem (extRVObj Sd e helem weakRV U)]
  ext a
  change (∃ u : resRVSet e (extRVSet Sd e U.definable), u.val = a .rv ∧
      resRVMap Sd e helem (extRVObj Sd e helem weakRV U).label
        (extRVObj Sd e helem weakRV U).graph u = rv O ∘ a .vf) ↔
    ∃ u : U.carrier, u.val = a .rv ∧ U.label u = rv O ∘ a .vf
  constructor
  · rintro ⟨u, hu, hlab⟩
    refine ⟨setOfEq (resRVSet_extRVSet Sd e helem U.definable) u, hu, ?_⟩
    rw [← extRVMap_res_spec Sd e helem U.definable U.label U.graph u]
    exact hlab
  · rintro ⟨u, hu, hlab⟩
    refine ⟨setOfEq (resRVSet_extRVSet Sd e helem U.definable).symm u, hu, ?_⟩
    change resRVMap Sd e helem (extRVMap Sd e helem U.definable U.label U.graph)
      ((extRVMap_graph_eq Sd e helem U.definable U.label U.graph).symm ▸ extSet_definable Sd e U.graph)
      (setOfEq (resRVSet_extRVSet Sd e helem U.definable).symm u) = rv O ∘ a .vf
    rw [extRVMap_res_spec Sd e helem U.definable U.label U.graph]
    exact hlab

theorem elemVFSemiringEquiv_liftObjectClass (U : GradedObject Md Sd) :
    elemVFSemiringEquiv Sd e helem terms hK hA weakRV (liftObjectClass U) =
      liftObjectClass (elemGradedObjEquiv Sd e helem weakRV U) := by
  rw [liftObjectClass, liftObjectClass, elemVFSemiringEquiv_fieldClass]
  apply fieldClass_of_iso Mc (imageBase Sd e)
  have hcar : (extFieldObj Sd e helem terms hK hA weakRV (liftFieldObject U.2)).carrier =
      ObjectLift.carrier (extRVObj Sd e helem weakRV U.2) := by
    change extSet Sd e (Var := ObjectLift.Vars (extRVObj Sd e helem weakRV U.2))
        (ObjectLift.definable U.2) =
      ObjectLift.carrier (extRVObj Sd e helem weakRV U.2)
    apply eq_of_resSet_eq Sd e helem (extSet_definable Sd e _) (ObjectLift.definable _)
    rw [resSet_extSet Sd e helem, resSet_objectLift_extRVObj Sd e helem weakRV U.2]
  change MixedDefinablyEquivalent Mc (imageBase Sd e)
    (extFieldObj Sd e helem terms hK hA weakRV (liftFieldObject U.2)).carrier
    (ObjectLift.carrier (extRVObj Sd e helem weakRV U.2))
  rw [hcar]
  exact MixedDefinablyEquivalent.refl (ObjectLift.definable _)

include helem weakRV in
omit [TopologicalSpace K] [OrderTopology K] [TopologicalSpace A] [OrderTopology A] in
theorem elem_liftsRVIsomorphisms_iff :
    LiftsRVIsomorphisms Md Sd ↔ LiftsRVIsomorphisms Mc (imageBase Sd e) := by
  constructor
  · intro hMd k U V hEq
    have hUV : RVDefinablyEquivalent Md Sd.carrier
        (resRVObj Sd e helem weakRV U).carrier (resRVObj Sd e helem weakRV V).carrier :=
      (rvDefinablyEquivalent_res_iff Sd e helem U.definable V.definable).mpr hEq
    have hLift := hMd (resRVObj Sd e helem weakRV U) (resRVObj Sd e helem weakRV V) hUV
    have hResU : resSet e (ObjectLift.carrier U) =
        ObjectLift.carrier (resRVObj Sd e helem weakRV U) :=
      resSet_objectLift_carrier_eq Sd e helem U
    have hResV : resSet e (ObjectLift.carrier V) =
        ObjectLift.carrier (resRVObj Sd e helem weakRV V) :=
      resSet_objectLift_carrier_eq Sd e helem V
    exact (mixedDefinablyEquivalent_res_iff Sd e helem
      (ObjectLift.definable U) (ObjectLift.definable V)).mp (by rw [hResU, hResV]; exact hLift)
  · intro hMc k U V hEq
    have hUV : RVDefinablyEquivalent Mc (imageBase Sd e).carrier
        (extRVObj Sd e helem weakRV U).carrier (extRVObj Sd e helem weakRV V).carrier :=
      (rvDefinablyEquivalent_res_iff Sd e helem
        (extRVSet_definable Sd e U.definable) (extRVSet_definable Sd e V.definable)).mp
        (by rw [resRVSet_extRVSet Sd e helem, resRVSet_extRVSet Sd e helem]; exact hEq)
    have hLift := hMc (extRVObj Sd e helem weakRV U) (extRVObj Sd e helem weakRV V) hUV
    have hRes := (mixedDefinablyEquivalent_res_iff Sd e helem
      (ObjectLift.definable (extRVObj Sd e helem weakRV U))
      (ObjectLift.definable (extRVObj Sd e helem weakRV V))).mpr hLift
    rw [resSet_objectLift_extRVObj Sd e helem weakRV U,
      resSet_objectLift_extRVObj Sd e helem weakRV V] at hRes
    exact hRes

include helem terms hK hA in
theorem elem_mixedVFDimensionInvariant_iff :
    MixedVFDimensionInvariant Sd ↔ MixedVFDimensionInvariant (imageBase Sd e) := by
  constructor
  · intro hMd n m d k A' B' hA' hB' hEq
    have hRes := hMd (resSet_definable Sd e helem hA') (resSet_definable Sd e helem hB')
      ((mixedDefinablyEquivalent_res_iff Sd e helem hA' hB').mpr hEq)
    rw [vfDimension_resSet_eq Sd e helem terms hK hA hA',
      vfDimension_resSet_eq Sd e helem terms hK hA hB'] at hRes
    exact hRes
  · intro hMc n m d k A' B' hA' hB' hEq
    have hExt := hMc (extSet_definable Sd e hA') (extSet_definable Sd e hB')
      ((mixedDefinablyEquivalent_res_iff Sd e helem (extSet_definable Sd e hA')
        (extSet_definable Sd e hB')).mp
        (by rw [resSet_extSet Sd e helem, resSet_extSet Sd e helem]; exact hEq))
    rw [vfDimension_extSet_eq Sd e helem terms hK hA hA',
      vfDimension_extSet_eq Sd e helem terms hK hA hB'] at hExt
    exact hExt

end CatEquiv

end ElementaryCategories

end ElementaryTransfer

/-! ### Part 5A: Weak o-minimality on `RV` in any `CanonicalQEModel` of `rcfUnivTheory` -/

section CanonicalWeakRV

theorem canonicalQEModel_weakRV {A : Type 0}
    (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms
      rcfUnivRationalPowerGraph A)
    (hc : c.satisfiesTCVF)
    (residueModel : ∀ (N : Type 0) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [rcfUnivLanguage.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ ho : IsTConvex rcfUnivLanguage O,
        InterpretsOrderedFieldTerms (A := N) rcfUnivTerms → N ⊨ rcfUnivTheory →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex))
    (tyne : ∀ {N : Type 0} (c' : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph N), c'.satisfiesTCVF →
      letI := c'.field; letI := c'.order; letI := c'.languageStructure
      HasTyneAdjunctionProperties rcfUnivTerms c'.orderedTerms c'.ring)
    (vanDenDries : VanDenDries1997Proposition76.{0, 0, 0} rcfUnivTheory rcfUnivTerms) :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    ∀ U : Set (RV0 c.ring),
      SortedDefinableOver c.structureOn (topSubstructure c.structureOn).carrier
        {x : labelAssignment 1 (CanonicalSort c.ring) | x .rv 0 ∈ U} →
      letI := rvLinearOrder c.ring c.convex
      FiniteConvexUnion U := by
  letI := c.field; letI := c.order; letI := c.orderedRing
  letI := c.languageStructure; letI := c.residueStructure; letI := c.models
  letI := Preorder.topology A
  letI := residueLinearOrder c.ring c.convex
  letI := Preorder.topology (Residue c.ring)
  intro U hU
  obtain ⟨R, _, hRV, _⟩ := c.realizes_interpretedTheory hc rcfUnivContinuousPresentation
  have prop1 := c.vdDValuationProperty hc residueModel rcfUniv_powers tyne
  refine canonical_label_finiteConvexUnion (O := c.ring) (hO := c.convex) (power := c.rvPowers.pow)
    (S := topSubstructure c.structureOn) R hRV (fun V hV => ?_) U hU
  exact UnaryValuativeSet.finiteConvexUnion (O := c.ring) c.convex
    (vanDenDries A c.ring c.orderedTerms c.models hc.1.tConvex hc.1.nontrivial prop1
      V hV).unaryValuativeSet

end CanonicalWeakRV

end ModelTransfer

/-! ### Part 5B: Paper-level model transfer, category equivalences, and transferred integration and
Euler characteristics on `puR` (`MotivicMilnor.Section4`) -/

/-- The image `B = e(puR)` of the full parameter base `realPuiseuxFullBase` inside a canonical
elementary extension `c` of `puR`. -/
abbrev realPuiseuxImageBase {A : Type 0}
    (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms
      rcfUnivRationalPowerGraph A)
    (hQE : EliminatesQuantifiers rcfTheory)
    (e : SortedEmbedding (realPuiseuxCanonicalQEModel hQE).structureOn c.structureOn) :
    letI := c.field
    SortedSubstructure c.structureOn :=
  letI := c.field
  (e.comp realPuiseuxFullBase.inclusion).rangeSubstructure

/-- Canonical `B`-definable extension in `c` of any `puR`-definable set (defined in
`realPuiseuxTCVFStructure` over `realPuiseuxOrdFullBase`). -/
def realPuiseuxExtendSet {A : Type 0}
    (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms
      rcfUnivRationalPowerGraph A)
    (hQE : EliminatesQuantifiers rcfTheory)
    (e : SortedEmbedding (realPuiseuxCanonicalQEModel hQE).structureOn c.structureOn)
    {Var : TCsort → Type 0}
    {D : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var)}
    (hD : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D) :
    letI := c.field
    Set (SortedAssignment (CanonicalSort c.ring) Var) :=
  letI := c.field
  ModelTransfer.extSet realPuiseuxFullBase e
    ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hD)

/-- Canonical `B`-definable RV extension in `c` of any `puR`-definable RV set (defined in
`realPuiseuxTCVFStructure` over `realPuiseuxOrdFullBase`). -/
def realPuiseuxExtendRVSet {A : Type 0}
    (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms
      rcfUnivRationalPowerGraph A)
    (hQE : EliminatesQuantifiers rcfTheory)
    (e : SortedEmbedding (realPuiseuxCanonicalQEModel hQE).structureOn c.structureOn)
    {I : Type} {U : Set (I → RealPuiseuxRV0)}
    (hU : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase U) :
    letI := c.field
    Set (I → RV0 c.ring) :=
  letI := c.field
  ModelTransfer.extRVSet realPuiseuxFullBase e
    ((ModelTransfer.isRVSet_realPuiseuxTCVF_iff_univ _).mp hU)

/-- **Restriction and extension between `puR` and a canonical elementary extension `c`**:
Package collecting the exact correspondence between `puR`-definable sets (in
`realPuiseuxTCVFStructure`, all parameters allowed) and `B`-definable sets in a canonical
elementary extension `c` (`B = e(puR)`): uniqueness, trace on `e(puR)`, formula-and-parameter
pullback/pushforward, definable bijections (graphs), products, disjoint unions, lifting `𝕃`,
and every object condition of `generalized-Euler`'s categories (`vfDimension`, finite RV-fibers,
nonzero finite-to-one RV label maps, finite signed-valuation image, `DegreeAtMost`,
`LiftsRVIsomorphisms`, and `MixedVFDimensionInvariant`).

Formalizes the model-transfer step for §4.1.

Note on Lean form: `puR`-definability is formulated in `realPuiseuxTCVFStructure`
(`orderedFieldLanguage`), while `c` is a `CanonicalQEModel` in the conservative universal
definitional extension `rcfUnivLanguage`; the paper writes `Γ` additively while the libraries
write `SignedValueGroup` / `O.ValueGroup` multiplicatively. -/
structure RealPuiseuxDefinableTransfer {A : Type 0}
    (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms
      rcfUnivRationalPowerGraph A)
    (hQE : EliminatesQuantifiers rcfTheory)
    (e : SortedEmbedding (realPuiseuxCanonicalQEModel hQE).structureOn c.structureOn) : Prop where
  res_definable :
    letI := c.field
    ∀ {Var : TCsort → Type 0} {E : Set (SortedAssignment (CanonicalSort c.ring) Var)},
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier E →
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        (ModelTransfer.resSet e E)
  ext_definable :
    letI := c.field
    ∀ {Var : TCsort → Type 0} {D : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var)}
      (hD : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D),
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier
        (realPuiseuxExtendSet c hQE e hD)
  res_ext :
    letI := c.field
    ∀ {Var : TCsort → Type 0} {D : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var)}
      (hD : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D),
      ModelTransfer.resSet e (realPuiseuxExtendSet c hQE e hD) = D
  ext_unique :
    letI := c.field
    ∀ {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
      {D : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var)}
      (hD : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D)
      {E : Set (SortedAssignment (CanonicalSort c.ring) Var)},
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier E →
      (E = realPuiseuxExtendSet c hQE e hD ↔ ModelTransfer.resSet e E = D)
  exists_unique_puR :
    letI := c.field
    ∀ {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
      {E : Set (SortedAssignment (CanonicalSort c.ring) Var)},
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier E →
      ∃! D : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var),
        ∃ hD : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D,
          E = realPuiseuxExtendSet c hQE e hD
  same_formula_pullback :
    letI := c.field
    ∀ {Var : TCsort → Type 0}
      (ψ : SortedFormula rcfUnivLanguage ℚ (fun s => (realPuiseuxImageBase c hQE e).carrier s ⊕ Var s))
      (x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var),
      (ModelTransfer.mapFormulaBToSd realPuiseuxFullBase e ψ).realize realPuiseuxUnivTCVFStructure
          (fun s => Sum.elim Subtype.val (x s)) ↔
        ψ.realize c.structureOn (fun s => Sum.elim Subtype.val (e.mapAssignment x s))
  same_formula_pushforward :
    letI := c.field
    ∀ {Var : TCsort → Type 0}
      (φ : SortedFormula orderedFieldLanguage ℚ (fun s => realPuiseuxOrdFullBase.carrier s ⊕ Var s))
      (x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var),
      (ModelTransfer.mapFormulaSdToB realPuiseuxFullBase e
          (ModelTransfer.liftSortedFormula φ)).realize c.structureOn
          (fun s => Sum.elim Subtype.val (e.mapAssignment x s)) ↔
        φ.realize realPuiseuxTCVFStructure (fun s => Sum.elim Subtype.val (x s))
  ext_trace :
    letI := c.field
    ∀ {Var : TCsort → Type 0} {D : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var)}
      (hD : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D),
      realPuiseuxExtendSet c hQE e hD ∩ Set.range e.mapAssignment = e.mapAssignment '' D
  res_trace :
    letI := c.field
    ∀ {Var : TCsort → Type 0} (E : Set (SortedAssignment (CanonicalSort c.ring) Var)),
      E ∩ Set.range e.mapAssignment = e.mapAssignment '' ModelTransfer.resSet e E
  ext_union :
    letI := c.field
    ∀ {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
      {D₁ D₂ : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var)}
      (h₁ : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D₁)
      (h₂ : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D₂),
      realPuiseuxExtendSet c hQE e (h₁.union h₂) =
        realPuiseuxExtendSet c hQE e h₁ ∪ realPuiseuxExtendSet c hQE e h₂
  ext_disjoint_iff :
    letI := c.field
    ∀ {Var : TCsort → Type 0} [Finite (Var .vf)] [Finite (Var .rv)]
      {D₁ D₂ : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) Var)}
      (h₁ : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D₁)
      (h₂ : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D₂),
      Disjoint (realPuiseuxExtendSet c hQE e h₁) (realPuiseuxExtendSet c hQE e h₂) ↔ Disjoint D₁ D₂
  ext_mixedProduct :
    letI := c.field
    ∀ {n m d k : ℕ}
      {D₁ : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin m)))}
      {D₂ : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables d (Fin k)))}
      (h₁ : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D₁)
      (h₂ : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D₂),
      realPuiseuxExtendSet c hQE e (MixedTaggedFamily.mixedProduct_definable h₁ h₂) =
        mixedProduct (realPuiseuxExtendSet c hQE e h₁) (realPuiseuxExtendSet c hQE e h₂)
  ext_rvProduct :
    letI := c.field
    ∀ {I J : Type} [Finite I] [Finite J]
      {U₁ : Set (I → RealPuiseuxRV0)} {U₂ : Set (J → RealPuiseuxRV0)}
      (h₁ : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase U₁)
      (h₂ : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase U₂),
      realPuiseuxExtendRVSet c hQE e (rv_product_definable h₁ h₂) =
        productSet (realPuiseuxExtendRVSet c hQE e h₁) (realPuiseuxExtendRVSet c hQE e h₂)
  mixedBij_res_iff :
    letI := c.field
    ∀ {V W : TCsort → Type 0} [Finite (V .vf)] [Finite (V .rv)] [Finite (W .vf)] [Finite (W .rv)]
      {E₁ : Set (SortedAssignment (CanonicalSort c.ring) V)}
      {E₂ : Set (SortedAssignment (CanonicalSort c.ring) W)},
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier E₁ →
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier E₂ →
      (MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (ModelTransfer.resSet e E₁) (ModelTransfer.resSet e E₂) ↔
        MixedDefinablyEquivalent c.structureOn (realPuiseuxImageBase c hQE e) E₁ E₂)
  rvBij_res_iff :
    letI := c.field
    ∀ {I J : Type} [Finite I] [Finite J]
      {U₁ : Set (I → RV0 c.ring)} {U₂ : Set (J → RV0 c.ring)},
      isRVSet c.structureOn (realPuiseuxImageBase c hQE e) U₁ →
      isRVSet c.structureOn (realPuiseuxImageBase c hQE e) U₂ →
      (RVDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
          (ModelTransfer.resRVSet e U₁) (ModelTransfer.resRVSet e U₂) ↔
        RVDefinablyEquivalent c.structureOn (realPuiseuxImageBase c hQE e).carrier U₁ U₂)
  vfDimension_res_eq :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ {n m : ℕ} {E : Set (SortedAssignment (CanonicalSort c.ring) (MixedVariables n (Fin m)))},
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier E →
      vfDimension (mixedTuple '' ModelTransfer.resSet e E) = vfDimension (mixedTuple '' E)
  vfDimension_ext_eq :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ {n m : ℕ} {D : Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin m)))}
      (hD : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier D),
      vfDimension (mixedTuple '' realPuiseuxExtendSet c hQE e hD) = vfDimension (mixedTuple '' D)
  fieldFiniteFibers_res_iff :
    letI := c.field
    ∀ {n m : ℕ} {E : Set (SortedAssignment (CanonicalSort c.ring) (MixedVariables n (Fin m)))},
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier E →
      ((∀ b : Fin n → RealPuiseux,
          {r : Fin m → RealPuiseuxRV0 | (b, r) ∈ mixedTuple '' ModelTransfer.resSet e E}.Finite) ↔
        (∀ b : Fin n → A,
          {r : Fin m → RV0 c.ring | (b, r) ∈ mixedTuple '' E}.Finite))
  rvFiniteFibers_res_iff :
    letI := c.field
    ∀ {m k : ℕ} {U : Set (Fin m → RV0 c.ring)} (label : U → Fin k → RV0 c.ring),
      SortedDefinableOver c.structureOn (realPuiseuxImageBase c hQE e).carrier (rvGraph label) →
      (∃ label' : ModelTransfer.resRVSet e U → Fin k → RealPuiseuxRV0,
        (∀ x, e.toEmbedding .rv ∘ label' x = label ⟨e.toEmbedding .rv ∘ x.val, x.property⟩) ∧
        SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier (rvGraph label') ∧
        ((∀ x j, label' x j ≠ 0) ↔ (∀ x j, label x j ≠ 0)) ∧
        ((∀ y, (label' ⁻¹' {y}).Finite) ↔ (∀ y, (label ⁻¹' {y}).Finite)))
  isResidue_res_iff :
    letI := c.field; letI := c.order; letI := c.orderedRing
    ∀ {I : Type} [Finite I] {U : Set (I → RV0 c.ring)},
      isRVSet c.structureOn (realPuiseuxImageBase c hQE e) U →
      ((Set.range (fun x : ModelTransfer.resRVSet e U => fun i => realPuiseuxSignedLabel (x.val i))).Finite ↔
        (Set.range (fun x : U => fun i => signedLabel c.ring c.convex (x.val i))).Finite)
  liftsRVIsomorphisms_iff :
    letI := c.field
    LiftsRVIsomorphisms realPuiseuxTCVFStructure realPuiseuxOrdFullBase ↔
      LiftsRVIsomorphisms c.structureOn (realPuiseuxImageBase c hQE e)
  mixedVFDimensionInvariant_iff :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    MixedVFDimensionInvariant realPuiseuxOrdFullBase ↔
      MixedVFDimensionInvariant (realPuiseuxImageBase c hQE e)

/-- **Proof of restriction and extension between `puR` and any canonical elementary extension `c`**:
Under `hQE` and `generalized-Euler`'s named inputs `residueModel`, `tyne`, and `vanDenDries`,
every canonical elementary extension `c` of `realPuiseuxCanonicalQEModel hQE` satisfies
`RealPuiseuxDefinableTransfer`: every `B`-definable set in `c` is the extension of a unique
`puR`-definable set, every `puR`-definable set extends to `c` with trace equal to its `e`-image,
and definable bijections, products, disjoint unions, and ALL object conditions of
`generalized-Euler`'s categories transfer without exception.

Formalizes the restriction/extension step for §4.1. -/
theorem realPuiseux_definable_transfer
    (hQE : EliminatesQuantifiers rcfTheory)
    (residueModel : ∀ (N : Type 0) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [rcfUnivLanguage.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ ho : IsTConvex rcfUnivLanguage O,
        InterpretsOrderedFieldTerms (A := N) rcfUnivTerms → N ⊨ rcfUnivTheory →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex))
    (tyne : ∀ {N : Type 0} (c' : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph N), c'.satisfiesTCVF →
      letI := c'.field; letI := c'.order; letI := c'.languageStructure
      HasTyneAdjunctionProperties rcfUnivTerms c'.orderedTerms c'.ring)
    (vanDenDries : VanDenDries1997Proposition76.{0, 0, 0} rcfUnivTheory rcfUnivTerms)
    {A : Type 0}
    (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms
      rcfUnivRationalPowerGraph A)
    (hc : c.satisfiesTCVF)
    (e : SortedEmbedding (realPuiseuxCanonicalQEModel hQE).structureOn c.structureOn)
    (helem : ∀ {Q : TCsort → Type 0} (φ : SortedFormula rcfUnivLanguage ℚ Q)
      (v : ∀ s, Q s → CanonicalSort realPuiseuxValuationRing s),
      φ.realize (realPuiseuxCanonicalQEModel hQE).structureOn v ↔
        φ.realize c.structureOn (e.mapAssignment v)) :
    RealPuiseuxDefinableTransfer c hQE e := by
  letI := c.field; letI := c.order; letI := c.orderedRing
  letI := c.languageStructure; letI := c.residueStructure
  letI : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
  letI : OrderTopology RealPuiseux := ⟨rfl⟩
  letI : TopologicalSpace A := Preorder.topology A
  letI : OrderTopology A := ⟨rfl⟩
  letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
  letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
    PuiseuxEuler.realPuiseuxResidueUnivStructure
  have hK : InterpretsOrderedFieldTerms (A := RealPuiseux) rcfUnivTerms :=
    interprets_rcfUnivStandardStructure RealPuiseux
  have hA : InterpretsOrderedFieldTerms (A := A) rcfUnivTerms := c.orderedTerms
  have weakRV := ModelTransfer.canonicalQEModel_weakRV c hc residueModel tyne vanDenDries
  have helem' : ∀ {Q : TCsort → Type 0} (φ : SortedFormula rcfUnivLanguage ℚ Q)
      (v : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Q),
      φ.realize realPuiseuxUnivTCVFStructure v ↔ φ.realize c.structureOn (e.mapAssignment v) :=
    helem
  refine
    { res_definable := fun hE =>
        (ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr
          (ModelTransfer.resSet_definable realPuiseuxFullBase e helem' hE)
      ext_definable := fun hD =>
        ModelTransfer.extSet_definable realPuiseuxFullBase e
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hD)
      res_ext := fun hD =>
        ModelTransfer.resSet_extSet realPuiseuxFullBase e helem'
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hD)
      ext_unique := by
        intro Var _ _ D hD E hE
        exact ModelTransfer.extSet_unique realPuiseuxFullBase e helem'
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hD) hE
      exists_unique_puR := fun hE => by
        refine ⟨ModelTransfer.resSet e _,
          ⟨(ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr
              (ModelTransfer.resSet_definable realPuiseuxFullBase e helem' hE),
            (ModelTransfer.extSet_unique realPuiseuxFullBase e helem' _ hE).mpr rfl⟩,
          ?_⟩
        rintro D ⟨hD, rfl⟩
        exact (ModelTransfer.resSet_extSet realPuiseuxFullBase e helem' _).symm
      same_formula_pullback := fun ψ x =>
        ModelTransfer.realize_mapFormulaBToSd realPuiseuxFullBase e helem' ψ x
      same_formula_pushforward := fun φ x =>
        (ModelTransfer.realize_mapFormulaSdToB_mapAssignment realPuiseuxFullBase e helem'
          (ModelTransfer.liftSortedFormula φ) x).trans
          (ModelTransfer.realize_liftSortedFormula φ _)
      ext_trace := fun hD =>
        ModelTransfer.extSet_trace realPuiseuxFullBase e helem'
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hD)
      res_trace := fun E => by
        ext y
        constructor
        · rintro ⟨hy, x, rfl⟩; exact ⟨x, hy, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x, rfl⟩
      ext_union := fun h₁ h₂ =>
        ModelTransfer.extSet_union realPuiseuxFullBase e helem'
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp h₁)
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp h₂)
      ext_disjoint_iff := fun h₁ h₂ =>
        ModelTransfer.extSet_disjoint_iff realPuiseuxFullBase e helem'
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp h₁)
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp h₂)
      ext_mixedProduct := fun h₁ h₂ =>
        ModelTransfer.extSet_mixedProduct realPuiseuxFullBase e helem'
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp h₁)
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp h₂)
      ext_rvProduct := fun h₁ h₂ =>
        ModelTransfer.extRVSet_productSet realPuiseuxFullBase e helem'
          ((ModelTransfer.isRVSet_realPuiseuxTCVF_iff_univ _).mp h₁)
          ((ModelTransfer.isRVSet_realPuiseuxTCVF_iff_univ _).mp h₂)
      mixedBij_res_iff := fun h₁ h₂ =>
        (ModelTransfer.mixedDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).trans
          (ModelTransfer.mixedDefinablyEquivalent_res_iff realPuiseuxFullBase e helem' h₁ h₂)
      rvBij_res_iff := fun h₁ h₂ =>
        (ModelTransfer.rvDefinablyEquivalent_realPuiseuxTCVF_iff_univ _ _).trans
          (ModelTransfer.rvDefinablyEquivalent_res_iff realPuiseuxFullBase e helem' h₁ h₂)
      vfDimension_res_eq := fun hE =>
        ModelTransfer.vfDimension_resSet_eq realPuiseuxFullBase e helem' rcfUnivTerms hK hA hE
      vfDimension_ext_eq := fun hD =>
        ModelTransfer.vfDimension_extSet_eq realPuiseuxFullBase e helem' rcfUnivTerms hK hA
          ((ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mp hD)
      fieldFiniteFibers_res_iff := fun hE =>
        ModelTransfer.fieldObject_finiteFibers_res_iff realPuiseuxFullBase e helem' weakRV hE
      rvFiniteFibers_res_iff := fun label hgraph =>
        ⟨ModelTransfer.resRVMap realPuiseuxFullBase e helem' label hgraph,
          fun x => ModelTransfer.resRVMap_spec realPuiseuxFullBase e helem' label hgraph x,
          (ModelTransfer.sortedDefinableOver_realPuiseuxTCVF_iff_univ _ _).mpr
            (ModelTransfer.resRVMap_graph_definable realPuiseuxFullBase e helem' label hgraph),
          ModelTransfer.rvObject_nonzero_res_iff realPuiseuxFullBase e helem' label hgraph,
          ModelTransfer.rvObject_finiteFibers_res_iff realPuiseuxFullBase e helem' weakRV label hgraph⟩
      isResidue_res_iff := fun hU =>
        ModelTransfer.resRVSet_finite_signedLabel_iff realPuiseuxFullBase e helem' hU
      liftsRVIsomorphisms_iff :=
        ModelTransfer.ordToUniv_liftsRVIsomorphisms_iff.trans
          (ModelTransfer.elem_liftsRVIsomorphisms_iff realPuiseuxFullBase e helem' weakRV)
      mixedVFDimensionInvariant_iff :=
        ModelTransfer.ordToUniv_mixedVFDimensionInvariant_iff.trans
          (ModelTransfer.elem_mixedVFDimensionInvariant_iff realPuiseuxFullBase e helem'
            rcfUnivTerms hK hA) }

/-- **Category equivalences and Grothendieck semiring/ring isomorphisms between `puR` and
generalized-Euler's saturated extension `c`**:
Bundles the saturated canonical elementary extension `(A, c, e)` from
`realPuiseux_generalized_euler_fullBase`, `generalized-Euler`'s integration data over `B = e(puR)`
and every field-generated extension `B⟨p⟩`, the full `RealPuiseuxDefinableTransfer`, all 7
`CategoryTheory.Equivalence`s between `puR`'s paper categories (`TVF[k]`, `TVF_*`, `TRV[k]`,
`TRV[*]`, `TRV[≤k]`, `TRES[k]`, `TRES`) and `generalized-Euler`'s categories over `B` in `c`,
and all 13 Grothendieck semiring and ring isomorphisms with their compatibility laws.

Formalizes §4.1. -/
structure RealPuiseuxModelTransferData (hQE : EliminatesQuantifiers rcfTheory) where
  A : Type 0
  c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory rcfUnivTerms rcfUnivRationalPowerGraph A
  hc : c.satisfiesTCVF
  e :
    letI := c.field
    SortedEmbedding (realPuiseuxCanonicalQEModel hQE).structureOn c.structureOn
  helem :
    letI := c.field
    ∀ {Q : TCsort → Type 0} (φ : SortedFormula rcfUnivLanguage ℚ Q)
      (v : ∀ s, Q s → CanonicalSort realPuiseuxValuationRing s),
      φ.realize (realPuiseuxCanonicalQEModel hQE).structureOn v ↔
        φ.realize c.structureOn (e.mapAssignment v)
  saturated :
    letI := c.field; letI := c.order; letI := c.languageStructure
    ∃ κ : Cardinal.{0}, Cardinal.aleph0 < κ ∧
      Cardinal.mk (Σ i, rcfUnivLanguage.Functions i) < κ ∧
      Cardinal.mk (TaggedVar (fun s => (realPuiseuxFullBase.carrier s : Type 0))) < κ ∧
      (letI := convexStructure c.ring rcfUnivLanguage;
       SaturatedExtension.IsSat (L := convexLanguage rcfUnivLanguage) A κ)
  vfRank :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI := Preorder.topology A
    HasVFProjectionRankBySingletons (L := rcfUnivLanguage) (hO := c.convex) (power := c.rvPowers.pow)
  rvProjLaws :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI := rvOrderTopology c.ring c.convex
    OrdinaryRVProjectionLaws c.structureOn
  neg :
    letI := c.field
    rv c.ring (-1) ∈ (realPuiseuxImageBase c hQE e).carrier .rv
  integrationB :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI := Preorder.topology A; letI : OrderTopology A := ⟨rfl⟩
    HasGeneralizedEulerIntegration (realPuiseuxImageBase c hQE e) neg
  integrationRel :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI := Preorder.topology A; letI : OrderTopology A := ⟨rfl⟩
    ∀ n (p : fieldAssignment n (CanonicalSort c.ring)),
      HasGeneralizedEulerIntegration
        (relativeBase (realPuiseuxImageBase c hQE e) p)
        (relativeBase_neg (realPuiseuxImageBase c hQE e) neg p)
  definableTransfer : RealPuiseuxDefinableTransfer c hQE e
  -- Object bijections
  vfObjEquiv :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase ≃
      VFObject c.structureOn (realPuiseuxImageBase c hQE e)
  vfObjEquiv_deg :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ X, (vfObjEquiv X).1 = X.1
  gradedObjEquiv :
    letI := c.field
    GradedObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase ≃
      GradedObject c.structureOn (realPuiseuxImageBase c hQE e)
  gradedObjEquiv_deg :
    letI := c.field
    ∀ U, (gradedObjEquiv U).1 = U.1
  gradedObjEquiv_nonempty :
    letI := c.field
    ∀ U, (gradedObjEquiv U).2.carrier.Nonempty ↔ U.2.carrier.Nonempty
  -- All 7 category equivalences
  vfCatEquiv :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ k : ℕ, TVF k ≌ ModelTransfer.VFCat c.structureOn (realPuiseuxImageBase c hQE e) k
  vfTotalCatEquiv :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    TVFStar ≌ ModelTransfer.VFTotalCat c.structureOn (realPuiseuxImageBase c hQE e)
  rvCatEquiv :
    letI := c.field
    ∀ k : ℕ, TRV k ≌ ModelTransfer.RVCat c.structureOn (realPuiseuxImageBase c hQE e) k
  rvTotalCatEquiv :
    letI := c.field
    TRVStar ≌ ModelTransfer.RVTotalCat c.structureOn (realPuiseuxImageBase c hQE e)
  rvAtMostCatEquiv :
    letI := c.field
    ∀ k : ℕ, TRVAtMost k ≌ ModelTransfer.RVAtMostCat c.structureOn (realPuiseuxImageBase c hQE e) k
  resGradedCatEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    ∀ k : ℕ,
      TRESGraded k ≌
        ModelTransfer.RESGradedCat c.structureOn (realPuiseuxImageBase c hQE e)
          (signedLabel c.ring c.convex) k
  resCatEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    TRES ≌
      ModelTransfer.RESCat c.structureOn (realPuiseuxImageBase c hQE e)
        (signedLabel c.ring c.convex)
  -- All 13 Grothendieck semiring and ring isomorphisms
  vfSemiringEquiv :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    KPlusTVFStar ≃+* VFSemiring c.structureOn (realPuiseuxImageBase c hQE e)
  vfAtMostEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ k : ℕ, KPlusTVF k ≃+ vfDimensionAtMost (realPuiseuxImageBase c hQE e) k
  vfRingEquiv :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    KTVFStar ≃+* SemiringGroupification.Ring (VFSemiring c.structureOn (realPuiseuxImageBase c hQE e))
  rvSemiringEquiv :
    letI := c.field
    KPlusTRVStar ≃+* RVSemiring c.structureOn (realPuiseuxImageBase c hQE e)
  rvAtMostEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    ∀ k : ℕ, KPlusTRVAtMost k ≃+ rvDegreeAtMost (realPuiseuxImageBase c hQE e) k
  rvRingEquiv :
    letI := c.field
    KTRVStar ≃+* SemiringGroupification.Ring (RVSemiring c.structureOn (realPuiseuxImageBase c hQE e))
  rvModIspEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    KPlusTRVStarModIsp ≃+*
      (gradedBlowupCongruence c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e) neg).Quotient
  rvAtMostModIspEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    ∀ k : ℕ, KPlusTRVAtMostModIsp k ≃+ RVAtMostModIsp (realPuiseuxImageBase c hQE e) neg k
  rvRingModBlowupEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    (KTRVStar ⧸ realPuiseuxElementaryBlowupIdeal) ≃+*
      (SemiringGroupification.Ring (RVSemiring c.structureOn (realPuiseuxImageBase c hQE e)) ⧸
        elementaryBlowupIdeal c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e) neg)
  resGradedSemiringEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    KPlusTRESStar ≃+*
      ResidueSemiring c.structureOn (realPuiseuxImageBase c hQE e) (signedLabel c.ring c.convex)
  resGradedRingEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    KTRESStar ≃+*
      SemiringGroupification.Ring
        (ResidueSemiring c.structureOn (realPuiseuxImageBase c hQE e) (signedLabel c.ring c.convex))
  resSemiringEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    KPlusTRES ≃+*
      finiteValueFamilies c.structureOn (realPuiseuxImageBase c hQE e) (signedLabel c.ring c.convex)
  resRingEquiv :
    letI := c.field; letI := c.order; letI := c.orderedRing
    KTRES ≃+*
      SemiringGroupification.Ring
        (finiteValueFamilies c.structureOn (realPuiseuxImageBase c hQE e) (signedLabel c.ring c.convex))
  -- Compatibility laws
  vfSemiringEquiv_fieldClass :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ X, vfSemiringEquiv (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase X) =
      fieldClass c.structureOn (realPuiseuxImageBase c hQE e) (vfObjEquiv X)
  vfAtMostEquiv_coe :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ k (a : KPlusTVF k), (vfAtMostEquiv k a).1 = vfSemiringEquiv a.1
  vfRingEquiv_of :
    letI := c.field; letI := c.order
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ x : KPlusTVFStar,
      vfRingEquiv (SemiringGroupification.of KPlusTVFStar x) =
        SemiringGroupification.of (VFSemiring c.structureOn (realPuiseuxImageBase c hQE e))
          (vfSemiringEquiv x)
  rvSemiringEquiv_objectClass :
    letI := c.field
    ∀ U, rvSemiringEquiv (objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase U) =
      objectClass c.structureOn (realPuiseuxImageBase c hQE e) (gradedObjEquiv U)
  rvAtMostEquiv_coe :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    ∀ k (a : KPlusTRVAtMost k), (rvAtMostEquiv k a).1 = rvSemiringEquiv a.1
  rvRingEquiv_of :
    letI := c.field
    ∀ a : KPlusTRVStar,
      rvRingEquiv (SemiringGroupification.of KPlusTRVStar a) =
        SemiringGroupification.of (RVSemiring c.structureOn (realPuiseuxImageBase c hQE e))
          (rvSemiringEquiv a)
  rvSemiringEquiv_residuePoint :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    rvSemiringEquiv (residuePointClass realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase) =
      residuePointClass c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e)
  rvSemiringEquiv_multiplier :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    rvSemiringEquiv (multiplierClass realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg) =
      multiplierClass c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e) neg
  vfSemiringEquiv_liftObjectClass :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : TopologicalSpace (CanonicalSort c.ring .vf) := Preorder.topology A
    ∀ U, vfSemiringEquiv (liftObjectClass U) = liftObjectClass (gradedObjEquiv U)
  rvModIspEquiv_mk :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    ∀ a : KPlusTRVStar, rvModIspEquiv (realPuiseuxBlowupCongruence.mk' a) =
      (gradedBlowupCongruence c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e) neg).mk'
        (rvSemiringEquiv a)
  rvAtMostModIspEquiv_mk :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    ∀ k (a : KPlusTRVAtMost k),
      rvAtMostModIspEquiv k (a : KPlusTRVAtMostModIsp k) =
        ((rvAtMostEquiv k a : rvDegreeAtMost (realPuiseuxImageBase c hQE e) k) :
          RVAtMostModIsp (realPuiseuxImageBase c hQE e) neg k)
  rvAtMostModIspEquiv_inclusion :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    ∀ k (x : KPlusTRVAtMostModIsp k),
      rvAtMostInclusion (realPuiseuxImageBase c hQE e) neg k (rvAtMostModIspEquiv k x) =
        rvModIspEquiv (rvAtMostInclusion realPuiseuxOrdFullBase realPuiseuxOrdNeg k x)
  rvRingModBlowupEquiv_mk :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    ∀ x : KTRVStar, rvRingModBlowupEquiv (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (rvRingEquiv x)
  rvRingModBlowupEquiv_comm_groupified :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    ∀ x : KTRVStar ⧸ realPuiseuxElementaryBlowupIdeal,
      groupifiedBlowupQuotientEquiv c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e) neg
          (rvRingModBlowupEquiv x) =
        groupifyRingEquiv rvModIspEquiv
          (groupifiedBlowupQuotientEquiv realPuiseuxValuationRing
            realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase
            realPuiseuxOrdNeg x)
  resGradedSemiringEquiv_residueClass :
    letI := c.field; letI := c.order; letI := c.orderedRing
    ∀ {k : ℕ} (U : RVObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase k)
      (hu : U.IsResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel),
      ∃ hu' : (gradedObjEquiv ⟨k, U⟩).2.IsResidue c.structureOn (realPuiseuxImageBase c hQE e)
          (signedLabel c.ring c.convex),
        resGradedSemiringEquiv (residueClass U hu) =
          residueClass (gradedObjEquiv ⟨k, U⟩).2 hu'
  resGradedSemiringEquiv_residuePoint :
    letI := c.field; letI := c.order; letI := c.orderedRing
    letI := c.languageStructure; letI := c.residueStructure
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    resGradedSemiringEquiv
      (residueClass (residuePointObject realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase)
        (residuePoint_finite realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
          realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxSignedLabel)) =
      residueClass (residuePointObject c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e))
        (residuePoint_finite c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e)
          (signedLabel c.ring c.convex))
  includeResidue_comm :
    letI := c.field; letI := c.order; letI := c.orderedRing
    ∀ a : KPlusTRESStar,
      rvSemiringEquiv (includeResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          realPuiseuxSignedLabel a) =
        includeResidue c.structureOn (realPuiseuxImageBase c hQE e) (signedLabel c.ring c.convex)
          (resGradedSemiringEquiv a)
  forgetDegree_comm :
    letI := c.field; letI := c.order; letI := c.orderedRing
    ∀ a : KPlusTRESStar,
      resSemiringEquiv (forgetDegree realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          realPuiseuxSignedLabel a) =
        forgetDegree c.structureOn (realPuiseuxImageBase c hQE e) (signedLabel c.ring c.convex)
          (resGradedSemiringEquiv a)

/-- **Existence of the full model-transfer package for `puR`**:
Under the exact same hypotheses as `realPuiseux_generalized_euler_fullBase`, constructs
`TwoPointEulerFacts` and a `RealPuiseuxModelTransferData hQE` giving all 7 category equivalences
(`TVF[k]`, `TVF_*`, `TRV[k]`, `TRV[*]`, `TRV[≤k]`, `TRES[k]`, `TRES`) and all 13 Grothendieck
semiring and ring isomorphisms between `puR` (in `realPuiseuxTCVFStructure` with all parameters
allowed) and `generalized-Euler`'s saturated canonical elementary extension `c` over `B = e(puR)`.

Formalizes §4.1. -/
theorem realPuiseux_modelTransfer
    (hQE : EliminatesQuantifiers rcfTheory)
    (hQEv : EliminatesQuantifiers rcfUnivConvexTheory)
    (residueModel : ∀ (A : Type 0) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [rcfUnivLanguage.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex rcfUnivLanguage O,
        InterpretsOrderedFieldTerms (A := A) rcfUnivTerms → A ⊨ rcfUnivTheory →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex))
    (pullback : ResidueSectionsOnElementaryPullbacks.{0, 0, 0} rcfUnivTheory)
    (wilkie : OneGeneratorWilkieBounds.{0, 0, 0, 0} (rcfUnivTheory_eliminatesQuantifiers hQE)
      rcfUnivTerms rcfUnivRationalPowerGraph)
    (tyne : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties rcfUnivTerms c.orderedTerms c.ring)
    (geometry' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{0, 0, 0} rcfUnivTheory rcfUnivTerms)
    (euler' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (mms44 : MMSFiniteUnionDimension.{0}) (mms47 : MMSBijectionDimension.{0})
    (mms412 : MMSRankDimension.{0}) :
    TwoPointEulerFacts ∧ Nonempty (RealPuiseuxModelTransferData hQE) := by
  obtain ⟨hTwoPt, A, c, hc, e, helem, hsat, hrank, hrvlaws, neg, hintB, hintRel⟩ :=
    realPuiseux_generalized_euler_fullBase hQE hQEv residueModel pullback wilkie tyne geometry'
      vanDenDries euler' mms44 mms47 mms412
  refine ⟨hTwoPt, ⟨?_⟩⟩
  letI := c.field; letI := c.order; letI := c.orderedRing
  letI := c.languageStructure; letI := c.residueStructure
  letI : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
  letI : OrderTopology RealPuiseux := ⟨rfl⟩
  letI : TopologicalSpace A := Preorder.topology A
  letI : OrderTopology A := ⟨rfl⟩
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  letI : rcfUnivLanguage.Structure RealPuiseux := rcfUnivStandardStructure RealPuiseux
  letI : rcfUnivLanguage.Structure (Residue realPuiseuxValuationRing) :=
    PuiseuxEuler.realPuiseuxResidueUnivStructure
  have hK : InterpretsOrderedFieldTerms (A := RealPuiseux) rcfUnivTerms :=
    interprets_rcfUnivStandardStructure RealPuiseux
  have hA : InterpretsOrderedFieldTerms (A := A) rcfUnivTerms := c.orderedTerms
  have weakRV := ModelTransfer.canonicalQEModel_weakRV c hc residueModel tyne vanDenDries
  have helem' : ∀ {Q : TCsort → Type 0} (φ : SortedFormula rcfUnivLanguage ℚ Q)
      (v : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Q),
      φ.realize realPuiseuxUnivTCVFStructure v ↔ φ.realize c.structureOn (e.mapAssignment v) :=
    helem
  have hnegU : rv realPuiseuxValuationRing (-1) ∈ realPuiseuxFullBase.carrier .rv := Set.mem_univ _
  let fVF := ModelTransfer.ordVFObjEquiv.trans
    (ModelTransfer.elemVFObjEquiv realPuiseuxFullBase e helem' rcfUnivTerms hK hA weakRV)
  let fRV := ModelTransfer.ordGradedObjEquiv.trans
    (ModelTransfer.elemGradedObjEquiv realPuiseuxFullBase e helem' weakRV)
  let eVF := ModelTransfer.ordToUnivVFSemiringEquiv.trans
    (ModelTransfer.elemVFSemiringEquiv realPuiseuxFullBase e helem' rcfUnivTerms hK hA weakRV)
  let eRV := ModelTransfer.ordToUnivRVSemiringEquiv.trans
    (ModelTransfer.elemRVSemiringEquiv realPuiseuxFullBase e helem' weakRV)
  let eRESGr := ModelTransfer.ordToUnivResidueSemiringEquiv.trans
    (ModelTransfer.elemResidueSemiringEquiv realPuiseuxFullBase e helem' weakRV)
  let eRES := ModelTransfer.ordToUnivFiniteValueFamiliesEquiv.trans
    (ModelTransfer.elemFiniteValueFamiliesEquiv realPuiseuxFullBase e helem')
  have hfVF_deg : ∀ X, (fVF X).1 = X.1 := fun _ => rfl
  have hfRV_deg : ∀ U, (fRV U).1 = U.1 := fun _ => rfl
  have hfRV_ne : ∀ U, (fRV U).2.carrier.Nonempty ↔ U.2.carrier.Nonempty := fun U => by
    change (ModelTransfer.extRVSet realPuiseuxFullBase e
        (ModelTransfer.ordRVObjToUniv U.2).definable).Nonempty ↔ U.2.carrier.Nonempty
    rw [← ModelTransfer.resRVSet_nonempty_iff realPuiseuxFullBase e helem'
        (ModelTransfer.extRVSet_definable realPuiseuxFullBase e _),
      ModelTransfer.resRVSet_extRVSet realPuiseuxFullBase e helem']
    rfl
  have heVF_cls : ∀ X, eVF (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase X) =
      fieldClass c.structureOn (realPuiseuxImageBase c hQE e) (fVF X) := fun X => by
    change ModelTransfer.elemVFSemiringEquiv realPuiseuxFullBase e helem' rcfUnivTerms hK hA weakRV
        (ModelTransfer.ordToUnivVFSemiringEquiv
          (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase X)) = _
    rw [ModelTransfer.ordToUnivVFSemiringEquiv_fieldClass]
    exact ModelTransfer.elemVFSemiringEquiv_fieldClass realPuiseuxFullBase e helem' rcfUnivTerms
      hK hA weakRV (ModelTransfer.ordVFObjEquiv X)
  have heRV_cls : ∀ U, eRV (objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase U) =
      objectClass c.structureOn (realPuiseuxImageBase c hQE e) (fRV U) := fun U => by
    change ModelTransfer.elemRVSemiringEquiv realPuiseuxFullBase e helem' weakRV
        (ModelTransfer.ordToUnivRVSemiringEquiv
          (objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase U)) = _
    rw [ModelTransfer.ordToUnivRVSemiringEquiv_objectClass]
    exact ModelTransfer.elemRVSemiringEquiv_objectClass realPuiseuxFullBase e helem' weakRV
      (ModelTransfer.ordGradedObjEquiv U)
  have hpt : eRV (residuePointClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase) =
      residuePointClass c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e) := by
    rw [RingEquiv.trans_apply, ModelTransfer.ordToUnivRVSemiringEquiv_residuePoint]
    exact ModelTransfer.elemRVSemiringEquiv_residuePoint realPuiseuxFullBase e helem' weakRV
  have hmul : eRV (multiplierClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg) =
      multiplierClass c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e) neg := by
    rw [RingEquiv.trans_apply, ModelTransfer.ordToUnivRVSemiringEquiv_multiplier hnegU]
    exact ModelTransfer.elemRVSemiringEquiv_multiplier realPuiseuxFullBase e helem' rcfUnivTerms
      hK hA weakRV hnegU neg
  have hlift : ∀ U, eVF (liftObjectClass U) = liftObjectClass (fRV U) := fun U => by
    rw [RingEquiv.trans_apply, ModelTransfer.ordToUnivVFSemiringEquiv_liftObjectClass]
    exact ModelTransfer.elemVFSemiringEquiv_liftObjectClass realPuiseuxFullBase e helem'
      rcfUnivTerms hK hA weakRV (ModelTransfer.ordGradedObjEquiv U)
  have hresCls : ∀ {k : ℕ} (U : RVObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase k)
      (hu : U.IsResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel),
      ∃ hu' : (fRV ⟨k, U⟩).2.IsResidue c.structureOn (realPuiseuxImageBase c hQE e)
          (signedLabel c.ring c.convex),
        eRESGr (residueClass U hu) = residueClass (fRV ⟨k, U⟩).2 hu' := fun {k} U hu => by
    refine ⟨(ModelTransfer.extRVSet_finite_signedLabel_iff realPuiseuxFullBase e helem'
      (ModelTransfer.ordRVObjToUniv U).definable).mpr hu, ?_⟩
    rw [RingEquiv.trans_apply, ModelTransfer.ordToUnivResidueSemiringEquiv_residueClass]
    exact ModelTransfer.elemResidueSemiringEquiv_residueClass realPuiseuxFullBase e helem' weakRV
      (ModelTransfer.ordRVObjToUniv U) hu
  have hresPt : eRESGr
        (residueClass (residuePointObject realPuiseuxValuationRing
            realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase)
          (residuePoint_finite realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
            realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxSignedLabel)) =
      residueClass (residuePointObject c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e))
        (residuePoint_finite c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e)
          (signedLabel c.ring c.convex)) := by
    obtain ⟨hu', hEq⟩ := hresCls
      (residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase)
      (residuePoint_finite realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxSignedLabel)
    rw [hEq]
    have hcar : (fRV ⟨1, residuePointObject realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase⟩).2.carrier =
        (residuePointObject c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e)).carrier := by
      apply ModelTransfer.eq_of_resRVSet_eq realPuiseuxFullBase e helem'
        (ModelTransfer.extRVSet_definable realPuiseuxFullBase e _)
        (residuePointObject c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e)).definable
      rw [ModelTransfer.resRVSet_extRVSet realPuiseuxFullBase e helem']
      exact (ModelTransfer.resRVSet_residuePointObject realPuiseuxFullBase e).symm
    have hiso : RVObject.Isomorphic c.structureOn (realPuiseuxImageBase c hQE e)
        (fRV ⟨1, residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
          realPuiseuxRVPow realPuiseuxOrdFullBase⟩).2
        (residuePointObject c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e)) := by
      change RVDefinablyEquivalent c.structureOn (realPuiseuxImageBase c hQE e).carrier _ _
      rw [hcar]
      exact rv_reindex_equivalent c.structureOn (realPuiseuxImageBase c hQE e) (Equiv.refl _) _
        (residuePointObject c.ring c.convex c.rvPowers.pow (realPuiseuxImageBase c hQE e)).definable
    exact Quotient.sound (RingConGen.Rel.of _ _ (by
      unfold residueRelation
      simp only [MvPolynomial.rename_X]
      exact RVRelation.iso _ _ hiso))
  exact
    { A := A
      c := c
      hc := hc
      e := e
      helem := helem
      saturated := hsat
      vfRank := hrank
      rvProjLaws := hrvlaws
      neg := neg
      integrationB := hintB
      integrationRel := hintRel
      definableTransfer := realPuiseux_definable_transfer hQE residueModel tyne vanDenDries c hc e helem
      vfObjEquiv := fVF
      vfObjEquiv_deg := hfVF_deg
      gradedObjEquiv := fRV
      gradedObjEquiv_deg := hfRV_deg
      gradedObjEquiv_nonempty := hfRV_ne
      vfCatEquiv := fun k =>
        (ModelTransfer.ordToUnivVFCatEquiv k).trans
          (ModelTransfer.elemVFCatEquiv realPuiseuxFullBase e helem' rcfUnivTerms hK hA weakRV k)
      vfTotalCatEquiv :=
        ModelTransfer.ordToUnivVFTotalCatEquiv.trans
          (ModelTransfer.elemVFTotalCatEquiv realPuiseuxFullBase e helem' rcfUnivTerms hK hA weakRV)
      rvCatEquiv := fun k =>
        (ModelTransfer.ordToUnivRVCatEquiv k).trans
          (ModelTransfer.elemRVCatEquiv realPuiseuxFullBase e helem' weakRV k)
      rvTotalCatEquiv :=
        ModelTransfer.ordToUnivRVTotalCatEquiv.trans
          (ModelTransfer.elemRVTotalCatEquiv realPuiseuxFullBase e helem' weakRV)
      rvAtMostCatEquiv := fun k =>
        (ModelTransfer.ordToUnivRVAtMostCatEquiv k).trans
          (ModelTransfer.elemRVAtMostCatEquiv realPuiseuxFullBase e helem' weakRV k)
      resGradedCatEquiv := fun k =>
        (ModelTransfer.ordToUnivRESGradedCatEquiv k).trans
          (ModelTransfer.elemRESGradedCatEquiv realPuiseuxFullBase e helem' weakRV k)
      resCatEquiv :=
        ModelTransfer.ordToUnivRESCatEquiv.trans
          (ModelTransfer.elemRESCatEquiv realPuiseuxFullBase e helem')
      vfSemiringEquiv := eVF
      vfAtMostEquiv := ModelTransfer.vfDimensionAtMostEquiv eVF fVF hfVF_deg heVF_cls
      vfRingEquiv := groupifyRingEquiv eVF
      rvSemiringEquiv := eRV
      rvAtMostEquiv := ModelTransfer.rvDegreeAtMostEquiv eRV fRV hfRV_deg heRV_cls
      rvRingEquiv := groupifyRingEquiv eRV
      rvModIspEquiv := ModelTransfer.blowupQuotientEquivOfEquiv eRV hpt hmul
      rvAtMostModIspEquiv :=
        ModelTransfer.rvAtMostModIspEquivOfEquiv eRV fRV hfRV_deg heRV_cls hpt hmul
      rvRingModBlowupEquiv := ModelTransfer.rvRingModBlowupEquivOfEquiv eRV hpt hmul
      resGradedSemiringEquiv := eRESGr
      resGradedRingEquiv := groupifyRingEquiv eRESGr
      resSemiringEquiv := eRES
      resRingEquiv := groupifyRingEquiv eRES
      vfSemiringEquiv_fieldClass := heVF_cls
      vfAtMostEquiv_coe := fun k a =>
        ModelTransfer.vfDimensionAtMostEquiv_coe eVF fVF hfVF_deg heVF_cls k a
      vfRingEquiv_of := fun x => groupifyRingEquiv_of eVF x
      rvSemiringEquiv_objectClass := heRV_cls
      rvAtMostEquiv_coe := fun k a =>
        ModelTransfer.rvDegreeAtMostEquiv_coe eRV fRV hfRV_deg heRV_cls k a
      rvRingEquiv_of := fun a => groupifyRingEquiv_of eRV a
      rvSemiringEquiv_residuePoint := hpt
      rvSemiringEquiv_multiplier := hmul
      vfSemiringEquiv_liftObjectClass := hlift
      rvModIspEquiv_mk := fun a =>
        ModelTransfer.blowupQuotientEquivOfEquiv_mk eRV hpt hmul a
      rvAtMostModIspEquiv_mk := fun k a =>
        ModelTransfer.rvAtMostModIspEquivOfEquiv_mk eRV fRV hfRV_deg heRV_cls hpt hmul k a
      rvAtMostModIspEquiv_inclusion := fun k x =>
        ModelTransfer.rvAtMostModIspEquivOfEquiv_inclusion eRV fRV hfRV_deg heRV_cls hpt hmul k x
      rvRingModBlowupEquiv_mk := fun x =>
        ModelTransfer.rvRingModBlowupEquivOfEquiv_mk eRV hpt hmul x
      rvRingModBlowupEquiv_comm_groupified := fun x =>
        ModelTransfer.rvRingModBlowupEquivOfEquiv_comm_groupified eRV hpt hmul x
      resGradedSemiringEquiv_residueClass := hresCls
      resGradedSemiringEquiv_residuePoint := hresPt
      includeResidue_comm := fun a =>
        ModelTransfer.includeResidue_comm_of_equiv eRV eRESGr fRV heRV_cls hresCls a
      forgetDegree_comm := fun a => by
        change ModelTransfer.elemFiniteValueFamiliesEquiv realPuiseuxFullBase e helem'
            (ModelTransfer.ordToUnivFiniteValueFamiliesEquiv _) = _
        rw [ModelTransfer.ordToUnivFiniteValueFamiliesEquiv_forgetDegree]
        exact ModelTransfer.elemFiniteValueFamiliesEquiv_forgetDegree realPuiseuxFullBase e
          helem' weakRV (ModelTransfer.ordToUnivResidueSemiringEquiv a) }

/-- **Theorems 5.40–5.41 transferred directly to `puR`**:
All integration and Euler characteristic structures from `generalized-Euler` Theorems 5.40–5.41
formulated intrinsically over `puR` (`realPuiseuxTCVFStructure` / `realPuiseuxOrdFullBase`, with no
reference to the auxiliary saturated extension `c` or the universal definitional extension
`rcfUnivLanguage`):
* `LiftsRVIsomorphisms` and `MixedVFDimensionInvariant` on `puR`;
* `∫₊ : K₊ TVF_* ≃+* K₊ TRV[*] / isp` inverse to `liftClassHom`;
* for every `k : ℕ`, `∫₊ : K₊ TVF[k] ≃+ K₊ TRV[≤ k] / isp[k]` with object characterization
  `∫₊ [A] = [U]/isp ↔ [A] = ∑ l, [𝕃 (U.2 l)]`, compatibility with total `∫₊`, and `ObjectIspAtMost`
  characterization of `isp[k]`;
* `∫ : K TVF_* ≃+* K TRV[*] / (1_K + [P])` induced by `∫₊`;
* `E_RV : K TRV[*] ≃+* ℤ[X, Y^{(2)}]`, `E_Γ : K TRV[*] / (1_K + [P]) ≃+* ℤ^{(2)}[X]`, and
  `∫^G : K TVF_* ≃+* ℤ^{(2)}[X]`;
* the two unique distinct Euler characteristics `∫^R_g, ∫^R_b : K TVF_* →+* ℤ`,
  `HasFieldEulerComparison`, and the residue Euler characteristic `χ_K : K₊ TRES[*] →+* ℤ`
  satisfying `∫^R_g [𝕃 U] = (-1)^k χ_K([U])` and `∫^R_b [𝕃 U] = χ_K([U])` on every `U ∈ TRES[k]`.

Formalizes §4.1.

Note on Lean form: `puR` is modeled in `realPuiseuxTCVFStructure` (`OrderedPuiseux.lean`) with full
parameter base `realPuiseuxOrdFullBase`; `Γ` (`SignedValueGroup realPuiseuxValuationRing`) is written
multiplicatively. -/
structure RealPuiseuxIntegrationAndEulerData where
  liftsRV : LiftsRVIsomorphisms realPuiseuxTCVFStructure realPuiseuxOrdFullBase
  mixedVFDim :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    MixedVFDimensionInvariant realPuiseuxOrdFullBase
  /-- Positive integration semiring isomorphism `∫₊ : K₊ TVF_* ≃+* K₊ TRV[*] / isp`. -/
  positiveIntegral : KPlusTVFStar ≃+* KPlusTRVStarModIsp
  positiveIntegral_lift :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    ∀ a : KPlusTRVStar, positiveIntegral (liftClassHom liftsRV a) = realPuiseuxBlowupCongruence.mk' a
  positiveIntegral_symm_mk :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    ∀ a : KPlusTRVStar, positiveIntegral.symm (realPuiseuxBlowupCongruence.mk' a) = liftClassHom liftsRV a
  /-- Per-degree positive integration `∫₊ : K₊ TVF[k] ≃+ K₊ TRV[≤ k] / isp[k]`. -/
  positiveIntegralAtMost : ∀ k : ℕ, KPlusTVF k ≃+ KPlusTRVAtMostModIsp k
  positiveIntegralAtMost_objects :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    ∀ (k : ℕ) (A : VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase) (hA : A.1 ≤ k)
      (U : RVTaggedObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase) (hU : U.DegreeAtMost k),
      positiveIntegralAtMost k
          ⟨fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A,
            fieldClass_mem_vfDimensionAtMost realPuiseuxOrdFullBase hA⟩ =
        ((⟨U.toClass, toClass_mem_rvDegreeAtMost realPuiseuxOrdFullBase hU⟩ : KPlusTRVAtMost k) :
          KPlusTRVAtMostModIsp k) ↔
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A = ∑ l, liftObjectClass (U.2 l)
  positiveIntegralAtMost_total :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    ∀ (k : ℕ) (a : KPlusTVF k),
      rvAtMostInclusion realPuiseuxOrdFullBase realPuiseuxOrdNeg k (positiveIntegralAtMost k a) =
        positiveIntegral a.1
  ispAtMost_objects :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    ∀ (k : ℕ) (U V : RVTaggedObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase)
      (hU : U.DegreeAtMost k) (hV : V.DegreeAtMost k),
      ((⟨U.toClass, toClass_mem_rvDegreeAtMost realPuiseuxOrdFullBase hU⟩ : KPlusTRVAtMost k) :
          KPlusTRVAtMostModIsp k) =
        ((⟨V.toClass, toClass_mem_rvDegreeAtMost realPuiseuxOrdFullBase hV⟩ : KPlusTRVAtMost k) :
          KPlusTRVAtMostModIsp k) ↔
        ObjectIspAtMost realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
          realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg k U V
  /-- Groupified integration isomorphism `∫ : K TVF_* ≃+* K TRV[*] / (1_K + [P])`. -/
  ringIntegral : KTVFStar ≃+* (KTRVStar ⧸ realPuiseuxElementaryBlowupIdeal)
  ringIntegral_of :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    ∀ x : KPlusTVFStar,
      groupifiedBlowupQuotientEquiv realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
          realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg
          (ringIntegral (SemiringGroupification.of _ x)) =
        SemiringGroupification.of _ (positiveIntegral x)
  ringIntegral_lift :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    ∀ a : KPlusTRVStar,
      ringIntegral (SemiringGroupification.of _ (liftClassHom liftsRV a)) =
        Ideal.Quotient.mk realPuiseuxElementaryBlowupIdeal (SemiringGroupification.of _ a)
  /-- Graded Euler isomorphism `K TRV[*] ≃+* ℤ[X, Y^{(2)}]`. -/
  gradedRVEquiv : KTRVStar ≃+* valueRing
  gradedRVEquiv_special :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    gradedRVEquiv
      (1 + SemiringGroupification.of KPlusTRVStar
          (multiplierClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
            realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg) -
        SemiringGroupification.of KPlusTRVStar
          (residuePointClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
            realPuiseuxRVPow realPuiseuxOrdFullBase)) =
      GeneralizedEuler.Section4.special
  /-- `E_Γ : K TRV[*] / (1_K + [P]) ≃+* ℤ^{(2)}[X]`. -/
  eGamma : (KTRVStar ⧸ realPuiseuxElementaryBlowupIdeal) ≃+* TwoPointEulerRing
  eGamma_mk : ∀ x : KTRVStar, eGamma (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (gradedRVEquiv x)
  /-- `∫^G : K TVF_* ≃+* ℤ^{(2)}[X]`. -/
  integralG : KTVFStar ≃+* TwoPointEulerRing
  integralG_eq : ∀ x : KTVFStar, integralG x = eGamma (ringIntegral x)
  /-- Geometric Euler characteristic `∫^R_g : K TVF_* →+* ℤ`. -/
  integralRg : KTVFStar →+* ℤ
  /-- Bounded Euler characteristic `∫^R_b : K TVF_* →+* ℤ`. -/
  integralRb : KTVFStar →+* ℤ
  integralRg_eq : ∀ x : KTVFStar, integralRg x = geometricEvaluation (integralG x)
  integralRb_eq : ∀ x : KTVFStar, integralRb x = boundedEvaluation (integralG x)
  twoPointProd_integralG : ∀ x : KTVFStar, twoPointProd (integralG x) = (integralRg x, integralRb x)
  integralRg_ne_integralRb : integralRg ≠ integralRb
  integral_ringHom : ∀ f : KTVFStar →+* ℤ, f = integralRg ∨ f = integralRb
  fieldEulerComparison :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    HasFieldEulerComparison realPuiseuxOrdFullBase
  /-- Transferred residue Euler characteristic `χ_K : K₊ TRES[*] →+* ℤ`. -/
  residueEuler : KPlusTRESStar →+* ℤ
  residueEuler_point :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    residueEuler
      (residueClass (residuePointObject realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase)
        (residuePoint_finite realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
          realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxSignedLabel)) = 1
  integralR_lift_residue :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    ∀ {k : ℕ} (U : RVObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase k)
      (hu : U.IsResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel),
      integralRg (SemiringGroupification.of _ (liftObjectClass ⟨k, U⟩)) =
          (-1) ^ k * residueEuler (residueClass U hu) ∧
        integralRb (SemiringGroupification.of _ (liftObjectClass ⟨k, U⟩)) =
          residueEuler (residueClass U hu)

private theorem ringEquiv_comp_map_zero {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (e₁ : R ≃+* S) (e₂ : S ≃+* T) : e₂ (e₁ 0) = 0 := by
  rw [map_zero, map_zero]

private theorem ringEquiv_comp_map_one {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (e₁ : R ≃+* S) (e₂ : S ≃+* T) : e₂ (e₁ 1) = 1 := by
  rw [map_one, map_one]

private theorem ringEquiv_comp_map_add {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (e₁ : R ≃+* S) (e₂ : S ≃+* T) (x y : R) : e₂ (e₁ (x + y)) = e₂ (e₁ x) + e₂ (e₁ y) := by
  rw [map_add, map_add]

private theorem ringEquiv_comp_map_mul {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (e₁ : R ≃+* S) (e₂ : S ≃+* T) (x y : R) : e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y) := by
  rw [map_mul, map_mul]

private theorem groupification_fun_eq {R T : Type*} [CommSemiring R] [CommRing T]
    (f g : SemiringGroupification.Ring R → T)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hfadd : ∀ x y, f (x + y) = f x + f y)
    (hfmul : ∀ x y, f (x * y) = f x * f y)
    (hg0 : g 0 = 0) (hg1 : g 1 = 1) (hgadd : ∀ x y, g (x + y) = g x + g y)
    (hgmul : ∀ x y, g (x * y) = g x * g y)
    (h : ∀ a : R, f (SemiringGroupification.of R a) = g (SemiringGroupification.of R a))
    (x : SemiringGroupification.Ring R) : f x = g x := by
  let fHom : SemiringGroupification.Ring R →+* T :=
    { toFun := f, map_one' := hf1, map_mul' := hfmul, map_zero' := hf0, map_add' := hfadd }
  let gHom : SemiringGroupification.Ring R →+* T :=
    { toFun := g, map_one' := hg1, map_mul' := hgmul, map_zero' := hg0, map_add' := hgadd }
  exact DFunLike.congr_fun (SemiringGroupification.hom_ext (f := fHom) (g := gHom) h) x

/-- Algebraic transport of Theorems 5.40–5.41 from any `RealPuiseuxModelTransferData hQE` directly
to `puR`. -/
def RealPuiseuxModelTransferData.toIntegrationAndEulerData
    {hQE : EliminatesQuantifiers rcfTheory} (M : RealPuiseuxModelTransferData hQE) :
    RealPuiseuxIntegrationAndEulerData :=
  Classical.choice <| by
    letI := M.c.field; letI := M.c.order; letI := M.c.orderedRing
    letI := M.c.languageStructure; letI := M.c.residueStructure
    letI : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux
    letI : OrderTopology RealPuiseux := ⟨rfl⟩
    letI : TopologicalSpace M.A := Preorder.topology M.A
    letI : OrderTopology M.A := ⟨rfl⟩
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    let B := realPuiseuxImageBase M.c hQE M.e
    obtain ⟨U, hPerDeg, hEuler, hComp, _⟩ := M.integrationB
    let H : IntegrationHypotheses B M.neg := U.integration.original
    obtain ⟨JS, instJS, Aval, defSharp, liftIsoVal, D, _⟩ := hEuler
    letI : JS.Structure (SignedValueGroup M.c.ring) := instJS
    have hLifts : LiftsRVIsomorphisms realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
      M.definableTransfer.liftsRVIsomorphisms_iff.mpr H.liftIso
    have hDim : MixedVFDimensionInvariant realPuiseuxOrdFullBase :=
      M.definableTransfer.mixedVFDimensionInvariant_iff.mpr U.dimensionInvariant
    let posInt : KPlusTVFStar ≃+* KPlusTRVStarModIsp :=
      (M.vfSemiringEquiv.trans (positiveLiftEquiv B M.neg H).symm).trans M.rvModIspEquiv.symm
    have hLiftComm : ∀ a : KPlusTRVStar,
        M.vfSemiringEquiv (liftClassHom hLifts a) = liftClassHom H.liftIso (M.rvSemiringEquiv a) :=
      fun a => ModelTransfer.liftClassHom_comm_of_equiv M.vfSemiringEquiv M.rvSemiringEquiv
        M.gradedObjEquiv M.rvSemiringEquiv_objectClass M.vfSemiringEquiv_liftObjectClass
        hLifts H.liftIso a
    have hPosLift : ∀ a : KPlusTRVStar,
        posInt (liftClassHom hLifts a) = realPuiseuxBlowupCongruence.mk' a := fun a => by
      change M.rvModIspEquiv.symm ((positiveLiftEquiv B M.neg H).symm (M.vfSemiringEquiv (liftClassHom hLifts a))) = _
      rw [hLiftComm a, hPerDeg.1 (M.rvSemiringEquiv a), ← M.rvModIspEquiv_mk a,
        RingEquiv.symm_apply_apply]
    have hPosSymmMk : ∀ a : KPlusTRVStar,
        posInt.symm (realPuiseuxBlowupCongruence.mk' a) = liftClassHom hLifts a := fun a => by
      rw [← hPosLift a, RingEquiv.symm_apply_apply]
    let posIntAtMost (k : ℕ) : KPlusTVF k ≃+ KPlusTRVAtMostModIsp k :=
      ((M.vfAtMostEquiv k).trans (Classical.choose (hPerDeg.2 k))).trans (M.rvAtMostModIspEquiv k).symm
    have hPosAtMostSpec (k : ℕ) := Classical.choose_spec (hPerDeg.2 k)
    let ringInt : KTVFStar ≃+* (KTRVStar ⧸ realPuiseuxElementaryBlowupIdeal) :=
      (groupifyRingEquiv posInt).trans
        (groupifiedBlowupQuotientEquiv realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
          realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg).symm
    have hRingIntOf : ∀ x : KPlusTVFStar,
        groupifiedBlowupQuotientEquiv realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
            realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg
            (ringInt (SemiringGroupification.of _ x)) =
          SemiringGroupification.of _ (posInt x) := fun x => by
      change (groupifiedBlowupQuotientEquiv _ _ _ _ _)
        ((groupifiedBlowupQuotientEquiv _ _ _ _ _).symm (groupifyRingEquiv posInt (SemiringGroupification.of _ x))) = _
      rw [RingEquiv.apply_symm_apply, groupifyRingEquiv_of]
    have hRingIntLift : ∀ a : KPlusTRVStar,
        ringInt (SemiringGroupification.of _ (liftClassHom hLifts a)) =
          Ideal.Quotient.mk realPuiseuxElementaryBlowupIdeal (SemiringGroupification.of _ a) := fun a => by
      apply (groupifiedBlowupQuotientEquiv realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase
        realPuiseuxOrdNeg).injective
      rw [hRingIntOf, hPosLift a]
      exact (groupifiedBlowupQuotientEquiv_mk realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase
        realPuiseuxOrdNeg a).symm
    have hRingIntComm : ∀ x : KTVFStar,
        M.rvRingModBlowupEquiv (ringInt x) = ringIntegrationEquiv B M.neg H (M.vfRingEquiv x) := by
      refine groupification_fun_eq
        (fun x => M.rvRingModBlowupEquiv (ringInt x))
        (fun x => ringIntegrationEquiv B M.neg H (M.vfRingEquiv x))
        (ringEquiv_comp_map_zero ringInt M.rvRingModBlowupEquiv)
        (ringEquiv_comp_map_one ringInt M.rvRingModBlowupEquiv)
        (ringEquiv_comp_map_add ringInt M.rvRingModBlowupEquiv)
        (ringEquiv_comp_map_mul ringInt M.rvRingModBlowupEquiv)
        (ringEquiv_comp_map_zero M.vfRingEquiv (ringIntegrationEquiv B M.neg H))
        (ringEquiv_comp_map_one M.vfRingEquiv (ringIntegrationEquiv B M.neg H))
        (ringEquiv_comp_map_add M.vfRingEquiv (ringIntegrationEquiv B M.neg H))
        (ringEquiv_comp_map_mul M.vfRingEquiv (ringIntegrationEquiv B M.neg H)) ?_
      intro x
      obtain ⟨a, ha⟩ : ∃ a : KPlusTRVStar, realPuiseuxBlowupCongruence.mk' a = posInt x :=
        Quotient.exists_rep (posInt x)
      have hx : liftClassHom hLifts a = x := by
        rw [← hPosSymmMk a, ha, RingEquiv.symm_apply_apply]
      rw [← hx, hRingIntLift a, M.rvRingModBlowupEquiv_mk, M.rvRingEquiv_of,
        M.vfRingEquiv_of, hLiftComm a]
      exact (ringIntegrationEquiv_lift B M.neg H (M.rvSemiringEquiv a)).symm
    let gradedRV : KTRVStar ≃+* valueRing := M.rvRingEquiv.trans D.equiv
    let eGam : (KTRVStar ⧸ realPuiseuxElementaryBlowupIdeal) ≃+* TwoPointEulerRing :=
      M.rvRingModBlowupEquiv.trans D.EGamma
    let intG : KTVFStar ≃+* TwoPointEulerRing := ringInt.trans eGam
    let intRg : KTVFStar →+* ℤ := geometricEvaluation.comp intG.toRingHom
    let intRb : KTVFStar →+* ℤ := boundedEvaluation.comp intG.toRingHom
    let resEuler : KPlusTRESStar →+* ℤ := D.residueEuler.comp M.resGradedSemiringEquiv.toRingHom
    exact ⟨
      { liftsRV := hLifts
        mixedVFDim := hDim
        positiveIntegral := posInt
        positiveIntegral_lift := hPosLift
        positiveIntegral_symm_mk := hPosSymmMk
        positiveIntegralAtMost := posIntAtMost
        positiveIntegralAtMost_objects := fun k A hA U' hU' => by
          let A' := M.vfObjEquiv A
          have hA' : A'.1 ≤ k := (M.vfObjEquiv_deg A).symm ▸ hA
          let U'' : RVTaggedObject M.c.structureOn B := ⟨U'.1, fun l => M.gradedObjEquiv (U'.2 l)⟩
          have hU'' : U''.DegreeAtMost k := by
            intro l hne
            rw [M.gradedObjEquiv_deg]
            exact hU' l ((M.gradedObjEquiv_nonempty (U'.2 l)).mp hne)
          have hAeq : M.vfAtMostEquiv k ⟨fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A,
              fieldClass_mem_vfDimensionAtMost realPuiseuxOrdFullBase hA⟩ =
              ⟨fieldClass M.c.structureOn B A', fieldClass_mem_vfDimensionAtMost B hA'⟩ := by
            apply Subtype.ext
            rw [M.vfAtMostEquiv_coe, M.vfSemiringEquiv_fieldClass]
          have hUeq : M.rvAtMostEquiv k ⟨U'.toClass, toClass_mem_rvDegreeAtMost realPuiseuxOrdFullBase hU'⟩ =
              ⟨U''.toClass, toClass_mem_rvDegreeAtMost B hU''⟩ := by
            apply Subtype.ext
            rw [M.rvAtMostEquiv_coe]
            change M.rvSemiringEquiv (∑ l, objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (U'.2 l)) =
              ∑ l, objectClass M.c.structureOn B (M.gradedObjEquiv (U'.2 l))
            rw [ModelTransfer.ringEquiv_map_sum M.rvSemiringEquiv]
            exact Finset.sum_congr rfl fun l _ => M.rvSemiringEquiv_objectClass (U'.2 l)
          change (M.rvAtMostModIspEquiv k).symm (Classical.choose (hPerDeg.2 k) (M.vfAtMostEquiv k _)) = _ ↔ _
          rw [AddEquiv.symm_apply_eq, M.rvAtMostModIspEquiv_mk, hAeq, hUeq]
          refine ((hPosAtMostSpec k).1 A' hA' U'' hU'').trans ?_
          constructor
          · intro h
            apply M.vfSemiringEquiv.injective
            calc M.vfSemiringEquiv (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A)
              _ = fieldClass M.c.structureOn B A' := M.vfSemiringEquiv_fieldClass A
              _ = ∑ l, liftObjectClass (U''.2 l) := h
              _ = ∑ l, M.vfSemiringEquiv (liftObjectClass (U'.2 l)) :=
                    Finset.sum_congr rfl fun l _ => (M.vfSemiringEquiv_liftObjectClass (U'.2 l)).symm
              _ = M.vfSemiringEquiv (∑ l, liftObjectClass (U'.2 l)) :=
                    (ModelTransfer.ringEquiv_map_sum M.vfSemiringEquiv _ _).symm
          · intro h
            calc fieldClass M.c.structureOn B A'
              _ = M.vfSemiringEquiv (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase A) :=
                    (M.vfSemiringEquiv_fieldClass A).symm
              _ = M.vfSemiringEquiv (∑ l, liftObjectClass (U'.2 l)) := congrArg M.vfSemiringEquiv h
              _ = ∑ l, M.vfSemiringEquiv (liftObjectClass (U'.2 l)) :=
                    ModelTransfer.ringEquiv_map_sum M.vfSemiringEquiv _ _
              _ = ∑ l, liftObjectClass (U''.2 l) :=
                    Finset.sum_congr rfl fun l _ => M.vfSemiringEquiv_liftObjectClass (U'.2 l)
        positiveIntegralAtMost_total := fun k a => by
          apply M.rvModIspEquiv.injective
          rw [← M.rvAtMostModIspEquiv_inclusion k]
          have h1 : (M.rvAtMostModIspEquiv k) ((M.rvAtMostModIspEquiv k).symm
              (Classical.choose (hPerDeg.2 k) (M.vfAtMostEquiv k a))) =
              Classical.choose (hPerDeg.2 k) (M.vfAtMostEquiv k a) :=
            (M.rvAtMostModIspEquiv k).apply_symm_apply _
          have h2 : M.rvModIspEquiv (M.rvModIspEquiv.symm
              ((positiveLiftEquiv B M.neg H).symm (M.vfSemiringEquiv a.1))) =
              (positiveLiftEquiv B M.neg H).symm (M.vfSemiringEquiv a.1) :=
            M.rvModIspEquiv.apply_symm_apply _
          have h3 : rvAtMostInclusion B M.neg k (Classical.choose (hPerDeg.2 k) (M.vfAtMostEquiv k a)) =
              (positiveLiftEquiv B M.neg H).symm (M.vfAtMostEquiv k a).1 :=
            (hPosAtMostSpec k).2.1 (M.vfAtMostEquiv k a)
          have h4 : (positiveLiftEquiv B M.neg H).symm (M.vfAtMostEquiv k a).1 =
              (positiveLiftEquiv B M.neg H).symm (M.vfSemiringEquiv a.1) :=
            congrArg (positiveLiftEquiv B M.neg H).symm (M.vfAtMostEquiv_coe k a)
          exact (congrArg (rvAtMostInclusion B M.neg k) h1).trans ((h3.trans h4).trans h2.symm)
        ispAtMost_objects := fun k U' V' hU' hV' => by
          rw [← ispAtMost_objects realPuiseuxOrdFullBase realPuiseuxOrdNeg k U' V' hU' hV']
          exact AddCon.eq _
        ringIntegral := ringInt
        ringIntegral_of := hRingIntOf
        ringIntegral_lift := hRingIntLift
        gradedRVEquiv := gradedRV
        gradedRVEquiv_special := by
          change D.equiv (M.rvRingEquiv (1 + SemiringGroupification.of KPlusTRVStar _ - SemiringGroupification.of KPlusTRVStar _)) = _
          have hmap : M.rvRingEquiv (1 + SemiringGroupification.of KPlusTRVStar
                (multiplierClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
                  realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg) -
              SemiringGroupification.of KPlusTRVStar
                (residuePointClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
                  realPuiseuxRVPow realPuiseuxOrdFullBase)) =
              1 + SemiringGroupification.of (RVSemiring M.c.structureOn B)
                  (multiplierClass M.c.ring M.c.convex M.c.rvPowers.pow B M.neg) -
                SemiringGroupification.of (RVSemiring M.c.structureOn B)
                  (residuePointClass M.c.ring M.c.convex M.c.rvPowers.pow B) := by
            rw [ModelTransfer.ringEquiv_map_one_add_sub M.rvRingEquiv, M.rvRingEquiv_of,
              M.rvRingEquiv_of, M.rvSemiringEquiv_multiplier, M.rvSemiringEquiv_residuePoint]
          rw [hmap]
          exact D.special
        eGamma := eGam
        eGamma_mk := fun x => by
          change D.EGamma (M.rvRingModBlowupEquiv (Ideal.Quotient.mk _ x)) = _
          rw [M.rvRingModBlowupEquiv_mk]
          exact D.EGamma_mk (M.rvRingEquiv x)
        integralG := intG
        integralG_eq := fun _ => rfl
        integralRg := intRg
        integralRb := intRb
        integralRg_eq := fun _ => rfl
        integralRb_eq := fun _ => rfl
        twoPointProd_integralG := fun _ => rfl
        integralRg_ne_integralRb := fun h => by
          apply geometricEvaluation_ne_bounded
          apply RingHom.ext; intro y
          have hy := DFunLike.congr_fun h (intG.symm y)
          change geometricEvaluation (intG (intG.symm y)) = boundedEvaluation (intG (intG.symm y)) at hy
          rwa [RingEquiv.apply_symm_apply] at hy
        integral_ringHom := fun f => by
          rcases twoPoint_ringHom (f.comp intG.symm.toRingHom) with h | h
          · left; apply RingHom.ext; intro x
            have hx := DFunLike.congr_fun h (intG x)
            change f (intG.symm (intG x)) = intRg x at hx
            rwa [RingEquiv.symm_apply_apply] at hx
          · right; apply RingHom.ext; intro x
            have hx := DFunLike.congr_fun h (intG x)
            change f (intG.symm (intG x)) = intRb x at hx
            rwa [RingEquiv.symm_apply_apply] at hx
        fieldEulerComparison := by
          obtain ⟨q, hq⟩ := hComp
          refine ⟨M.vfRingEquiv.trans q, fun f => ?_⟩
          rcases hq (f.comp M.vfRingEquiv.symm.toRingHom) with h | h
          · left; apply RingHom.ext; intro x
            have hx := DFunLike.congr_fun h (M.vfRingEquiv x)
            change f (M.vfRingEquiv.symm (M.vfRingEquiv x)) = (q (M.vfRingEquiv x)).1 at hx
            rwa [RingEquiv.symm_apply_apply] at hx
          · right; apply RingHom.ext; intro x
            have hx := DFunLike.congr_fun h (M.vfRingEquiv x)
            change f (M.vfRingEquiv.symm (M.vfRingEquiv x)) = (q (M.vfRingEquiv x)).2 at hx
            rwa [RingEquiv.symm_apply_apply] at hx
        residueEuler := resEuler
        residueEuler_point := by
          change D.residueEuler (M.resGradedSemiringEquiv _) = 1
          rw [M.resGradedSemiringEquiv_residuePoint]
          exact D.residue_point
        integralR_lift_residue := fun {k} U' hu => by
          obtain ⟨hu', hresEq⟩ := M.resGradedSemiringEquiv_residueClass U' hu
          have h1 : M.rvRingModBlowupEquiv
                (ringInt (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨k, U'⟩))) =
              ringIntegrationEquiv B M.neg H
                (M.vfRingEquiv (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨k, U'⟩))) :=
            hRingIntComm _
          have h2 : M.vfRingEquiv (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨k, U'⟩)) =
              SemiringGroupification.of (VFSemiring M.c.structureOn B)
                (liftObjectClass (M.gradedObjEquiv ⟨k, U'⟩)) :=
            (M.vfRingEquiv_of _).trans
              (congrArg (SemiringGroupification.of _) (M.vfSemiringEquiv_liftObjectClass ⟨k, U'⟩))
          have hEq : intG (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨k, U'⟩)) =
              D.integralG H (SemiringGroupification.of _ (liftObjectClass (M.gradedObjEquiv ⟨k, U'⟩))) :=
            congrArg D.EGamma (h1.trans (congrArg (ringIntegrationEquiv B M.neg H) h2))
          have hdeg : (M.gradedObjEquiv ⟨k, U'⟩).1 = k := M.gradedObjEquiv_deg ⟨k, U'⟩
          have hRes := D.integralR_lift_residue H (M.gradedObjEquiv ⟨k, U'⟩).2 hu'
          have hG : intG (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨k, U'⟩)) =
              D.integralG H (SemiringGroupification.of _
                (liftObjectClass ⟨(M.gradedObjEquiv ⟨k, U'⟩).1, (M.gradedObjEquiv ⟨k, U'⟩).2⟩)) := hEq
          have hRg : intRg (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨k, U'⟩)) =
              D.integralRg H (SemiringGroupification.of _
                (liftObjectClass ⟨(M.gradedObjEquiv ⟨k, U'⟩).1, (M.gradedObjEquiv ⟨k, U'⟩).2⟩)) :=
            congrArg geometricEvaluation hG
          have hRb : intRb (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨k, U'⟩)) =
              D.integralRb H (SemiringGroupification.of _
                (liftObjectClass ⟨(M.gradedObjEquiv ⟨k, U'⟩).1, (M.gradedObjEquiv ⟨k, U'⟩).2⟩)) :=
            congrArg boundedEvaluation hG
          have hResE : D.residueEuler (residueClass (M.gradedObjEquiv ⟨k, U'⟩).2 hu') =
              resEuler (residueClass U' hu) :=
            congrArg D.residueEuler hresEq.symm
          refine ⟨?_, ?_⟩
          · calc intRg (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨k, U'⟩))
              _ = D.integralRg H (SemiringGroupification.of _
                    (liftObjectClass ⟨(M.gradedObjEquiv ⟨k, U'⟩).1, (M.gradedObjEquiv ⟨k, U'⟩).2⟩)) := hRg
              _ = (-1) ^ (M.gradedObjEquiv ⟨k, U'⟩).1 *
                    D.residueEuler (residueClass (M.gradedObjEquiv ⟨k, U'⟩).2 hu') := hRes.1
              _ = (-1) ^ k * resEuler (residueClass U' hu) :=
                    congrArg₂ (· * ·) (congrArg ((-1 : ℤ) ^ ·) hdeg) hResE
          · exact hRb.trans (hRes.2.trans hResE) }⟩

/-- **Headline transfer of `generalized-Euler` Theorems 5.40–5.41 to `puR`**:
Under the exact same hypotheses as `realPuiseux_generalized_euler_fullBase` (`hQE` and
`generalized-Euler`'s named literature inputs, nothing else), transfers `generalized-Euler`'s
positive integration isomorphism `∫₊ : K₊ TVF[k] ≃+ K₊ TRV[≤k] / isp[k]` and
`∫₊ : K₊ TVF_* ≃+* K₊ TRV[*] / isp`, the groupified integration isomorphism
`∫ : K TVF_* ≃+* K TRV[*] / (1_K + [P])`, the graded Euler isomorphism `∫^G : K TVF_* ≃+* ℤ^{(2)}[X]`,
and the two unique Euler characteristics `∫^R_g, ∫^R_b : K TVF_* →+* ℤ` directly to `puR`
(`realPuiseuxTCVFStructure` over `realPuiseuxOrdFullBase`).

Formalizes §4.1. -/
theorem realPuiseux_tconvex_integration_and_euler
    (hQE : EliminatesQuantifiers rcfTheory)
    (hQEv : EliminatesQuantifiers rcfUnivConvexTheory)
    (residueModel : ∀ (A : Type 0) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [rcfUnivLanguage.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex rcfUnivLanguage O,
        InterpretsOrderedFieldTerms (A := A) rcfUnivTerms → A ⊨ rcfUnivTheory →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex))
    (pullback : ResidueSectionsOnElementaryPullbacks.{0, 0, 0} rcfUnivTheory)
    (wilkie : OneGeneratorWilkieBounds.{0, 0, 0, 0} (rcfUnivTheory_eliminatesQuantifiers hQE)
      rcfUnivTerms rcfUnivRationalPowerGraph)
    (tyne : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties rcfUnivTerms c.orderedTerms c.ring)
    (geometry' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{0, 0, 0} rcfUnivTheory rcfUnivTerms)
    (euler' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
        rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (mms44 : MMSFiniteUnionDimension.{0}) (mms47 : MMSBijectionDimension.{0})
    (mms412 : MMSRankDimension.{0}) :
    TwoPointEulerFacts ∧ Nonempty RealPuiseuxIntegrationAndEulerData :=
  let h := realPuiseux_modelTransfer hQE hQEv residueModel pullback wilkie tyne geometry'
    vanDenDries euler' mms44 mms47 mms412
  ⟨h.1, h.2.map RealPuiseuxModelTransferData.toIntegrationAndEulerData⟩

end MotivicMilnor.Section4
