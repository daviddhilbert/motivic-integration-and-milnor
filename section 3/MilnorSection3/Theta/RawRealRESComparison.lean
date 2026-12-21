import MilnorSection3.Theta.RealFrames
import FubiniTheorems.Comparison.RESRawComparisonEquivalence
import FubiniTheorems.Comparison.RESGroundTransfer

/-!
# Section 3 · Raw RES comparison over the real Laurent ground

Formalization of the raw real RES comparison, the
first equivalence in the real realization chain for the homomorphism `Θ` at the start of Section 3.3
of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

## Choice of ground

We work on the concrete Puiseux carrier `PuiseuxOriginal.Carrier = PuiseuxSeries ℂ ⊕ RV` with the
real Laurent ground `realOriginalGround = EmptyGammaGround.base realCarrierNames` (`Theta/RealFrames.lean`),
for the following reasons:

1. The existing complex raw comparison `PuiseuxOriginal.rawRESComparison` lives on the exact same
   model `PuiseuxOriginal.Carrier` over `originalPuiseuxGround = EmptyGammaGround.base {c | baseCarrier c}`.
   With `realCarrierNames ⊆ {c | baseCarrier c}`, parameter enlargement `enlargeRawRES` and the
   complex compatibility square `frame_forgetReal` live directly on the same carrier.
2. Every object-level framing, pattern-partition, and descent construction in `FubiniTheorems`
   (`RationalFrameComparison`, `RationalBijectionDescent`, `DiagonalRESRingMap`, `NativeRESForwardRing`,
   `RESRawComparisonMaps`, `RESRawComparisonEquivalence`) can be reused directly, adding only the
   conjugation-invariance and real-definability results proved in `Theta/RealFrames.lean` (via
   `KummerReal.lean`).
3. `image_realCarrierNames_eq_realLaurent_S` and `ambient_e_rationalFrame_eq_kummerCoord` in
   `Theta/RealFrames.lean` identify `realCarrierNames` and `rationalFrame` with
   `realLaurentKummerGround P` and `kummerCoordPuCEquivComplex` in any `PuiseuxAmbient`, preparing
   the elementary ambient transfer directly.

## Main declarations

* `RealRawRES`: `RESDimensionFreeRing.Ring realOriginalGround`, the raw (degree-free, before
  value-line relations) RES Grothendieck ring over `ℝ((t))`;
* `frameHom : RealRawRES →+* DihedralConstructible.Raw`: the forward framing homomorphism sending
  a finite-value `ℝ((t))`-definable `RV`-set to the sum of dihedral constructible classes over its
  intrinsic `WithTop ℚ`-value patterns, with generator formula `frameHom_resSetClass` and
  supported-object formula `frameHom_of_support`;
* `framedRealObject_change_level` and `cls_negRootFramedRealObject`: independence of the framing
  class from enlarging the level `N` and from choosing the negative real root `-t^{1/N}` (via the
  sign-flip isomorphism `signFlipDihedralIso` changing coordinates by `(-1)^{a_j}`);
* `unframeHom : DihedralConstructible.Raw →+* RealRawRES`: the inverse homomorphism sending a
  dihedral constructible object `X` to the raw real RES class of `realRationalDescendedSet`;
* `unframe_frame`, `frame_unframe`, and `rawRealRESComparison : RealRawRES ≃+* DihedralConstructible.Raw`:
  both inverse identities and the raw real RES ring equivalence;
* `enlargeRawRES`, `frame_forgetReal`, and `unframe_forgetReal`: compatibility with the existing
  complex comparison `PuiseuxOriginal.rawRESComparison` after forgetting the real structure and
  enlarging the ground from `ℝ((t))` to `ℂ((t))`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.RawRealRESComparison`.
* Public ring definitions, homomorphisms, equivalence, and compatibility theorems live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal

namespace MotivicMilnor.Section3

local instance rawRealRESComparisonStructure : LRV.Structure Carrier := canonicalInterpret
local instance rawRealRESComparisonModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The raw (degree-free, before value-line fibre relations) RES Grothendieck ring over the
concrete real Laurent ground `realOriginalGround`. -/
abbrev RealRawRES :=
  RESDimensionFreeRing.Ring realOriginalGround

/-! ### Part 1: Forward framing value on finite-value `ℝ((t))`-definable `RV`-sets -/

namespace RawRealRESComparison

theorem dihedralObject_ext {X Y : DihedralConstructible.Object} (h : X.rot = Y.rot) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

/-- Dihedral constructible object associated to a `realCarrierNames`-definable `RV`-set `A` and
a value pattern `p : Fin n → WithTop ℚ`. -/
def realValuePatternObject {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) (p : Fin n → WithTop ℚ) :
    DihedralConstructible.Object :=
  framedRealObject (valuePatternWeights p) (realPatternPiece A p)

/-- Class of `realValuePatternObject A p` in `DihedralConstructible.Raw`. -/
def realValuePatternClass {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) (p : Fin n → WithTop ℚ) :
    DihedralConstructible.Raw :=
  DihedralConstructible.cls (realValuePatternObject A p)

theorem realValuePatternClass_zero {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) (p : Fin n → WithTop ℚ)
    (hp : p ∉ actualValuePatterns (enlargeDefSet A)) : realValuePatternClass A p = 0 := by
  apply DihedralConstructible.cls_empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hm := (realPatternPiece_mem_iff A p (rationalFrame (valuePatternWeights p) x)).mp hx
  exact hp ⟨⟨_, hm.1⟩, hm.2⟩

/-- Forward value in `DihedralConstructible.Raw` of a finite-value `realCarrierNames`-definable
`RV`-set `A`, summing over its finitely many intrinsic `WithTop ℚ`-value patterns. -/
def realForwardRESValue {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite) :
    DihedralConstructible.Raw :=
  ∑ p ∈ (actualValuePatterns_finite (enlargeDefSet A) hA).toFinset, realValuePatternClass A p

theorem realForwardRESValue_eq_sum {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (s : Finset (Fin n → WithTop ℚ)) (hs : actualValuePatterns (enlargeDefSet A) ⊆ (s : Set _)) :
    realForwardRESValue A hA = ∑ p ∈ s, realValuePatternClass A p := by
  apply Finset.sum_subset
  · intro p hp
    exact hs ((actualValuePatterns_finite (enlargeDefSet A) hA).mem_toFinset.mp hp)
  · intro p _ hp
    exact realValuePatternClass_zero A p (fun he =>
      hp ((actualValuePatterns_finite (enlargeDefSet A) hA).mem_toFinset.mpr he))

theorem realForwardRESValue_congr {n : ℕ}
    (A B : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite)
    (he : A.carrier = B.carrier) :
    realForwardRESValue A hA = realForwardRESValue B hB := by
  have hab : A = B := RealFrames.defSet_ext he
  subst B
  rfl

theorem framedRealObject_class_scissor {n : ℕ} (q : Fin n → ℚ)
    (A D E : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hd : D.carrier ⊆ A.carrier) (he : E.carrier = A.carrier \ D.carrier) :
    DihedralConstructible.cls (framedRealObject q A) =
      DihedralConstructible.cls (framedRealObject q D) +
        DihedralConstructible.cls (framedRealObject q E) := by
  let XA := framedRealObject q A
  let XD := framedRealObject q D
  let XE := framedRealObject q E
  have h := DihedralConstructible.cls_scissor XA XD.rot.domain XD.rot.definable
    XD.rot.invariant XD.real
  have hi : (DihedralConstructible.cut XA XD.rot.domain XD.rot.definable
      XD.rot.invariant XD.real).rot.domain = XD.rot.domain := by
    ext x
    change (rationalFrame q x ∈ A.carrier ∧ rationalFrame q x ∈ D.carrier) ↔
      rationalFrame q x ∈ D.carrier
    exact ⟨And.right, fun hx => ⟨hd hx, hx⟩⟩
  have ho : (DihedralConstructible.outside XA XD.rot.domain XD.rot.definable
      XD.rot.invariant XD.real).rot.domain = XE.rot.domain := by
    ext x
    change (rationalFrame q x ∈ A.carrier ∧ rationalFrame q x ∉ D.carrier) ↔
      rationalFrame q x ∈ E.carrier
    rw [he]
    rfl
  have hic : DihedralConstructible.cls (DihedralConstructible.cut XA XD.rot.domain
      XD.rot.definable XD.rot.invariant XD.real) = DihedralConstructible.cls XD :=
    DihedralConstructible.setClass_congr q _ _ _ _ _ _ _ _ hi
  have hoc : DihedralConstructible.cls (DihedralConstructible.outside XA XD.rot.domain
      XD.rot.definable XD.rot.invariant XD.real) = DihedralConstructible.cls XE :=
    DihedralConstructible.setClass_congr q _ _ _ _ _ _ _ _ ho
  exact h.trans (congrArg₂ (· + ·) hic hoc)

theorem realValuePatternClass_scissor {n : ℕ}
    (A D E : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hd : D.carrier ⊆ A.carrier) (he : E.carrier = A.carrier \ D.carrier)
    (p : Fin n → WithTop ℚ) :
    realValuePatternClass A p = realValuePatternClass D p + realValuePatternClass E p := by
  apply framedRealObject_class_scissor
  · intro r hr
    have hm := (realPatternPiece_mem_iff D p r).mp hr
    exact (realPatternPiece_mem_iff A p r).mpr ⟨hd hm.1, hm.2⟩
  · ext r
    rw [Set.mem_sdiff, realPatternPiece_mem_iff, realPatternPiece_mem_iff,
      realPatternPiece_mem_iff, he]
    simp only [Set.mem_sdiff]
    tauto

theorem realForwardRESValue_scissor {n : ℕ}
    (A D E : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hD : (Set.range (fun u : D => fun i => Values.vrv (u.val i))).Finite)
    (hE : (Set.range (fun u : E => fun i => Values.vrv (u.val i))).Finite)
    (hd : D.carrier ⊆ A.carrier) (he : E.carrier = A.carrier \ D.carrier) :
    realForwardRESValue A hA = realForwardRESValue D hD + realForwardRESValue E hE := by
  let s := (actualValuePatterns_finite (enlargeDefSet A) hA).toFinset
  have hs : actualValuePatterns (enlargeDefSet A) ⊆ (s : Set _) :=
    fun _ hp => (actualValuePatterns_finite (enlargeDefSet A) hA).mem_toFinset.mpr hp
  have hds : actualValuePatterns (enlargeDefSet D) ⊆ (s : Set _) :=
    (actualValuePatterns_mono (enlargeDefSet D) (enlargeDefSet A) hd).trans hs
  have hes : actualValuePatterns (enlargeDefSet E) ⊆ (s : Set _) :=
    (actualValuePatterns_mono (enlargeDefSet E) (enlargeDefSet A)
      (by change E.carrier ⊆ A.carrier; rw [he]; exact Set.sdiff_subset)).trans hs
  rw [realForwardRESValue_eq_sum A hA s hs, realForwardRESValue_eq_sum D hD s hds,
    realForwardRESValue_eq_sum E hE s hes, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => realValuePatternClass_scissor A D E hd he p)

theorem realForwardRESValue_empty {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (he : A.carrier = ∅) : realForwardRESValue A hA = 0 := by
  rw [realForwardRESValue_eq_sum A hA ∅ (by
    rintro p ⟨u, _⟩
    have hu : u.val ∈ A.carrier := u.property
    rw [he] at hu
    exact hu.elim)]
  exact Finset.sum_empty

theorem framedRealObject_class_finite_partition {n : ℕ} {I : Type} [Fintype I] (q : Fin n → ℚ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (D : I → DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hd : Pairwise (fun i j => Disjoint (D i).carrier (D j).carrier))
    (hc : ∀ r, r ∈ A.carrier ↔ ∃ i, r ∈ (D i).carrier) :
    DihedralConstructible.cls (framedRealObject q A) =
      ∑ i, DihedralConstructible.cls (framedRealObject q (D i)) := by
  apply DihedralConstructible.finite_partition_class q
    (rationalFramedSet q (enlargeDefSet A))
    (framedRealObject q A).rot.definable (framedRealObject q A).rot.invariant
    (framedRealObject q A).real
    (fun i => rationalFramedSet q (enlargeDefSet (D i)))
    (fun i => (framedRealObject q (D i)).rot.definable)
    (fun i => (framedRealObject q (D i)).rot.invariant)
    (fun i => (framedRealObject q (D i)).real)
  · intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (hd hij) hi hj)
  · exact fun x => hc (rationalFrame q x)

/-! #### Real-ground bijection slices and invariance under definable bijections -/

def realRVMapSlice {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : Map A B) (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    DefSet (rawRVSpace (M := Carrier) n) realCarrierNames where
  carrier := (realPatternPiece A p).carrier ∩
    {r | ∃ u : A, u.val = r ∧ (f u).val ∈ (realPatternPiece B q).carrier}
  definable := Space.Definable.inter _ (realPatternPiece A p).definable
    (f.definable_preimage (realPatternPiece B q).definable)

theorem enlargeDefSet_realRVMapSlice {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : Map A B) (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    enlargeDefSet (realRVMapSlice f p q) = rvMapSlice (enlargeMap f) p q :=
  RealFrames.defSet_ext rfl

theorem realRVMapSlice_subset {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : Map A B) (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    (realRVMapSlice f p q).carrier ⊆ A.carrier :=
  rvMapSlice_subset (enlargeMap f) p q

def realRVSliceMap {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : Map A B) (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    Map (realRVMapSlice f p q) B :=
  f.restrict (realRVMapSlice_subset f p q)

def realRVSliceImage {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : Map A B) (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    DefSet (rawRVSpace (M := Carrier) m) realCarrierNames :=
  (realRVSliceMap f p q).image

theorem enlargeDefSet_realRVSliceImage {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : Map A B) (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    enlargeDefSet (realRVSliceImage f p q) = rvSliceImage (enlargeMap f) p q :=
  RealFrames.defSet_ext rfl

def realRVSliceBijection {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : DefinableBijection A B) (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    DefinableBijection (realRVMapSlice f.map p q) (realRVSliceImage f.map p q) where
  map := (realRVSliceMap f.map p q).toImage
  bijective := by
    constructor
    · intro x y he
      have hv : f.map ⟨x.val, realRVMapSlice_subset f.map p q x.property⟩ =
          f.map ⟨y.val, realRVMapSlice_subset f.map p q y.property⟩ :=
        Subtype.ext (congrArg (fun z : realRVSliceImage f.map p q => z.val) he)
      exact Subtype.ext (congrArg (fun z : A => z.val) (f.bijective.injective hv))
    · rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩

theorem realValuePatternClass_slice_sum {n m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (f : Map A B) (p : Fin n → WithTop ℚ)
    (s : Finset (Fin m → WithTop ℚ))
    (hs : actualValuePatterns (enlargeDefSet B) ⊆ (s : Set _)) :
    realValuePatternClass A p = ∑ q ∈ s,
      DihedralConstructible.cls (framedRealObject (valuePatternWeights p) (realRVMapSlice f p q)) := by
  obtain ⟨hd, hc⟩ := rvMapSlice_partition (enlargeMap f) p s hs
  have he := framedRealObject_class_finite_partition (valuePatternWeights p)
    (realPatternPiece A p) (fun q : s => realRVMapSlice f p q.val) hd hc
  exact he.trans (Finset.sum_coe_sort s (fun q =>
    DihedralConstructible.cls (framedRealObject (valuePatternWeights p) (realRVMapSlice f p q))))

theorem realValuePatternClass_image_sum {n m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (f : DefinableBijection A B) (q : Fin m → WithTop ℚ)
    (s : Finset (Fin n → WithTop ℚ))
    (hs : actualValuePatterns (enlargeDefSet A) ⊆ (s : Set _)) :
    realValuePatternClass B q = ∑ p ∈ s,
      DihedralConstructible.cls (framedRealObject (valuePatternWeights q) (realRVSliceImage f.map p q)) := by
  obtain ⟨hd, hc⟩ := rvSliceImage_partition (enlargeBijection f) q s hs
  have he := framedRealObject_class_finite_partition (valuePatternWeights q)
    (realPatternPiece B q) (fun p : s => realRVSliceImage f.map p.val q) hd hc
  exact he.trans (Finset.sum_coe_sort s (fun p =>
    DihedralConstructible.cls (framedRealObject (valuePatternWeights q) (realRVSliceImage f.map p q))))

theorem realForwardRESValue_bijection {n m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite)
    (f : DefinableBijection A B) :
    realForwardRESValue A hA = realForwardRESValue B hB := by
  let s := (actualValuePatterns_finite (enlargeDefSet A) hA).toFinset
  let t := (actualValuePatterns_finite (enlargeDefSet B) hB).toFinset
  have hs : actualValuePatterns (enlargeDefSet A) ⊆ (s : Set _) :=
    fun _ hp => (actualValuePatterns_finite (enlargeDefSet A) hA).mem_toFinset.mpr hp
  have ht : actualValuePatterns (enlargeDefSet B) ⊆ (t : Set _) :=
    fun _ hp => (actualValuePatterns_finite (enlargeDefSet B) hB).mem_toFinset.mpr hp
  calc
    realForwardRESValue A hA = ∑ p ∈ s, realValuePatternClass A p :=
      realForwardRESValue_eq_sum A hA s hs
    _ = ∑ p ∈ s, ∑ q ∈ t, DihedralConstructible.cls
          (framedRealObject (valuePatternWeights p) (realRVMapSlice f.map p q)) :=
        Finset.sum_congr rfl (fun p _ => realValuePatternClass_slice_sum A B f.map p t ht)
    _ = ∑ p ∈ s, ∑ q ∈ t, DihedralConstructible.cls
          (framedRealObject (valuePatternWeights q) (realRVSliceImage f.map p q)) := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        exact DihedralConstructible.cls_iso
          (rationalFramedRealIso _ _ _ _
            (rvMapSlice_support (enlargeMap f.map) p q)
            (rvSliceImage_support (enlargeMap f.map) p q)
            (realRVSliceBijection f p q))
    _ = ∑ q ∈ t, ∑ p ∈ s, DihedralConstructible.cls
          (framedRealObject (valuePatternWeights q) (realRVSliceImage f.map p q)) :=
        Finset.sum_comm
    _ = ∑ q ∈ t, realValuePatternClass B q :=
        Finset.sum_congr rfl (fun q _ => (realValuePatternClass_image_sum A B f q s hs).symm)
    _ = realForwardRESValue B hB := (realForwardRESValue_eq_sum B hB t ht).symm

/-! #### Products -/

theorem enlargeDefSet_resSetProduct {n m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite) :
    enlargeDefSet (resSetProduct canonicalInterpret_isCanonical A B hA hB) =
      resSetProduct canonicalInterpret_isCanonical (enlargeDefSet A) (enlargeDefSet B) hA hB := by
  apply RealFrames.defSet_ext
  ext z
  change z ∈ (resSetProduct canonicalInterpret_isCanonical A B hA hB).carrier ↔
    z ∈ (resSetProduct canonicalInterpret_isCanonical (enlargeDefSet A) (enlargeDefSet B) hA hB).carrier
  rw [resSetProduct_mem, resSetProduct_mem]
  rfl

theorem realValuePatternObject_product {n m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite)
    (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    realValuePatternObject (resSetProduct canonicalInterpret_isCanonical A B hA hB) (Fin.append p q) =
      DihedralConstructible.product (realValuePatternObject A p) (realValuePatternObject B q) := by
  apply dihedralObject_ext
  change framedObject (valuePatternWeights (Fin.append p q))
      (enlargeDefSet (realPatternPiece (resSetProduct canonicalInterpret_isCanonical A B hA hB)
        (Fin.append p q))) =
    DiagonalConstructible.product
      (framedObject (valuePatternWeights p) (enlargeDefSet (realPatternPiece A p)))
      (framedObject (valuePatternWeights q) (enlargeDefSet (realPatternPiece B q)))
  rw [enlargeDefSet_realPatternPiece, enlargeDefSet_resSetProduct,
    enlargeDefSet_realPatternPiece, enlargeDefSet_realPatternPiece]
  exact valuePatternObject_product (enlargeDefSet A) (enlargeDefSet B) hA hB p q

theorem realForwardRESValue_product {n m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite) :
    realForwardRESValue (resSetProduct canonicalInterpret_isCanonical A B hA hB)
      (originalDomain_finite_values _ _) =
      realForwardRESValue A hA * realForwardRESValue B hB := by
  let P := resSetProduct canonicalInterpret_isCanonical A B hA hB
  let s := (actualValuePatterns_finite (enlargeDefSet A) hA).toFinset
  let t := (actualValuePatterns_finite (enlargeDefSet B) hB).toFinset
  let append : ((Fin n → WithTop ℚ) × (Fin m → WithTop ℚ)) → (Fin (n + m) → WithTop ℚ) :=
    fun pq => Fin.append pq.1 pq.2
  have hs : actualValuePatterns (enlargeDefSet P) ⊆ (↑((s ×ˢ t).image append) : Set _) := by
    rintro p ⟨u, rfl⟩
    have hu := (resSetProduct_mem canonicalInterpret_isCanonical A B hA hB u.val).mp u.property
    let a : enlargeDefSet A := ⟨fun i => u.val (Fin.castAdd m i), hu.1⟩
    let b : enlargeDefSet B := ⟨fun i => u.val (Fin.natAdd n i), hu.2⟩
    refine Finset.mem_image.mpr ⟨(valuePattern a.val, valuePattern b.val),
      Finset.mem_product.mpr ⟨(actualValuePatterns_finite (enlargeDefSet A) hA).mem_toFinset.mpr ⟨a, rfl⟩,
        (actualValuePatterns_finite (enlargeDefSet B) hB).mem_toFinset.mpr ⟨b, rfl⟩⟩, ?_⟩
    exact ((valuePattern_eq_append_iff u.val _ _).mpr ⟨rfl, rfl⟩).symm
  have hi : Function.Injective append := by
    intro x y he
    apply Prod.ext
    · funext i
      simpa only [append, Fin.append_left] using congrFun he (Fin.castAdd m i)
    · funext i
      simpa only [append, Fin.append_right] using congrFun he (Fin.natAdd n i)
  rw [realForwardRESValue_eq_sum P _ _ hs, Finset.sum_image (fun _ _ _ _ he => hi he),
    Finset.sum_product]
  change (∑ p ∈ s, ∑ q ∈ t, realValuePatternClass P (Fin.append p q)) = _
  have hpq (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
      realValuePatternClass P (Fin.append p q) =
        realValuePatternClass A p * realValuePatternClass B q := by
    change DihedralConstructible.cls (realValuePatternObject P (Fin.append p q)) = _
    rw [realValuePatternObject_product, DihedralConstructible.cls_product]
    rfl
  simp_rw [hpq]
  exact (Finset.sum_mul_sum s t (realValuePatternClass A) (realValuePatternClass B)).symm

/-! #### Native positive additive map, ring completion, and descent through `degreeIdeal` -/

def realNativeForwardValue {k : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k) :
    DihedralConstructible.Raw :=
  realForwardRESValue (originalDomain canonicalInterpret_isCanonical U)
    (originalDomain_finite_values canonicalInterpret_isCanonical U)

theorem realNativeForwardValue_bijection {k l : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k)
    (V : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround l)
    (f : GammaGroundBijection U.obj.domain V.obj.domain) :
    realNativeForwardValue U = realNativeForwardValue V :=
  realForwardRESValue_bijection _ _ _ _ (EmptyGammaGround.bijectionToReal canonicalInterpret_isCanonical f)

theorem realNativeForwardValue_empty (k : ℕ) :
    realNativeForwardValue (GammaGroundRESObject.empty canonicalInterpret_isCanonical realOriginalGround k) = 0 :=
  realForwardRESValue_empty _ _ rfl

theorem realNativeForwardValue_cut {k : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k)
    (X : GammaGroundDefSet canonicalInterpret_isCanonical realOriginalGround (rawRVSpace (M := Carrier) U.obj.arity))
    (hX : X.carrier ⊆ U.obj.domain.carrier) :
    realNativeForwardValue (U.restrict X hX) +
      realNativeForwardValue (U.restrict (U.obj.domain.sdiff X) (fun _ h => h.1)) =
      realNativeForwardValue U :=
  (realForwardRESValue_scissor (originalDomain canonicalInterpret_isCanonical U)
    (originalDomain canonicalInterpret_isCanonical (U.restrict X hX))
    (originalDomain canonicalInterpret_isCanonical (U.restrict (U.obj.domain.sdiff X) (fun _ h => h.1)))
    _ _ _ hX rfl).symm

theorem realNativeForwardValue_scissor {k : ℕ}
    (A B D E : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k)
    (h : gammaGroundRVScissor A.obj B.obj D.obj E.obj) :
    realNativeForwardValue A + realNativeForwardValue B =
      realNativeForwardValue D + realNativeForwardValue E := by
  obtain ⟨W, X, hX, hA, hB, hD, hE⟩ := h
  subst W
  have ha : A = D.restrict X hX := by apply ObjectProperty.FullSubcategory.ext; exact hA
  have hb : B = D.restrict (D.obj.domain.sdiff X) (fun _ h => h.1) := by
    apply ObjectProperty.FullSubcategory.ext
    exact hB
  have he : E = GammaGroundRESObject.empty canonicalInterpret_isCanonical realOriginalGround k := by
    apply ObjectProperty.FullSubcategory.ext
    exact hE
  rw [ha, hb, he, realNativeForwardValue_empty, add_zero]
  exact realNativeForwardValue_cut D X hX

def realNativeForwardComponent (k : ℕ) :
    GammaGroundRESKPlus canonicalInterpret_isCanonical realOriginalGround k →+ DihedralConstructible.Raw :=
  PositiveAdditiveGrothendieck.lift (gammaGroundRESPresentation canonicalInterpret_isCanonical realOriginalGround k) {
    toFun := realNativeForwardValue
    iso := fun h => by obtain ⟨e⟩ := h; exact realNativeForwardValue_bijection _ _ e.hom.hom
    empty := realNativeForwardValue_empty k
    scissor := fun h => realNativeForwardValue_scissor _ _ _ _ h }

theorem realNativeForwardComponent_class {k : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k) :
    realNativeForwardComponent k (gammaGroundRESClass U) = realNativeForwardValue U :=
  PositiveAdditiveGrothendieck.lift_of _ _ U

def realNativeForwardPositive :
    GammaGroundRESDirectSum canonicalInterpret_isCanonical realOriginalGround →+ DihedralConstructible.Raw :=
  DirectSum.toAddMonoid (fun k => realNativeForwardComponent k)

theorem realNativeForwardPositive_class {k : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k) :
    realNativeForwardPositive (gammaGroundRESDirectSumClass U) = realNativeForwardValue U := by
  rw [gammaGroundRESDirectSumClass, realNativeForwardPositive, DirectSum.toAddMonoid_of,
    realNativeForwardComponent_class]

theorem realNativeForwardValue_unit :
    realNativeForwardValue (GammaGroundRESObject.unit canonicalInterpret_isCanonical realOriginalGround) = 1 := by
  let A : DefSet (rawRVSpace (M := Carrier) 0) realCarrierNames := DefSet.univ _ _
  let U := GammaGroundRESObject.unit canonicalInterpret_isCanonical realOriginalGround
  have hs : actualValuePatterns (enlargeDefSet A) ⊆ (↑({Fin.elim0} : Finset (Fin 0 → WithTop ℚ)) : Set _) := by
    rintro p ⟨u, rfl⟩
    exact Finset.mem_singleton.mpr (funext (fun i => Fin.elim0 i))
  have he : realValuePatternObject A Fin.elim0 = DihedralConstructible.unit := by
    apply dihedralObject_ext
    have hw : valuePatternWeights (Fin.elim0 : Fin 0 → WithTop ℚ) = Fin.elim0 :=
      funext (fun i => Fin.elim0 i)
    have hd : rationalFramedSet (valuePatternWeights (Fin.elim0 : Fin 0 → WithTop ℚ))
        (enlargeDefSet (realPatternPiece A Fin.elim0)) = Set.univ := by
      ext x
      constructor
      · intro _; exact Set.mem_univ _
      · intro _
        exact (realPatternPiece_mem_iff A Fin.elim0 _).mpr ⟨Set.mem_univ _, funext (fun i => Fin.elim0 i)⟩
    change DiagonalConstructible.Object.mk 0 _ _ _ _ = DiagonalConstructible.Object.mk 0 _ _ _ _
    congr 1
  have hv := realForwardRESValue_eq_sum A (originalDomain_finite_values canonicalInterpret_isCanonical U)
    {Fin.elim0} hs
  change realForwardRESValue A _ = 1
  rw [hv, Finset.sum_singleton]
  change DihedralConstructible.cls (realValuePatternObject A Fin.elim0) = 1
  rw [he, DihedralConstructible.cls_unit]

theorem realNativeForwardValue_product {k l : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k)
    (V : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround l) :
    realNativeForwardValue (U.product V) = realNativeForwardValue U * realNativeForwardValue V := by
  let A := originalDomain canonicalInterpret_isCanonical U
  let B := originalDomain canonicalInterpret_isCanonical V
  have he : (originalDomain canonicalInterpret_isCanonical (U.product V)).carrier =
      (resSetProduct canonicalInterpret_isCanonical A B (originalDomain_finite_values _ U)
        (originalDomain_finite_values _ V)).carrier := rfl
  exact (realForwardRESValue_congr _ _ _ _ he).trans (realForwardRESValue_product A B _ _)

theorem realNativeForwardPositive_one : realNativeForwardPositive 1 = 1 := by
  change realNativeForwardPositive (gammaGroundRESDirectSumClass
    (GammaGroundRESObject.unit canonicalInterpret_isCanonical realOriginalGround)) = 1
  rw [realNativeForwardPositive_class, realNativeForwardValue_unit]

theorem realNativeForwardPositive_mul
    (a b : GammaGroundRESDirectSum canonicalInterpret_isCanonical realOriginalGround) :
    realNativeForwardPositive (a * b) = realNativeForwardPositive a * realNativeForwardPositive b := by
  induction a using DirectSum.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | of k a =>
    obtain ⟨U, rfl⟩ := gammaGroundRESClass_surjective a
    induction b using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | of l b =>
      obtain ⟨V, rfl⟩ := gammaGroundRESClass_surjective b
      change realNativeForwardPositive (gammaGroundRESDirectSumClass U * gammaGroundRESDirectSumClass V) =
        realNativeForwardPositive (gammaGroundRESDirectSumClass U) *
          realNativeForwardPositive (gammaGroundRESDirectSumClass V)
      rw [← gammaGroundRESDirectSumClass_product, realNativeForwardPositive_class,
        realNativeForwardPositive_class, realNativeForwardPositive_class,
        realNativeForwardValue_product]
    | add b c hb hc => simp only [mul_add, map_add, hb, hc]
  | add a c ha hc => simp only [add_mul, map_add, ha, hc]

def realNativeForwardPositiveRing :
    GammaGroundRESDirectSum canonicalInterpret_isCanonical realOriginalGround →+* DihedralConstructible.Raw where
  __ := realNativeForwardPositive
  map_one' := realNativeForwardPositive_one
  map_mul' := realNativeForwardPositive_mul

def realNativeForwardOrdinary :
    Section3RESClassCuts.OrdinaryRing canonicalInterpret_isCanonical realOriginalGround →+*
      DihedralConstructible.Raw :=
  Algebra.GrothendieckAddGroup.liftRingHom realNativeForwardPositiveRing

theorem realNativeForwardOrdinary_class {k : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k) :
    realNativeForwardOrdinary (Section3RESClassCuts.ordinaryClass U) = realNativeForwardValue U := by
  rw [realNativeForwardOrdinary, Section3RESClassCuts.ordinaryClass,
    Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
  exact realNativeForwardPositive_class U

def realChartToDihedral :
    RESOrdinaryRing.Ring realOriginalGround →+* DihedralConstructible.Raw :=
  realNativeForwardOrdinary.comp
    (Section3RESRingEquivalences.ordinary canonicalInterpret_isCanonical realOriginalGround).toRingHom

theorem realChartToDihedral_objectClass {k : ℕ}
    (a : RVMeasuredCharts.RESChart realOriginalGround k) :
    realChartToDihedral (RESOrdinaryRing.objectClass a) =
      realNativeForwardValue (Section3RVChartBridge.nativeRES canonicalInterpret_isCanonical a) := by
  change realNativeForwardOrdinary
    (Section3RESRingEquivalences.ordinary canonicalInterpret_isCanonical realOriginalGround
      (RESOrdinaryRing.objectClass a)) = _
  rw [Section3RESRingEquivalences.ordinary_class, realNativeForwardOrdinary_class]

def realChartUnderlyingBijection {k l : ℕ}
    (a : RVMeasuredCharts.RESChart realOriginalGround k)
    (b : RVMeasuredCharts.RESChart realOriginalGround l)
    (f : RVUnderlyingIsomorphisms.Iso a.toChart b.toChart) :
    GammaGroundBijection
      (Section3RVChartBridge.nativeRES canonicalInterpret_isCanonical a).obj.domain
      (Section3RVChartBridge.nativeRES canonicalInterpret_isCanonical b).obj.domain :=
  Section3RVCodeBridge.bijectionOfRaw a.domain b.domain a.domain_definable b.domain_definable
    f.extension f.extension_graph f.extension_bijOn

theorem realChartToDihedral_degreeIdeal :
    RESDimensionFreeRing.degreeIdeal realOriginalGround ≤ RingHom.ker realChartToDihedral := by
  apply Ideal.span_le.mpr
  rintro x ⟨k, l, a, b, f, rfl⟩
  change realChartToDihedral (RESOrdinaryRing.objectClass a - RESOrdinaryRing.objectClass b) = 0
  rw [map_sub, realChartToDihedral_objectClass, realChartToDihedral_objectClass, sub_eq_zero]
  exact realNativeForwardValue_bijection _ _ (realChartUnderlyingBijection a b f)

theorem realForwardRESValue_of_support {n : ℕ} (q : Fin n → ℚ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hS : RationalFrameSupport q (enlargeDefSet A)) :
    realForwardRESValue A hA = DihedralConstructible.cls (framedRealObject q A) := by
  let s := (actualValuePatterns_finite (enlargeDefSet A) hA).toFinset
  have hs : actualValuePatterns (enlargeDefSet A) ⊆ (s : Set _) :=
    fun _ hp => (actualValuePatterns_finite (enlargeDefSet A) hA).mem_toFinset.mpr hp
  obtain ⟨hd, hc⟩ := canonical_pattern_partition (enlargeDefSet A) s hs
  have hp := framedRealObject_class_finite_partition q A (fun p : s => realPatternPiece A p.val) hd hc
  have hsum := hp.trans (Finset.sum_coe_sort s (fun p =>
    DihedralConstructible.cls (framedRealObject q (realPatternPiece A p))))
  rw [realForwardRESValue_eq_sum A hA s hs]
  apply Eq.trans _ hsum.symm
  apply Finset.sum_congr rfl
  intro p _
  exact (DihedralConstructible.cls_iso (rationalFramedRealIso q (valuePatternWeights p)
    (realPatternPiece A p) (realPatternPiece A p) (fun r hr => hS r hr.1)
    (realPatternPiece_rationalSupport A p) (DefinableBijection.id _))).symm

end RawRealRESComparison

/-- The forward framing ring homomorphism `RealRawRES →+* DihedralConstructible.Raw`, descending
through `RESDimensionFreeRing.degreeIdeal`.

Formalizes the constructible-level framing step in the construction of `Θ` at the start of
Section 3.3 of *Motivic integration and Milnor fiber*.

Differences from the paper wording:
* The domain is `RealRawRES = RESDimensionFreeRing.Ring realOriginalGround`, the concrete raw
  (degree-free) RES ring over `ℝ((t))` on `PuiseuxOriginal.Carrier`, *before* imposing the
  value-line fibre relation `[q^♯] = [G_m]` of `!K RES`.
* The target is `DihedralConstructible.Raw` (Grothendieck ring of dihedral constructible subsets
  of `ℂ^n` with rational weights `q_j = a_j / N`), *before* passing to varieties
  `K^{♭, δ̂} Var_ℝ → K^{δ̂} Var_ℝ` and quotienting by the linear-action ideal (3.2).
* General finite-value `RV`-sets are framed by summing over their finite partition into intrinsic
  `WithTop ℚ`-value patterns, agreeing with `framedRealObject q A` on sets supported in
  `∏_j L_{q_j}` (`frameHom_of_support`). -/
def frameHom : RealRawRES →+* DihedralConstructible.Raw :=
  Ideal.Quotient.lift (RESDimensionFreeRing.degreeIdeal realOriginalGround)
    RawRealRESComparison.realChartToDihedral
    (fun _ hx => RawRealRESComparison.realChartToDihedral_degreeIdeal hx)

theorem frameHom_objectClass {k : ℕ}
    (a : RVMeasuredCharts.RESChart realOriginalGround k) :
    frameHom (RESDimensionFreeRing.objectClass a) =
      RawRealRESComparison.realNativeForwardValue
        (Section3RVChartBridge.nativeRES canonicalInterpret_isCanonical a) :=
  RawRealRESComparison.realChartToDihedral_objectClass a

theorem frameHom_nativeClass {k : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k) :
    frameHom (nativeUngradedClass canonicalInterpret_isCanonical U) =
      RawRealRESComparison.realNativeForwardValue U := by
  rw [nativeUngradedClass, frameHom_objectClass]
  exact RawRealRESComparison.realNativeForwardValue_bijection _ _
    (Section3RVRoundtripBridge.native_chart U.obj)

theorem frameHom_resSetClass {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite) :
    frameHom (resSetClass canonicalInterpret_isCanonical A hA) =
      RawRealRESComparison.realForwardRESValue A hA :=
  frameHom_nativeClass (nativeRESObjectOfSet canonicalInterpret_isCanonical A hA)

/-- For any `ℝ((t))`-definable `RV`-set `A` supported on the rational value-line product
`∏_j L_{q_j}`, `frameHom ([A]) = [framedRealObject q A]` in `DihedralConstructible.Raw`. -/
theorem frameHom_of_support {n : ℕ} (q : Fin n → ℚ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hS : RationalFrameSupport q (enlargeDefSet A)) :
    frameHom (resSetClass canonicalInterpret_isCanonical A hA) =
      DihedralConstructible.cls (framedRealObject q A) :=
  (frameHom_resSetClass A hA).trans (RawRealRESComparison.realForwardRESValue_of_support q A hA hS)

/-! ### Part 2: Independence of level `N` and of the choice of real root `±t^{1/N}` -/

/-- Enlarging the common denominator `N` to a multiple `M` (replacing `a_j` by `b_j` with
`a_j / N = b_j / M`) gives the exact same dihedral constructible object.

Formalizes the independence of the level noted at the start of Section 3.3 of *Motivic integration
and Milnor fiber*. Because `framedRealObject`
is indexed directly by the rational weight tuple `q : Fin n → ℚ` (`q i = (a i : ℚ) / N`), any two
presentations `(N, a)` and `(M, b)` of the same rational weights yield literally identical dihedral
constructible objects (and hence identical classes in `DihedralConstructible.Raw`). -/
theorem framedRealObject_change_level {n : ℕ} (N M : ℕ+)
    (a b : Fin n → ℤ) (hab : ∀ i, (a i : ℚ) / (N : ℕ) = (b i : ℚ) / (M : ℕ))
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    framedRealObject (fun i => (a i : ℚ) / (N : ℕ)) A =
      framedRealObject (fun i => (b i : ℚ) / (M : ℕ)) A := by
  have hq : (fun i => (a i : ℚ) / (N : ℕ)) = (fun i => (b i : ℚ) / (M : ℕ)) := funext hab
  rw [hq]

namespace RawRealRESComparison

/-- Sign-flip coordinate change `x_j ↦ (-1)^{a_j} x_j` on `ℂ^n`, corresponding to replacing the
positive real root `t^{1/N}` by `-t^{1/N}` when `N` is even. -/
def signFlipTuple {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ((-1 : ℂ) ^ (a i)) * x i

theorem signFlipTuple_involutive {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℂ) :
    signFlipTuple a (signFlipTuple a x) = x := by
  funext i
  simp only [signFlipTuple, ← mul_assoc, ← mul_zpow]
  norm_num

theorem signFlipTuple_rationalAction {n : ℕ} (q : Fin n → ℚ) (a : Fin n → ℤ)
    (η : CompatibleRoots ℂ) (x : Fin n → ℂ) :
    signFlipTuple a (rationalAction q η x) = rationalAction q η (signFlipTuple a x) := by
  funext i
  simp only [signFlipTuple, rationalAction]
  ring

theorem signFlipTuple_tupleConj {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℂ) :
    signFlipTuple a (tupleConj x) = tupleConj (signFlipTuple a x) := by
  funext i
  simp only [signFlipTuple, tupleConj, complexTupleConj, map_mul, map_zpow₀, map_neg, map_one]

theorem signFlipTuple_definable_preimage {n : ℕ} (a : Fin n → ℤ)
    {D : Set (Fin n → ℂ)} (hD : (Set.univ : Set ℂ).Definable Language.ring D) :
    (Set.univ : Set ℂ).Definable Language.ring {x | signFlipTuple a x ∈ D} := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hD
  let termCoord (i : Fin n) : Language.ring.Term (↥(Set.univ : Set ℂ) ⊕ Fin n) :=
    if Even (a i) then Term.var (Sum.inr i)
    else Term.func FirstOrder.ringFunc.neg ![Term.var (Sum.inr i)]
  have hreal (x : Fin n → ℂ) (i : Fin n) :
      (termCoord i).realize (Sum.elim Subtype.val x) = signFlipTuple a x i := by
    dsimp only [termCoord, signFlipTuple]
    split_ifs with hev
    · rw [hev.neg_one_zpow, one_mul]; rfl
    · rw [(Int.not_even_iff_odd.mp hev).neg_one_zpow, neg_one_mul]
      change Structure.funMap (L := Language.ring) FirstOrder.ringFunc.neg
        (fun k => (![Term.var (Sum.inr i)] k).realize (Sum.elim Subtype.val x)) = _
      rw [FirstOrder.Ring.CompatibleRing.funMap_neg]
      rfl
  let substFn : ↥(Set.univ : Set ℂ) ⊕ Fin n → Language.ring.Term (↥(Set.univ : Set ℂ) ⊕ Fin n) :=
    Sum.elim (fun c => Term.var (Sum.inl c)) termCoord
  let ψ : Language.ring.Formula (↥(Set.univ : Set ℂ) ⊕ Fin n) := BoundedFormula.subst φ substFn
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨ψ, ?_⟩
  ext x
  rw [Set.mem_ofPred_eq, hφ]
  change φ.Realize (Sum.elim Subtype.val (signFlipTuple a x)) ↔
    ψ.Realize (Sum.elim Subtype.val x)
  dsimp only [ψ]
  simp only [Formula.Realize, BoundedFormula.realize_subst]
  have hcomp : (fun s => (substFn s).realize (Sum.elim Subtype.val x)) =
      Sum.elim Subtype.val (signFlipTuple a x) := by
    funext s
    cases s with
    | inl c => rfl
    | inr i => exact hreal x i
  rw [hcomp]

theorem definable_coord_signFlip_eq {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    (Set.univ : Set ℂ).Definable Language.ring
      {z : Fin (n + n) → ℂ | z (Fin.natAdd n i) = ((-1 : ℂ) ^ (a i)) * z (Fin.castAdd n i)} := by
  by_cases hev : Even (a i)
  · have h1 : ((-1 : ℂ) ^ (a i)) = 1 := hev.neg_one_zpow
    simp only [h1, one_mul]
    exact Theta.DihedralConstructible.definable_coord_eq (Fin.natAdd n i) (Fin.castAdd n i)
  · have h1 : ((-1 : ℂ) ^ (a i)) = -1 := (Int.not_even_iff_odd.mp hev).neg_one_zpow
    simp only [h1, neg_one_mul]
    let t : Language.ring.Term (Fin (n + n)) :=
      Term.func FirstOrder.ringFunc.add
        ![Term.var (Fin.natAdd n i), Term.var (Fin.castAdd n i)]
    have hreal (z : Fin (n + n) → ℂ) : t.realize z = z (Fin.natAdd n i) + z (Fin.castAdd n i) := by
      change Structure.funMap (L := Language.ring) FirstOrder.ringFunc.add
        (fun k => (![Term.var (Fin.natAdd n i), Term.var (Fin.castAdd n i)] k).realize z) = _
      rw [FirstOrder.Ring.CompatibleRing.funMap_add]
      rfl
    have hfun : (Set.univ : Set ℂ).DefinableFun Language.ring
        (fun z : Fin (n + n) → ℂ => z (Fin.natAdd n i) + z (Fin.castAdd n i)) := by
      have ht := Set.DefinableFun.of_empty (A := (Set.univ : Set ℂ)) t.definableFun_realize
      convert ht using 1
      funext z
      exact (hreal z).symm
    have h0 := hfun.ofPred_eq_const (Set.mem_univ (0 : ℂ))
    convert h0 using 1
    ext z
    simp [eq_neg_iff_add_eq_zero]

end RawRealRESComparison

/-- The dihedral constructible object obtained by framing `A` using the negative real root
`-t^{1/N}` (for `N` even), which changes the `j`-th coordinate by the sign `(-1)^{a_j}`. -/
def negRootFramedRealObject {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    DihedralConstructible.Object :=
  let q : Fin n → ℚ := fun i => (a i : ℚ) / (N : ℕ)
  DihedralConstructible.ofSet q
    {y : Fin n → ℂ | RawRealRESComparison.signFlipTuple a y ∈ rationalFramedSet q (enlargeDefSet A)}
    (RawRealRESComparison.signFlipTuple_definable_preimage a (framedRealObject q A).rot.definable)
    (fun η y => by
      change RawRealRESComparison.signFlipTuple a (rationalAction q η y) ∈
          rationalFramedSet q (enlargeDefSet A) ↔
        RawRealRESComparison.signFlipTuple a y ∈ rationalFramedSet q (enlargeDefSet A)
      rw [RawRealRESComparison.signFlipTuple_rationalAction]
      exact (framedRealObject q A).rot.invariant η _)
    (fun y => by
      change RawRealRESComparison.signFlipTuple a (tupleConj y) ∈
          rationalFramedSet q (enlargeDefSet A) ↔
        RawRealRESComparison.signFlipTuple a y ∈ rationalFramedSet q (enlargeDefSet A)
      rw [RawRealRESComparison.signFlipTuple_tupleConj]
      exact (framedRealObject q A).real _)

/-- The sign-flip map `x_j ↦ (-1)^{a_j} x_j` induces a `DihedralConstructible.Iso` between the
positive-root frame and the negative-root frame (§3.3 of the paper). -/
def signFlipDihedralIso {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    DihedralConstructible.Iso
      (framedRealObject (fun i => (a i : ℚ) / (N : ℕ)) A)
      (negRootFramedRealObject N a A) := by
  let q : Fin n → ℚ := fun i => (a i : ℚ) / (N : ℕ)
  let D : Set (Fin n → ℂ) := rationalFramedSet q (enlargeDefSet A)
  let X := framedRealObject q A
  let Y := negRootFramedRealObject N a A
  let e : X.rot.domain ≃ Y.rot.domain :=
    { toFun := fun x => ⟨RawRealRESComparison.signFlipTuple a x.val, by
        change RawRealRESComparison.signFlipTuple a (RawRealRESComparison.signFlipTuple a x.val) ∈ D
        rw [RawRealRESComparison.signFlipTuple_involutive]
        exact x.property⟩
      invFun := fun y => ⟨RawRealRESComparison.signFlipTuple a y.val, y.property⟩
      left_inv := fun x => Subtype.ext (RawRealRESComparison.signFlipTuple_involutive a x.val)
      right_inv := fun y => Subtype.ext (RawRealRESComparison.signFlipTuple_involutive a y.val) }
  have hGraph : framedEquivGraph X.rot.domain Y.rot.domain e =
      {z : Fin (n + n) → ℂ | (fun i => z (Fin.castAdd n i)) ∈ D} ∩
        ⋂ i : Fin n, {z : Fin (n + n) → ℂ |
          z (Fin.natAdd n i) = ((-1 : ℂ) ^ (a i)) * z (Fin.castAdd n i)} := by
    ext z
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨?_, Set.mem_iInter.mpr fun i => ?_⟩
      · change (fun i => z (Fin.castAdd n i)) ∈ D
        have hx' : (fun i => z (Fin.castAdd n i)) = x.val := hx
        rw [hx']
        exact x.property
      · change z (Fin.natAdd n i) = ((-1 : ℂ) ^ (a i)) * z (Fin.castAdd n i)
        have h1 : z (Fin.natAdd n i) = ((-1 : ℂ) ^ (a i)) * x.val i := congrFun hy i
        have h2 : z (Fin.castAdd n i) = x.val i := congrFun hx i
        rw [h1, h2]
    · rintro ⟨hx, heq⟩
      refine ⟨⟨fun i => z (Fin.castAdd n i), hx⟩, rfl, ?_⟩
      funext i
      exact Set.mem_iInter.mp heq i
  refine DihedralConstructible.Iso.ofComm
    { equiv := e
      graph_definable := by
        rw [hGraph]
        exact (X.rot.definable.preimage_comp (Fin.castAdd n)).inter
          (Set.definable_iInter_of_finite (RawRealRESComparison.definable_coord_signFlip_eq a))
      graph_invariant := fun η z => by
        let z' : Fin (n + n) → ℂ := z
        change rationalAction (Fin.append q q) η z' ∈ framedEquivGraph X.rot.domain Y.rot.domain e ↔
          z' ∈ framedEquivGraph X.rot.domain Y.rot.domain e
        rw [hGraph]
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        have hcast : (fun i => rationalAction (Fin.append q q) η z' (Fin.castAdd n i)) =
            rationalAction q η (fun i => z' (Fin.castAdd n i)) := by
          funext i; simp [rationalAction, Fin.append_left]
        have hinv : rationalAction q η (fun i => z' (Fin.castAdd n i)) ∈ D ↔
            (fun i => z' (Fin.castAdd n i)) ∈ D :=
          X.rot.invariant η (fun i => z' (Fin.castAdd n i))
        rw [hcast, hinv]
        refine and_congr Iff.rfl (forall_congr' fun i => ?_)
        simp only [rationalAction, Fin.append_left, Fin.append_right]
        rw [mul_left_comm]
        exact mul_right_inj' (Units.ne_zero _) }
    (fun x => by
      change RawRealRESComparison.signFlipTuple a (tupleConj x.val) =
        tupleConj (RawRealRESComparison.signFlipTuple a x.val)
      exact RawRealRESComparison.signFlipTuple_tupleConj a x.val)

/-- Choosing the other real root `-t^{1/N}` (for `N` even) yields the exact same class in
`DihedralConstructible.Raw`.

Formalizes the independence of the chosen real root noted at the start of Section 3.3 of
*Motivic integration and Milnor fiber*.

Differences from the paper wording: the sign-flip isomorphism `signFlipDihedralIso` holds for
every `N : ℕ+` (not only even `N`, though `-t^{1/N} ∈ puR` is an `N`-th root of `t` specifically
when `N` is even), and `negRootFramedRealObject` models the coordinate change `y_j ↦ (-1)^{a_j} y_j`
directly on `rationalFramedSet (a_j / N) A` (which is the effect of replacing `r = rv(t^{1/N})` by
`rv(-t^{1/N}) = rv(-1) · r`). -/
theorem cls_negRootFramedRealObject {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    DihedralConstructible.cls (negRootFramedRealObject N a A) =
      DihedralConstructible.cls (framedRealObject (fun i => (a i : ℚ) / (N : ℕ)) A) :=
  (DihedralConstructible.cls_iso (signFlipDihedralIso N a A)).symm

/-! ### Part 3: Inverse unframing map `unframeHom : DihedralConstructible.Raw →+* RealRawRES` -/

namespace RawRealRESComparison

/-- Raw real RES class of a dihedral constructible object via real-ground Kummer descent. -/
def dihedralRESClass (X : DihedralConstructible.Object) : RealRawRES :=
  resSetClass canonicalInterpret_isCanonical
    (realRationalDescendedSet X.rot.weights X.rot.domain X.rot.definable X.real)
    (realRationalDescendedSet_finite_values X.rot.weights X.rot.domain X.rot.definable X.real)

theorem dihedralRESClass_iso {X Y : DihedralConstructible.Object}
    (f : DihedralConstructible.Iso X Y) :
    dihedralRESClass X = dihedralRESClass Y :=
  resSetClass_bijection canonicalInterpret_isCanonical _ _ _ _ (realRationalObjectBijection f)

theorem dihedralRESClass_product (X Y : DihedralConstructible.Object) :
    dihedralRESClass (DihedralConstructible.product X Y) =
      dihedralRESClass X * dihedralRESClass Y := by
  have heq : (realRationalDescendedSet (DihedralConstructible.product X Y).rot.weights
        (DihedralConstructible.product X Y).rot.domain
        (DihedralConstructible.product X Y).rot.definable
        (DihedralConstructible.product X Y).real).carrier =
      (resSetProduct canonicalInterpret_isCanonical
        (realRationalDescendedSet X.rot.weights X.rot.domain X.rot.definable X.real)
        (realRationalDescendedSet Y.rot.weights Y.rot.domain Y.rot.definable Y.real)
        (realRationalDescendedSet_finite_values _ _ _ _)
        (realRationalDescendedSet_finite_values _ _ _ _)).carrier := by
    have hprod := rationalDescent_product X.rot Y.rot
    exact hprod.trans (by ext z; rw [resSetProduct_mem, resSetProduct_mem]; rfl)
  exact (resSetClass_congr canonicalInterpret_isCanonical _ _ _ _ heq).trans
    (resSetClass_product canonicalInterpret_isCanonical _ _ _ _)

theorem dihedralRESClass_empty (X : DihedralConstructible.Object) (he : X.rot.domain = ∅) :
    dihedralRESClass X = 0 := by
  apply resSetClass_empty
  change (rationalDescendedSet X.rot.weights X.rot.domain X.rot.definable).carrier = ∅
  rw [rationalDescent_carrier_image _ _ _ X.rot.invariant, he, Set.image_empty]

theorem dihedralRESClass_unit : dihedralRESClass DihedralConstructible.unit = 1 := by
  let U := GammaGroundRESObject.unit canonicalInterpret_isCanonical realOriginalGround
  have he : (realRationalDescendedSet DihedralConstructible.unit.rot.weights
        DihedralConstructible.unit.rot.domain
        DihedralConstructible.unit.rot.definable
        DihedralConstructible.unit.real).carrier =
      (originalDomain canonicalInterpret_isCanonical U).carrier := by
    ext r
    rw [realRationalDescent_mem_image _ _ _ DihedralConstructible.unit.rot.invariant
      DihedralConstructible.unit.real]
    constructor
    · intro _; exact Set.mem_univ _
    · intro _; exact ⟨Fin.elim0, Set.mem_univ _, funext (fun i => Fin.elim0 i)⟩
  exact (resSetClass_congr canonicalInterpret_isCanonical _ _ _ _ he).trans
    ((resSetClass_originalDomain _ U).trans (nativeUngradedClass_unit _ _))

theorem dihedralRESClass_scissor (X : DihedralConstructible.Object)
    (D : Set (Fin X.rot.arity → ℂ))
    (hD : (Set.univ : Set ℂ).Definable Language.ring D)
    (hiD : RationalInvariant X.rot.weights D) (hcD : ConjInvariant D) :
    dihedralRESClass X =
      dihedralRESClass (DihedralConstructible.cut X D hD hiD hcD) +
        dihedralRESClass (DihedralConstructible.outside X D hD hiD hcD) := by
  apply resSetClass_scissor
  · change (rationalDescendedSet (DiagonalConstructible.cut X.rot D hD hiD).weights
        (DiagonalConstructible.cut X.rot D hD hiD).domain
        (DiagonalConstructible.cut X.rot D hD hiD).definable).carrier ⊆
      (rationalDescendedSet X.rot.weights X.rot.domain X.rot.definable).carrier
    rw [rationalDescent_carrier_image _ _ _ (DiagonalConstructible.cut X.rot D hD hiD).invariant,
      rationalDescent_carrier_image _ _ _ X.rot.invariant]
    exact Set.image_mono Set.inter_subset_left
  · exact rationalDescent_scissor X.rot D hD hiD

/-- Scissor-multiplicative invariant lifting `dihedralRESClass` to a ring homomorphism. -/
def dihedralRESInvariant : DihedralConstructible.Invariant RealRawRES where
  toFun := dihedralRESClass
  iso f := dihedralRESClass_iso f
  empty := dihedralRESClass_empty DihedralConstructible.emptyObject rfl
  unit := dihedralRESClass_unit
  product := dihedralRESClass_product
  scissor := dihedralRESClass_scissor

end RawRealRESComparison

/-- The unframing ring homomorphism `DihedralConstructible.Raw →+* RealRawRES`, inverse to
`frameHom`. -/
def unframeHom : DihedralConstructible.Raw →+* RealRawRES :=
  DihedralConstructible.lift RawRealRESComparison.dihedralRESInvariant

@[simp]
theorem unframeHom_cls (X : DihedralConstructible.Object) :
    unframeHom (DihedralConstructible.cls X) = RawRealRESComparison.dihedralRESClass X :=
  DihedralConstructible.lift_cls RawRealRESComparison.dihedralRESInvariant X

/-! ### Part 4: Both inverse identities and the raw real RES equivalence -/

namespace RawRealRESComparison

theorem realPatternPiece_finite_values {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) (p : Fin n → WithTop ℚ) :
    (Set.range (fun u : realPatternPiece A p => fun i => Values.vrv (u.val i))).Finite :=
  patternPiece_finite_values (enlargeDefSet A) p

theorem unframeHom_framedRealObject {n : ℕ} (q : Fin n → ℚ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hs : RationalFrameSupport q (enlargeDefSet A)) :
    unframeHom (DihedralConstructible.cls (framedRealObject q A)) =
      resSetClass canonicalInterpret_isCanonical A hA := by
  rw [unframeHom_cls]
  exact resSetClass_congr canonicalInterpret_isCanonical _ A _ hA
    (rational_descent_framed q (enlargeDefSet A) hs)

theorem unframeHom_realForwardRESValue {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite) :
    unframeHom (realForwardRESValue A hA) = resSetClass canonicalInterpret_isCanonical A hA := by
  let s := (actualValuePatterns_finite (enlargeDefSet A) hA).toFinset
  have hs : actualValuePatterns (enlargeDefSet A) ⊆ (s : Set _) :=
    fun _ hp => (actualValuePatterns_finite (enlargeDefSet A) hA).mem_toFinset.mpr hp
  obtain ⟨hd, hc⟩ := canonical_pattern_partition (enlargeDefSet A) s hs
  have hp := resSetClass_finite_partition canonicalInterpret_isCanonical A hA
    (fun p : s => realPatternPiece A p.val) (fun p => realPatternPiece_finite_values A p.val) hd hc
  have hsum := hp.trans (Finset.sum_coe_sort s (fun p =>
    resSetClass canonicalInterpret_isCanonical (realPatternPiece A p)
      (realPatternPiece_finite_values A p)))
  rw [realForwardRESValue_eq_sum A hA s hs, map_sum]
  exact (Finset.sum_congr rfl (fun p _ =>
    unframeHom_framedRealObject (valuePatternWeights p) (realPatternPiece A p)
      (realPatternPiece_finite_values A p) (realPatternPiece_rationalSupport A p))).trans hsum.symm

theorem frameHom_dihedralRESClass (X : DihedralConstructible.Object) :
    frameHom (dihedralRESClass X) = DihedralConstructible.cls X := by
  change frameHom (resSetClass canonicalInterpret_isCanonical
    (realRationalDescendedSet X.rot.weights X.rot.domain X.rot.definable X.real) _) = _
  rw [frameHom_resSetClass,
    realForwardRESValue_of_support _ _ _ (rationalDescendedSet_support X.rot)]
  exact DihedralConstructible.setClass_congr X.rot.weights _ X.rot.domain _ _ _
    X.rot.definable X.rot.invariant X.real (rational_framed_descent X.rot)

theorem unframeHom_realNativeForwardValue {k : ℕ}
    (U : GammaGroundRESObject canonicalInterpret_isCanonical realOriginalGround k) :
    unframeHom (realNativeForwardValue U) = nativeUngradedClass canonicalInterpret_isCanonical U :=
  (unframeHom_realForwardRESValue _ _).trans (resSetClass_originalDomain _ U)

end RawRealRESComparison

/-- `frameHom ∘ unframeHom = id`. -/
theorem frame_unframe : frameHom.comp unframeHom = RingHom.id _ := by
  apply DihedralConstructible.hom_ext
  intro X
  change frameHom (unframeHom (DihedralConstructible.cls X)) = DihedralConstructible.cls X
  rw [unframeHom_cls, RawRealRESComparison.frameHom_dihedralRESClass]

/-- `unframeHom ∘ frameHom = id`. -/
theorem unframe_frame : unframeHom.comp frameHom = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply RESOrdinaryRing.hom_ext realOriginalGround
  intro k a
  change unframeHom (frameHom (RESDimensionFreeRing.objectClass a)) =
    RESDimensionFreeRing.objectClass a
  rw [frameHom_objectClass, RawRealRESComparison.unframeHom_realNativeForwardValue]
  exact RESDimensionFreeRing.objectClass_iso _ _
    (RVUnderlyingIsomorphisms.ofFixed (Section3RVRoundtripBridge.chart_native a.toChart))

/-- **Raw real RES comparison**:
the concrete raw degree-free RES ring over `ℝ((t))` is canonically isomorphic to the raw
Grothendieck ring of dihedral constructible sets.

Formalizes the first equivalence in the realization chain for the homomorphism `Θ` (3.6) at the
start of Section 3.3 of *Motivic integration and Milnor fiber*.

Differences from the paper wording: this is the raw constructible-level ring equivalence
`RealRawRES ≃+* DihedralConstructible.Raw` over the concrete real Laurent ground
`realOriginalGround` on `PuiseuxOriginal.Carrier`, before imposing the value-line fibre relations
`[q^♯] = [G_m]` of `!K RES` and before passing to dihedral varieties
`K^{♭, δ̂} Var_ℝ → K^{δ̂} Var_ℝ` modulo the linear-action ideal (3.2). -/
def rawRealRESComparison : RealRawRES ≃+* DihedralConstructible.Raw :=
  RingEquiv.ofRingHom frameHom unframeHom frame_unframe unframe_frame

theorem rawRealRESComparison_resSetClass {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite) :
    rawRealRESComparison (resSetClass canonicalInterpret_isCanonical A hA) =
      RawRealRESComparison.realForwardRESValue A hA :=
  frameHom_resSetClass A hA

theorem rawRealRESComparison_of_support {n : ℕ} (q : Fin n → ℚ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hS : RationalFrameSupport q (enlargeDefSet A)) :
    rawRealRESComparison (resSetClass canonicalInterpret_isCanonical A hA) =
      DihedralConstructible.cls (framedRealObject q A) :=
  frameHom_of_support q A hA hS

@[simp]
theorem rawRealRESComparison_symm_cls (X : DihedralConstructible.Object) :
    rawRealRESComparison.symm (DihedralConstructible.cls X) =
      RawRealRESComparison.dihedralRESClass X :=
  unframeHom_cls X

/-! ### Part 5: Compatibility with the complex comparison `PuiseuxOriginal.rawRESComparison` -/

namespace RawRealRESComparison

theorem realOriginalGround_definable_to_complex {n : ℕ} (sn : Fin n → SortTag)
    (A : Set (Fin n → Carrier))
    (h : DefinableOverBase realOriginalGround sn A) :
    DefinableOverBase originalPuiseuxGround sn A := by
  obtain ⟨k, γ, hγ, R, rfl⟩ := h
  have hdef := R.definable
  refine ⟨k, γ, hγ, ⟨R.carrier, ?_, R.proper, R.invariant⟩, rfl⟩
  let _ : LRV.Structure Carrier := CanonicalStructure.normalize (M := Carrier)
  exact Set.Definable.mono hdef realCarrierNames_subset_baseCarrier

def enlargeOrdinaryToRaw :
    RESOrdinaryRing.Ring realOriginalGround →+* RESDimensionFreeRing.Ring originalPuiseuxGround :=
  (RESDimensionFreeRing.quotient originalPuiseuxGround).comp
    (resGroundTransferOrdinary realOriginalGround_definable_to_complex)

theorem enlargeOrdinaryToRaw_degreeIdeal :
    RESDimensionFreeRing.degreeIdeal realOriginalGround ≤ RingHom.ker enlargeOrdinaryToRaw := by
  apply Ideal.span_le.mpr
  rintro x ⟨k, l, a, b, f, rfl⟩
  change enlargeOrdinaryToRaw (RESOrdinaryRing.objectClass a - RESOrdinaryRing.objectClass b) = 0
  rw [map_sub, enlargeOrdinaryToRaw, RingHom.comp_apply, RingHom.comp_apply,
    resGroundTransferOrdinary_class, resGroundTransferOrdinary_class, sub_eq_zero]
  exact RESDimensionFreeRing.objectClass_iso _ _
    (resGroundTransferIso realOriginalGround_definable_to_complex f)

theorem forgetReal_realForwardRESValue {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite) :
    DihedralConstructible.forgetReal (realForwardRESValue A hA) =
      forwardRESValue (enlargeDefSet A) hA := by
  rw [realForwardRESValue, map_sum, forwardRESValue]
  apply Finset.sum_congr rfl
  intro p _
  change DihedralConstructible.forgetReal (DihedralConstructible.cls (realValuePatternObject A p)) = _
  rw [DihedralConstructible.forgetReal_cls]
  change DiagonalConstructible.objectClass
    (framedObject (valuePatternWeights p) (enlargeDefSet (realPatternPiece A p))) = _
  rw [enlargeDefSet_realPatternPiece]
  rfl

end RawRealRESComparison

/-- Parameter enlargement ring homomorphism from the real raw RES ring (`ℝ((t))`) to the complex
raw RES ring (`ℂ((t))`) on `PuiseuxOriginal.Carrier`. -/
def enlargeRawRES :
    RealRawRES →+* RESDimensionFreeRing.Ring originalPuiseuxGround :=
  Ideal.Quotient.lift (RESDimensionFreeRing.degreeIdeal realOriginalGround)
    RawRealRESComparison.enlargeOrdinaryToRaw
    (fun _ hx => RawRealRESComparison.enlargeOrdinaryToRaw_degreeIdeal hx)

theorem enlargeRawRES_objectClass {k : ℕ}
    (a : RVMeasuredCharts.RESChart realOriginalGround k) :
    enlargeRawRES (RESDimensionFreeRing.objectClass a) =
      RESDimensionFreeRing.objectClass
        (resGroundTransferObject RawRealRESComparison.realOriginalGround_definable_to_complex a) :=
  congrArg (RESDimensionFreeRing.quotient originalPuiseuxGround)
    (resGroundTransferOrdinary_class RawRealRESComparison.realOriginalGround_definable_to_complex a)

/-- **Compatibility with the complex raw RES comparison**:
forgetting the real structure on `DihedralConstructible.Raw` after framing agrees with enlarging
parameters from `ℝ((t))` to `ℂ((t))` and applying `PuiseuxOriginal.rawRESComparison`. -/
theorem frame_forgetReal :
    DihedralConstructible.forgetReal.comp frameHom =
      PuiseuxOriginal.rawRESComparison.toRingHom.comp enlargeRawRES := by
  apply Ideal.Quotient.ringHom_ext
  apply RESOrdinaryRing.hom_ext realOriginalGround
  intro k a
  change DihedralConstructible.forgetReal (frameHom (RESDimensionFreeRing.objectClass a)) =
    PuiseuxOriginal.resToDiagonal (enlargeRawRES (RESDimensionFreeRing.objectClass a))
  rw [frameHom_objectClass, enlargeRawRES_objectClass, PuiseuxOriginal.resToDiagonal_objectClass]
  change DihedralConstructible.forgetReal
    (RawRealRESComparison.realForwardRESValue
      (originalDomain canonicalInterpret_isCanonical
        (Section3RVChartBridge.nativeRES canonicalInterpret_isCanonical a)) _) =
    forwardRESValue
      (originalDomain canonicalInterpret_isCanonical
        (Section3RVChartBridge.nativeRES canonicalInterpret_isCanonical
          (resGroundTransferObject RawRealRESComparison.realOriginalGround_definable_to_complex a))) _
  rw [RawRealRESComparison.forgetReal_realForwardRESValue]
  exact forwardRESValue_congr _ _ _ _ rfl

/-- Compatibility of the inverse unframing map with `PuiseuxOriginal.rawRESComparison.symm`:
enlarging parameters after unframing agrees with forgetting the real structure and applying the
complex unframing isomorphism. -/
theorem unframe_forgetReal :
    enlargeRawRES.comp unframeHom =
      PuiseuxOriginal.rawRESComparison.symm.toRingHom.comp DihedralConstructible.forgetReal := by
  apply DihedralConstructible.hom_ext
  intro X
  have h := congrArg (fun f : RealRawRES →+* DiagonalConstructible.Ring =>
    f (unframeHom (DihedralConstructible.cls X))) frame_forgetReal
  simp only [RingHom.comp_apply] at h
  have hfu : frameHom (unframeHom (DihedralConstructible.cls X)) = DihedralConstructible.cls X :=
    RingHom.congr_fun frame_unframe (DihedralConstructible.cls X)
  rw [hfu] at h
  have h2 := congrArg PuiseuxOriginal.rawRESComparison.symm h
  change PuiseuxOriginal.rawRESComparison.symm
      (DihedralConstructible.forgetReal (DihedralConstructible.cls X)) =
    PuiseuxOriginal.rawRESComparison.symm
      (PuiseuxOriginal.rawRESComparison (enlargeRawRES (unframeHom (DihedralConstructible.cls X)))) at h2
  rw [RingEquiv.symm_apply_apply] at h2
  exact h2.symm

end MotivicMilnor.Section3
