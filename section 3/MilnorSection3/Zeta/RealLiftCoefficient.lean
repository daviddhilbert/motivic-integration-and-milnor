import MilnorSection3.Zeta.RealLiftGeometry
import MilnorSection3.Zeta.RealLiftPresentation
import MilnorSection3.Zeta.RealLemma85
import MilnorSection3.Zeta.RealTruncBounds

/-!
# Section 3 · The truncation class of a real RV lift

A sufficiently deep truncation of a scaled RV lift is partitioned by the
corrected weight and the structural values of its RV labels. Each piece
projects bijectively to its label piece times one value line for each free
coefficient. This is a class identity over the real ground, before evaluation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6
open DiamondIntegral.Section8 DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.GammaCells
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealLiftCoefficient

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "Γ" => Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N)
local notation "π" => uniformizerValue C

open RealLiftPresentation RealTruncTransfer RealTruncBounds RealRESClasses

private abbrev ground : Set (C).N := (P).S
private abbrev RVSet (n : ℕ) := DefSet (rawRVSpace (M := (C).N) n) ground

variable {n : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (M := (C).N) ground n)
variable (hU : U.doublyBounded) (m : ℕ+) (L : ℕ) (b : Fin n → ℕ)

abbrev scaled := scaleDefSet C L (rvLift U.object)

theorem scaled_trace :
    mixedSet (RealTruncation.trace (scaled U L)) =
      mixedSet (strace C L (rvLift (complex U).object)) := by
  have h := scaleDefSet_trace C L (rvLift U.object)
  have he : RealTruncChain.complexSet C (rvLift U.object) = rvLift (complex U).object :=
    DefSet.eq_of_carrier_eq rfl
  exact h.trans (congrArg (fun A => mixedSet (strace C L A)) he)

include hU in
theorem scaled_rvBounded : RVSupportDoublyBounded (scaled U L).carrier := by
  apply scaleDefSet_rvBounded C L
  obtain ⟨γ, hγ⟩ := hU.1
  refine ⟨γ, ?_⟩
  intro p hp
  obtain ⟨u, hu, _⟩ := hp
  rw [← hu]
  exact hγ u.val u.property

private def unionRV {k : ℕ} {ι : Type} [Finite ι] (D : ι → RVSet k) : RVSet k :=
  ⟨⋃ i, (D i).carrier, by
    let Q := rawRVSpace (M := (C).N) k
    have h : ∀ i, ground.Definable LRV (Q.preimage (D i).carrier) := fun i => (D i).definable
    change ground.Definable LRV (Q.preimage (⋃ i, (D i).carrier))
    have he : Q.preimage (⋃ i, (D i).carrier) = ⋃ i, Q.preimage (D i).carrier := by
      refine Set.ext fun x => ?_
      rw [mem_rawRV_preimage]
      constructor
      · rintro ⟨u, hu, hx⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨i, (mem_rawRV_preimage (D i).carrier x).mpr ⟨u, hi, hx⟩⟩
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨u, hu, hx⟩ := (mem_rawRV_preimage (D i).carrier x).mp hi
        exact ⟨u, Set.mem_iUnion.mpr ⟨i, hu⟩, hx⟩
    rw [he]
    exact Set.definable_iUnion_of_finite h⟩

variable (hi : Invariant m b (mixedSet (RealTruncation.trace (scaled U L))))
variable (hform : ∀ u, gammaMapValue U.form u = 1)

private abbrev T := realTruncObject m b (scaled U L) hi (scaled_rvBounded U hU L)
private abbrev Tfin := RealLemma85.finiteValues m b (scaled U L) hi (scaled_rvBounded U hU L)
private abbrev labelIndex (j : Fin U.object.arity) : Fin (Kt b U.object.arity) :=
  εt b U.object.arity (.inr j)
private abbrev D (w : Γ) (z : Fin n → ℤ) := piece U hU m w z
private abbrev Dfin (w : Γ) (z : Fin n → ℤ) := piece_finite U hU m w z
private abbrev X (w : Γ) (z : Fin n → ℤ) := cut (T U hU m L b hi) (D U hU m w z) (labelIndex U b)
private abbrev Xfin (w : Γ) (z : Fin n → ℤ) :=
  cut_finite (T U hU m L b hi) (D U hU m w z) (labelIndex U b) (Tfin U hU m L b hi)

private theorem piece_concrete (w : Γ) (z : Fin n → ℤ) :
    IsPiece C (complex U) m w z (traceComplex (D U hU m w z)) := by
  intro x
  exact mem_piece U hU m w z (fun i => elementaryRVMap (C).e (x i))

include hform in
private theorem class_piece (w : Γ) (z : Fin n → ℤ)
    (hz0 : ∀ i, 0 ≤ z i + (m : ℕ) * L) (hzb : ∀ i, lead m L z i ≤ b i) :
    reducedClass P (X U hU m L b hi w z) (Xfin U hU m L b hi w z) =
      reducedClass P (D U hU m w z) (Dfin U hU m w z) *
        Retraction.reducedRESAffineClass P ^ nfree m L b z := by
  obtain ⟨Q, hQ⟩ := RealTruncation.exists_patterns m (scaled U L) (scaled_rvBounded U hU L)
  have hi' : Invariant m b (mixedSet (strace C L (rvLift (complex U).object))) := scaled_trace U L ▸ hi
  have hQ' : Covers m Q (mixedSet (strace C L (rvLift (complex U).object))) := scaled_trace U L ▸ hQ
  let D' := traceComplex (D U hU m w z)
  let Y := RealValueLines.lines (wtf m L b z)
  let XY := resSetProduct (P).hc (D U hU m w z) Y (Dfin U hU m w z) (RealValueLines.lines_finite _)
  have hX : Trace (X U hU m L b hi w z) =
      (Tpiece b (fullTruncDefSet m b Q (strace_definableOver C L _) hi' hQ') D').carrier := by
    refine Set.ext fun x => ?_
    rw [trace_cut]
    have hx := realTruncObject_mem_trace m b (scaled U L) hi (scaled_rvBounded U hU L) x
    have he : x ∈ Trace (T U hU m L b hi) ↔
        x ∈ fullTruncSet m b (mixedSet (strace C L (rvLift (complex U).object))) :=
      hx.trans (by rw [scaled_trace])
    exact and_congr he Iff.rfl
  have hY : Trace XY =
      (resSetProduct canonicalInterpret_isCanonical D' (Lines m L b z)
        (traceComplex_finite _ (Dfin U hU m w z)) (Lines_finite m L b z)).carrier := by
    refine Set.ext fun x => ?_
    change elementaryRVMap (C).e ∘ x ∈ XY.carrier ↔ _
    rw [resSetProduct_mem, resSetProduct_mem, mem_Lines]
    exact and_congr Iff.rfl (RealValueLines.mem_lines_trace _ _)
  have hbij := RealLiftGeometry.piece_bijOn C (complex U) m L b hform Q hi' hQ'
    (piece_concrete U hU m w z) (traceComplex_finite _ (Dfin U hU m w z)) hz0 hzb
  rw [← hX, ← hY] at hbij
  rw [reducedClass_reindex_of_trace _ XY _ (originalDomain_finite_values (P).hc _) _ hbij,
    reducedClass_product, RealValueLines.reduced_lines]

include hform in
/-- The unnormalized class of a truncated RV lift is the sum of the classes of the
structural label pieces, multiplied by the classes of their free coefficients. -/
theorem reduced_lift_class (Z : Finset (Fin n → ℤ))
    (hZ : ∀ w u, u ∈ RealLattice.latticeFibre C (realChart U hU).toChart m w →
      ∃ z ∈ Z, u ∈ RealLiftCount.structuralFibre (realChart U hU).toChart m w z)
    (hz0 : ∀ z ∈ Z, ∀ i, 0 ≤ z i + (m : ℕ) * L)
    (hzb : ∀ z ∈ Z, ∀ i, lead m L z i ≤ b i) :
    reducedClass P (T U hU m L b hi) (Tfin U hU m L b hi) =
      ∑ w ∈ RealLattice.weights C (realChart U hU).toChart (realChart U hU).domain_bounded m,
        ∑ z ∈ Z, reducedClass P (D U hU m w z) (Dfin U hU m w z) *
          Retraction.reducedRESAffineClass P ^ nfree m L b z := by
  let W := RealLattice.weights C (realChart U hU).toChart (realChart U hU).domain_bounded m
  let I := ↥(W ×ˢ Z)
  let F := fun i : I => X U hU m L b hi i.val.1 i.val.2
  have hdisj : Pairwise (fun i j => Disjoint (F i).carrier (F j).carrier) := by
    intro i j hne
    refine Set.disjoint_left.mpr fun u hu hu' => hne (Subtype.ext (Prod.ext ?_ ?_))
    · have h₁ := (mem_piece U hU m i.val.1 i.val.2 _).mp hu.2
      have h₂ := (mem_piece U hU m j.val.1 j.val.2 _).mp hu'.2
      exact h₁.1.2.symm.trans h₂.1.2
    · have h₁ := (mem_piece U hU m i.val.1 i.val.2 _).mp hu.2
      have h₂ := (mem_piece U hU m j.val.1 j.val.2 _).mp hu'.2
      funext a
      have he := Truncation.qpow_injective C ((h₁.2 a).symm.trans (h₂.2 a))
      have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
      field_simp at he
      exact_mod_cast he
  have hsub : (T U hU m L b hi).carrier ⊆ (unionRV F).carrier := by
    apply subset_of_trace_subset
    intro x hx
    change (elementaryRVMap (C).e ∘ x) ∈ (T U hU m L b hi).carrier at hx
    rw [realTruncObject_mem_trace, scaled_trace] at hx
    obtain ⟨⟨y, t⟩, hp, hRI, rfl⟩ := (mem_fullTruncSet_iff m b _ x).mp hx
    obtain ⟨ht, -⟩ := (mem_lift C (complex U) L y t).mp hp
    let u := rvValues (eRVs C t)
    have hul : u ∈ RealLattice.latticeDomain C (realChart U hU).toChart m :=
      ⟨⟨eRVs C t, ht, rfl⟩, fun i => lattice_of_label_rational C m (hRI.2 i)⟩
    let w := (realChart U hU).toChart.correctedWeight u
    have hw := (RealLattice.mem_weights C (realChart U hU).toChart (realChart U hU).domain_bounded m w).mpr
      ⟨u, hul, rfl⟩
    obtain ⟨z, hz, huz⟩ := hZ w u ⟨hul, rfl⟩
    have hpT : (elementaryRVMap (C).e ∘ truncOf m b (y, t)) ∈ (T U hU m L b hi).carrier :=
      (realTruncObject_mem_trace m b _ hi _ _).mpr (by
        rw [scaled_trace]
        exact (mem_fullTruncSet_iff m b _ _).mpr ⟨(y, t), hp, hRI, rfl⟩)
    let j : I := ⟨(w, z), Finset.mem_product.mpr ⟨hw, hz⟩⟩
    change _ ∈ ⋃ i, (F i).carrier
    refine Set.mem_iUnion.mpr ⟨j, hpT, ?_⟩
    apply (mem_piece U hU m w z _).mpr
    have he : rvValues ((elementaryRVMap (C).e ∘ truncOf m b (y, t)) ∘ labelIndex U b) = u := by
      funext i
      change (elementaryRVMap (C).e (truncOf m b (y, t) (labelIndex U b i))).val = u i
      rw [truncOf_label]
      rfl
    exact Eq.mpr (congrArg (fun v : Fin (realChart U hU).arity → (C).N =>
      v ∈ RealLiftCount.structuralFibre (realChart U hU).toChart m w z) he) huz
  have hcover (r : Fin (Kt b U.object.arity) → CanonicalRV.RVSort (C).N) :
      r ∈ (T U hU m L b hi).carrier ↔ ∃ i, r ∈ (F i).carrier :=
    ⟨fun h => Set.mem_iUnion.mp (hsub h), fun ⟨_, h⟩ => h.1⟩
  rw [reducedClass_partition P _ _ F (fun i => Xfin U hU m L b hi i.val.1 i.val.2) hdisj hcover]
  let term (p : Γ × (Fin n → ℤ)) :=
    reducedClass P (D U hU m p.1 p.2) (Dfin U hU m p.1 p.2) *
      Retraction.reducedRESAffineClass P ^ nfree m L b p.2
  calc
    _ = ∑ i : I, term i.val := Finset.sum_congr rfl fun i _ => by
      have hz := (Finset.mem_product.mp i.property).2
      exact class_piece U hU m L b hi hform i.val.1 i.val.2 (hz0 _ hz) (hzb _ hz)
    _ = ∑ p ∈ W ×ˢ Z, term p := Finset.sum_coe_sort _ _
    _ = _ := Finset.sum_product _ _ _

end MotivicMilnor.Section3.RealLiftCoefficient
