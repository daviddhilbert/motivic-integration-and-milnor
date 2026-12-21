import MilnorSection3.Zeta.RealLattice
import MilnorSection2.DiamondEuler
import «section 8».RESPieces
import FubiniTheorems.Comparison.RESFinitePartitions
import FubiniTheorems.Comparison.RESSetOperations

/-!
# Section 3 · Reduced classes of real-definable RES sets

This module relates literal finite-value RV sets to the reduced ring used by the
real counting homomorphism. Coordinate projections, products, and partitions can
be used before passing to this ring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open RVMeasuredCharts Section3RVCodeBridge
open DiamondIntegral.Section8.RESPieces
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealRESClasses

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable (P : PaperGround M)

local notation "RVSet" n => DefSet (rawRVSpace (M := M) n) (P.S : Set M)

/-- Finiteness of the tuple of RV values of a literal RV set. -/
def FiniteValues {n : ℕ} (A : RVSet n) : Prop :=
  (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite

/-- Change from the dimension-free chart presentation over the empty value base to reduced RES. -/
def reduce : RESDimensionFreeRing.Ring P.BT →+* ReducedRESRing P :=
  Ideal.Quotient.lift (RESDimensionFreeRing.degreeIdeal P.BT)
    ((RESDimensionFreeReduction.fromOrdinary P.B_Γ).comp
      (DiamondEuler.resOrdinaryRingTransfer (DiamondEuler.transferBTToBGamma P))) (by
    intro x hx
    apply RingHom.mem_ker.mp
    refine Ideal.span_le.mpr ?_ hx
    rintro _ ⟨k, l, a, b, f, rfl⟩
    change _ - _ ∈ RingHom.ker _
    rw [RingHom.mem_ker, map_sub]
    apply sub_eq_zero.mpr
    change RESDimensionFreeReduction.fromOrdinary P.B_Γ
        (DiamondEuler.resOrdinaryRingTransfer (DiamondEuler.transferBTToBGamma P)
          (RESOrdinaryRing.objectClass a)) =
      RESDimensionFreeReduction.fromOrdinary P.B_Γ
        (DiamondEuler.resOrdinaryRingTransfer (DiamondEuler.transferBTToBGamma P)
          (RESOrdinaryRing.objectClass b))
    rw [DiamondEuler.resOrdinaryRingTransfer_class, DiamondEuler.resOrdinaryRingTransfer_class]
    exact nativeRESChartClass_iso _ _ (RVUnderlyingIsomorphisms.ofMap _ _ f.extension
      (DiamondEuler.transferBTToBGamma P f.extension_graph) f.extension_bijOn))

/-- The class of a literal finite-value RV set in `!K RES`. -/
def reducedClass {n : ℕ} (A : RVSet n) (hA : FiniteValues P A) : ReducedRESRing P :=
  reduce P (resSetClass P.hc A hA)

/-- A chart representing the same literal set computes its reduced class. -/
theorem reducedClass_chart {n : ℕ} (A : RVSet n) (hA : FiniteValues P A) :
    reducedClass P A hA = nativeRESChartClass
      (DiamondEuler.resChartExt (DiamondEuler.transferBTToBGamma P)
        (Section3RVChartBridge.chartRES (nativeRESObjectOfSet P.hc A hA))) := by
  unfold reducedClass resSetClass nativeUngradedClass RESDimensionFreeRing.objectClass
  change RESDimensionFreeReduction.fromOrdinary P.B_Γ
    (DiamondEuler.resOrdinaryRingTransfer (DiamondEuler.transferBTToBGamma P)
      (RESOrdinaryRing.objectClass _)) = _
  rw [DiamondEuler.resOrdinaryRingTransfer_class]
  rfl

theorem chart_domain {n : ℕ} (A : RVSet n) (hA : FiniteValues P A) :
    (DiamondEuler.resChartExt (DiamondEuler.transferBTToBGamma P)
        (Section3RVChartBridge.chartRES (nativeRESObjectOfSet P.hc A hA))).domain =
      rvValues '' A.carrier := rfl

theorem reducedClass_congr {n : ℕ} (A B : RVSet n) (hA : FiniteValues P A)
    (hB : FiniteValues P B) (h : A.carrier = B.carrier) :
    reducedClass P A hA = reducedClass P B hB :=
  congrArg (reduce P) (resSetClass_congr P.hc A B hA hB h)

theorem reducedClass_empty {n : ℕ} (A : RVSet n) (hA : FiniteValues P A)
    (h : A.carrier = ∅) : reducedClass P A hA = 0 := by
  rw [reducedClass, resSetClass_empty P.hc A hA h, map_zero]

theorem reducedClass_bijection {n k : ℕ} (A : RVSet n) (B : RVSet k)
    (hA : FiniteValues P A) (hB : FiniteValues P B) (f : DefinableBijection A B) :
    reducedClass P A hA = reducedClass P B hB :=
  congrArg (reduce P) (resSetClass_bijection P.hc A B hA hB f)

theorem reducedClass_product {n k : ℕ} (A : RVSet n) (B : RVSet k)
    (hA : FiniteValues P A) (hB : FiniteValues P B) :
    reducedClass P (resSetProduct P.hc A B hA hB) (originalDomain_finite_values P.hc _) =
      reducedClass P A hA * reducedClass P B hB := by
  simp only [reducedClass, resSetClass_product, map_mul]

theorem reducedClass_partition {n : ℕ} {ι : Type} [Fintype ι] (A : RVSet n)
    (hA : FiniteValues P A) (D : ι → RVSet n) (hD : ∀ i, FiniteValues P (D i))
    (hdisj : Pairwise (fun i j => Disjoint (D i).carrier (D j).carrier))
    (hcover : ∀ r, r ∈ A.carrier ↔ ∃ i, r ∈ (D i).carrier) :
    reducedClass P A hA = ∑ i, reducedClass P (D i) (hD i) := by
  rw [reducedClass, resSetClass_finite_partition P.hc A hA D hD hdisj hcover, map_sum]
  rfl

/-- Coordinate selection preserves the reduced class when it gives a bijection. -/
theorem reducedClass_reindex {n k : ℕ} (A : RVSet n) (B : RVSet k)
    (hA : FiniteValues P A) (hB : FiniteValues P B) (p : Fin k → Fin n)
    (h : Set.BijOn (fun (x : Fin n → CanonicalRV.RVSort M) => x ∘ p) A.carrier B.carrier) :
    reducedClass P A hA = reducedClass P B hB := by
  let X := DiamondEuler.resChartExt (DiamondEuler.transferBTToBGamma P)
    (Section3RVChartBridge.chartRES (nativeRESObjectOfSet P.hc A hA))
  let Y := DiamondEuler.resChartExt (DiamondEuler.transferBTToBGamma P)
    (Section3RVChartBridge.chartRES (nativeRESObjectOfSet P.hc B hB))
  rw [reducedClass_chart, reducedClass_chart]
  apply nativeRESChartClass_iso X Y
  refine RVUnderlyingIsomorphisms.ofMap _ _ (fun u => u ∘ p)
    (RVCoordinateMaps.coordinate_graph_definable _ _ X.domain_definable p) ?_
  change Set.BijOn (fun (u : Fin n → M) => u ∘ p) (rvValues '' A.carrier) (rvValues '' B.carrier)
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x ∘ p, h.mapsTo hx, rfl⟩
  · constructor
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
      have h' : x ∘ p = y ∘ p := rvValues_injective heq
      rw [h.injOn hx hy h']
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h.surjOn hy
      exact ⟨rvValues x, Set.mem_image_of_mem _ hx, rfl⟩

end MotivicMilnor.Section3.RealRESClasses
