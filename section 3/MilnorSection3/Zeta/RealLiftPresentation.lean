import MilnorSection3.Zeta.RealRESClasses
import MilnorSection3.Zeta.RealLiftCount
import MilnorSection3.Zeta.RealTruncChain
import «section 7».ChartOfMeasured

/-!
# Section 3 · Real RES pieces of a measured lift

The real bounded chart of a measured lift and its complex parameter enlargement
have identical domains, structural coordinates, and forms. The structural
lattice fibres of that chart are represented by literal real-definable RV sets.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section7.ChartOfMeasured
open DiamondIntegral.Section8 DiamondIntegral.Section8.RESPieces DiamondIntegral.Section8.PuiseuxValues
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealLiftPresentation

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "Γ" => Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N)

private abbrev ground : Set (C).N := (P).S

variable {n : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject (M := (C).N) ground n)

def complex : DiamondIntegral.Section6.MeasuredRVObject (M := (C).N) ((C).G.real : Set (C).N) n where
  object :=
    { arity := U.object.arity
      domain := U.object.domain.extend (RealTruncChain.real_subset_complex C)
      volume := U.object.volume.extend (RealTruncChain.real_subset_complex C) }
  finiteVolume := U.finiteVolume
  nonzero := U.nonzero
  form := U.form.extend (RealTruncChain.real_subset_complex C)

theorem complex_bounded (hU : U.doublyBounded) : (complex U).doublyBounded := hU

abbrev realChart (hU : U.doublyBounded) :=
  RealHm.promoteBounded C (objOf (P).hc (P).S U hU)

theorem chart_form (hU : U.doublyBounded) (hform : ∀ u, gammaMapValue U.form u = 1) :
    ∀ u ∈ (realChart U hU).toChart.domain, (realChart U hU).toChart.volume u = 1 := by
  rintro _ ⟨u, hu, rfl⟩
  exact (rawVol_of U ⟨u, hu⟩).trans (hform ⟨u, hu⟩)

theorem chart_structural_bounded (hU : U.doublyBounded) :
    ∃ β : Γ, ∀ u ∈ (realChart U hU).toChart.domain, ∀ i,
      β⁻¹ ≤ codeValue ((realChart U hU).toChart.coordinate u i) ∧
      codeValue ((realChart U hU).toChart.coordinate u i) ≤ β := by
  obtain ⟨β, hβ⟩ := hU.2
  refine ⟨β, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ i
  let t : U.object.domain := ⟨u, hu⟩
  change β⁻¹ ≤ codeValue (rawCoord U (rvValues t.val) i) ∧
    codeValue (rawCoord U (rvValues t.val) i) ≤ β
  rw [rawCoord_of]
  have hb := hβ (U.object.value t) ⟨t, rfl⟩ i
  have hv := nonzero_rv_codeValue_val (U.object.value t i)
    (fun h => U.nonzero t i (congrArg Subtype.val h))
  exact ⟨show (β⁻¹).val ≤ (codeValue ((U.object.value t i).val)).val by rw [hv]; exact hb.1,
    show (codeValue ((U.object.value t i).val)).val ≤ β.val by rw [hv]; exact hb.2⟩

/-- The literal real RES set underlying a structural lattice piece. -/
def piece (hU : U.doublyBounded) (m : ℕ+) (w : Γ) (z : Fin n → ℤ) :
    DefSet (rawRVSpace (M := (C).N) U.object.arity) ground :=
  let a := realChart U hU
  let I := RealLiftCount.structuralFibre a.toChart m w z
  let hI := RealLiftCount.structuralFibre_definable a.toChart m a.domain_bounded w z
  EmptyGammaGround.toReal (P).hc
    (Section3RVCodeBridge.ofRaw I (DiamondEuler.transferBGammaToBT P hI))

theorem mem_piece (hU : U.doublyBounded) (m : ℕ+) (w : Γ) (z : Fin n → ℤ)
    (x : Fin U.object.arity → CanonicalRV.RVSort (C).N) :
    x ∈ (piece U hU m w z).carrier ↔
      rvValues x ∈ RealLiftCount.structuralFibre (realChart U hU).toChart m w z :=
  Iff.rfl

theorem piece_finite (hU : U.doublyBounded) (m : ℕ+) (w : Γ) (z : Fin n → ℤ) :
    RealRESClasses.FiniteValues P (piece U hU m w z) := by
  let a := realChart U hU
  let F := RealLattice.fibreChart C a.toChart a.domain_bounded m w
  apply F.finite_values.subset
  rintro _ ⟨u, rfl⟩
  have hmem := (mem_piece U hU m w z u.val).mp u.property
  exact ⟨⟨rvValues u.val, hmem.1⟩, rfl⟩

theorem reduced_piece (hU : U.doublyBounded) (m : ℕ+) (w : Γ) (z : Fin n → ℤ) :
    let a := realChart U hU
    RealRESClasses.reducedClass P (piece U hU m w z) (piece_finite U hU m w z) =
      classOn (RealLattice.fibreChart C a.toChart a.domain_bounded m w)
        (RealLiftCount.structuralFibre a.toChart m w z) := by
  let a := realChart U hU
  dsimp only
  rw [RealRESClasses.reducedClass_chart]
  symm
  refine classOn_eq_of_domain _ _
    (RealLiftCount.structuralFibre_definable a.toChart m a.domain_bounded w z)
    (fun _ h => h.1) _ rfl (fun x => ?_)
  simp only [Fin.cast_refl, Function.comp_id]
  rw [RealRESClasses.chart_domain]
  constructor
  · intro hx
    let hD := a.toChart.domain_definable.proper x hx.1.1.1
    exact ⟨fun i => ⟨x i, hD i⟩, hx, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (mem_piece U hU m w z u).mp hu

end MotivicMilnor.Section3.RealLiftPresentation
