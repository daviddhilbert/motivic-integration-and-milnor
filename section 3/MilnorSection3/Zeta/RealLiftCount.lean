import MilnorSection3.Zeta.RealHmLocalized
import «section 8».LiftHm

/-!
# Section 3 · Counting the lattice pieces of a constant-form lift

For the comparison in Lemma 3.15, partition each counting fibre by the values of
the structural coordinates. All of these cuts and their reduced RES classes use
the real parameter ground.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts RVVolumeMaps
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.RESPieces DiamondIntegral.Section8.Hm DiamondIntegral.Section8.ValueMaps
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealLiftCount

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "Γ" => Values.Gamma (M := DiamondIntegral.Section8.Closed.ambient.N)
local notation "π" => uniformizerValue C

open RealLattice

variable {R : Type*} [CommRing R] (θ : ReducedRESRing P →+* R)

/-- Evaluate the lattice-fibre formula on a chart in the natural subring. -/
theorem etaHm_chart {n : ℕ} (m : ℕ+) (L : Rˣ) (a : RVBoundedCharts.BoundedChart (P).BT n)
    (ha : RVBoundedRing.objectClass a ∈ naturalRing θ m) :
    let b := RealHm.promoteBounded C a
    etaHm θ m L ⟨RVBoundedRing.objectClass a, ha⟩ =
      ∑ w ∈ weights C b.toChart b.domain_bounded m,
        etaTerm L (-(m : ℚ) * ratValue π w)
          (θ (nativeRESChartClass (fibreChart C b.toChart b.domain_bounded m w))) := by
  dsimp only
  rw [etaHm, PuiseuxPolynomial.etaNatural_apply]
  change PuiseuxPolynomial.eta L (PuiseuxPolynomial.integerPart R
    (hm θ m (RVBoundedRing.objectClass a))) = _
  rw [hm_lattice_fibre_formula, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => eta_integerPart_single L _ _

variable {n : ℕ} (a : Chart (B C) n) (m : ℕ+)

/-- A lattice weight fibre cut by the values of its structural coordinates. -/
def structuralFibre (w : Γ) (z : Fin n → ℤ) : Set (Fin a.arity → (C).N) :=
  {u | u ∈ latticeFibre C a m w ∧ ∀ i,
    codeValue (a.coordinate u i) = qpow π ((z i : ℚ) / (m : ℕ))}

theorem structuralFibre_definable (ha : RVMeasuredBounds.DomainBounded a) (w : Γ) (z : Fin n → ℤ) :
    DefinableOverBase (B C) (fun _ : Fin a.arity => .rv) (structuralFibre a m w z) := by
  let F := latticeFibre C a m w
  have hF : DefinableOverBase (B C) (fun _ : Fin a.arity => .rv) F :=
    latticeFibre_definable' C a ha m w
  have hs : F ⊆ a.domain := fun _ h => h.1.1
  have aux (s : Finset (Fin n)) : DefinableOverBase (B C) (fun _ : Fin a.arity => .rv)
      {u | u ∈ F ∧ ∀ i ∈ s, codeValue (a.coordinate u i) = qpow π ((z i : ℚ) / (m : ℕ))} := by
    induction s using Finset.induction_on with
    | empty => simpa using hF
    | insert j s hj ih =>
      have hv : VolumeDefinable (B C) F (fun u => codeValue (a.coordinate u j)) :=
        volume_restrict (B C) (chart_coordinate_volume (B C) a j) hF hs
      have hp := preimage_definable (B C) hF hv (qpow_definable C ((z j : ℚ) / (m : ℕ)))
      convert ih.inter hp using 1
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.forall_mem_insert]
      tauto
  simpa only [structuralFibre, Finset.mem_univ, true_implies] using aux Finset.univ

/-- Each lattice weight fibre is the disjoint union of its structural-value pieces. -/
theorem fibreClass_sum (ha : RVMeasuredBounds.DomainBounded a) (w : Γ)
    (Z : Finset (Fin n → ℤ))
    (hZ : ∀ u ∈ latticeFibre C a m w, ∃ z ∈ Z, u ∈ structuralFibre a m w z) :
    nativeRESChartClass (fibreChart C a ha m w) =
      ∑ z ∈ Z, classOn (fibreChart C a ha m w) (structuralFibre a m w z) := by
  let F := fibreChart C a ha m w
  have hsub (z : Fin n → ℤ) : structuralFibre a m w z ⊆ F.domain := fun _ h => h.1
  have hcov : F.domain = ⋃ z ∈ Z, structuralFibre a m w z := by
    ext u
    constructor
    · intro hu
      obtain ⟨z, hz, hmem⟩ := hZ u hu
      exact Set.mem_biUnion hz hmem
    · intro hu
      obtain ⟨z, _, hmem⟩ := Set.mem_iUnion₂.mp hu
      exact hsub z hmem
  rw [← classOn_domain F]
  conv_lhs => rw [hcov]
  apply classOn_biUnion F Z _ (fun z _ => structuralFibre_definable a m ha w z)
    (fun z _ => hsub z)
  intro z _ z' _ hne
  refine Set.disjoint_left.mpr fun u hu hu' => hne (funext fun i => ?_)
  have h := Truncation.qpow_injective C ((hu.2 i).symm.trans (hu'.2 i))
  have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
  field_simp at h
  exact_mod_cast h

private theorem exponent_of_structuralFibre {w : Γ} {z : Fin n → ℤ} {u : Fin a.arity → (C).N}
    (hu : u ∈ structuralFibre a m w z) (hform : a.volume u = 1) :
    -(m : ℚ) * ratValue π w = ((-(∑ i, z i) : ℤ) : ℚ) := by
  have hw : w = qpow π (((∑ i, z i : ℤ) : ℚ) / (m : ℕ)) := by
    rw [← hu.1.2, Chart.correctedWeight, hform, one_mul, Int.cast_sum, Finset.sum_div, Truncation.qpow_sum]
    exact Finset.prod_congr rfl fun i _ => hu.2 i
  rw [hw, Truncation.ratValue_qpow]
  have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
  push_cast
  field_simp

/-- On a constant-zero chart the exponent of a structural piece is the negative sum of its
integer value coordinates. This is the counting side of the lift comparison in Lemma 3.15. -/
theorem etaHm_structuralFibre_sum {n : ℕ} (m : ℕ+) (L : Rˣ)
    (a : RVBoundedCharts.BoundedChart (P).BT n)
    (hform : ∀ u ∈ a.toChart.domain, a.toChart.volume u = 1)
    (Z : Finset (Fin n → ℤ))
    (hZ : let b := RealHm.promoteBounded C a
      ∀ w u, u ∈ latticeFibre C b.toChart m w → ∃ z ∈ Z, u ∈ structuralFibre b.toChart m w z)
    (ha : RVBoundedRing.objectClass a ∈ naturalRing θ m) :
    let b := RealHm.promoteBounded C a
    etaHm θ m L ⟨RVBoundedRing.objectClass a, ha⟩ =
      ∑ w ∈ weights C b.toChart b.domain_bounded m, ∑ z ∈ Z,
        θ (classOn (fibreChart C b.toChart b.domain_bounded m w) (structuralFibre b.toChart m w z)) *
          ((L ^ (-(∑ i, z i)) : Rˣ) : R) := by
  let b := RealHm.promoteBounded C a
  rw [etaHm_chart]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [fibreClass_sum _ _ _ _ Z (hZ w), map_sum, Truncation.etaTerm_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hn : (structuralFibre b.toChart m w z).Nonempty
  · obtain ⟨u, hu⟩ := hn
    rw [exponent_of_structuralFibre _ _ hu (hform u hu.1.1.1), Truncation.etaTerm_int]
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, classOn_empty, map_zero, zero_mul, Truncation.etaTerm_zero']

/-- A common two-sided bound on the structural values gives a finite box of their lattice
patterns, even when the ambient value group is non-Archimedean. -/
theorem structural_patterns (a : Chart (B C) n) (m : ℕ+)
    (hbounded : ∃ β : Γ, ∀ u ∈ a.domain, ∀ i,
      β⁻¹ ≤ codeValue (a.coordinate u i) ∧ codeValue (a.coordinate u i) ≤ β) :
    ∃ N : ℕ, ∀ w u, u ∈ latticeFibre C a m w →
      ∃ z ∈ (Truncation.patternBox (-((m : ℕ) : ℤ) * N) (((m : ℕ) : ℤ) * N) :
        Finset (Fin n → ℤ)), u ∈ structuralFibre a m w z := by
  obtain ⟨β, hβ⟩ := hbounded
  have hb (i : Fin n) : ∃ N : ℕ, ∀ u ∈ a.domain,
      π ^ (-(N : ℤ)) ≤ codeValue (a.coordinate u i) ∧ codeValue (a.coordinate u i) ≤ π ^ (N : ℤ) := by
    let a' := complexChart C a
    let Y := (fun u => codeValue (a.coordinate u i)) '' a.domain
    have hy := image_definable (base C) (chart_coordinate_volume (base C) a' i)
    have he := (GammaOrderLogic.unary_definable_iff (base C) Y).mpr hy
    obtain ⟨N, hN⟩ := PuiseuxValues.exists_pow_bound C _ he β (by
      rintro t ⟨u, hu, ht⟩ j
      rw [Subsingleton.elim j 0, ← ht]
      exact hβ u hu i)
    exact ⟨N, fun u hu => hN (fun _ => codeValue (a.coordinate u i)) ⟨u, hu, rfl⟩ 0⟩
  choose N hN using hb
  refine ⟨Finset.univ.sup N, fun w u hu => ?_⟩
  let B := Finset.univ.sup N
  have hm : (0 : ℚ) < (m : ℕ) := by exact_mod_cast m.pos
  have hex (i : Fin n) : ∃ z : ℤ, z ∈ Finset.Icc (-((m : ℕ) : ℤ) * B) (((m : ℕ) : ℤ) * B) ∧
      codeValue (a.coordinate u i) = qpow π ((z : ℚ) / (m : ℕ)) := by
    obtain ⟨z, hz⟩ := eq_qpow_of_inLattice m.ne_zero
      (map_lattice C a.domain_definable _ a.coordinate_definable m hu.1.1 hu.1.2 i)
    obtain ⟨hlo, hhi⟩ := hN i u hu.1.1
    rw [hz, ← qpow_intCast] at hlo hhi
    have hle : (N i : ℚ) ≤ B := by exact_mod_cast Finset.le_sup (Finset.mem_univ i)
    have hlo' := (le_div_iff₀ hm).mp ((Hm.qpow_le_iff C).mp hlo)
    have hhi' := (div_le_iff₀ hm).mp ((Hm.qpow_le_iff C).mp hhi)
    push_cast at hlo' hhi'
    refine ⟨z, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hz⟩
    · have hh : -(m : ℚ) * B ≤ (z : ℚ) := by nlinarith
      exact_mod_cast hh
    · have hh : (z : ℚ) ≤ (m : ℚ) * B := by nlinarith
      exact_mod_cast hh
  choose z hz using hex
  exact ⟨z, Fintype.mem_piFinset.mpr (fun i => (hz i).1), hu, fun i => (hz i).2⟩

end MotivicMilnor.Section3.RealLiftCount
