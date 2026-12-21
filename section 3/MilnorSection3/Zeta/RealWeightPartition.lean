import MilnorSection3.Zeta.RealLattice
import FubiniTheorems.Prerequisites.Grothendieck.RVGammaFormValuePartition

/-!
# Section 3 · Partition by corrected weight

Before making the monomial decomposition in (3.11), partition a measured RV domain into
definable sets on which the corrected weight is a function of the coordinate-value tuple.
The library's residue/value-group orthogonality gives a finite family of value-group functions
and partitions the domain by their equalizers with the corrected weight.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open IntegrationInACVF.Section3 IntegrationInACVF.Section3ACVF
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts RVVolumeMaps
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.ValueMaps
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace RealWeightPartition

variable (P : PuiseuxAmbient)

local notation "B" => RealLattice.B P
local notation "hc" => P.hc

/-- The part of a raw chart in the paper's nonzero RV sort. -/
def unitDomain {k : ℕ} (a : Chart B k) : GammaGroundDefSet hc B (rawRVUnitSpace a.arity) :=
  gammaGroundRVUnitSetOfBase a.domain a.domain_definable

/-- On a chart of nonzero RV tuples, every raw point is represented by a point of `unitDomain`. -/
theorem mem_domain_iff {k : ℕ} (a : Chart B k) (h : ∀ u ∈ a.domain, Proper u)
    (u : Fin a.arity → P.N) : u ∈ a.domain ↔ u ∈ rvUnitValues '' (unitDomain P a).carrier := by
  constructor
  · intro hu
    obtain ⟨x, rfl⟩ := (Set.ext_iff.mp rvUnitValues_range u).mpr (h u hu)
    exact ⟨x, hu, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

/-- The corrected weight of the chart as a map between definable sets in the Section 2 encoding. -/
def unitWeight {k : ℕ} (a : Chart B k) (h : ∀ u ∈ a.domain, Proper u) :
    GammaGroundMap (unitDomain P a) (GammaGroundDefSet.univ hc B (volumeGammaSpace hc)) := by
  let Q := (rawRVUnitSpace (M := P.N) a.arity).prod (volumeGammaSpace hc)
  refine ⟨fun u => ⟨a.correctedWeight (rvUnitValues u.val), Set.mem_univ _⟩, ?_⟩
  have hQ : ∀ z ∈ Q.domain, ∀ i, iRV (z i) := by
    intro z hz i
    cases i with
    | inl i => exact rawRVUnitSpace_code_proper _ hz.1 i
    | inr i =>
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hz.2.1
  apply (gammaGroundDefinable_iff_full_rv_codes Q hQ _).mpr
  let e : Fin (a.arity + 1) → Fin a.arity ⊕ Fin 1 := Fin.cons (Sum.inr 0) Sum.inl
  have hg := FullRawDefinable.reindex (P := fun w => w ∈ volumeGraph a.domain a.correctedWeight)
    (integrationGammaDefinable (weight_volume_definable B a)) e
  apply FullBaseAtomicity.OverBase.congr hg
  intro z
  change (z ∘ e) ∈ volumeGraph a.domain a.correctedWeight ↔
    ∃ hz : z ∈ Q.domain, ∃ u : unitDomain P a,
      u.val = (rawRVUnitSpace a.arity).decode ⟨z ∘ Sum.inl, hz.1⟩ ∧
      a.correctedWeight (rvUnitValues u.val) = (volumeGammaSpace hc).decode ⟨z ∘ Sum.inr, hz.2⟩
  have ht : Fin.tail (z ∘ e) = z ∘ Sum.inl := rfl
  rw [mem_volumeGraph, ht]
  constructor
  · rintro ⟨hu, hv, hw⟩
    have hz₁ : z ∘ Sum.inl ∈ (rawRVUnitSpace a.arity).domain := by
      change z ∘ Sum.inl ∈ Set.range rvUnitValues
      rw [rvUnitValues_range]
      exact h _ hu
    have hz₂ : z ∘ Sum.inr ∈ (volumeGammaSpace hc).domain := hv
    let u := (rawRVUnitSpace a.arity).decode ⟨z ∘ Sum.inl, hz₁⟩
    have hraw : rvUnitValues u = z ∘ Sum.inl := rvUnitValues_decode _
    have hdom : u ∈ (unitDomain P a).carrier := by
      change rvUnitValues u ∈ a.domain
      rwa [hraw]
    refine ⟨⟨hz₁, hz₂⟩, ⟨u, hdom⟩, rfl, ?_⟩
    rw [gammaVolume_code_decode, hraw]
    exact hw.symm
  · rintro ⟨hz, u, hu, hw⟩
    have hraw : rvUnitValues u.val = z ∘ Sum.inl :=
      (congrArg rvUnitValues hu).trans (rvUnitValues_decode _)
    rw [gammaVolume_code_decode, hraw] at hw
    exact ⟨hraw ▸ u.property, hz.2, hw.symm⟩

end RealWeightPartition

/-- The partition is obtained by disjointifying equalizers with the finite family of definable
value-group functions supplied by orthogonality. Its contraction and definability are the
same as in the increasing-order construction. The domain hypothesis says the ambient
coordinates belong to the paper's nonzero RV sort. -/
theorem correctedWeight_value_partition (P : PuiseuxAmbient) {k : ℕ}
    (a : Chart (RealLattice.B P) k) (h : ∀ u ∈ a.domain, Proper u) :
    ∃ J : ℕ, ∃ Q : Fin J → GammaGroundDefSet P.hc (RealLattice.B P) (rawRVUnitSpace a.arity),
      ∃ f : Fin J → GammaValueFunctionData (RealLattice.B P) a.arity,
      (∀ i j, i ≠ j → Disjoint (Q i).carrier (Q j).carrier) ∧
      (∀ u, rvUnitValues u ∈ a.domain ↔ ∃ j, u ∈ (Q j).carrier) ∧
      ∀ j u, u ∈ (Q j).carrier → a.correctedWeight (rvUnitValues u) = (f j).val (rvUnitTupleValues u) := by
  let G := (realLaurentKummerGround P).toPaperGround
  obtain ⟨J, Q, f, hsub, hdis, hcov, hf⟩ := gammaGroundRVUnitGammaForm_value_partition G.hκ.le
    G.hs G.h00 G.hsmall G.context.small_gamma (RealWeightPartition.unitDomain P a)
    (RealWeightPartition.unitWeight P a h)
  refine ⟨J, Q, f, hdis, hcov, fun j u hu => ?_⟩
  exact (hf j ⟨u, hsub j hu⟩ hu).symm

/-- An upper bound is the number of contraction functions in the real-definable partition.
The statement covers all value tuples, with the empty image on a fibre outside `vrv(U)`. -/
theorem correctedWeight_fibres_finite (P : PuiseuxAmbient) {k : ℕ}
    (a : Chart (RealLattice.B P) k) (h : ∀ u ∈ a.domain, Proper u) :
    ∃ N : ℕ, ∀ γ : Fin a.arity → Values.Gamma (M := P.N),
      let S := a.correctedWeight '' {u | u ∈ a.domain ∧ ∀ i, codeValue (u i) = γ i}
      S.Finite ∧ S.ncard ≤ N := by
  obtain ⟨J, Q, f, _, hcov, hf⟩ := correctedWeight_value_partition P a h
  refine ⟨J, fun γ => ?_⟩
  let W := Finset.univ.image (fun j : Fin J => (f j).val γ)
  have hs : a.correctedWeight '' {u | u ∈ a.domain ∧ ∀ i, codeValue (u i) = γ i} ⊆ ↑W := by
    rintro _ ⟨u, ⟨hu, hγ⟩, rfl⟩
    obtain ⟨t, rfl⟩ := (Set.ext_iff.mp rvUnitValues_range u).mpr (h u hu)
    obtain ⟨j, hj⟩ := (hcov t).mp hu
    have he : rvUnitTupleValues t = γ := funext fun i => by
      have hn : NonzeroRV (rvUnitValues t i) := h _ hu i
      have hv : codeValue (rvUnitValues t i) = rvUnitTupleValues t i := by
        unfold codeValue
        exact dite_eq_left hn
      exact hv.symm.trans (hγ i)
    rw [hf j t hj, he]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  refine ⟨W.finite_toSet.subset hs, (Set.ncard_le_ncard hs W.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

end MotivicMilnor.Section3
