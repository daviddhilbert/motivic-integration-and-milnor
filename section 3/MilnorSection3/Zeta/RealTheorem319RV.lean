import MilnorSection3.Zeta.RealHmFormula
import MilnorSection2.DiamondEuler
import MilnorSection2.Diamond
import MilnorSection3.Zeta.RealZeta
import MilnorSection3.Zeta.RealGraphSeries
import FubiniTheorems.Fubini.NativeBoundedRetraction
import «section 4».RVStrictBoundedComparison
import «section 8».Theorem811RV

/-!
# Section 3 · The limit on bounded RV charts

The proof of Theorem 3.19 uses the same residue coefficients in the monomial
formula for the zeta series and in the bounded Euler retraction. RV-zero
coordinates are handled by the strict chart presentation when passing to the
whole bounded RV ring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts RVVolumeMaps FiniteTupleBlocks
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open GammaOrderLogic GammaDefinableMaps GammaRVChartPresentation RationalSeries
open MotivicMilnor.Section2 MotivicMilnor.Section2.Monomial

namespace MotivicMilnor.Section3.RealTheorem319RV

open RealLattice RealHmMonomial RealHmFormula
open RVStrictBoundedComparison RVChartDisjointUnion RVChartRestrictions

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "G" => KummerGround.toPaperGround (realLaurentKummerGround C)
set_option quotPrecheck false in
local notation "Γ" => Values.Gamma (M := (C).N)
local notation "π" => uniformizerValue C

private theorem diamondRetraction_chartClass {k : ℕ} (a : RVBoundedCharts.BoundedChart (G).BT k) :
    diamondRetraction G (RVBoundedRing.objectClass a) =
      Retraction.chartBoundedRaw G (RVOrdinaryRing.objectClass (RealHm.promoteBounded C a).toChart) := by
  rw [diagram_2_7_apply, forgetBoundedToOrdinaryRV]
  simp only [RingHom.comp_apply, RVOrdinaryMaps.boundedForget_class]
  rw [Diamond.ordinaryChartBTToBGamma_objectClass]
  change Retraction.chartBoundedRaw G ((Section3RVRingEquivalences.ordinary (G).hc (G).B_Γ).symm
    ((Section3RVRingEquivalences.ordinary (G).hc (G).B_Γ)
      (RVOrdinaryRing.objectClass (RealHm.promoteBounded C a).toChart))) = _
  rw [RingEquiv.symm_apply_apply]

private theorem chartBoundedRaw_eq_native :
    Retraction.chartBoundedRaw G = nativeRVEvaluation (G).h00 Retraction.linearInput (G).context.uncountable.le
      (G).hs (G).hc (G).B_Γ (G).context.small_real (G).context.small_gamma (G).context.nontrivial_definable_gamma
      EulerKind.bounded := rfl

private theorem chartBoundedRaw_same_domain {k l : ℕ} (a : Chart (G).B_Γ k) (b : Chart (G).B_Γ l)
    (h : a.arity = b.arity)
    (hd : ∀ u : Fin a.arity → (C).N, u ∈ a.domain ↔ u ∘ Fin.cast h.symm ∈ b.domain) :
    Retraction.chartBoundedRaw G (RVOrdinaryRing.objectClass a) =
      Retraction.chartBoundedRaw G (RVOrdinaryRing.objectClass b) := by
  rw [chartBoundedRaw_eq_native]
  refine nativeRVEvaluation_underlyingIso _ _ _ _ _ _ _ _ _ _ _ _
    (RVUnderlyingIsomorphisms.ofMap _ _ (fun u => u ∘ Fin.cast h.symm)
      (RVCoordinateMaps.coordinate_graph_definable (G).B_Γ a.domain a.domain_definable _)
      ⟨fun u hu => (hd u).mp hu, fun u _ v _ huv => ?_, fun v hv => ⟨v ∘ Fin.cast h, (hd _).mpr ?_, ?_⟩⟩)
  · funext i
    have hi := congrFun huv (Fin.cast h i)
    simpa using hi
  · simpa [Function.comp_def] using hv
  · funext i
    simp

private theorem monomial_retraction {n : ℕ} {U : UnitDefSet C n} (p : MonomialPiece G U) :
    retractionB G (Section3RVClassCuts.ordinaryClass (rvUnitObject G p.piece)) =
      (chiB G (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single p.gamma))) :
        ReducedRESRing G) *
      (Retraction.resToReducedRES G (Section3RESClassCuts.ordinaryClass p.residueRESObject) *
        Retraction.reducedRESTorusClass G ^ p.freeDim) := by
  unfold Section3RVClassCuts.ordinaryClass
  rw [p.rvClass_eq_psi, psi_apply_generators, ← psiGroup_apply_generators]
  rw [Retraction.retractionB_psiGroup_objects]
  unfold Section3RESClassCuts.ordinaryClass
  ring

/-- The raw domain of one monomial piece. -/
private def pieceDomain {k : ℕ} {a : Chart (G).B_Γ k} (D : WeightedMonomialDecomposition C a)
    (i : PieceIndex D) : Set (Fin a.arity → (C).N) :=
  encode C '' (RealHmFormula.piece D i).piece.carrier

private theorem pieceDomain_definable {k : ℕ} {a : Chart (G).B_Γ k} (D : WeightedMonomialDecomposition C a)
    (i : PieceIndex D) : DefinableOverBase (G).B_Γ (fun _ : Fin a.arity => .rv) (pieceDomain D i) := by
  rw [pieceDomain, ← rawDomain_rvUnitObject]
  exact (Section3RVChartBridge.chart (rvUnitObject G (RealHmFormula.piece D i).piece)).domain_definable

private theorem pieceDomain_disjoint {k : ℕ} {a : Chart (G).B_Γ k} (D : WeightedMonomialDecomposition C a)
    {i j : PieceIndex D} (h : i ≠ j) : Disjoint (pieceDomain D i) (pieceDomain D j) := by
  rcases i with ⟨i, l⟩
  rcases j with ⟨j, r⟩
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  have hev : v = u := encode_injective he
  subst v
  have hil := ((D.decompositions i).pieces_cover u).mpr ⟨l, hu⟩
  have hjr := ((D.decompositions j).pieces_cover u).mpr ⟨r, hv⟩
  have e : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (D.pairwise_disjoint i j hne) hil hjr
  subst j
  have e : l = r := by
    by_contra hne
    exact Set.disjoint_left.mp ((D.decompositions i).pieces_pairwise_disjoint l r hne) hu hv
  exact h (by rw [e])

/-- The bounded retraction is the sum of the residue coefficients with Euler multiplicity. -/
private theorem diamondRetraction_monomial {k : ℕ} (U : RVBoundedCharts.BoundedChart (G).BT k)
    (D : WeightedMonomialDecomposition C (RealHm.promoteBounded C U).toChart) :
    diamondRetraction G (RVBoundedRing.objectClass U) =
      ∑ i : PieceIndex D,
        (chiB G (of (gammaGroundGammaSemiringClass
          (GammaGroundGammaObject.single (RealHmFormula.piece D i).gamma))) : ReducedRESRing G) *
        residueCoeff D i := by
  let a := RealHm.promoteBounded C U
  let E := fun i : PieceIndex D =>
    restrict (ofChart a.toChart) (pieceDomain D i) (pieceDomain_definable D i)
      (by rintro _ ⟨u, hu, rfl⟩; exact piece_subset D i hu)
  have hE (i) : RVMeasuredBounds.DomainBounded (E i).toChart :=
    bounded_mono (D := E i) (E := ofChart a.toChart)
      (by rintro _ ⟨v, hv, rfl⟩; exact piece_subset D i hv) a.domain_bounded
  have hpartition : bclass (ofChart a.toChart) = ∑ i : PieceIndex D, bclass (E i) := by
    refine sum_cover bclass (fun x => RVMeasuredBounds.DomainBounded x.toChart)
      (fun _ _ h hc => bounded_mono h hc) bclass_empty bclass_add E Finset.univ (ofChart a.toChart)
      a.domain_bounded (fun _ _ => ⟨rfl, rfl⟩) (fun i _ j _ h => pieceDomain_disjoint D h) ?_
    ext u
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    constructor
    · intro hu
      obtain ⟨j, v, hv, rfl⟩ := (D.covers u).mp hu
      obtain ⟨i, hi⟩ := ((D.decompositions j).pieces_cover v).mp hv
      exact ⟨⟨j, i⟩, v, hi, rfl⟩
    · rintro ⟨i, v, hv, rfl⟩
      exact piece_subset D i hv
  rw [diamondRetraction_chartClass]
  change Retraction.chartBoundedRaw G (RVOrdinaryRing.objectClass a.toChart) = _
  rw [← RVOrdinaryMaps.boundedForget_class (G).B_Γ a, ← bclass_ofChart a, hpartition, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bclass_eq (hE i), RVOrdinaryMaps.boundedForget_class]
  let p := RealHmFormula.piece D i
  let V := rvUnitObject G p.piece
  rw [chartBoundedRaw_same_domain (E i).toChart (Section3RVChartBridge.chart V) rfl (fun u => by
    simp only [Fin.cast_refl, Function.comp_id]
    change u ∈ encode C '' p.piece.carrier ↔ u ∈ Section3RVCodeBridge.rawDomain V.domain
    rw [show Section3RVCodeBridge.rawDomain V.domain = _ from rawDomain_rvUnitObject C p.piece])]
  have hV : Retraction.chartBoundedRaw G (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart V)) =
      retractionB G (Section3RVClassCuts.ordinaryClass V) := by
    change _ = Retraction.chartBoundedRaw G ((Section3RVRingEquivalences.ordinary (G).hc (G).B_Γ).symm
      (Section3RVClassCuts.ordinaryClass V))
    rw [Section3RVRingEquivalences.ordinary_symm_class]
  exact hV.trans (monomial_retraction p)

/-- The free value coordinates after applying the monomial matrix. -/
private def freeValues {n : ℕ} {U : UnitDefSet C n} (p : MonomialPiece G U) (δ : Fin n → Γ) :
    Fin p.freeDim → Γ :=
  (tupleSplitEquiv p.m_le (gammaMatrixAction G p.matrix δ)).2

private theorem freeValues_definable {n : ℕ} {U : UnitDefSet C n} (p : MonomialPiece G U) (j : Fin p.freeDim) :
    MapDefinable (G).B_Γ (fun δ => freeValues p δ j) := by
  have hj : j.val < n - p.m := j.isLt
  let r : Fin n := ⟨p.m + j.val, by omega⟩
  change MapDefinable (G).B_Γ (fun δ => ∏ b, δ b ^ p.matrix.val r b)
  exact GammaWeightProfiles.finset_prod_definable (G).B_Γ Finset.univ _
    (fun b _ => int_power_definable (G).B_Γ _ (projection_definable (G).B_Γ b) _)

private theorem split_values {n : ℕ} {U : UnitDefSet C n} (p : MonomialPiece G U) (u : UnitsTuple C n)
    (hu : u ∈ p.piece.carrier) :
    (tupleSplitEquiv p.m_le (gammaMatrixAction G p.matrix (rvUnitTupleValues u))).1 = p.beta ∧
      freeValues p (rvUnitTupleValues u) ∈ p.gamma.carrier := by
  have hmon : monomialMap G p.matrix u ∈ monomialMap G p.matrix '' p.piece.carrier := ⟨u, hu, rfl⟩
  rw [p.image_eq] at hmon
  have hres : rvUnitTupleValues ((tupleSplitEquiv p.m_le (monomialMap G p.matrix u)).1) ∈
      rvUnitTupleValues '' p.residue.carrier := ⟨_, hmon.1, rfl⟩
  rw [p.residue_vrv_eq] at hres
  rw [← vrv_monomialMap, freeValues, ← vrv_monomialMap]
  exact ⟨hres, hmon.2⟩

private theorem monomial_gamma_injective {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Function.Injective (gammaMatrixAction G A) := by
  intro x y h
  obtain ⟨u, rfl⟩ := rvUnitTupleValues_surjective n x
  obtain ⟨v, rfl⟩ := rvUnitTupleValues_surjective n y
  rw [← vrv_monomialMap, ← vrv_monomialMap] at h
  have h := congrArg (gammaMatrixAction G A⁻¹) h
  simpa only [← vrv_monomialMap, monomialMap_inv_left] using h

private theorem freeValues_bijOn {k : ℕ} {a : Chart (G).B_Γ k} (D : WeightedMonomialDecomposition C a)
    (i : PieceIndex D) :
    Set.BijOn (freeValues (RealHmFormula.piece D i)) (RealHmFormula.piece D i).values.carrier
      (RealHmFormula.piece D i).gamma.carrier := by
  let p := RealHmFormula.piece D i
  change Set.BijOn (freeValues p) p.values.carrier p.gamma.carrier
  have hv : rvUnitTupleValues '' p.piece.carrier = p.values.carrier :=
    (D.decompositions i.1).piece_vrv_eq i.2
  rw [← hv]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (split_values p u hu).2
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    apply monomial_gamma_injective p.matrix
    apply (tupleSplitEquiv p.m_le).injective
    exact Prod.ext ((split_values p u hu).1.trans (split_values p v hv).1.symm) h
  · intro δ hδ
    obtain ⟨v, hv⟩ := p.residue_nonempty
    obtain ⟨w, hw⟩ := rvUnitTupleValues_surjective p.freeDim δ
    have hw' : w ∈ (gammaPreimage G p.gamma).carrier :=
      (mem_gammaPreimage_iff G p.gamma w).mpr (hw.symm ▸ hδ)
    obtain ⟨_, ⟨u, hu, rfl⟩, hsplit⟩ := (Set.ext_iff.mp p.image_split_eq (v, w)).mpr ⟨hv, hw'⟩
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    rw [freeValues, ← vrv_monomialMap]
    change rvUnitTupleValues (tupleSplitEquiv p.m_le (monomialMap G p.matrix u)).2 = _
    exact (congrArg (fun y => rvUnitTupleValues y.2) hsplit).trans hw

private theorem values_bounded {k : ℕ} {a : Chart (G).B_Γ k} (D : WeightedMonomialDecomposition C a)
    (ha : RVMeasuredBounds.DomainBounded a) (i : PieceIndex D) :
    ∃ β : Γ, ∀ δ : Fin a.arity → Γ, δ ∈ (RealHmFormula.piece D i).values.carrier →
      ∀ j, β⁻¹ ≤ δ j ∧ δ j ≤ β := by
  obtain ⟨β, hβ⟩ := ha
  refine ⟨β, ?_⟩
  rw [← (D.decompositions i.1).piece_vrv_eq i.2]
  rintro _ ⟨u, hu, rfl⟩ j
  rw [← codeValue_encode]
  exact hβ (encode C u) (piece_subset D i hu) j (nonzero_encode C u j)

private theorem monomial_chi {k : ℕ} {a : Chart (G).B_Γ k} (D : WeightedMonomialDecomposition C a)
    (ha : RVMeasuredBounds.DomainBounded a) (i : PieceIndex D) :
    RealGraphSeries.chi C (RealHmFormula.piece D i).values.carrier
      ((Section3GammaCodeBridge.native_iff _).mp (RealHmFormula.piece D i).values.definable) =
    chiB G (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single (RealHmFormula.piece D i).gamma))) := by
  let p := RealHmFormula.piece D i
  let hD := (Section3GammaCodeBridge.native_iff p.values.carrier).mp p.values.definable
  let hI := (Section3GammaCodeBridge.native_iff p.gamma.carrier).mp p.gamma.definable
  have hbij := freeValues_bijOn D i
  have hχ := RealGraphSeries.chi_eq_of_bijOn C _ hD _ hI (freeValues p)
    (GammaTupleMaps.graph_definable (G).B_Γ _ hD _ (freeValues_definable p)) hbij
  rw [hχ]
  have hb j := GammaBoundedMapImage.bounded_map_image (G).hc (G).h00 Retraction.linearInput
    (G).hκ.le (G).hs (G).B_Γ (G).hsmall (G).context.small_gamma (G).context.nontrivial_definable_gamma
    _ hD _ (freeValues_definable p j) (values_bounded D ha i)
  choose γ hγ using hb
  refine (RealGraphSeries.chiB_eq_chi C p.gamma (∏ j, max (γ j) 1) ?_).symm
  intro δ hδ j
  obtain ⟨d, hd, rfl⟩ := hbij.surjOn hδ
  obtain ⟨h1, h2⟩ := hγ j d hd
  obtain ⟨c1, c2⟩ := RVBoundedDecomposition.common_bound γ j
  exact ⟨c1.trans h1, h2.trans c2⟩

section Series

variable {R : Type*} [CommRing R] (θ : ReducedRESRing G →+* R) (L : Rˣ)

/-- The weight graph has one output coordinate, the contracted corrected weight. -/
private def weightGraph {k : ℕ} {a : Chart (G).B_Γ k} (D : WeightedMonomialDecomposition C a)
    (i : PieceIndex D) (δ : Fin a.arity → Γ) (_ : Fin (0 + 1)) : Γ := D.sigma i.1 i.2 δ

private theorem etaTerm_weight (m : ℕ+) {w : Γ} (hw : IsRationalValue π w) (c : R) :
    Hm.etaTerm L (-(m : ℚ) * ratValue π w) c =
      if InLattice π m w then c * ((L ^ (-latExp C m w) : Rˣ) : R) else 0 := by
  have h := inLattice_iff (one_lt_uniformizerValue C) m.ne_zero hw
  have hmq : ((m : ℕ+) : ℚ) = ((m : ℕ) : ℚ) := rfl
  rw [Hm.etaTerm, neg_mul, hmq]
  by_cases hl : InLattice π m w
  · obtain ⟨z, hz⟩ := h.mp hl
    have he : ∃ y : ℤ, (y : ℚ) = -((m : ℕ) * ratValue π w) := ⟨-z, by simp [hz]⟩
    rw [dite_eq_left he, ite_eq_left hl]
    have hchoose := he.choose_spec.trans (congrArg Neg.neg hz)
    have heq : he.choose = -z := by exact_mod_cast hchoose
    rw [heq, latExp, hz, Int.floor_intCast]
  · have he : ¬ ∃ y : ℤ, (y : ℚ) = -((m : ℕ) * ratValue π w) := by
      rintro ⟨y, hy⟩
      exact hl (h.mpr ⟨-y, by rw [Int.cast_neg, hy, neg_neg]⟩)
    simp [he, hl]

private theorem latPts_weightGraph {k : ℕ} {a : Chart (G).B_Γ k} (D : WeightedMonomialDecomposition C a)
    (ha : RVMeasuredBounds.DomainBounded a) (i : PieceIndex D) (m : ℕ+) :
    latPts C m (RealHmFormula.piece D i).values.carrier (weightGraph D i) =
      ↑((valueFinset D i ha m).filter fun δ => InLattice π m (D.sigma i.1 i.2 δ)) := by
  ext δ
  simp only [latPts, weightGraph, Finset.coe_filter, Set.mem_ofPred_eq, mem_valueFinset]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3 0⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun _ => h3⟩⟩

/-- In the monomial formula, the integer part imposes the lattice condition on the weight. -/
private theorem zeta_monomial {k : ℕ} (U : RVBoundedCharts.BoundedChart (G).BT k)
    (D : WeightedMonomialDecomposition C (RealHm.promoteBounded C U).toChart) :
    realZeta θ L (RVBoundedRing.objectClass U) =
      ∑ i : PieceIndex D, PowerSeries.C (θ (residueCoeff D i)) *
        graphSeries C L (RealHmFormula.piece D i).values.carrier (weightGraph D i) := by
  ext m
  by_cases hm₀ : m = 0
  · simp [hm₀, graphSeries]
  let n : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm₀⟩
  have hn : (n : ℕ) = m := rfl
  rw [← hn, RealZeta.coeff_pos, hm_objectClass, hmValue_monomial θ D]
  simp only [map_sum, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
    Hm.eta_integerPart_single, PowerSeries.coeff_C_mul, graphSeries, PowerSeries.coeff_mk,
    n.ne_zero, ↓reduceIte, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [latPts_weightGraph D (RealHm.promoteBounded C U).domain_bounded ⟨j, i⟩ n]
  rw [finsum_mem_coe_finset, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hδ' : (⟨⟨j, i⟩, δ⟩ : TermIndex D) ∈ termFinset D (RealHm.promoteBounded C U).domain_bounded n :=
    Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hδ⟩
  have hw : IsRationalValue π (D.sigma j i δ) :=
    RealHmFormula.weight_rational D (RealHm.promoteBounded C U).domain_bounded n hδ'
  exact etaTerm_weight L n hw (θ (residueCoeff D ⟨j, i⟩))

/-- In the proof of Theorem 3.19: the series `Z([𝐔])(T)` lies in the dagger ring, with limit
`−(Ξ ∘ Θ ∘ 𝔼^◇)([𝐔])` at infinity.

This is the generator calculation for a bounded chart in the paper's nonzero RV sort.
The graph of the corrected weight is counted over its original value coordinates. The
monomial bijection identifies its Euler characteristic with that of the free value block.
The formula uses the integer-part extension of `η ∘ h_m` and allows every coefficient map
`θ` and every unit `L`. -/
theorem hasLimit_proper {k : ℕ} (U : RVBoundedCharts.BoundedChart (G).BT k)
    (hU : ∀ u ∈ (RealHm.promoteBounded C U).domain, Proper u) :
    HasLimit L (realZeta θ L (RVBoundedRing.objectClass U))
      (-θ (diamondRetraction G (RVBoundedRing.objectClass U))) := by
  let a := RealHm.promoteBounded C U
  obtain ⟨J, Q, f, hdis, hcov, hf⟩ := correctedWeight_value_partition C a.toChart hU
  let D := ofWeightPartition (RealWeightPartition.unitDomain C a.toChart)
    (RealWeightPartition.mem_domain_iff C a.toChart hU) Q (fun j => (f j).val) hdis hcov hf
  rw [zeta_monomial θ L U D, diamondRetraction_monomial U D]
  have hlim := HasLimit.sum L (Finset.univ : Finset (PieceIndex D)) _ _ fun i _ => by
    let p := RealHmFormula.piece D i
    let hI := (Section3GammaCodeBridge.native_iff p.values.carrier).mp p.values.definable
    obtain ⟨β, hβ⟩ := values_bounded D a.domain_bounded i
    have hd (j : Fin (0 + 1)) : MapDefinable (G).B_Γ (fun δ => weightGraph D i δ j) :=
      (Section3GammaCodeBridge.function_iff _).mp (f i.1).property
    have h := RealGraphSeries.graph_hasLimit C p.values.carrier hI β hβ (weightGraph D i) hd L
    rw [monomial_chi D a.domain_bounded i] at h
    exact Hm.HasLimit.const_mul h (θ (residueCoeff D i))
  convert hlim using 1
  simp only [map_sum, map_mul, map_intCast, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Series

end MotivicMilnor.Section3.RealTheorem319RV
