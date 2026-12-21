import MilnorSection3.Zeta.RealHm
import MilnorSection2.Monomial
import «section 8».ZetaPieces
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionRestrictions

/-!
# Section 3 · The monomial counting formula

Equation (3.11) of *Motivic integration and Milnor fiber* computes each lattice-fibre class
by decomposing it into single-value pieces. On such a piece the monomial matrix identifies
the domain with its fixed residue factor times a product of one-coordinate value fibres.
Their reduced RES class is the corresponding power of `[G_m]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace MotivicMilnor.Section3

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts RVVolumeMaps FiniteTupleBlocks
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.RESPieces
open MotivicMilnor.Section2 MotivicMilnor.Section2.Monomial
open GammaOrderLogic GammaDefinableMaps GammaRVChartPresentation
open Algebra.GrothendieckAddGroup

namespace RealHmMonomial

open RealLattice

variable (P : PuiseuxAmbient)

local notation "G" => KummerGround.toPaperGround (realLaurentKummerGround P)
local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

abbrev UnitDefSet (n : ℕ) := GammaGroundDefSet (G).hc (B P) (rawRVUnitSpace (M := P.N) n)
abbrev UnitsTuple (n : ℕ) := Fin n → (CanonicalRV.RVSort P.N)ˣ

/-- The raw chart coordinates of a tuple of nonzero RV elements. -/
def encode {n : ℕ} (u : UnitsTuple P n) : Fin n → P.N := fun i => (u i).val.val

theorem nonzero_encode {n : ℕ} (u : UnitsTuple P n) (i : Fin n) : NonzeroRV (encode P u i) :=
  ⟨(u i).val.property, fun h => (u i).ne_zero (Subtype.ext (h.trans RVOperations.zero_val.symm))⟩

theorem codeValue_encode {n : ℕ} (u : UnitsTuple P n) (i : Fin n) :
    codeValue (encode P u i) = rvUnitTupleValues u i := by
  rw [codeValue, dite_eq_left (nonzero_encode P u i)]
  rfl

theorem rawDomain_rvUnitObject {n : ℕ} (X : UnitDefSet P n) :
    Section3RVCodeBridge.rawDomain (rvUnitObject G X).domain = encode P '' X.carrier := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_rvUnitObject_domain_iff G X t).mp ht
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i => (x i).val, (mem_rvUnitObject_domain_iff G X _).mpr ⟨x, hx, rfl⟩, rfl⟩

/-- A definable singleton value tuple. -/
theorem point_definable {ℓ : ℕ} (δ : Fin ℓ → Γ)
    (hδ : ∀ i, GammaDefinableClosureAtBase (B P) (δ i)) :
    GammaDefinable (B P) ({δ} : Set (Fin ℓ → Γ)) := by
  have h := GammaQuantifierLogic.finite_iInter_definable_base (B P)
    (fun i : Fin ℓ => {z : Fin ℓ → Γ | z ∘ (fun _ : Fin 1 => i) ∈ {w : Fin 1 → Γ | w 0 ∈ ({δ i} : Set Γ)}})
    (fun i => GammaRelationLogic.preimage_definable_base (B P) _
      ((unary_definable_iff (B P) {δ i}).mpr (hδ i)) _)
  convert h using 1
  ext z
  simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, Function.comp]
  exact ⟨fun h i => h ▸ rfl, fun h => funext h⟩

def pointPiece {ℓ : ℕ} (δ : Fin ℓ → Γ) (hδ : ∀ i, GammaDefinableClosureAtBase (B P) (δ i)) :
    GammaGroundGammaPiece (G).hc (B P) ℓ :=
  Section3GammaCodeBridge.native (G).hc {δ} (point_definable P δ hδ)

/-- A definable subset at one value tuple is an RES object. -/
def fixedValueRES {n : ℕ} (X : UnitDefSet P n) (δ : Fin n → Γ)
    (hδ : ∀ u ∈ X.carrier, rvUnitTupleValues u = δ) : GammaGroundRESObject (G).hc (B P) n :=
  ⟨rvUnitObject G X, by
    apply (Set.finite_singleton (fun i => (δ i).val)).subset
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (mem_rvUnitObject_domain_iff G X t).mp ht
    exact congrArg (fun z : Fin n → Γ => fun i => (z i).val) (hδ u hu)⟩

def pointRES {ℓ : ℕ} (δ : Fin ℓ → Γ) (hδ : ∀ i, GammaDefinableClosureAtBase (B P) (δ i)) :
    GammaGroundRESObject (G).hc (B P) ℓ :=
  fixedValueRES P (gammaPreimage G (pointPiece P δ hδ)) δ fun _ h => h

theorem reduced_class_chart {n : ℕ} (U : GammaGroundRESObject (G).hc (B P) n) :
    Retraction.resToReducedRES G (Section3RESClassCuts.ordinaryClass U) =
      nativeRESChartClass (Section3RVChartBridge.chartRES U) := by
  change RESDimensionFreeReduction.fromOrdinary (B P)
    ((Section3RESRingEquivalences.ordinary (G).hc (B P)).symm (Section3RESClassCuts.ordinaryClass U)) = _
  exact congrArg (RESDimensionFreeReduction.fromOrdinary (B P))
    (Section3RESRingEquivalences.ordinary_symm_class (G).hc (B P) U)

theorem unitEncode_fibre {ℓ : ℕ} (δ : Fin ℓ → Γ) :
    encode P '' (rvUnitTupleValues ⁻¹' ({δ} : Set (Fin ℓ → Γ))) =
      {z | Proper z ∧ codeValues z = δ} := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨nonzero_encode P u, (funext (codeValue_encode P u)).trans hu⟩
  · rintro ⟨hp, hz⟩
    let u : UnitsTuple P ℓ := fun i => Units.mk0 ⟨z i, (hp i).1⟩
      (fun h => (hp i).2 ((congrArg Subtype.val h).trans RVOperations.zero_val))
    have hu : encode P u = z := rfl
    refine ⟨u, ?_, hu⟩
    change rvUnitTupleValues u = δ
    rw [← funext (codeValue_encode P u), hu]
    exact hz

/-- The class of a full RV fibre at a definable `ℓ`-tuple is `[G_m]^ℓ`. -/
theorem pointRES_class {ℓ : ℕ} (δ : Fin ℓ → Γ)
    (hδ : ∀ i, GammaDefinableClosureAtBase (B P) (δ i)) :
    Retraction.resToReducedRES G (Section3RESClassCuts.ordinaryClass (pointRES P δ hδ)) =
      Retraction.reducedRESTorusClass G ^ ℓ := by
  let g := GammaFiniteRVCharts.ofTotal (B P) ℓ {δ} (point_definable P δ hδ)
    (Set.finite_singleton δ) (fun _ => 1) (constant_definable (B P) 1 (GammaGroupNames.one_definable_base _))
  have hdom : (Section3RVChartBridge.chartRES (pointRES P δ hδ)).domain = (GammaFiniteRVCharts.sharp g).domain := by
    change Section3RVCodeBridge.rawDomain (rvUnitObject G (gammaPreimage G (pointPiece P δ hδ))).domain = _
    rw [rawDomain_rvUnitObject]
    exact unitEncode_fibre P δ
  refine (reduced_class_chart P _).trans ((class_eq_of_domain (Section3RVChartBridge.chartRES (pointRES P δ hδ)) (GammaFiniteRVCharts.sharp g) rfl
    (fun u => by simp only [Fin.cast_refl, Function.comp_id, hdom])).trans ?_)
  have hΓ : Cardinal.mk (B P).gamma < P.G.κ := (G).context.small_gamma
  have hS : Cardinal.mk (B P).real < P.G.κ := (G).context.small_real
  have hb := RESAllBoundedFiniteBalancing.finite_balance (G).hc P.G.model00
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine P.G.uncountable.le P.G.saturated (B P)
    hS hΓ (G).context.nontrivial_definable_gamma EulerKind.geometric
  have h := RingHom.congr_fun hb (GammaFiniteRVPresentation.objectClass g)
  rw [RESAllBoundedFiniteBalancing.gammaMap_class] at h
  change RESOrdinaryReduction.forget _ (GammaFiniteRVMaps.sharp _
    (GammaFiniteRVPresentation.objectClass g)) = _ at h
  rw [GammaFiniteRVMaps.sharp_class, RESOrdinaryReduction.forget_objectClass] at h
  have hχ : GammaIteratedIntegral.integrateAll P.G.model00 P.G.uncountable.le P.G.saturated (B P)
      hS hΓ EulerKind.geometric ℓ (GammaIndicators.indicatorFamily (B P) g.support g.support_definable) = 1 :=
    GammaPointFamilies.integrateAll_singleton P.G.model00 P.G.uncountable.le P.G.saturated (B P)
      hS hΓ EulerKind.geometric ℓ _ δ 1 (fun z => by
        simp [GammaIndicators.indicatorFamily, g, GammaFiniteRVCharts.ofTotal, GammaChartOperations.ofTotal])
  rw [hχ, Int.cast_one, one_mul] at h
  rw [nativeRESChartClass, ← RESDimensionFreeReduction.fromGradedReduced_raw, h, map_pow]
  rfl

section Piece

variable {n : ℕ} {U : UnitDefSet P n} (p : MotivicMilnor.Section2.MonomialPiece (KummerGround.toPaperGround (realLaurentKummerGround P)) U)

def pieceFibre (γ : Fin n → Γ)
    (hγ : ∀ i, GammaDefinableClosureAtBase (B P) (γ i)) : UnitDefSet P n :=
  p.piece.inter (gammaPreimage G (pointPiece P γ hγ))

def pieceFibreRES (γ : Fin n → Γ)
    (hγ : ∀ i, GammaDefinableClosureAtBase (B P) (γ i)) : GammaGroundRESObject (G).hc (B P) n :=
  fixedValueRES P (pieceFibre P p γ hγ) γ fun _ h => h.2

theorem pieceFibre_domain (γ : Fin n → Γ)
    (hγ : ∀ i, GammaDefinableClosureAtBase (B P) (γ i)) : (Section3RVChartBridge.chartRES (pieceFibreRES P p γ hγ)).domain =
    encode P '' (p.piece.carrier ∩ rvUnitTupleValues ⁻¹' {γ}) :=
  rawDomain_rvUnitObject P (pieceFibre P p γ hγ)

def freeValue (γ : Fin n → Γ) : Fin p.freeDim → Γ :=
  (tupleSplitEquiv p.m_le (gammaMatrixAction G p.matrix γ)).2

theorem freeValue_definable (γ : Fin n → Γ)
    (hγ : ∀ i, GammaDefinableClosureAtBase (B P) (γ i)) : ∀ i : Fin p.freeDim, GammaDefinableClosureAtBase (B P) (freeValue P p γ i) := by
  intro i
  let H := GammaNamesSubgroup.namesSubgroup (B P)
  change gammaMatrixAction G p.matrix γ ⟨p.m + i.val, by have hi : i.val < n - p.m := i.isLt; omega⟩ ∈ H
  rw [gammaMatrixAction_apply]
  exact H.prod_mem fun j _ => H.zpow_mem (hγ j) _

theorem pieceBijection_value (u : p.piece) :
    tupleSplitEquiv p.m_le (gammaMatrixAction G p.matrix (rvUnitTupleValues u.val)) =
      (p.beta, rvUnitTupleValues (p.definableBijection.map u).val.2) := by
  rw [← vrv_monomialMap]
  refine Prod.ext ?_ rfl
  change rvUnitTupleValues (p.definableBijection.map u).val.1 = p.beta
  have hu : rvUnitTupleValues (p.definableBijection.map u).val.1 ∈
      rvUnitTupleValues '' p.residue.carrier :=
    ⟨_, (p.definableBijection.map u).property.1, rfl⟩
  rwa [p.residue_vrv_eq] at hu

theorem gammaMatrixAction_injective : Function.Injective (gammaMatrixAction G p.matrix) :=
  (integerMonomialEquiv p.matrix.val (p.matrix⁻¹).val p.matrix.mul_inv p.matrix.inv_mul).injective

/-- The monomial bijection restricted to a fixed value tuple of its source. -/
def pieceFibreBijection (γ : Fin n → Γ)
    (hγ : ∀ i, GammaDefinableClosureAtBase (B P) (γ i))
    (hmem : γ ∈ rvUnitTupleValues '' p.piece.carrier) :
    GammaGroundBijection (pieceFibre P p γ hγ)
      (p.residue.prod (gammaPreimage G (pointPiece P (freeValue P p γ) (freeValue_definable P p γ hγ)))) := by
  let Y := p.residue.prod (gammaPreimage G (pointPiece P (freeValue P p γ) (freeValue_definable P p γ hγ)))
  let F := p.definableBijection
  let u := hmem.choose
  have hu : u ∈ p.piece.carrier := hmem.choose_spec.1
  have hval : rvUnitTupleValues u = γ := hmem.choose_spec.2
  have hv : rvUnitTupleValues (F.map ⟨u, hu⟩).val.2 = freeValue P p γ := by
    rw [← hval]
    exact (congrArg Prod.snd (pieceBijection_value P p ⟨u, hu⟩)).symm
  have hβ : (tupleSplitEquiv p.m_le (gammaMatrixAction G p.matrix γ)).1 = p.beta := by
    rw [← hval, pieceBijection_value P p ⟨u, hu⟩]
  have hi : Y.carrier ⊆ (p.residue.prod (gammaPreimage G p.gamma)).carrier := by
    intro v hv'
    refine ⟨hv'.1, ?_⟩
    change rvUnitTupleValues v.2 ∈ p.gamma.carrier
    rw [show rvUnitTupleValues v.2 = freeValue P p γ from hv'.2, ← hv]
    exact (F.map ⟨u, hu⟩).property.2
  refine (F.restrictTarget Y hi).comp (GammaGroundBijection.ofCarrierEq ?_)
  ext v
  constructor
  · intro h
    refine ⟨⟨v, h.1⟩, rfl, (F.map ⟨v, h.1⟩).property.1, ?_⟩
    have hv' : rvUnitTupleValues v = γ := h.2
    change rvUnitTupleValues (F.map ⟨v, h.1⟩).val.2 = freeValue P p γ
    exact (congrArg Prod.snd (pieceBijection_value P p ⟨v, h.1⟩)).symm.trans
      (congrArg (freeValue P p) hv')
  · rintro ⟨v', rfl, hv'⟩
    refine ⟨v'.property, ?_⟩
    change rvUnitTupleValues v'.val = γ
    apply gammaMatrixAction_injective P p
    apply (tupleSplitEquiv p.m_le).injective
    rw [pieceBijection_value P p v']
    exact Prod.ext hβ.symm hv'.2

theorem pieceFibre_class (γ : Fin n → Γ)
    (hγ : ∀ i, GammaDefinableClosureAtBase (B P) (γ i))
    (hmem : γ ∈ rvUnitTupleValues '' p.piece.carrier) :
    nativeRESChartClass (Section3RVChartBridge.chartRES (pieceFibreRES P p γ hγ)) =
      Retraction.resToReducedRES G (Section3RESClassCuts.ordinaryClass p.residueRESObject) *
        Retraction.reducedRESTorusClass G ^ p.freeDim := by
  let X := pieceFibreRES P p γ hγ
  let T := pointRES P (freeValue P p γ) (freeValue_definable P p γ hγ)
  let Y := p.residueRESObject.product T
  let F : GammaGroundBijection X.obj.domain Y.obj.domain :=
    (gammaGroundRVPackBijection _ _).comp
      (((rvUnitObjectBijection G p.residue).prodMap
        (rvUnitObjectBijection G (gammaPreimage G (pointPiece P (freeValue P p γ)
          (freeValue_definable P p γ hγ))))).comp
        ((pieceFibreBijection P p γ hγ hmem).comp (rvUnitObjectBijection G (pieceFibre P p γ hγ)).symm))
  have h : nativeRESChartClass (Section3RVChartBridge.chartRES X) =
      nativeRESChartClass (Section3RVChartBridge.chartRES Y) :=
    nativeRESChartClass_iso _ _ (RVUnderlyingIsomorphisms.ofMap _ _
      (Section3RVCodeBridge.rawMap F.map) (Section3RVCodeBridge.rawMap_definable F.map)
      (Section3RVCodeBridge.rawMap_bijective F.map F.bijective))
  change nativeRESChartClass (Section3RVChartBridge.chartRES X) = _
  rw [h, ← reduced_class_chart, Section3RESBasicClasses.ordinary_product, map_mul, pointRES_class]

end Piece

end RealHmMonomial
end MotivicMilnor.Section3
