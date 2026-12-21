import MilnorSection4.Remark49
import FubiniTheorems.Prerequisites.Euler.GammaBoundaryStackCoverage
import FubiniTheorems.Prerequisites.Euler.GammaBoundaryStackDisjointness
import FubiniTheorems.Prerequisites.Euler.GammaCounterweightedRay
import FubiniTheorems.Prerequisites.Euler.GammaOrdinaryFinitePartitions
import FubiniTheorems.Prerequisites.Euler.GammaTupleMaps
import FubiniTheorems.Prerequisites.Euler.GammaTupleSingletonProfiles

/-!
# Section 4 · Remark 4.9: value-group double-cover identities and unconditional diagram (4.1)

Proves the value-group identities `χ_b(I_T) = 2^l χ_b(I)` and `χ_g(I_T) = 2^l χ_g(I)` for degree-`l`
classes in `K Γ_{M₀}[*]` (where `M₀ = ℝ⟨⟨t⟩⟩` over `S = ℝ((t))`), and deduces the unconditional
commutativity of the right squares of diagram (4.1), the full diagram (4.1), and its pasting below
diagram (3.1).

The proof works on the ordinary value-group chart ring `GammaOrdinaryRing.Ring remark49Ground.B_Γ`
and compares `T.tGammaChi* ∘ gammaTraceToTGamma ∘ gammaTraceRingHom M₀ ∘ E` with the ordinary Euler
evaluation `eval₂` at parameter `2`:

1. Both homomorphisms are invariant under arbitrary equal-arity `S`-definable bijections in `Γ`.
2. Any two bijection-invariant homomorphisms into `ℤ` agreeing on `{1}` and `(1, ∞)` are equal, by
   induction on arity using boundary-stack decompositions.
3. On `{1}` and `(1, ∞)` the signed pullbacks are the two-point kernel of the double cover and the
   signed ideal values, matching `eval₂`.
4. Rewriting `eval₂` through the grading coaction supplies the factor `2^l` on each homogeneous
   piece `traceGammaDegreeSubgroup M₀ l`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

namespace Remark49Values

/-! ### Part 1: Characterization of `Set.range signedGammaToAmbient` and order comparisons -/

/-- Every element of `Γ(ℝ⟨⟨t⟩⟩)` equals `v(t^q)` for some rational exponent `q`. -/
theorem exists_rat_of_mem_puiseuxGamma {γ : Values.Gamma (M := remark49Ambient.N)}
    (hγ : γ ∈ M₀.toTraceSubstructure.gamma) :
    ∃ q : ℚ, γ = Trace.ambientPuiseuxGamma remark49Ambient q := by
  let _ : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  let _ : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := PuiseuxOriginal.canonical_model_ACVF
  change γ ∈ vfFieldGamma (ambientRealPuiseuxSubfield remark49Ambient) at hγ
  obtain ⟨u, rfl⟩ := hγ
  obtain ⟨r, hr⟩ := (u : ambientRealPuiseuxSubfield remark49Ambient).property
  have hr0 : r ≠ 0 := by
    intro h0
    apply u.ne_zero
    apply Subtype.ext
    rw [← hr, h0, map_zero]
    rfl
  let q : ℚ := (r : HahnSeries ℚ ℝ).order
  refine ⟨q, ?_⟩
  have hpred : ∀ x y : ComplexPuiseux,
      Values.presentationValuation (ambientComplexPuiseuxHom remark49Ambient x) ≤
        Values.presentationValuation (ambientComplexPuiseuxHom remark49Ambient y) ↔
      puiseuxValuation ℂ x ≤ puiseuxValuation ℂ y := by
    intro x y
    rw [← Values.presentation_compatible]
    have h1 : VFValued.predV (ambientComplexPuiseuxHom remark49Ambient x)
          (ambientComplexPuiseuxHom remark49Ambient y) ↔
        VFValued.predV (PuiseuxOriginal.taggedFieldEquiv.symm x)
          (PuiseuxOriginal.taggedFieldEquiv.symm y) :=
      elementaryVFFieldHom_predV remark49Ambient.e _ _
    rw [h1]
    simpa only [RingEquiv.apply_symm_apply] using
      PuiseuxOriginal.taggedFieldEquiv_valuation (PuiseuxOriginal.taggedFieldEquiv.symm x)
        (PuiseuxOriginal.taggedFieldEquiv.symm y)
  have hord_p : ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      (q : WithTop ℚ) := by
    rw [realPuiseuxToComplexPuiseux_eq_pair, complexPuiseux_orderTop_pair]
    simp only [Subfield.coe_zero, HahnSeries.orderTop_zero, min_top_right]
    exact (HahnSeries.order_eq_orderTop_of_ne_zero (fun h => hr0 (Subtype.ext h))).symm
  have hord_m : ((puiseuxMonomial (k := ℂ) q 1 : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
      (q : WithTop ℚ) := by
    change (HahnSeries.single q (1 : ℂ)).orderTop = (q : WithTop ℚ)
    exact HahnSeries.orderTop_single one_ne_zero
  have hval_c : puiseuxValuation ℂ (realPuiseuxToComplexPuiseux r) =
      puiseuxValuation ℂ (puiseuxMonomial (k := ℂ) q 1) := by
    change Multiplicative.ofAdd (OrderDual.toDual
        (((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop)) =
      Multiplicative.ofAdd (OrderDual.toDual
        (((puiseuxMonomial (k := ℂ) q 1 : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop))
    rw [hord_p, hord_m]
  have hval_eq : Values.presentationValuation (realVFToAmbient r) =
      Values.presentationValuation
        (ambientComplexPuiseuxHom remark49Ambient (puiseuxMonomial (k := ℂ) q 1)) := by
    apply le_antisymm
    · exact (hpred (realPuiseuxToComplexPuiseux r) (puiseuxMonomial q 1)).mpr hval_c.le
    · exact (hpred (puiseuxMonomial q 1) (realPuiseuxToComplexPuiseux r)).mpr hval_c.ge
  apply Subtype.ext
  rw [vfFieldGammaMap_val]
  change Values.vfValueHom (u : VF remark49Ambient.N) =
    Values.vfValueHom (ambientComplexPuiseuxHom remark49Ambient (puiseuxMonomial (k := ℂ) q 1))
  have hu_eq : (u : VF remark49Ambient.N) = realVFToAmbient r := hr.symm
  rw [hu_eq]
  exact (vfValue_eq_iff Values.presentationValuation Values.presentation_compatible _ _).mpr hval_eq

/-- The image of `signedGammaToAmbient` is precisely the set of `remark49Ground.B_Γ`-definable
elements of the ambient value group `Γ(U)`. -/
theorem signedGamma_range_iff_definable (γ : Values.Gamma (M := remark49Ambient.N)) :
    γ ∈ Set.range signedGammaToAmbient ↔
      GammaParameters.GammaDefinableClosureAtBase remark49Ground.B_Γ γ := by
  rw [signedGammaToAmbient_range]
  constructor
  · intro hγ
    rw [gammaDefinable_B_Γ_iff_BT remark49Ground γ, remark_2_1_divisibleHull remark49Ground γ]
    obtain ⟨q, rfl⟩ := exists_rat_of_mem_puiseuxGamma hγ
    have hdiv : ∃ k : ℕ, k ≠ 0 ∧
        (Trace.ambientPuiseuxGamma remark49Ambient q) ^ k ∈
          (puiseuxPaperGround remark49Ambient).gamma :=
      (Trace.mem_divisibleHull_laurentGamma_iff_exists_rat remark49Ambient _).mpr ⟨q, rfl⟩
    obtain ⟨k, hk, hmem⟩ := hdiv
    refine ⟨k, hk, ?_⟩
    change (Trace.ambientPuiseuxGamma remark49Ambient q) ^ k ∈
      (realLaurentKummerGround remark49Ambient).gamma
    rwa [realLaurentKummerGround_gamma_eq_complex remark49Ambient]
  · intro hγ
    exact hdiv₀.gammaDefinable_mem_gamma hγ

/-- Comparison of the order on `Γ(U)` with the unsigned valuation order on `RealPuiseuxGamma`. -/
theorem signedGamma_one_lt_iff (g : RealPuiseuxGamma) :
    1 < signedGammaToAmbient g ↔ realPuiseuxGammaToUnsigned g < 1 :=
  (unsignedGammaToAmbient_lt_one_iff (realPuiseuxGammaToUnsigned g)).symm

/-- Kernel characterization of `signedGammaToAmbient`. -/
theorem signedGamma_eq_one_iff (g : RealPuiseuxGamma) :
    signedGammaToAmbient g = 1 ↔ realPuiseuxGammaToUnsigned g = 1 := by
  rw [signedGammaToAmbient, MonoidHom.comp_apply, ← map_one unsignedGammaToAmbient]
  exact unsignedGammaToAmbient_injective.eq_iff

/-! ### Part 2: Bijection invariance of the signed pullback ring homomorphism -/

/-- A `remark49Ground.B_Γ`-definable bijection between equal-arity subsets of `Γ(U)^n` preserves
tuples with coordinates in `Γ(ℝ⟨⟨t⟩⟩)` in both directions. -/
theorem gammaDefinable_bijOn_mem_gammaPoints {n : ℕ}
    {X Y : Set (Fin n → Values.Gamma (M := remark49Ambient.N))}
    {f : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      (Fin n → Values.Gamma (M := remark49Ambient.N))}
    (hgraph : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaBijectiveRelations.graphOn X f))
    (hbij : Set.BijOn f X Y) :
    (∀ x ∈ X, x ∈ M₀.toTraceSubstructure.gammaPoints n →
      f x ∈ M₀.toTraceSubstructure.gammaPoints n) ∧
    (∀ y ∈ Y, y ∈ M₀.toTraceSubstructure.gammaPoints n →
      ∃ x ∈ X, f x = y ∧ x ∈ M₀.toTraceSubstructure.gammaPoints n) := by
  constructor
  · intro x hxX hxM
    have hxdef : ∀ i : Fin n,
        GammaParameters.GammaDefinableClosureAtBase remark49Ground.B_Γ (x i) := fun i =>
      (signedGamma_range_iff_definable (x i)).mp (by rw [signedGammaToAmbient_range]; exact hxM i)
    let S : Set (Fin (n + n) → Values.Gamma (M := remark49Ambient.N)) :=
      GammaBijectiveRelations.graphOn X f ∩
        {w | w ∘ FiniteTupleBlocks.headIndex n n ∈ ({x} : Set _)}
    have hS : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ S :=
      GammaRelationLogic.inter_definable_base _ _ _ hgraph
        (GammaRelationLogic.preimage_definable_base _ _
          (GammaTupleSingletonProfiles.singleton_definable _ x hxdef)
          (FiniteTupleBlocks.headIndex n n))
    have hSne : S.Nonempty := by
      refine ⟨FiniteTupleBlocks.join n n x (f x),
        (GammaBijectiveRelations.graphOn_join X f x (f x)).mpr ⟨hxX, rfl⟩, ?_⟩
      change FiniteTupleBlocks.join n n x (f x) ∘ FiniteTupleBlocks.headIndex n n = x
      exact funext (FiniteTupleBlocks.join_head n n x (f x))
    obtain ⟨w, ⟨hwgr, hwhead⟩, hwdef⟩ :=
      TraceRetraction.nonempty_gammaDefinable_has_definable_point remark49Ground S hS hSne
    have hwhead' : w ∘ FiniteTupleBlocks.headIndex n n = x := hwhead
    have hfx : f x = w ∘ FiniteTupleBlocks.tailIndex n n := by
      rw [← hwhead']
      exact hwgr.2
    intro i
    rw [congrFun hfx i]
    exact hdiv₀.gammaDefinable_mem_gamma (hwdef (FiniteTupleBlocks.tailIndex n n i))
  · intro y hyY hyM
    have hydef : ∀ i : Fin n,
        GammaParameters.GammaDefinableClosureAtBase remark49Ground.B_Γ (y i) := fun i =>
      (signedGamma_range_iff_definable (y i)).mp (by rw [signedGammaToAmbient_range]; exact hyM i)
    let S : Set (Fin (n + n) → Values.Gamma (M := remark49Ambient.N)) :=
      GammaBijectiveRelations.graphOn X f ∩
        {w | w ∘ FiniteTupleBlocks.tailIndex n n ∈ ({y} : Set _)}
    have hS : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ S :=
      GammaRelationLogic.inter_definable_base _ _ _ hgraph
        (GammaRelationLogic.preimage_definable_base _ _
          (GammaTupleSingletonProfiles.singleton_definable _ y hydef)
          (FiniteTupleBlocks.tailIndex n n))
    have hSne : S.Nonempty := by
      obtain ⟨x₀, hx₀, hfx₀⟩ := hbij.surjOn hyY
      refine ⟨FiniteTupleBlocks.join n n x₀ y,
        (GammaBijectiveRelations.graphOn_join X f x₀ y).mpr ⟨hx₀, hfx₀⟩, ?_⟩
      change FiniteTupleBlocks.join n n x₀ y ∘ FiniteTupleBlocks.tailIndex n n = y
      exact funext (FiniteTupleBlocks.join_tail n n x₀ y)
    obtain ⟨w, ⟨hwgr, hwtail⟩, hwdef⟩ :=
      TraceRetraction.nonempty_gammaDefinable_has_definable_point remark49Ground S hS hSne
    have hwtail' : w ∘ FiniteTupleBlocks.tailIndex n n = y := hwtail
    refine ⟨w ∘ FiniteTupleBlocks.headIndex n n, hwgr.1, hwgr.2.trans hwtail', fun i => ?_⟩
    exact hdiv₀.gammaDefinable_mem_gamma (hwdef (FiniteTupleBlocks.headIndex n n i))

/-- Intersection of two `TGammaDefinable` subsets of `I → RealPuiseuxGamma` is `TGammaDefinable`. -/
theorem tGammaDefinable_inter {I : Type} [Finite I] {A B : Set (I → RealPuiseuxGamma)}
    (hA : TGammaDefinable A) (hB : TGammaDefinable B) : TGammaDefinable (A ∩ B) := by
  unfold TGammaDefinable isRVSet at *
  have h := hA.inter hB
  convert h using 1
  ext a
  simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

/-- Pullback of a `TGammaDefinable` set along a surjective coordinate reindexing is
`TGammaDefinable`. -/
theorem tGammaDefinable_preimage_of_surj {I J : Type} [Finite I] [Finite J]
    (p : I → J) (hp : Function.Surjective p)
    {D : Set (I → RealPuiseuxGamma)} (hD : TGammaDefinable D) :
    TGammaDefinable {w : J → RealPuiseuxGamma | w ∘ p ∈ D} := by
  unfold TGammaDefinable at *
  have h := isRVSet_precomp p hD
  convert h using 1
  ext s
  simp only [tGammaSharp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hmem⟩
    exact ⟨fun i => hs (p i), hmem⟩
  · rintro ⟨hs, hmem⟩
    refine ⟨fun j => ?_, hmem⟩
    obtain ⟨i, rfl⟩ := hp j
    exact hs i

/-- Reindexing `Fin (n + n) → Fin n ⊕ Fin n` matching `FiniteTupleBlocks.headIndex` to `Sum.inl`
and `FiniteTupleBlocks.tailIndex` to `Sum.inr`. -/
def blockJoinSum (n : ℕ) : Fin (n + n) → Fin n ⊕ Fin n :=
  FiniteTupleBlocks.join n n Sum.inl Sum.inr

theorem blockJoinSum_surjective (n : ℕ) : Function.Surjective (blockJoinSum n) := by
  intro x
  cases x with
  | inl i => exact ⟨FiniteTupleBlocks.headIndex n n i, FiniteTupleBlocks.join_head n n _ _ i⟩
  | inr i => exact ⟨FiniteTupleBlocks.tailIndex n n i, FiniteTupleBlocks.join_tail n n _ _ i⟩

theorem comp_blockJoinSum_head {α : Type*} (n : ℕ) (w : Fin n ⊕ Fin n → α) :
    (w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.headIndex n n = w ∘ Sum.inl :=
  funext fun i => congrArg w (FiniteTupleBlocks.join_head n n Sum.inl Sum.inr i)

theorem comp_blockJoinSum_tail {α : Type*} (n : ℕ) (w : Fin n ⊕ Fin n → α) :
    (w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.tailIndex n n = w ∘ Sum.inr :=
  funext fun i => congrArg w (FiniteTupleBlocks.join_tail n n Sum.inl Sum.inr i)

/-- Every `remark49Ground.B_Γ`-definable bijection between definable sets `X, Y ⊆ Γ(U)^n` lifts to
a sign-preserving `TΓ[n]`-morphism between their signed pullbacks. -/
theorem signedPullback_bijOn_hom {n : ℕ}
    {X Y : Set (Fin n → Values.Gamma (M := remark49Ambient.N))}
    {f : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      (Fin n → Values.Gamma (M := remark49Ambient.N))}
    (hXT : TGammaDefinable (realTraceGammaSet X))
    (hYT : TGammaDefinable (realTraceGammaSet Y))
    (hgraph : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaBijectiveRelations.graphOn X f))
    (hbij : Set.BijOn f X Y) :
    Nonempty (tGammaSingle (realTraceGammaSet X) hXT ⟶
      tGammaSingle (realTraceGammaSet Y) hYT) := by
  obtain ⟨hfwd, hbwd⟩ := gammaDefinable_bijOn_mem_gammaPoints hgraph hbij
  have hmem_gam (g : Fin n → RealPuiseuxGamma) :
      signedGammaToAmbient ∘ g ∈ M₀.toTraceSubstructure.gammaPoints n := fun i => by
    change signedGammaToAmbient (g i) ∈ M₀.toTraceSubstructure.gamma
    rw [← SetLike.mem_coe, ← signedGammaToAmbient_range]
    exact ⟨g i, rfl⟩
  let toFun : (tGammaSingle (realTraceGammaSet X) hXT).Points →
      (tGammaSingle (realTraceGammaSet Y) hYT).Points := fun p =>
    let γ := f (signedGammaToAmbient ∘ p.2.val)
    have hγM : γ ∈ M₀.toTraceSubstructure.gammaPoints n :=
      hfwd _ p.2.property (hmem_gam p.2.val)
    let ε : Fin n → SignTypeˣ := fun i => (realPuiseuxGammaEquivSignedValueGroup (p.2.val i)).1
    let g' := Remark49Maps.signedGammaTupleOfSignAndAmbient ε γ hγM
    ⟨PUnit.unit, ⟨g', by
      change signedGammaToAmbient ∘ g' ∈ Y
      rw [Remark49Maps.signedGammaTupleOfSignAndAmbient_ambient]
      exact hbij.mapsTo p.2.property⟩⟩
  let invFun : (tGammaSingle (realTraceGammaSet Y) hYT).Points →
      (tGammaSingle (realTraceGammaSet X) hXT).Points := fun q =>
    have hex := hbwd _ q.2.property (hmem_gam q.2.val)
    let x := Classical.choose hex
    have hx := Classical.choose_spec hex
    let ε : Fin n → SignTypeˣ := fun i => (realPuiseuxGammaEquivSignedValueGroup (q.2.val i)).1
    let g := Remark49Maps.signedGammaTupleOfSignAndAmbient ε x hx.2.2
    ⟨PUnit.unit, ⟨g, by
      change signedGammaToAmbient ∘ g ∈ X
      rw [Remark49Maps.signedGammaTupleOfSignAndAmbient_ambient]
      exact hx.1⟩⟩
  have hto_sign (p : (tGammaSingle (realTraceGammaSet X) hXT).Points) (i : Fin n) :
      (realPuiseuxGammaEquivSignedValueGroup ((toFun p).2.val i)).1 =
        (realPuiseuxGammaEquivSignedValueGroup (p.2.val i)).1 := by
    dsimp only [toFun]
    exact Remark49Maps.signedGammaTupleOfSignAndAmbient_sign _ _ _ i
  have hto_amb (p : (tGammaSingle (realTraceGammaSet X) hXT).Points) :
      signedGammaToAmbient ∘ (toFun p).2.val = f (signedGammaToAmbient ∘ p.2.val) := by
    dsimp only [toFun]
    exact Remark49Maps.signedGammaTupleOfSignAndAmbient_ambient _ _ _
  have hinv_sign (q : (tGammaSingle (realTraceGammaSet Y) hYT).Points) (i : Fin n) :
      (realPuiseuxGammaEquivSignedValueGroup ((invFun q).2.val i)).1 =
        (realPuiseuxGammaEquivSignedValueGroup (q.2.val i)).1 := by
    dsimp only [invFun]
    exact Remark49Maps.signedGammaTupleOfSignAndAmbient_sign _ _ _ i
  have hinv_amb (q : (tGammaSingle (realTraceGammaSet Y) hYT).Points) :
      f (signedGammaToAmbient ∘ (invFun q).2.val) = signedGammaToAmbient ∘ q.2.val := by
    dsimp only [invFun]
    rw [Remark49Maps.signedGammaTupleOfSignAndAmbient_ambient]
    exact (Classical.choose_spec (hbwd _ q.2.property (hmem_gam q.2.val))).2.1
  let e : (tGammaSingle (realTraceGammaSet X) hXT).Points ≃
      (tGammaSingle (realTraceGammaSet Y) hYT).Points :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨⟨⟩, g⟩ => by
        refine Remark49Maps.tGammaPoints_ext rfl ?_
        apply Remark49Maps.signedGammaTuple_eq_of_sign_ambient
        · intro i
          exact (hinv_sign (toFun ⟨PUnit.unit, g⟩) i).trans (hto_sign ⟨PUnit.unit, g⟩ i)
        · exact hbij.injOn (invFun (toFun ⟨PUnit.unit, g⟩)).2.property g.property
            ((hinv_amb (toFun ⟨PUnit.unit, g⟩)).trans (hto_amb ⟨PUnit.unit, g⟩))
      right_inv := fun ⟨⟨⟩, g⟩ => by
        refine Remark49Maps.tGammaPoints_ext rfl ?_
        apply Remark49Maps.signedGammaTuple_eq_of_sign_ambient
        · intro i
          exact (hto_sign (invFun ⟨PUnit.unit, g⟩) i).trans (hinv_sign ⟨PUnit.unit, g⟩ i)
        · exact (hto_amb (invFun ⟨PUnit.unit, g⟩)).trans (hinv_amb ⟨PUnit.unit, g⟩) }
  have hpull_gr : TGammaDefinable
      {w : Fin n ⊕ Fin n → RealPuiseuxGamma |
        w ∘ blockJoinSum n ∈ realTraceGammaSet (GammaBijectiveRelations.graphOn X f)} :=
    tGammaDefinable_preimage_of_surj (blockJoinSum n) (blockJoinSum_surjective n)
      (realTraceGammaSet_definable
        (Section3GammaCodeBridge.native remark49Ground.hc _ hgraph))
  refine ⟨⟨e, fun ⟨⟩ ⟨⟩ => ?_⟩⟩
  have hEq : {w : Fin n ⊕ Fin n → RealPuiseuxGamma |
        ∃ (x : (tGammaSingle (realTraceGammaSet X) hXT).piece PUnit.unit)
          (y : (tGammaSingle (realTraceGammaSet Y) hYT).piece PUnit.unit),
          x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ e ⟨PUnit.unit, x⟩ = ⟨PUnit.unit, y⟩} =
      {w : Fin n ⊕ Fin n → RealPuiseuxGamma |
        ∀ i : Fin n, (realPuiseuxGammaEquivSignedValueGroup (w (.inl i))).1 =
          (realPuiseuxGammaEquivSignedValueGroup (w (.inr i))).1} ∩
      {w : Fin n ⊕ Fin n → RealPuiseuxGamma |
        w ∘ blockJoinSum n ∈ realTraceGammaSet (GammaBijectiveRelations.graphOn X f)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      have hxy' : (toFun ⟨PUnit.unit, x⟩).2.val = y.val :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
      refine ⟨fun i => ?_, ?_⟩
      · have hxi : w (.inl i) = x.val i := (congrFun hx i).symm
        have hyi : w (.inr i) = y.val i := (congrFun hy i).symm
        rw [hxi, hyi, ← congrFun hxy' i]
        exact (hto_sign ⟨PUnit.unit, x⟩ i).symm
      · change (signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.headIndex n n ∈ X ∧
          f ((signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.headIndex n n) =
            (signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.tailIndex n n
        have hL : (signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.headIndex n n =
            signedGammaToAmbient ∘ x.val := by
          rw [Function.comp_assoc, comp_blockJoinSum_head, ← hx]
        have hR : (signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.tailIndex n n =
            signedGammaToAmbient ∘ y.val := by
          rw [Function.comp_assoc, comp_blockJoinSum_tail, ← hy]
        rw [hL, hR, ← hxy']
        exact ⟨x.property, (hto_amb ⟨PUnit.unit, x⟩).symm⟩
    · rintro ⟨hsign, hgr⟩
      change (signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.headIndex n n ∈ X ∧
        f ((signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.headIndex n n) =
          (signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.tailIndex n n at hgr
      have hL : (signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.headIndex n n =
          signedGammaToAmbient ∘ (w ∘ Sum.inl) := by
        rw [Function.comp_assoc, comp_blockJoinSum_head]
      have hR : (signedGammaToAmbient ∘ w ∘ blockJoinSum n) ∘ FiniteTupleBlocks.tailIndex n n =
          signedGammaToAmbient ∘ (w ∘ Sum.inr) := by
        rw [Function.comp_assoc, comp_blockJoinSum_tail]
      rw [hL, hR] at hgr
      have hx : w ∘ Sum.inl ∈ realTraceGammaSet X := hgr.1
      have hy : w ∘ Sum.inr ∈ realTraceGammaSet Y := by
        change signedGammaToAmbient ∘ (w ∘ Sum.inr) ∈ Y
        rw [← hgr.2]
        exact hbij.mapsTo hgr.1
      refine ⟨⟨w ∘ Sum.inl, hx⟩, ⟨w ∘ Sum.inr, hy⟩, rfl, rfl, ?_⟩
      refine Remark49Maps.tGammaPoints_ext rfl ?_
      apply Remark49Maps.signedGammaTuple_eq_of_sign_ambient
      · intro i
        exact (hto_sign ⟨PUnit.unit, ⟨w ∘ Sum.inl, hx⟩⟩ i).trans (hsign i)
      · exact (hto_amb ⟨PUnit.unit, ⟨w ∘ Sum.inl, hx⟩⟩).trans hgr.2
  rw [hEq]
  exact tGammaDefinable_inter (Remark49Maps.tGammaDefinable_sameSign n) hpull_gr

/-- The composite ring homomorphism from the ordinary value-group chart ring into `K TΓ[*]`. -/
def signedPullbackRingHom : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* KTGammaStar :=
  gammaTraceToTGamma.comp
    ((gammaTraceRingHom M₀).comp
      (Section3GammaRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ).toRingHom)

/-- Action of `signedPullbackRingHom` on an ordinary chart generator `[a]`. -/
theorem signedPullback_class {n : ℕ}
    (a : GammaOrdinaryCharts.Chart remark49Ground.B_Γ n) :
    signedPullbackRingHom (GammaOrdinaryRing.objectClass a) =
      SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass (realTraceGammaSet a.support)
          (realTraceGammaSet_definable
            (Section3GammaCodeBridge.native remark49Ground.hc a.support a.support_definable))) := by
  unfold signedPullbackRingHom
  rw [RingHom.comp_apply, RingHom.comp_apply]
  change gammaTraceToTGamma (gammaTraceRingHom M₀
    (Section3GammaRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ
      (GammaOrdinaryRing.objectClass a))) = _
  rw [Section3GammaRingEquivalences.ordinary_class]
  change gammaTraceToTGamma (gammaTraceRingHom M₀
    (Algebra.GrothendieckAddGroup.of
      (gammaGroundGammaSemiringClass
        (GammaGroundGammaObject.single
          (Section3GammaCodeBridge.native remark49Ground.hc a.support a.support_definable))))) = _
  rw [gammaTraceRingHom_of, gammaTraceHom_class, gammaTraceToTGamma_class]
  congr 1
  set G := Section3GammaCodeBridge.native remark49Ground.hc a.support a.support_definable
  set U := traceGammaObjToTGamma (M₀.gammaTraceObj (GammaGroundGammaObject.single G))
  have hsum := Remark49.tGammaClass_eq_sum_pieces U
  rw [hsum]
  letI : Fintype (Fin 1) := Fintype.ofFinite (Fin 1)
  have huniq :
      @Finset.sum (Fin 1) KPlusTGammaStar _ Finset.univ
        (fun i => tGammaPieceClass (U.piece i) (U.isDefinable i)) =
      tGammaPieceClass (U.piece (0 : Fin 1)) (U.isDefinable (0 : Fin 1)) :=
    Fintype.sum_unique _
  refine huniq.trans ?_
  have hpiece : U.piece (0 : Fin 1) = realTraceGammaSet a.support := by
    ext g
    change (signedGammaToAmbient ∘ g ∈ a.support ∧
        ∀ j, signedGammaToAmbient (g j) ∈ M₀.toTraceSubstructure.gamma) ↔
      signedGammaToAmbient ∘ g ∈ a.support
    refine ⟨fun h => h.1, fun h => ⟨h, fun j => ?_⟩⟩
    rw [← SetLike.mem_coe, ← signedGammaToAmbient_range]
    exact ⟨g j, rfl⟩
  have heq_obj : ∀ {D₁ D₂ : Set (Fin n → RealPuiseuxGamma)}
      (h₁ : TGammaDefinable D₁) (h₂ : TGammaDefinable D₂),
      D₁ = D₂ → tGammaPieceClass D₁ h₁ = tGammaPieceClass D₂ h₂ := by
    rintro D₁ _ h₁ h₂ rfl
    rfl
  exact heq_obj _ _ hpiece

/-- `signedPullbackRingHom` is invariant under equal-arity `remark49Ground.B_Γ`-definable
bijections. -/
theorem signedPullback_class_bijOn {n : ℕ}
    (a b : GammaOrdinaryCharts.Chart remark49Ground.B_Γ n)
    (f : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      (Fin n → Values.Gamma (M := remark49Ambient.N)))
    (hgraph : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaBijectiveRelations.graphOn a.support f))
    (hbij : Set.BijOn f a.support b.support) :
    signedPullbackRingHom (GammaOrdinaryRing.objectClass a) =
      signedPullbackRingHom (GammaOrdinaryRing.objectClass b) := by
  rw [signedPullback_class a, signedPullback_class b]
  congr 1
  exact Quotient.sound (RingConGen.Rel.of _ _
    (TGammaRelation.iso _ _ (signedPullback_bijOn_hom _ _ hgraph hbij)))

/-! ### Part 3: Uniqueness of bijection-invariant Euler homomorphisms via boundary stacks -/

/-- Bijection invariance for a ring homomorphism from the ordinary value-group chart ring to `ℤ`. -/
def GammaBijInv (F : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ) : Prop :=
  ∀ {n : ℕ} (a b : GammaOrdinaryCharts.Chart remark49Ground.B_Γ n)
    (f : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      (Fin n → Values.Gamma (M := remark49Ambient.N))),
    GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaBijectiveRelations.graphOn a.support f) →
    Set.BijOn f a.support b.support →
    F (GammaOrdinaryRing.objectClass a) = F (GammaOrdinaryRing.objectClass b)

/-- Ordinary Euler evaluation on `GammaOrdinaryRing.Ring remark49Ground.B_Γ` specialized at `2`. -/
def eval₂ (e : EulerKind) : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ :=
  GammaOrdinaryEulerEvaluation.evaluation remark49Ground.h00
    (Retraction.linearInput (M := remark49Ambient.N))
    remark49Ground.context.uncountable.le remark49Ground.hs remark49Ground.B_Γ
    remark49Ground.context.small_real remark49Ground.context.small_gamma
    remark49Ground.context.nontrivial_definable_gamma (2 : ℤ) e

theorem gammaInvariant_of_signedPullback (χ : KTGammaStar →+* ℤ) :
    GammaBijInv (χ.comp signedPullbackRingHom) := fun a b f hgraph hbij =>
  congrArg χ (signedPullback_class_bijOn a b f hgraph hbij)

theorem gammaInvariant_eval₂ (e : EulerKind) : GammaBijInv (eval₂ e) := by
  intro n a b f hgraph hbij
  unfold eval₂
  rw [GammaOrdinaryEulerEvaluation.evaluation_class,
    GammaOrdinaryEulerEvaluation.evaluation_class]
  exact congrArg (fun z : ℤ => z * (2 : ℤ) ^ n)
    (GammaBijectiveRelations.integrateAll_bijOn remark49Ground.h00
      (Retraction.linearInput (M := remark49Ambient.N))
      remark49Ground.context.uncountable.le remark49Ground.hs remark49Ground.B_Γ
      remark49Ground.context.small_real remark49Ground.context.small_gamma
      remark49Ground.context.nontrivial_definable_gamma e n n
      a.support a.support_definable b.support b.support_definable f hgraph hbij)

/-- Degree-`1` singleton `{1}` as an ordinary chart. -/
def pointSet : Set (Fin 1 → Values.Gamma (M := remark49Ambient.N)) :=
  {fun _ => 1}

theorem pointSet_definable : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ pointSet :=
  GammaTupleSingletonProfiles.singleton_definable remark49Ground.B_Γ
    (fun _ : Fin 1 => (1 : Values.Gamma (M := remark49Ambient.N)))
    (fun _ => GammaGroupNames.one_definable_base remark49Ground.B_Γ)

def pointChart : GammaOrdinaryCharts.Chart remark49Ground.B_Γ 1 :=
  GammaOrdinaryCharts.ofSet remark49Ground.B_Γ 1 pointSet pointSet_definable

/-- Degree-`1` open ray `{z | 1 < z 0}` as an ordinary chart. -/
def rayChart : GammaOrdinaryCharts.Chart remark49Ground.B_Γ 1 :=
  GammaOrdinaryCharts.ofSet remark49Ground.B_Γ 1 GammaCounterweightedRay.positiveRay
    (GammaCounterweightedRay.positiveRay_definable remark49Ground.B_Γ)

/-- Support membership in the product of a degree-`1` chart with a degree-`n` chart. -/
theorem mem_product_unary_iff {n : ℕ}
    (u : GammaOrdinaryCharts.Chart remark49Ground.B_Γ 1)
    (c : GammaOrdinaryCharts.Chart remark49Ground.B_Γ n)
    (z : Fin (n + 1) → Values.Gamma (M := remark49Ambient.N)) :
    z ∈ (GammaOrdinaryCharts.product u c).support ↔
      (fun _ : Fin 1 => z 0) ∈ u.support ∧ Fin.tail z ∈ c.support := by
  change z ∘ FiniteTupleBlocks.headIndex n 1 ∈ u.support ∧
      z ∘ FiniteTupleBlocks.tailIndex n 1 ∈ c.support ↔ _
  have hh : z ∘ FiniteTupleBlocks.headIndex n 1 = fun _ : Fin 1 => z 0 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  have ht : z ∘ FiniteTupleBlocks.tailIndex n 1 = Fin.tail z := by
    funext i
    rfl
  rw [hh, ht]

/-- Disjoint union additivity in `GammaOrdinaryRing.Ring`. -/
theorem ordinary_class_disjoint_union {n : ℕ}
    (a b c : GammaOrdinaryCharts.Chart remark49Ground.B_Γ n)
    (hdisj : Disjoint a.support b.support) (hun : c.support = a.support ∪ b.support) :
    GammaOrdinaryRing.objectClass c =
      GammaOrdinaryRing.objectClass a + GammaOrdinaryRing.objectClass b := by
  have hsc := GammaOrdinaryRing.class_scissor a b c (GammaOrdinaryCharts.inter a b) ⟨hun, rfl⟩
  have hem : GammaOrdinaryRing.objectClass (GammaOrdinaryCharts.inter a b) = 0 :=
    GammaOrdinaryRing.class_empty _ (Set.disjoint_iff_inter_eq_empty.mp hdisj)
  rwa [hem, add_zero] at hsc

/-- Value of a bijection-invariant homomorphism on a graph cell `graphCell C f`. -/
theorem gammaInvariant_graph {F : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ}
    (hF : GammaBijInv F) {n : ℕ}
    (C : Set (Fin n → Values.Gamma (M := remark49Ambient.N)))
    (hC : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ C)
    (f : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      Values.Gamma (M := remark49Ambient.N))
    (hf : GammaDefinableMaps.MapDefinable remark49Ground.B_Γ f)
    (hG : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ (GammaCellSections.graphCell C f)) :
    F (GammaOrdinaryRing.objectClass (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
        (GammaCellSections.graphCell C f) hG)) =
      F (GammaOrdinaryRing.objectClass pointChart) *
        F (GammaOrdinaryRing.objectClass
          (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n C hC)) := by
  let c := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n C hC
  let gChart := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellSections.graphCell C f) hG
  let T : (Fin (n + 1) → Values.Gamma (M := remark49Ambient.N)) →
      (Fin (n + 1) → Values.Gamma (M := remark49Ambient.N)) :=
    fun z => Fin.cons (z 0 * (f (Fin.tail z))⁻¹) (Fin.tail z)
  have hT_coord : ∀ i : Fin (n + 1),
      GammaDefinableMaps.MapDefinable remark49Ground.B_Γ (fun z => T z i) := fun i =>
    Fin.cases
      (GammaDefinableMaps.mul_definable remark49Ground.B_Γ _ _
        (GammaDefinableMaps.projection_definable remark49Ground.B_Γ 0)
        (GammaDefinableMaps.inverse_definable remark49Ground.B_Γ _
          (GammaDefinableMaps.reindex_definable remark49Ground.B_Γ f hf Fin.succ)))
      (fun j => GammaDefinableMaps.projection_definable remark49Ground.B_Γ j.succ) i
  have hT_gr : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaBijectiveRelations.graphOn gChart.support T) :=
    GammaTupleMaps.graph_definable remark49Ground.B_Γ _ hG T hT_coord
  have hbij : Set.BijOn T gChart.support (GammaOrdinaryCharts.product pointChart c).support := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [mem_product_unary_iff]
      refine ⟨?_, hz.1⟩
      change (fun _ : Fin 1 => z 0 * (f (Fin.tail z))⁻¹) = fun _ => 1
      funext _
      rw [hz.2, mul_inv_cancel]
    · intro z₁ hz₁ z₂ hz₂ hEq
      have htail : Fin.tail z₁ = Fin.tail z₂ := by
        funext j
        have h := congrFun hEq j.succ
        simpa only [T, Fin.cons_succ] using h
      have h0 : z₁ 0 = z₂ 0 := by
        rw [hz₁.2, hz₂.2, htail]
      rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, h0, htail]
    · intro w hw
      rw [mem_product_unary_iff] at hw
      have hw0 : w 0 = 1 := congrFun hw.1 0
      refine ⟨Fin.cons (f (Fin.tail w)) (Fin.tail w), ⟨hw.2, rfl⟩, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => rfl) i
      change f (Fin.tail w) * (f (Fin.tail w))⁻¹ = w 0
      rw [mul_inv_cancel, hw0]
  rw [hF gChart (GammaOrdinaryCharts.product pointChart c) T hT_gr hbij,
    GammaOrdinaryRing.class_product, map_mul]

/-- Value of a bijection-invariant homomorphism on an upper ray cell `upperRayCell C f`. -/
theorem gammaInvariant_upperRay {F : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ}
    (hF : GammaBijInv F) {n : ℕ}
    (C : Set (Fin n → Values.Gamma (M := remark49Ambient.N)))
    (hC : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ C)
    (f : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      Values.Gamma (M := remark49Ambient.N))
    (hf : GammaDefinableMaps.MapDefinable remark49Ground.B_Γ f)
    (hU : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaCellUnboundedSections.upperRayCell C f)) :
    F (GammaOrdinaryRing.objectClass (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
        (GammaCellUnboundedSections.upperRayCell C f) hU)) =
      F (GammaOrdinaryRing.objectClass rayChart) *
        F (GammaOrdinaryRing.objectClass
          (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n C hC)) := by
  let c := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n C hC
  let uChart := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellUnboundedSections.upperRayCell C f) hU
  let T : (Fin (n + 1) → Values.Gamma (M := remark49Ambient.N)) →
      (Fin (n + 1) → Values.Gamma (M := remark49Ambient.N)) :=
    fun z => Fin.cons (z 0 * (f (Fin.tail z))⁻¹) (Fin.tail z)
  have hT_coord : ∀ i : Fin (n + 1),
      GammaDefinableMaps.MapDefinable remark49Ground.B_Γ (fun z => T z i) := fun i =>
    Fin.cases
      (GammaDefinableMaps.mul_definable remark49Ground.B_Γ _ _
        (GammaDefinableMaps.projection_definable remark49Ground.B_Γ 0)
        (GammaDefinableMaps.inverse_definable remark49Ground.B_Γ _
          (GammaDefinableMaps.reindex_definable remark49Ground.B_Γ f hf Fin.succ)))
      (fun j => GammaDefinableMaps.projection_definable remark49Ground.B_Γ j.succ) i
  have hT_gr : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaBijectiveRelations.graphOn uChart.support T) :=
    GammaTupleMaps.graph_definable remark49Ground.B_Γ _ hU T hT_coord
  have hbij : Set.BijOn T uChart.support (GammaOrdinaryCharts.product rayChart c).support := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [mem_product_unary_iff]
      refine ⟨?_, hz.1⟩
      change (1 : Values.Gamma (M := remark49Ambient.N)) < z 0 * (f (Fin.tail z))⁻¹
      have hmul := mul_lt_mul_right hz.2 (f (Fin.tail z))⁻¹
      rwa [inv_mul_cancel, mul_comm] at hmul
    · intro z₁ _ z₂ _ hEq
      have htail : Fin.tail z₁ = Fin.tail z₂ := by
        funext j
        have h := congrFun hEq j.succ
        simpa only [T, Fin.cons_succ] using h
      have h0 : z₁ 0 = z₂ 0 := by
        have h := congrFun hEq 0
        change z₁ 0 * (f (Fin.tail z₁))⁻¹ = z₂ 0 * (f (Fin.tail z₂))⁻¹ at h
        rw [htail] at h
        exact mul_right_cancel h
      rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, h0, htail]
    · intro w hw
      rw [mem_product_unary_iff] at hw
      have hw0 : (1 : Values.Gamma (M := remark49Ambient.N)) < w 0 := hw.1
      refine ⟨Fin.cons (w 0 * f (Fin.tail w)) (Fin.tail w), ⟨hw.2, ?_⟩, ?_⟩
      · change f (Fin.tail w) < w 0 * f (Fin.tail w)
        have hmul := mul_lt_mul_right hw0 (f (Fin.tail w))
        rwa [mul_one, mul_comm] at hmul
      · funext i
        refine Fin.cases ?_ (fun j => rfl) i
        change w 0 * f (Fin.tail w) * (f (Fin.tail w))⁻¹ = w 0
        rw [mul_inv_cancel_right]
  rw [hF uChart (GammaOrdinaryCharts.product rayChart c) T hT_gr hbij,
    GammaOrdinaryRing.class_product, map_mul]

/-- Value of a bijection-invariant homomorphism on a lower ray cell `lowerRayCell C f`. -/
theorem gammaInvariant_lowerRay {F : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ}
    (hF : GammaBijInv F) {n : ℕ}
    (C : Set (Fin n → Values.Gamma (M := remark49Ambient.N)))
    (hC : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ C)
    (f : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      Values.Gamma (M := remark49Ambient.N))
    (hf : GammaDefinableMaps.MapDefinable remark49Ground.B_Γ f)
    (hL : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaCellUnboundedSections.lowerRayCell C f)) :
    F (GammaOrdinaryRing.objectClass (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
        (GammaCellUnboundedSections.lowerRayCell C f) hL)) =
      F (GammaOrdinaryRing.objectClass rayChart) *
        F (GammaOrdinaryRing.objectClass
          (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n C hC)) := by
  let c := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n C hC
  let lChart := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellUnboundedSections.lowerRayCell C f) hL
  let T : (Fin (n + 1) → Values.Gamma (M := remark49Ambient.N)) →
      (Fin (n + 1) → Values.Gamma (M := remark49Ambient.N)) :=
    fun z => Fin.cons (f (Fin.tail z) * (z 0)⁻¹) (Fin.tail z)
  have hT_coord : ∀ i : Fin (n + 1),
      GammaDefinableMaps.MapDefinable remark49Ground.B_Γ (fun z => T z i) := fun i =>
    Fin.cases
      (GammaDefinableMaps.mul_definable remark49Ground.B_Γ _ _
        (GammaDefinableMaps.reindex_definable remark49Ground.B_Γ f hf Fin.succ)
        (GammaDefinableMaps.inverse_definable remark49Ground.B_Γ _
          (GammaDefinableMaps.projection_definable remark49Ground.B_Γ 0)))
      (fun j => GammaDefinableMaps.projection_definable remark49Ground.B_Γ j.succ) i
  have hT_gr : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaBijectiveRelations.graphOn lChart.support T) :=
    GammaTupleMaps.graph_definable remark49Ground.B_Γ _ hL T hT_coord
  have hbij : Set.BijOn T lChart.support (GammaOrdinaryCharts.product rayChart c).support := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [mem_product_unary_iff]
      refine ⟨?_, hz.1⟩
      change (1 : Values.Gamma (M := remark49Ambient.N)) < f (Fin.tail z) * (z 0)⁻¹
      have hmul := mul_lt_mul_right hz.2 (z 0)⁻¹
      rwa [inv_mul_cancel, mul_comm] at hmul
    · intro z₁ _ z₂ _ hEq
      have htail : Fin.tail z₁ = Fin.tail z₂ := by
        funext j
        have h := congrFun hEq j.succ
        simpa only [T, Fin.cons_succ] using h
      have h0 : z₁ 0 = z₂ 0 := by
        have h := congrFun hEq 0
        change f (Fin.tail z₁) * (z₁ 0)⁻¹ = f (Fin.tail z₂) * (z₂ 0)⁻¹ at h
        rw [htail] at h
        exact inv_injective (mul_left_cancel h)
      rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, h0, htail]
    · intro w hw
      rw [mem_product_unary_iff] at hw
      have hw0 : (1 : Values.Gamma (M := remark49Ambient.N)) < w 0 := hw.1
      refine ⟨Fin.cons (f (Fin.tail w) * (w 0)⁻¹) (Fin.tail w), ⟨hw.2, ?_⟩, ?_⟩
      · change f (Fin.tail w) * (w 0)⁻¹ < f (Fin.tail w)
        have hinv : (w 0)⁻¹ < (1 : Values.Gamma (M := remark49Ambient.N)) := by
          have h := mul_lt_mul_right hw0 (w 0)⁻¹
          rwa [mul_one, inv_mul_cancel] at h
        have hmul := mul_lt_mul_left hinv (f (Fin.tail w))
        rwa [one_mul, mul_comm] at hmul
      · funext i
        refine Fin.cases ?_ (fun j => rfl) i
        change f (Fin.tail w) * (f (Fin.tail w) * (w 0)⁻¹)⁻¹ = w 0
        rw [mul_inv, inv_inv, mul_comm (f (Fin.tail w))⁻¹, ← mul_assoc,
          mul_comm (f (Fin.tail w)), mul_inv_cancel_right]
  rw [hF lChart (GammaOrdinaryCharts.product rayChart c) T hT_gr hbij,
    GammaOrdinaryRing.class_product, map_mul]

/-- Value of a bijection-invariant homomorphism on an open band cell `bandCell C f g` with `f < g`
on `C`. -/
theorem gammaInvariant_band {F : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ}
    (hF : GammaBijInv F) {n : ℕ}
    (C : Set (Fin n → Values.Gamma (M := remark49Ambient.N)))
    (hC : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ C)
    (f g : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      Values.Gamma (M := remark49Ambient.N))
    (hf : GammaDefinableMaps.MapDefinable remark49Ground.B_Γ f)
    (hg : GammaDefinableMaps.MapDefinable remark49Ground.B_Γ g)
    (hfg : ∀ y ∈ C, f y < g y)
    (hB : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ (GammaCellSections.bandCell C f g)) :
    F (GammaOrdinaryRing.objectClass (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
        (GammaCellSections.bandCell C f g) hB)) =
      -(F (GammaOrdinaryRing.objectClass pointChart) *
        F (GammaOrdinaryRing.objectClass
          (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n C hC))) := by
  let hUf := GammaPartialCellDefinability.upperRay_definable remark49Ground.B_Γ C hC f hf
  let hGg := GammaPartialCellDefinability.graph_definable remark49Ground.B_Γ C hC g hg
  let hUg := GammaPartialCellDefinability.upperRay_definable remark49Ground.B_Γ C hC g hg
  let bCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellSections.bandCell C f g) hB
  let gCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellSections.graphCell C g) hGg
  let ugCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellUnboundedSections.upperRayCell C g) hUg
  let ufCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellUnboundedSections.upperRayCell C f) hUf
  let guCh := GammaOrdinaryCharts.union gCh ugCh
  have hdisj1 : Disjoint gCh.support ugCh.support := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact ne_of_lt h2.2 h1.2.symm
  have hdisj2 : Disjoint bCh.support guCh.support := by
    rw [Set.disjoint_left]
    rintro z h1 (h2 | h2)
    · exact ne_of_lt h1.2.2 h2.2
    · exact lt_asymm h1.2.2 h2.2
  have hun : ufCh.support = bCh.support ∪ guCh.support := by
    ext z
    simp only [ufCh, bCh, guCh, gCh, ugCh, GammaOrdinaryCharts.ofSet, GammaOrdinaryCharts.union,
      Set.mem_union, GammaCellUnboundedSections.upperRayCell, GammaCellSections.bandCell,
      GammaCellSections.graphCell, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hfz⟩
      rcases lt_trichotomy (z 0) (g (Fin.tail z)) with hlt | heq | hgt
      · exact Or.inl ⟨hy, hfz, hlt⟩
      · exact Or.inr (Or.inl ⟨hy, heq⟩)
      · exact Or.inr (Or.inr ⟨hy, hgt⟩)
    · rintro (⟨hy, hfz, _⟩ | (⟨hy, heq⟩ | ⟨hy, hgt⟩))
      · exact ⟨hy, hfz⟩
      · exact ⟨hy, heq ▸ hfg _ hy⟩
      · exact ⟨hy, (hfg _ hy).trans hgt⟩
  have h1 := ordinary_class_disjoint_union gCh ugCh guCh hdisj1 rfl
  have h2 := ordinary_class_disjoint_union bCh guCh ufCh hdisj2 hun
  have hFsum := congrArg F h2
  rw [map_add, h1, map_add] at hFsum
  have hFuf := gammaInvariant_upperRay hF C hC f hf hUf
  have hFg := gammaInvariant_graph hF C hC g hg hGg
  have hFug := gammaInvariant_upperRay hF C hC g hg hUg
  change F (GammaOrdinaryRing.objectClass ufCh) = _ at hFuf
  change F (GammaOrdinaryRing.objectClass gCh) = _ at hFg
  change F (GammaOrdinaryRing.objectClass ugCh) = _ at hFug
  linarith

/-- Value of a bijection-invariant homomorphism on a full line cell `lineCell C`. -/
theorem gammaInvariant_line {F : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ}
    (hF : GammaBijInv F) {n : ℕ}
    (C : Set (Fin n → Values.Gamma (M := remark49Ambient.N)))
    (hC : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ C)
    (hLine : GammaOrderLogic.GammaDefinable remark49Ground.B_Γ
      (GammaCellUnboundedSections.lineCell C)) :
    F (GammaOrdinaryRing.objectClass (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
        (GammaCellUnboundedSections.lineCell C) hLine)) =
      (F (GammaOrdinaryRing.objectClass pointChart) +
        2 * F (GammaOrdinaryRing.objectClass rayChart)) *
        F (GammaOrdinaryRing.objectClass
          (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n C hC)) := by
  let oneFn : (Fin n → Values.Gamma (M := remark49Ambient.N)) →
      Values.Gamma (M := remark49Ambient.N) := fun _ => 1
  have hone : GammaDefinableMaps.MapDefinable remark49Ground.B_Γ oneFn :=
    GammaDefinableMaps.constant_definable remark49Ground.B_Γ 1
      (GammaGroupNames.one_definable_base remark49Ground.B_Γ)
  let hLow := GammaPartialCellDefinability.lowerRay_definable remark49Ground.B_Γ C hC oneFn hone
  let hGr := GammaPartialCellDefinability.graph_definable remark49Ground.B_Γ C hC oneFn hone
  let hUp := GammaPartialCellDefinability.upperRay_definable remark49Ground.B_Γ C hC oneFn hone
  let lCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellUnboundedSections.lowerRayCell C oneFn) hLow
  let gCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellSections.graphCell C oneFn) hGr
  let uCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellUnboundedSections.upperRayCell C oneFn) hUp
  let lineCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
    (GammaCellUnboundedSections.lineCell C) hLine
  let guCh := GammaOrdinaryCharts.union gCh uCh
  have hdisj1 : Disjoint gCh.support uCh.support := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact ne_of_lt h2.2 h1.2.symm
  have hdisj2 : Disjoint lCh.support guCh.support := by
    rw [Set.disjoint_left]
    rintro z h1 (h2 | h2)
    · exact ne_of_lt h1.2 h2.2
    · exact lt_asymm h1.2 h2.2
  have hun : lineCh.support = lCh.support ∪ guCh.support := by
    ext z
    simp only [lineCh, lCh, guCh, gCh, uCh, GammaOrdinaryCharts.ofSet, GammaOrdinaryCharts.union,
      Set.mem_union, GammaCellUnboundedSections.lineCell, GammaCellUnboundedSections.lowerRayCell,
      GammaCellSections.graphCell, GammaCellUnboundedSections.upperRayCell, Set.mem_ofPred_eq]
    constructor
    · intro hy
      rcases lt_trichotomy (z 0) (oneFn (Fin.tail z)) with hlt | heq | hgt
      · exact Or.inl ⟨hy, hlt⟩
      · exact Or.inr (Or.inl ⟨hy, heq⟩)
      · exact Or.inr (Or.inr ⟨hy, hgt⟩)
    · rintro (⟨hy, _⟩ | (⟨hy, _⟩ | ⟨hy, _⟩)) <;> exact hy
  have h1 := ordinary_class_disjoint_union gCh uCh guCh hdisj1 rfl
  have h2 := ordinary_class_disjoint_union lCh guCh lineCh hdisj2 hun
  have hFsum := congrArg F h2
  rw [map_add, h1, map_add] at hFsum
  have hFl := gammaInvariant_lowerRay hF C hC oneFn hone hLow
  have hFg := gammaInvariant_graph hF C hC oneFn hone hGr
  have hFu := gammaInvariant_upperRay hF C hC oneFn hone hUp
  change F (GammaOrdinaryRing.objectClass lCh) = _ at hFl
  change F (GammaOrdinaryRing.objectClass gCh) = _ at hFg
  change F (GammaOrdinaryRing.objectClass uCh) = _ at hFu
  linarith

/-- Decomposition of an ordinary chart class of arity `n + 1` into its finite boundary-stack
classes. -/
theorem gammaClass_eq_sum_boundaryStacks {n : ℕ}
    (a : GammaOrdinaryCharts.Chart remark49Ground.B_Γ (n + 1))
    (P : GammaFiniteGraphPartition.FiniteGraphPartition remark49Ground.B_Γ
      (GammaFamilyBoundary.Boundary a.support)) :
    GammaOrdinaryRing.objectClass a =
      ∑ lbl : GammaBoundaryStackFamily.Label P.size,
        GammaOrdinaryRing.objectClass
          (GammaOrdinaryCharts.ofSet remark49Ground.B_Γ (n + 1)
            (GammaBoundaryStackFamily.stack a.support P lbl)
            (GammaBoundaryStackFamily.stack_definable a.support a.support_definable P lbl)) := by
  have hcov : GammaOrdinaryFinitePartitions.support Finset.univ
      (GammaBoundaryStackFamily.stack a.support P) = a.support := by
    have hu := GammaBoundaryStackCoverage.union_stacks remark49Ground.h00 a.support
      a.support_definable P
    refine Eq.trans ?_ hu.symm
    ext z
    simp [GammaOrdinaryFinitePartitions.support, GammaRVFinitePartitions.support]
  exact GammaOrdinaryFinitePartitions.class_partition Finset.univ a
    (GammaBoundaryStackFamily.stack a.support P)
    (GammaBoundaryStackFamily.stack_definable a.support a.support_definable P)
    (fun i _ j _ hij => GammaBoundaryStackDisjointness.pairwise_disjoint a.support P hij)
    hcov

/-- Two bijection-invariant ring homomorphisms `GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ`
that agree on the unit point `{1}` and the open ray `(1, ∞)` are equal. -/
theorem gammaEuler_ext_of_bijOn
    (F G : GammaOrdinaryRing.Ring remark49Ground.B_Γ →+* ℤ)
    (hF : GammaBijInv F) (hG : GammaBijInv G)
    (hp : F (GammaOrdinaryRing.objectClass pointChart) =
      G (GammaOrdinaryRing.objectClass pointChart))
    (hr : F (GammaOrdinaryRing.objectClass rayChart) =
      G (GammaOrdinaryRing.objectClass rayChart)) :
    F = G := by
  apply GammaOrdinaryRing.hom_ext remark49Ground.B_Γ
  intro n
  induction n with
  | zero =>
    intro a
    rcases Set.eq_empty_or_nonempty a.support with hem | ⟨x, hx⟩
    · rw [GammaOrdinaryRing.class_empty a hem, map_zero, map_zero]
    · have huniv : a.support = (GammaOrdinaryCharts.unit remark49Ground.B_Γ).support := by
        ext y
        simp only [GammaOrdinaryCharts.unit, GammaOrdinaryCharts.ofWeighted,
          GammaChartOperations.unit, GammaChartOperations.ofTotal, Set.mem_univ, iff_true]
        rwa [Subsingleton.elim y x]
      rw [GammaOrdinaryRing.class_iso
          (GammaOrdinaryCharts.sameSupportIso a (GammaOrdinaryCharts.unit remark49Ground.B_Γ)
            huniv),
        GammaOrdinaryRing.class_unit, map_one, map_one]
  | succ n ih =>
    intro a
    obtain ⟨P⟩ := GammaFiniteGraphPartition.exists_boundaryPartition remark49Ground.h00
      remark49Ground.context.uncountable.le remark49Ground.hs remark49Ground.B_Γ
      remark49Ground.context.small_real remark49Ground.context.small_gamma
      a.support a.support_definable
    rw [gammaClass_eq_sum_boundaryStacks a P, map_sum, map_sum]
    refine Finset.sum_congr rfl fun lbl _ => ?_
    let hC := GammaBoundaryStackFamily.base_definable a.support a.support_definable P lbl
    let cCh := GammaOrdinaryCharts.ofSet remark49Ground.B_Γ n
      (GammaBoundaryStackFamily.base a.support P lbl) hC
    have hih : F (GammaOrdinaryRing.objectClass cCh) = G (GammaOrdinaryRing.objectClass cCh) :=
      ih cCh
    rcases lbl with i | (⟨i, j⟩ | (i | (i | u)))
    · dsimp only [GammaBoundaryStackFamily.stack, GammaBoundaryStackFamily.shape]
      rw [gammaInvariant_graph hF _ hC _ (GammaGraphPartitionEndpoints.endpoint_definable P i),
        gammaInvariant_graph hG _ hC _ (GammaGraphPartitionEndpoints.endpoint_definable P i),
        hp, hih]
    · dsimp only [GammaBoundaryStackFamily.stack, GammaBoundaryStackFamily.shape]
      have hlt : ∀ y ∈ GammaBoundaryStackFamily.base a.support P (.inr (.inl (i, j))),
          GammaGraphPartitionEndpoints.endpoint P i y <
            GammaGraphPartitionEndpoints.endpoint P j y := fun _ hy => hy.1.2
      rw [gammaInvariant_band hF _ hC _ _
          (GammaGraphPartitionEndpoints.endpoint_definable P i)
          (GammaGraphPartitionEndpoints.endpoint_definable P j) hlt,
        gammaInvariant_band hG _ hC _ _
          (GammaGraphPartitionEndpoints.endpoint_definable P i)
          (GammaGraphPartitionEndpoints.endpoint_definable P j) hlt,
        hp, hih]
    · dsimp only [GammaBoundaryStackFamily.stack, GammaBoundaryStackFamily.shape]
      rw [gammaInvariant_upperRay hF _ hC _ (GammaGraphPartitionEndpoints.endpoint_definable P i),
        gammaInvariant_upperRay hG _ hC _ (GammaGraphPartitionEndpoints.endpoint_definable P i),
        hr, hih]
    · dsimp only [GammaBoundaryStackFamily.stack, GammaBoundaryStackFamily.shape]
      rw [gammaInvariant_lowerRay hF _ hC _ (GammaGraphPartitionEndpoints.endpoint_definable P i),
        gammaInvariant_lowerRay hG _ hC _ (GammaGraphPartitionEndpoints.endpoint_definable P i),
        hr, hih]
    · dsimp only [GammaBoundaryStackFamily.stack, GammaBoundaryStackFamily.shape]
      rw [gammaInvariant_line hF _ hC, gammaInvariant_line hG _ hC, hp, hr, hih]

/-! ### Part 4: Point and ray computations on both sides -/

theorem tGammaFinToTGamma_of_class {k : ℕ} (U : TGammaFin k) :
    tGammaFinToTGamma (SemiringGroupification.of KPlusTGammaFinStar (tGammaFinClass U)) =
      SemiringGroupification.of KPlusTGammaStar (tGammaClass U.obj) := by
  unfold tGammaFinToTGamma
  rw [SemiringGroupification.map_of]
  congr 1
  unfold tGammaFinToTGammaPlus tGammaFinClass
  exact MvPolynomial.eval₂Hom_X' _ _ _

/-- The signed pullback of the unit point `{1}` is twice the signed unit point in `K TΓ[*]`. -/
theorem signedPullback_point :
    signedPullbackRingHom (GammaOrdinaryRing.objectClass pointChart) =
      2 * SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
          (TConvexIntegral.tGammaDefinable_singleton _)) := by
  rw [signedPullback_class pointChart]
  let hpt := realTraceGammaSet_definable
    (Section3GammaCodeBridge.native remark49Ground.hc pointChart.support
      pointChart.support_definable)
  have hker := realPuiseuxGammaToUnsigned_ker_eq_pair
  have hset : realTraceGammaSet pointChart.support =
      {fun _ : Fin 1 => (1 : RealPuiseuxGamma),
        fun _ : Fin 1 => realPuiseuxSignedVal (-1)} := by
    ext g
    simp only [realTraceGammaSet, pointChart, GammaOrdinaryCharts.ofSet, pointSet,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · intro hg
      have h0 : signedGammaToAmbient (g 0) = 1 := congrFun hg 0
      have hu : g 0 ∈ (realPuiseuxGammaToUnsigned.ker : Set RealPuiseuxGamma) :=
        (signedGamma_eq_one_iff (g 0)).mp h0
      rw [hker.1] at hu
      rcases hu with h1 | hm
      · left; funext i; rw [Subsingleton.elim i 0, h1]
      · right; funext i; rw [Subsingleton.elim i 0, hm]
    · rintro (rfl | rfl)
      · funext i
        exact (signedGamma_eq_one_iff 1).mpr (map_one _)
      · funext i
        have hm : realPuiseuxSignedVal (-1) ∈
            (realPuiseuxGammaToUnsigned.ker : Set RealPuiseuxGamma) := by
          rw [hker.1]
          exact Or.inr rfl
        exact (signedGamma_eq_one_iff _).mpr hm
  have h1_mem : (fun _ : Fin 1 => (1 : RealPuiseuxGamma)) ∈
      realTraceGammaSet pointChart.support := by
    rw [hset]; exact Or.inl rfl
  have hm_mem : (fun _ : Fin 1 => realPuiseuxSignedVal (-1)) ∈
      realTraceGammaSet pointChart.support := by
    rw [hset]; exact Or.inr rfl
  have hne_fun : (fun _ : Fin 1 => realPuiseuxSignedVal (-1)) ≠
      (fun _ : Fin 1 => (1 : RealPuiseuxGamma)) := fun h => hker.2 (congrFun h 0)
  let eBool : Bool ≃ (tGammaSingle (realTraceGammaSet pointChart.support) hpt).Points :=
    { toFun := fun b => if b then ⟨PUnit.unit, ⟨fun _ => 1, h1_mem⟩⟩
        else ⟨PUnit.unit, ⟨fun _ => realPuiseuxSignedVal (-1), hm_mem⟩⟩
      invFun := fun p => decide (p.2.val = fun _ => 1)
      left_inv := fun b => by
        cases b
        · simp [hne_fun]
        · simp
      right_inv := fun p => by
        rcases p with ⟨⟨⟩, ⟨g, hg⟩⟩
        have hg' : g ∈ realTraceGammaSet pointChart.support := hg
        have hgm : g = (fun _ => 1) ∨ g = (fun _ => realPuiseuxSignedVal (-1)) := by
          rw [hset] at hg'; exact hg'
        rcases hgm with rfl | rfl
        · simp
        · simp [hne_fun] }
  let eUnit : Unit ≃
      (tGammaSingle ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
        (TConvexIntegral.tGammaDefinable_singleton _)).Points :=
    { toFun := fun _ => ⟨PUnit.unit, ⟨fun _ => 1, rfl⟩⟩
      invFun := fun _ => ()
      left_inv := fun u => Subsingleton.elim _ _
      right_inv := fun ⟨⟨⟩, ⟨g, hg⟩⟩ => by
        have h : g = fun _ => 1 := hg
        subst h; rfl }
  let Upair : TGammaFin 1 :=
    ⟨tGammaSingle (realTraceGammaSet pointChart.support) hpt, Finite.of_equiv Bool eBool⟩
  let Uone : TGammaFin 1 :=
    ⟨tGammaSingle ({fun _ : Fin 1 => (1 : RealPuiseuxGamma)})
      (TConvexIntegral.tGammaDefinable_singleton _), Finite.of_equiv Unit eUnit⟩
  have hcard_pair : Nat.card Upair.obj.Points = 2 := by
    rw [Nat.card_congr eBool.symm, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcard_one : Nat.card Uone.obj.Points = 1 := by
    rw [Nat.card_congr eUnit.symm, Nat.card_eq_fintype_card, Fintype.card_unit]
  have hfin_eq : SemiringGroupification.of KPlusTGammaFinStar (tGammaFinClass Upair) =
      2 * SemiringGroupification.of KPlusTGammaFinStar (tGammaFinClass Uone) := by
    apply kTGammaFinStarEquivPoly.injective
    rw [map_mul, map_ofNat, kTGammaFinStarEquivPoly_of Upair, kTGammaFinStarEquivPoly_of Uone,
      hcard_pair, hcard_one]
    simp [map_ofNat]
  have hmap := congrArg tGammaFinToTGamma hfin_eq
  rw [map_mul, map_ofNat, tGammaFinToTGamma_of_class, tGammaFinToTGamma_of_class] at hmap
  exact hmap

/-- The signed pullback of the open ray `(1, ∞)` is the signed maximal ideal values in
`K TΓ[*]`. -/
theorem signedPullback_ray :
    signedPullbackRingHom (GammaOrdinaryRing.objectClass rayChart) =
      SemiringGroupification.of KPlusTGammaStar
        (tGammaPieceClass realPuiseuxIdealValues tGammaDefinable_realPuiseuxIdealValues) := by
  rw [signedPullback_class rayChart]
  congr 1
  have hset : realTraceGammaSet rayChart.support = realPuiseuxIdealValues := by
    ext g
    exact signedGamma_one_lt_iff (g 0)
  have heq_obj : ∀ {D₁ D₂ : Set (Fin 1 → RealPuiseuxGamma)}
      (h₁ : TGammaDefinable D₁) (h₂ : TGammaDefinable D₂),
      D₁ = D₂ → tGammaPieceClass D₁ h₁ = tGammaPieceClass D₂ h₂ := by
    rintro D₁ _ h₁ h₂ rfl
    rfl
  exact heq_obj _ _ hset

/-- Value of `eval₂ e` on the unit point `{1}`. -/
theorem eval₂_point (e : EulerKind) :
    eval₂ e (GammaOrdinaryRing.objectClass pointChart) = 2 := by
  unfold eval₂
  rw [GammaOrdinaryEulerEvaluation.evaluation_class]
  have hi : GammaIteratedIntegral.integrateAll remark49Ground.h00
      remark49Ground.context.uncountable.le remark49Ground.hs remark49Ground.B_Γ
      remark49Ground.context.small_real remark49Ground.context.small_gamma e 1
      (GammaIndicators.indicatorFamily remark49Ground.B_Γ pointChart.support
        pointChart.support_definable) = 1 := by
    apply GammaPointFamilies.integrateAll_singleton remark49Ground.h00
      remark49Ground.context.uncountable.le remark49Ground.hs remark49Ground.B_Γ
      remark49Ground.context.small_real remark49Ground.context.small_gamma e 1 _
      (fun _ : Fin 1 => (1 : Values.Gamma (M := remark49Ambient.N))) 1
    intro z
    by_cases hz : z = (fun _ : Fin 1 => (1 : Values.Gamma (M := remark49Ambient.N))) <;>
      simp [GammaIndicators.indicatorFamily, pointChart, GammaOrdinaryCharts.ofSet, pointSet, hz]
  rw [hi]
  norm_num

/-- Value of `eval₂ e` on the open ray `(1, ∞)`. -/
theorem eval₂_ray (e : EulerKind) :
    eval₂ e (GammaOrdinaryRing.objectClass rayChart) = 2 * e.rayValue := by
  unfold eval₂
  rw [GammaOrdinaryEulerEvaluation.evaluation_class]
  have hi := GammaCounterweightedRay.positiveRay_integral remark49Ground.h00
    remark49Ground.context.uncountable.le remark49Ground.hs remark49Ground.B_Γ
    remark49Ground.context.small_real remark49Ground.context.small_gamma e
  change GammaIteratedIntegral.integrateAll remark49Ground.h00
      remark49Ground.context.uncountable.le remark49Ground.hs remark49Ground.B_Γ
      remark49Ground.context.small_real remark49Ground.context.small_gamma e 1
      (GammaIndicators.indicatorFamily remark49Ground.B_Γ GammaCounterweightedRay.positiveRay
        (GammaCounterweightedRay.positiveRay_definable remark49Ground.B_Γ)) * (2 : ℤ) ^ 1 = _
  rw [hi]
  ring

/-- Equality of ring homomorphisms `T.tGammaChi* ∘ signedPullbackRingHom = eval₂ *` on the
ordinary value-group chart ring, for both bounded and geometric Euler characteristics. -/
theorem signedGammaEuler_eq_eval₂ (T : RealPuiseuxTGammaAndPsiData) :
    T.tGammaChiB.comp signedPullbackRingHom = eval₂ EulerKind.bounded ∧
    T.tGammaChiG.comp signedPullbackRingHom = eval₂ EulerKind.geometric := by
  constructor
  · apply gammaEuler_ext_of_bijOn _ _
      (gammaInvariant_of_signedPullback T.tGammaChiB)
      (gammaInvariant_eval₂ EulerKind.bounded)
    · rw [RingHom.comp_apply, signedPullback_point, map_mul, map_ofNat, T.tGammaChiB_unit,
        eval₂_point]
      norm_num
    · rw [RingHom.comp_apply, signedPullback_ray, T.tGammaChiB_ideal, eval₂_ray]
      rfl
  · apply gammaEuler_ext_of_bijOn _ _
      (gammaInvariant_of_signedPullback T.tGammaChiG)
      (gammaInvariant_eval₂ EulerKind.geometric)
    · rw [RingHom.comp_apply, signedPullback_point, map_mul, map_ofNat, T.tGammaChiG_unit,
        eval₂_point]
      norm_num
    · rw [RingHom.comp_apply, signedPullback_ray, T.tGammaChiG_ideal, eval₂_ray]
      rfl

/-! ### Part 5: Grading factor `2^l` on `GammaOrdinaryGrading.gradedPiece` -/

/-- `eval₂ e` factors through `GammaOrdinaryGrading.coaction` and `Retraction.chartChi`. -/
theorem eval₂_eq_chartChi_comp_coaction (e : EulerKind) :
    eval₂ e =
      (Polynomial.evalRingHom (2 : ℤ)).comp
        ((Polynomial.mapRingHom (Retraction.chartChi remark49Ground e)).comp
          (GammaOrdinaryGrading.coaction remark49Ground.B_Γ)) := by
  apply GammaOrdinaryRing.hom_ext remark49Ground.B_Γ
  intro n a
  change eval₂ e (GammaOrdinaryRing.objectClass a) =
    Polynomial.eval (2 : ℤ)
      ((GammaOrdinaryGrading.coaction remark49Ground.B_Γ (GammaOrdinaryRing.objectClass a)).map
        (Retraction.chartChi remark49Ground e))
  rw [GammaOrdinaryGrading.coaction_class, Polynomial.map_monomial, Polynomial.eval_monomial]
  unfold eval₂ Retraction.chartChi
  rw [GammaOrdinaryEulerEvaluation.evaluation_class,
    GammaOrdinaryEulerEvaluation.evaluation_class, one_pow, mul_one]

/-- On the degree-`l` graded piece of the ordinary chart ring, `eval₂ e` equals
`2^l * Retraction.chartChi remark49Ground e`. -/
theorem eval₂_of_mem_gradedPiece (e : EulerKind) {l : ℕ}
    {z : GammaOrdinaryRing.Ring remark49Ground.B_Γ}
    (hz : z ∈ GammaOrdinaryGrading.gradedPiece remark49Ground.B_Γ l) :
    eval₂ e z = (2 : ℤ) ^ l * Retraction.chartChi remark49Ground e z := by
  rw [eval₂_eq_chartChi_comp_coaction e]
  change Polynomial.eval (2 : ℤ)
    ((GammaOrdinaryGrading.coaction remark49Ground.B_Γ z).map
      (Retraction.chartChi remark49Ground e)) = _
  change GammaOrdinaryGrading.coaction remark49Ground.B_Γ z = Polynomial.monomial l z at hz
  rw [hz, Polynomial.map_monomial, Polynomial.eval_monomial, mul_comm]

end Remark49Values

/-! ### Main Remark 4.9 value-group identities and unconditional diagram theorems -/

/-- **Value-group double-cover identities (Remark 4.9)**:
for every degree-`l` class `y ∈ K Γ_{M₀}[l]` (with `M₀ = ℝ⟨⟨t⟩⟩` over `ℝ((t))`), the bounded and
geometric Euler characteristics of its signed pullback `gammaTraceToTGamma y` equal
`2^l * chiBM M₀ hdiv₀ y` and `2^l * chiGM M₀ hdiv₀ y`. -/
theorem tGammaChi_signedPullback_of_mem_degree (T : RealPuiseuxTGammaAndPsiData)
    {l : ℕ} {y : TraceGammaGrothendieckRing M₀} (hy : y ∈ traceGammaDegreeSubgroup M₀ l) :
    T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y ∧
    T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y := by
  obtain ⟨y₀, rfl⟩ := hy
  let E := Section3GammaRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ
  let z := E.symm (Retraction.gammaDegreeHom remark49Ground l y₀)
  have hz : z ∈ GammaOrdinaryGrading.gradedPiece remark49Ground.B_Γ l :=
    Retraction.gammaEquiv_symm_degree_mem remark49Ground l y₀
  have hEz : E z = Retraction.gammaDegreeHom remark49Ground l y₀ := E.apply_symm_apply _
  obtain ⟨hB, hG⟩ := Remark49Values.signedGammaEuler_eq_eval₂ T
  have hchiB := RingHom.congr_fun (chiBM_comp_gammaTraceRingHom M₀ hdiv₀)
    (Retraction.gammaDegreeHom remark49Ground l y₀)
  have hchiG := RingHom.congr_fun (chiGM_comp_gammaTraceRingHom M₀ hdiv₀)
    (Retraction.gammaDegreeHom remark49Ground l y₀)
  constructor
  · have h1 := RingHom.congr_fun hB z
    change T.tGammaChiB (gammaTraceToTGamma (gammaTraceRingHom M₀ (E z))) =
      Remark49Values.eval₂ EulerKind.bounded z at h1
    rw [hEz] at h1
    change T.tGammaChiB (gammaTraceToTGamma
        (gammaTraceRingHom M₀ (Retraction.gammaDegreeHom remark49Ground l y₀))) =
      2 ^ l * chiBM M₀ hdiv₀
        (gammaTraceRingHom M₀ (Retraction.gammaDegreeHom remark49Ground l y₀))
    rw [h1, Remark49Values.eval₂_of_mem_gradedPiece EulerKind.bounded hz]
    rw [show chiBM M₀ hdiv₀
        (gammaTraceRingHom M₀ (Retraction.gammaDegreeHom remark49Ground l y₀)) =
        chiB remark49Ground (Retraction.gammaDegreeHom remark49Ground l y₀) from hchiB]
    rfl
  · have h1 := RingHom.congr_fun hG z
    change T.tGammaChiG (gammaTraceToTGamma (gammaTraceRingHom M₀ (E z))) =
      Remark49Values.eval₂ EulerKind.geometric z at h1
    rw [hEz] at h1
    change T.tGammaChiG (gammaTraceToTGamma
        (gammaTraceRingHom M₀ (Retraction.gammaDegreeHom remark49Ground l y₀))) =
      2 ^ l * chiGM M₀ hdiv₀
        (gammaTraceRingHom M₀ (Retraction.gammaDegreeHom remark49Ground l y₀))
    rw [h1, Remark49Values.eval₂_of_mem_gradedPiece EulerKind.geometric hz]
    rw [show chiGM M₀ hdiv₀
        (gammaTraceRingHom M₀ (Retraction.gammaDegreeHom remark49Ground l y₀)) =
        chiG remark49Ground (Retraction.gammaDegreeHom remark49Ground l y₀) from hchiG]
    rfl

/-- **Value-group double-cover identities in object-class form (Remark 4.9)**:
for every object `I ∈ Γ_{M₀}[l]` with signed pullback `I_T = traceGammaObjToTGamma I`,
`χ_b([I_T]) = 2^l χ_b([I])` and `χ_g([I_T]) = 2^l χ_g([I])`. -/
theorem remark_4_9_values (T : RealPuiseuxTGammaAndPsiData) {l : ℕ} (I : TraceGammaObj M₀ l) :
    T.tGammaChiB (SemiringGroupification.of KPlusTGammaStar
        (tGammaClass (traceGammaObjToTGamma I))) =
      2 ^ l * chiBM M₀ hdiv₀ (Algebra.GrothendieckAddGroup.of (traceGammaSemiringClass I)) ∧
    T.tGammaChiG (SemiringGroupification.of KPlusTGammaStar
        (tGammaClass (traceGammaObjToTGamma I))) =
      2 ^ l * chiGM M₀ hdiv₀ (Algebra.GrothendieckAddGroup.of (traceGammaSemiringClass I)) := by
  simpa only [gammaTraceToTGamma_class] using
    tGammaChi_signedPullback_of_mem_degree T (mem_traceGammaDegreeSubgroup_of_obj M₀ I)

/-- **Unconditional bounded right square of diagram (4.1) (Remark 4.9)**:
`E^T_b ∘ traceRVQuotToTRVQuot = reducedRESTraceToTRES ∘ E_{b,M₀}`. -/
theorem remark_4_9_right_square_bounded' (T : RealPuiseuxTGammaAndPsiData) :
    T.ETbQuot.comp traceRVQuotToTRVQuot =
      reducedRESTraceToTRES.comp (retractionBM M₀ hdiv₀) :=
  remark_4_9_right_square_bounded T fun _ _ hy =>
    (tGammaChi_signedPullback_of_mem_degree T hy).1

/-- **Unconditional geometric right square of diagram (4.1) (Remark 4.9)**:
`E^T_g ∘ traceRVQuotToTRVQuot = reducedRESTraceAffineLocToTRES ∘ E_{g,M₀}`. -/
theorem remark_4_9_right_square_geometric' (T : RealPuiseuxTGammaAndPsiData) :
    T.ETgQuot.comp traceRVQuotToTRVQuot =
      reducedRESTraceAffineLocToTRES.comp (retractionGM M₀ hdiv₀) :=
  remark_4_9_right_square_geometric T fun _ _ hy =>
    (tGammaChi_signedPullback_of_mem_degree T hy).2

/-- **Unconditional full diagram (4.1), bounded version (Remark 4.9)**:
left square, right square, and outer composite
`χ^T_b ∘ traceVFToTVF = reducedRESTraceToTRES ∘ E_{b,M₀} ∘ ∫_{M₀}`. -/
theorem remark_4_9_diagram_bounded' (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) :
    (ringIntegralT I).toRingHom.comp traceVFToTVF =
        traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom ∧
      T.ETbQuot.comp traceRVQuotToTRVQuot =
        reducedRESTraceToTRES.comp (retractionBM M₀ hdiv₀) ∧
      (chiTb I T).comp traceVFToTVF =
        reducedRESTraceToTRES.comp ((retractionBM M₀ hdiv₀).comp (traceVFIntegral M₀).toRingHom) :=
  remark_4_9_diagram_bounded I T fun _ _ hy =>
    (tGammaChi_signedPullback_of_mem_degree T hy).1

/-- **Unconditional full diagram (4.1), geometric version (Remark 4.9)**:
left square, right square, and outer composite
`χ^T_g ∘ traceVFToTVF = reducedRESTraceAffineLocToTRES ∘ E_{g,M₀} ∘ ∫_{M₀}`. -/
theorem remark_4_9_diagram_geometric' (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) :
    (ringIntegralT I).toRingHom.comp traceVFToTVF =
        traceRVQuotToTRVQuot.comp (traceVFIntegral M₀).toRingHom ∧
      T.ETgQuot.comp traceRVQuotToTRVQuot =
        reducedRESTraceAffineLocToTRES.comp (retractionGM M₀ hdiv₀) ∧
      (chiTg I T).comp traceVFToTVF =
        reducedRESTraceAffineLocToTRES.comp
          ((retractionGM M₀ hdiv₀).comp (traceVFIntegral M₀).toRingHom) :=
  remark_4_9_diagram_geometric I T fun _ _ hy =>
    (tGammaChi_signedPullback_of_mem_degree T hy).2

/-- **Unconditional diagram (4.1) extending diagram (3.1), bounded version (Remark 4.9)**:
pasting diagram (4.1) below diagram (3.1) from Section 3's `K VF_*` over `ℝ((t))` yields a
commutative pasted rectangle (left pasted square, right pasted square, and full outer composite). -/
theorem remark_4_9_extends_diagram_3_1_bounded' (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) :
    (ringIntegralT I).toRingHom.comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
        (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)).comp
          (theorem_2_4_vfIntegral remark49Ground).toRingHom ∧
      T.ETbQuot.comp (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)) =
        (reducedRESTraceToTRES.comp (reducedRESTraceQuotient M₀)).comp
          (retractionBOnQuotient remark49Ground) ∧
      (chiTb I T).comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
        (reducedRESTraceToTRES.comp (reducedRESTraceQuotient M₀)).comp
          ((retractionBOnQuotient remark49Ground).comp
            (theorem_2_4_vfIntegral remark49Ground).toRingHom) :=
  remark_4_9_extends_diagram_3_1_bounded I T fun _ _ hy =>
    (tGammaChi_signedPullback_of_mem_degree T hy).1

/-- **Unconditional diagram (4.1) extending diagram (3.1), geometric version (Remark 4.9)**:
pasting the `[𝔸]`-inverted diagram (4.1) below the geometric diagram (3.1) from Section 3's
`K VF_*` over `ℝ((t))` yields a commutative pasted rectangle (left pasted square, right pasted
square, and full outer composite). -/
theorem remark_4_9_extends_diagram_3_1_geometric' (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) :
    (ringIntegralT I).toRingHom.comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
        (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)).comp
          (theorem_2_4_vfIntegral remark49Ground).toRingHom ∧
      T.ETgQuot.comp (traceRVQuotToTRVQuot.comp (rvQuotientTraceRingHom M₀)) =
        (reducedRESTraceAffineLocToTRES.comp (reducedRESAffineLocTraceHom M₀)).comp
          (retractionGOnQuotient remark49Ground) ∧
      (chiTg I T).comp (traceVFToTVF.comp (vfTraceRingHom M₀)) =
        (reducedRESTraceAffineLocToTRES.comp (reducedRESAffineLocTraceHom M₀)).comp
          ((retractionGOnQuotient remark49Ground).comp
            (theorem_2_4_vfIntegral remark49Ground).toRingHom) :=
  remark_4_9_extends_diagram_3_1_geometric I T fun _ _ hy =>
    (tGammaChi_signedPullback_of_mem_degree T hy).2

end MotivicMilnor.Section4
