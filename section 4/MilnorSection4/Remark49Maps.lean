import MilnorSection4.ComplexPairs
import MilnorSection4.TConvexIntegral

/-!
# Section 4 · Subcategory functors and vertical ring homomorphisms of diagram (4.1)

Constructs the point embeddings, trace-to-T-convex subcategory functors, and vertical
Grothendieck ring homomorphisms comparing the Section 3 real-Puiseux trace categories
over `ℝ((t))` with the Section 4 `T`-convex categories over `ℝ⟨⟨t⟩⟩` (with all parameters
allowed), together with the residue evaluations `[G_m] ↦ -2` and `[𝔸] ↦ -1`.

## Contents

1. **Point maps**: embeddings `RealPuiseux →+* VF U`, `RealPuiseuxRV0 → RV(U)`, and the
   value-group projections from `RealPuiseuxGamma` and the unsigned value group of `puR`
   into `Γ(U)`, with injectivity, exact images (`M₀`-rational points), and compatibility
   with `rv` and `vrv`.
2. **Definability of real traces**: pullback of `ComplexPairs.interpMixedSet` along the
   real slice `(a, 0)` in `puC = puR²` and `(s, ∞)` in `RV_∞(puR)²`, establishing
   `L_T^RV`-definability of real traces of `ℝ((t))`-definable mixed sets, RV sets, value
   sets, and definable bijections.
3. **Subcategory functors**: functors `VF_{M₀} ⥤ TVF_*`, `RV_{M₀}[k] ⥤ TRV[k]`,
   `RES_{M₀}[k] ⥤ TRES[k]`, `RES[k] ⥤ TRES[k]`, and `Γ_{M₀}[l] ⥤ TΓ[l]`.
4. **Vertical ring homomorphisms and residue values**: the ring homomorphisms
   `traceVFToTVF`, `traceRVToTRV`, `traceRVQuotToTRVQuot`, `traceRESToTRES`,
   `reducedRESTraceToTRES`, `reducedRESTraceAffineLocToTRES`, and `gammaTraceToTGamma`,
   with their object-class formulas and the evaluations `[G_m] ↦ -2` and `[𝔸] ↦ -1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-- The closed Puiseux ambient model used in Remark 4.9. -/
abbrev remark49Ambient : PuiseuxAmbient := DiamondIntegral.Section8.Closed.ambient

/-- The real Laurent parameter ground `S = ℝ((t))` inside `remark49Ambient`. -/
abbrev remark49Ground : PaperGround remark49Ambient.N :=
  closedRealLaurentKummerGround.toPaperGround

/-- Abbreviation for `closedRealPuiseuxHenselianSubstructure` (`M = puR`). -/
abbrev M₀ : HenselianSubstructure remark49Ground :=
  closedRealPuiseuxHenselianSubstructure

/-- Abbreviation for `closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma`. -/
theorem hdiv₀ : M₀.HasDivisibleGamma :=
  closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma

/-! ### Part 1: Point maps from `puR` into the saturated ACVF ambient `U` -/

/-- Canonical field embedding of `ℝ⟨⟨t⟩⟩` into the valued-field sort of the ambient ACVF
model `U = DiamondIntegral.Section8.Closed.ambient.N`. -/
abbrev realVFToAmbient : RealPuiseux →+* VF remark49Ambient.N :=
  ambientRealPuiseuxHom remark49Ambient

theorem realVFToAmbient_injective : Function.Injective realVFToAmbient :=
  realVFToAmbient.injective

theorem realPuiseuxToComplexPuiseux_eq_pair (a : RealPuiseux) :
    realPuiseuxToComplexPuiseux a = pairToComplexPuiseux (a, 0) := by
  apply Subtype.ext
  ext q
  rw [pairToComplexPuiseux_coeff]
  change ((a : HahnSeries ℚ ℝ).coeff q : ℂ) =
    ((a : HahnSeries ℚ ℝ).coeff q : ℂ) +
      Complex.I * (((0 : RealPuiseux) : HahnSeries ℚ ℝ).coeff q : ℂ)
  simp

theorem realVFToAmbient_eq_complexPair (a : RealPuiseux) :
    realVFToAmbient a = ambientComplexPuiseuxHom remark49Ambient (pairToComplexPuiseux (a, 0)) := by
  rw [← realPuiseuxToComplexPuiseux_eq_pair]
  rfl

theorem mem_realPuiseuxSub_vf_iff (x : VF remark49Ambient.N) :
    x.val ∈ M₀.sub ↔ ∃ a : RealPuiseux, realVFToAmbient a = x :=
  (M₀.toTraceSubstructure.fieldBase.mem_iff x).symm

theorem range_realVFToAmbient :
    Set.range realVFToAmbient = {x : VF remark49Ambient.N | x.val ∈ M₀.sub} := by
  ext x
  exact (mem_realPuiseuxSub_vf_iff x).symm

/-- Canonical embedding `RV₀(puR) → RV_∞(puC)` sending `0 ↦ ∞` (`none`) and a nonzero leading
term `(q, c) ∈ ℚ × ℝˣ` to `some (q, (c : ℂˣ))`. -/
def realRVToComplexRV : RealPuiseuxRV0 → PuiseuxOriginal.RV
  | 0 => none
  | (t : RealPuiseuxRV) =>
      let p := realPuiseuxRVEquiv t
      some (p.1, Units.map Complex.ofRealHom.toMonoidHom p.2)

@[simp] theorem realRVToComplexRV_zero : realRVToComplexRV 0 = none := rfl

theorem rvComplexToRealPair_realRVToComplexRV (s : RealPuiseuxRV0) :
    rvComplexToRealPair (realRVToComplexRV s) = (s, 0) := by
  cases s with
  | none => rfl
  | some t =>
    dsimp only [realRVToComplexRV, rvComplexToRealPair]
    set p := realPuiseuxRVEquiv t
    have hre : (((Units.map Complex.ofRealHom.toMonoidHom p.2 : ℂˣ) : ℂ)).re = (p.2 : ℝ) := by
      simp
    have him : (((Units.map Complex.ofRealHom.toMonoidHom p.2 : ℂˣ) : ℂ)).im = 0 := by
      simp
    have hre_ne : (((Units.map Complex.ofRealHom.toMonoidHom p.2 : ℂˣ) : ℂ)).re ≠ 0 := by
      rw [hre]; exact p.2.ne_zero
    rw [dite_eq_right hre_ne, dite_eq_left him]
    have hu : Units.mk0 (((Units.map Complex.ofRealHom.toMonoidHom p.2 : ℂˣ) : ℂ)).re hre_ne =
        p.2 := Units.ext hre
    rw [hu, Prod.mk.eta, realPuiseuxRVEquiv.symm_apply_apply]
    rfl

theorem realRVToComplexRV_injective : Function.Injective realRVToComplexRV := by
  intro s₁ s₂ h
  have hp := congrArg rvComplexToRealPair h
  rw [rvComplexToRealPair_realRVToComplexRV, rvComplexToRealPair_realRVToComplexRV] at hp
  exact congrArg Prod.fst hp

theorem realRVToComplexRV_rv (a : RealPuiseux) :
    realRVToComplexRV (rv realPuiseuxValuationRing a) =
      PuiseuxOriginal.rvOfField (realPuiseuxToComplexPuiseux a) := by
  apply rvComplexToRealPair_injective
  rw [rvComplexToRealPair_realRVToComplexRV, realPuiseuxToComplexPuiseux_eq_pair,
    rvComplexToRealPair_rv_eq]
  by_cases ha : a = 0
  · subst ha
    have hlt : ¬ ((0 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop <
        ((0 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop := lt_irrefl _
    simp only [hlt, ↓reduceIte, map_zero]
  · have ha0 : (a : HahnSeries ℚ ℝ) ≠ 0 := fun h => ha (Subtype.ext h)
    have hlt : ((a : HahnSeries ℚ ℝ).orderTop) < ((0 : RealPuiseux) : HahnSeries ℚ ℝ).orderTop := by
      rw [Subfield.coe_zero, HahnSeries.orderTop_zero, ← HahnSeries.order_eq_orderTop_of_ne_zero ha0]
      exact WithTop.coe_lt_top _
    rw [ite_eq_left hlt]

/-- Canonical embedding `RV₀(puR) → RV(U)` sending `0` (RV-infinity of `puR`) to the
RV-infinity of `U`. -/
def realRVToAmbient (s : RealPuiseuxRV0) : CanonicalRV.RVSort remark49Ambient.N :=
  ComplexPairs.ambientRVOfNormal remark49Ambient (realRVToComplexRV s)

theorem realRVToAmbient_injective : Function.Injective realRVToAmbient :=
  (ComplexPairs.ambientRVOfNormal_injective remark49Ambient).comp realRVToComplexRV_injective

theorem realRVToAmbient_rv (a : RealPuiseux) :
    realRVToAmbient (rv realPuiseuxValuationRing a) =
      DiamondIntegral.Section2.rv remark49Ambient.N (realVFToAmbient a) := by
  unfold realRVToAmbient
  rw [realRVToComplexRV_rv]
  change (RealGround.ambientComplexPuiseuxRVEquiv remark49Ambient
    (PuiseuxOriginal.rvOfField (realPuiseuxToComplexPuiseux a))).val = _
  rw [RealGround.ambientComplexPuiseuxRVEquiv_rvOfField]
  rfl

theorem realRVToAmbient_zero : (realRVToAmbient 0).val = iRVZero := by
  have h := congrArg Subtype.val (realRVToAmbient_rv 0)
  rw [map_zero, map_zero, DiamondIntegral.Section2.rv_zero] at h
  exact h

theorem realRVToAmbient_eq_zero_iff (s : RealPuiseuxRV0) :
    (realRVToAmbient s).val = iRVZero ↔ s = 0 := by
  constructor
  · intro h
    apply realRVToAmbient_injective
    exact Subtype.ext (h.trans realRVToAmbient_zero.symm)
  · rintro rfl
    exact realRVToAmbient_zero

theorem realRVToAmbient_ne_zero {s : RealPuiseuxRV0} (hs : s ≠ 0) :
    (realRVToAmbient s).val ≠ iRVZero :=
  fun h => hs ((realRVToAmbient_eq_zero_iff s).mp h)

theorem realRVToAmbient_one : (realRVToAmbient 1).val = iRVOne := by
  have h := congrArg Subtype.val (realRVToAmbient_rv 1)
  rw [map_one, map_one] at h
  exact h.trans (RVCalc.rv_one (inferInstance : remark49Ambient.N ⊨ Axioms.ACVF))

theorem realRVToAmbient_eq_one_iff (s : RealPuiseuxRV0) :
    (realRVToAmbient s).val = iRVOne ↔ s = 1 := by
  constructor
  · intro h
    apply realRVToAmbient_injective
    exact Subtype.ext (h.trans realRVToAmbient_one.symm)
  · rintro rfl
    exact realRVToAmbient_one

theorem realRVToAmbient_mul (s₁ s₂ : RealPuiseuxRV0) :
    realRVToAmbient (s₁ * s₂) = realRVToAmbient s₁ * realRVToAmbient s₂ := by
  obtain ⟨a₁, rfl⟩ := rv_surjective realPuiseuxValuationRing s₁
  obtain ⟨a₂, rfl⟩ := rv_surjective realPuiseuxValuationRing s₂
  rw [← map_mul, realRVToAmbient_rv, realRVToAmbient_rv, realRVToAmbient_rv, map_mul]
  exact RVOperations.rv_mul (realVFToAmbient a₁) (realVFToAmbient a₂)

theorem mem_realPuiseuxSub_rv_iff (t : CanonicalRV.RVSort remark49Ambient.N) :
    t.val ∈ M₀.sub ↔ ∃ s : RealPuiseuxRV0, realRVToAmbient s = t := by
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := M₀.toTraceSubstructure.rv_surjective_field t ht
    obtain ⟨r, hr⟩ := a.property
    refine ⟨rv realPuiseuxValuationRing r, ?_⟩
    rw [realRVToAmbient_rv]
    change DiamondIntegral.Section2.rv remark49Ambient.N (realVFToAmbient r) = t
    have hreq : realVFToAmbient r = a.val := hr
    rw [hreq]
    exact ha
  · rintro ⟨s, rfl⟩
    obtain ⟨r, rfl⟩ := rv_surjective realPuiseuxValuationRing s
    rw [realRVToAmbient_rv]
    have hr : (realVFToAmbient r).val ∈ M₀.sub := (mem_realPuiseuxSub_vf_iff _).mpr ⟨r, rfl⟩
    exact M₀.toTraceSubstructure.sub.fun_mem Fn.rvMap ![(realVFToAmbient r).val] (fun i => by
      fin_cases i; exact hr)

theorem range_realRVToAmbient :
    Set.range realRVToAmbient = {t : CanonicalRV.RVSort remark49Ambient.N | t.val ∈ M₀.sub} := by
  ext t
  exact (mem_realPuiseuxSub_rv_iff t).symm

/-- Embed a mixed tuple `(a, s) ∈ puR^n × RV₀(puR)^r` into `VF(U)^n × RV(U)^r`. -/
def realMixedToAmbient {n r : ℕ}
    (a : Fin n → RealPuiseux) (s : Fin r → RealPuiseuxRV0) :
    (rawMixedSpace (M := remark49Ambient.N) n r).Carrier :=
  (realVFToAmbient ∘ a, realRVToAmbient ∘ s)

theorem realMixedToAmbient_injective {n r : ℕ}
    {a₁ a₂ : Fin n → RealPuiseux} {s₁ s₂ : Fin r → RealPuiseuxRV0}
    (h : realMixedToAmbient a₁ s₁ = realMixedToAmbient a₂ s₂) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact ⟨funext fun i => realVFToAmbient_injective (congrFun h1 i),
    funext fun j => realRVToAmbient_injective (congrFun h2 j)⟩

theorem mem_realPuiseuxMixedPoints_iff {n r : ℕ}
    (q : (rawMixedSpace (M := remark49Ambient.N) n r).Carrier) :
    q ∈ M₀.toTraceSubstructure.mixedPoints n r ↔
      ∃ (a : Fin n → RealPuiseux) (s : Fin r → RealPuiseuxRV0),
        realMixedToAmbient a s = q := by
  constructor
  · rintro ⟨hvf, hrv⟩
    choose a ha using fun i => (mem_realPuiseuxSub_vf_iff (q.1 i)).mp (hvf i)
    choose s hs using fun j => (mem_realPuiseuxSub_rv_iff (q.2 j)).mp (hrv j)
    exact ⟨a, s, Prod.ext (funext ha) (funext hs)⟩
  · rintro ⟨a, s, rfl⟩
    exact ⟨fun i => (mem_realPuiseuxSub_vf_iff _).mpr ⟨a i, rfl⟩,
      fun j => (mem_realPuiseuxSub_rv_iff _).mpr ⟨s j, rfl⟩⟩

theorem mem_realPuiseuxRVPoints_iff {r : ℕ}
    (t : Fin r → CanonicalRV.RVSort remark49Ambient.N) :
    t ∈ M₀.toTraceSubstructure.rvPoints r ↔
      ∃ s : Fin r → RealPuiseuxRV0, realRVToAmbient ∘ s = t := by
  constructor
  · intro ht
    choose s hs using fun j => (mem_realPuiseuxSub_rv_iff (t j)).mp (ht j)
    exact ⟨s, funext hs⟩
  · rintro ⟨s, rfl⟩
    exact fun j => (mem_realPuiseuxSub_rv_iff _).mpr ⟨s j, rfl⟩

/-! #### Value-group embeddings `O.ValueGroupˣ →* Γ(U)` and `RealPuiseuxGamma →* Γ(U)` -/

namespace Remark49Maps

private theorem realPuiseux_valuation_le_iff_ambient_gamma_ge (x y : RealPuiseux)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    realPuiseuxValuationRing.valuation x ≤ realPuiseuxValuationRing.valuation y ↔
      Trace.vfGammaOfNeZero (realVFToAmbient y) ((map_ne_zero realVFToAmbient).mpr hy) ≤
        Trace.vfGammaOfNeZero (realVFToAmbient x) ((map_ne_zero realVFToAmbient).mpr hx) := by
  let _ : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  let _ : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := PuiseuxOriginal.canonical_model_ACVF
  have hle_ord : realPuiseuxValuationRing.valuation x ≤ realPuiseuxValuationRing.valuation y ↔
      (y : HahnSeries ℚ ℝ).orderTop ≤ (x : HahnSeries ℚ ℝ).orderTop := by
    rw [← not_lt, ← not_lt, realPuiseuxValuationRing_valuation_lt_iff]
  have hord_c (r : RealPuiseux) :
      ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
        (r : HahnSeries ℚ ℝ).orderTop := by
    rw [realPuiseuxToComplexPuiseux_eq_pair, complexPuiseux_orderTop_pair]
    simp
  have hval_c : (y : HahnSeries ℚ ℝ).orderTop ≤ (x : HahnSeries ℚ ℝ).orderTop ↔
      puiseuxValuation ℂ (realPuiseuxToComplexPuiseux x) ≤
        puiseuxValuation ℂ (realPuiseuxToComplexPuiseux y) := by
    change (y : HahnSeries ℚ ℝ).orderTop ≤ (x : HahnSeries ℚ ℝ).orderTop ↔
      ((realPuiseuxToComplexPuiseux y : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop ≤
        ((realPuiseuxToComplexPuiseux x : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop
    rw [hord_c, hord_c]
  have hpred : puiseuxValuation ℂ (realPuiseuxToComplexPuiseux x) ≤
        puiseuxValuation ℂ (realPuiseuxToComplexPuiseux y) ↔
      VFValued.predV (realVFToAmbient x) (realVFToAmbient y) := by
    have htag := PuiseuxOriginal.taggedFieldEquiv_valuation
      (PuiseuxOriginal.taggedFieldEquiv.symm (realPuiseuxToComplexPuiseux x))
      (PuiseuxOriginal.taggedFieldEquiv.symm (realPuiseuxToComplexPuiseux y))
    simp only [RingEquiv.apply_symm_apply] at htag
    rw [← htag]
    exact (elementaryVFFieldHom_predV remark49Ambient.e _ _).symm
  have hgam : VFValued.predV (realVFToAmbient x) (realVFToAmbient y) ↔
      Trace.vfGammaOfNeZero (realVFToAmbient y) ((map_ne_zero realVFToAmbient).mpr hy) ≤
        Trace.vfGammaOfNeZero (realVFToAmbient x) ((map_ne_zero realVFToAmbient).mpr hx) :=
    Values.vf_pred_iff_gamma_le (realVFToAmbient x) (realVFToAmbient y)
  exact hle_ord.trans (hval_c.trans (hpred.trans hgam))

private theorem exists_unit_valuation_eq (g : realPuiseuxValuationRing.ValueGroupˣ) :
    ∃ u : RealPuiseuxˣ,
      realPuiseuxValuationRing.valuation (u : RealPuiseux) =
        (g : realPuiseuxValuationRing.ValueGroup) := by
  obtain ⟨γ, hγ⟩ := realPuiseuxGammaToUnsigned_surjective g
  obtain ⟨t, ht0, hlab⟩ := signedLabel_rep realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex (realPuiseuxGammaEquivSignedValueGroup γ)
  obtain ⟨x, rfl⟩ := rv_surjective realPuiseuxValuationRing t
  have hx0 : x ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  refine ⟨Units.mk0 x hx0, ?_⟩
  rw [Units.val_mk0, ← unsignedValue_rv,
    unsignedValue_of_signedLabel realPuiseuxValuationRing
      realPuiseuxValuationRing_isOrderConvex _ ht0, hlab]
  exact congrArg Units.val hγ

end Remark49Maps

/-- Canonical order-reversing group embedding from the unsigned value group of `puR` into
`Values.Gamma (M := U)`. -/
def unsignedGammaToAmbient :
    realPuiseuxValuationRing.ValueGroupˣ →* Values.Gamma (M := remark49Ambient.N) where
  toFun g :=
    let u := Classical.choose (Remark49Maps.exists_unit_valuation_eq g)
    Trace.vfGammaOfNeZero (realVFToAmbient u) ((map_ne_zero realVFToAmbient).mpr u.ne_zero)
  map_one' := by
    let u := Classical.choose (Remark49Maps.exists_unit_valuation_eq 1)
    have hu : realPuiseuxValuationRing.valuation (u : RealPuiseux) =
        realPuiseuxValuationRing.valuation (1 : RealPuiseux) := by
      rw [map_one]
      exact Classical.choose_spec (Remark49Maps.exists_unit_valuation_eq 1)
    have hle1 := (Remark49Maps.realPuiseux_valuation_le_iff_ambient_gamma_ge
      u 1 u.ne_zero one_ne_zero).mp hu.le
    have hle2 := (Remark49Maps.realPuiseux_valuation_le_iff_ambient_gamma_ge
      1 u one_ne_zero u.ne_zero).mp hu.ge
    have h1 : Trace.vfGammaOfNeZero (realVFToAmbient 1)
        ((map_ne_zero realVFToAmbient).mpr one_ne_zero) = 1 := by
      apply Subtype.ext
      change Values.vfValueHom (realVFToAmbient 1) = (1 : Values.Gamma (M := remark49Ambient.N)).val
      rw [map_one]
      exact Values.vf_value_one
    exact le_antisymm (hle2.trans h1.le) (h1.ge.trans hle1)
  map_mul' g₁ g₂ := by
    let u₁ := Classical.choose (Remark49Maps.exists_unit_valuation_eq g₁)
    let u₂ := Classical.choose (Remark49Maps.exists_unit_valuation_eq g₂)
    let u₁₂ := Classical.choose (Remark49Maps.exists_unit_valuation_eq (g₁ * g₂))
    have h₁ := Classical.choose_spec (Remark49Maps.exists_unit_valuation_eq g₁)
    have h₂ := Classical.choose_spec (Remark49Maps.exists_unit_valuation_eq g₂)
    have h₁₂ := Classical.choose_spec (Remark49Maps.exists_unit_valuation_eq (g₁ * g₂))
    have heq : realPuiseuxValuationRing.valuation (u₁₂ : RealPuiseux) =
        realPuiseuxValuationRing.valuation ((u₁ * u₂ : RealPuiseuxˣ) : RealPuiseux) := by
      rw [Units.val_mul, map_mul, h₁, h₂, h₁₂, Units.val_mul]
    have hle1 := (Remark49Maps.realPuiseux_valuation_le_iff_ambient_gamma_ge
      u₁₂ (u₁ * u₂) u₁₂.ne_zero (u₁ * u₂).ne_zero).mp heq.le
    have hle2 := (Remark49Maps.realPuiseux_valuation_le_iff_ambient_gamma_ge
      (u₁ * u₂) u₁₂ (u₁ * u₂).ne_zero u₁₂.ne_zero).mp heq.ge
    have hmul : Trace.vfGammaOfNeZero (realVFToAmbient ((u₁ * u₂ : RealPuiseuxˣ) : RealPuiseux))
          ((map_ne_zero realVFToAmbient).mpr (u₁ * u₂).ne_zero) =
        Trace.vfGammaOfNeZero (realVFToAmbient u₁) ((map_ne_zero realVFToAmbient).mpr u₁.ne_zero) *
        Trace.vfGammaOfNeZero (realVFToAmbient u₂) ((map_ne_zero realVFToAmbient).mpr u₂.ne_zero) := by
      apply Subtype.ext
      change Values.vfValueHom (realVFToAmbient (u₁.val * u₂.val)) =
        Values.vfValueHom (realVFToAmbient u₁.val) * Values.vfValueHom (realVFToAmbient u₂.val)
      rw [map_mul, map_mul]
    exact (le_antisymm hle2 hle1).trans hmul

theorem unsignedGammaToAmbient_apply_unit (u : RealPuiseuxˣ)
    (g : realPuiseuxValuationRing.ValueGroupˣ)
    (hg : realPuiseuxValuationRing.valuation (u : RealPuiseux) =
      (g : realPuiseuxValuationRing.ValueGroup)) :
    unsignedGammaToAmbient g =
      Trace.vfGammaOfNeZero (realVFToAmbient u) ((map_ne_zero realVFToAmbient).mpr u.ne_zero) := by
  let u₀ := Classical.choose (Remark49Maps.exists_unit_valuation_eq g)
  have hu₀ : realPuiseuxValuationRing.valuation (u₀ : RealPuiseux) =
      realPuiseuxValuationRing.valuation (u : RealPuiseux) :=
    (Classical.choose_spec (Remark49Maps.exists_unit_valuation_eq g)).trans hg.symm
  have hle1 := (Remark49Maps.realPuiseux_valuation_le_iff_ambient_gamma_ge
    u₀ u u₀.ne_zero u.ne_zero).mp hu₀.le
  have hle2 := (Remark49Maps.realPuiseux_valuation_le_iff_ambient_gamma_ge
    u u₀ u.ne_zero u₀.ne_zero).mp hu₀.ge
  exact le_antisymm hle2 hle1

theorem unsignedGammaToAmbient_le_iff (g₁ g₂ : realPuiseuxValuationRing.ValueGroupˣ) :
    g₁ ≤ g₂ ↔ unsignedGammaToAmbient g₂ ≤ unsignedGammaToAmbient g₁ := by
  obtain ⟨u₁, hu₁⟩ := Remark49Maps.exists_unit_valuation_eq g₁
  obtain ⟨u₂, hu₂⟩ := Remark49Maps.exists_unit_valuation_eq g₂
  rw [unsignedGammaToAmbient_apply_unit u₁ g₁ hu₁, unsignedGammaToAmbient_apply_unit u₂ g₂ hu₂,
    ← Units.val_le_val, ← hu₁, ← hu₂]
  exact Remark49Maps.realPuiseux_valuation_le_iff_ambient_gamma_ge u₁ u₂ u₁.ne_zero u₂.ne_zero

theorem unsignedGammaToAmbient_lt_iff (g₁ g₂ : realPuiseuxValuationRing.ValueGroupˣ) :
    g₁ < g₂ ↔ unsignedGammaToAmbient g₂ < unsignedGammaToAmbient g₁ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, unsignedGammaToAmbient_le_iff,
    unsignedGammaToAmbient_le_iff]

theorem unsignedGammaToAmbient_lt_one_iff (g : realPuiseuxValuationRing.ValueGroupˣ) :
    g < 1 ↔ 1 < unsignedGammaToAmbient g := by
  simpa only [map_one] using unsignedGammaToAmbient_lt_iff g 1

theorem unsignedGammaToAmbient_injective : Function.Injective unsignedGammaToAmbient := by
  intro g₁ g₂ h
  exact le_antisymm ((unsignedGammaToAmbient_le_iff g₁ g₂).mpr h.ge)
    ((unsignedGammaToAmbient_le_iff g₂ g₁).mpr h.le)

theorem unsignedGammaToAmbient_range :
    Set.range unsignedGammaToAmbient =
      (M₀.toTraceSubstructure.gamma : Set (Values.Gamma (M := remark49Ambient.N))) := by
  ext γ
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨u, hu⟩ := Remark49Maps.exists_unit_valuation_eq g
    rw [unsignedGammaToAmbient_apply_unit u g hu]
    let x : ambientRealPuiseuxSubfield remark49Ambient := ⟨realVFToAmbient u, ⟨u, rfl⟩⟩
    have hx : x ≠ 0 := fun h => u.ne_zero (realVFToAmbient_injective
      ((congrArg Subtype.val h).trans (map_zero realVFToAmbient).symm))
    refine ⟨Units.mk0 x hx, ?_⟩
    apply Subtype.ext
    rw [vfFieldGammaMap_val]
    rfl
  · rintro ⟨u, rfl⟩
    obtain ⟨r, hr⟩ := (u : M₀.toTraceSubstructure.field).property
    have hr0 : r ≠ 0 := by
      intro h0
      apply u.ne_zero
      apply Subtype.ext
      change ((u : M₀.toTraceSubstructure.field) : VF remark49Ambient.N) = 0
      rw [← hr, h0, map_zero]
    let ru : RealPuiseuxˣ := Units.mk0 r hr0
    have hval0 : realPuiseuxValuationRing.valuation (ru : RealPuiseux) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact ru.ne_zero
    let g : realPuiseuxValuationRing.ValueGroupˣ := Units.mk0 _ hval0
    refine ⟨g, ?_⟩
    rw [unsignedGammaToAmbient_apply_unit ru g rfl]
    apply Subtype.ext
    rw [vfFieldGammaMap_val]
    change Values.vfValueHom (realVFToAmbient r) = Values.vfValueHom (u : VF remark49Ambient.N)
    exact congrArg Values.vfValueHom hr

/-- Canonical group homomorphism from the signed value group `RealPuiseuxGamma` of `puR`
into `Values.Gamma (M := U)`, factoring through `realPuiseuxGammaToUnsigned`. -/
def signedGammaToAmbient : RealPuiseuxGamma →* Values.Gamma (M := remark49Ambient.N) :=
  unsignedGammaToAmbient.comp realPuiseuxGammaToUnsigned

theorem signedGammaToAmbient_range :
    Set.range signedGammaToAmbient =
      (M₀.toTraceSubstructure.gamma : Set (Values.Gamma (M := remark49Ambient.N))) := by
  rw [signedGammaToAmbient, MonoidHom.coe_comp, Set.range_comp,
    realPuiseuxGammaToUnsigned_surjective.range_eq, Set.image_univ, unsignedGammaToAmbient_range]

theorem signedGammaToAmbient_vrvLabel (s : RealPuiseuxRV0) (hs : s ≠ 0) :
    signedGammaToAmbient (realPuiseuxVrvLabel s) =
      Values.gammaOf (realRVToAmbient s) (realRVToAmbient_ne_zero hs) := by
  obtain ⟨r, rfl⟩ := rv_surjective realPuiseuxValuationRing s
  have hr0 : r ≠ 0 := fun h => hs (by rw [h, map_zero])
  let ru : RealPuiseuxˣ := Units.mk0 r hr0
  have hg : realPuiseuxValuationRing.valuation (ru : RealPuiseux) =
      (realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel (rv realPuiseuxValuationRing r)) :
        realPuiseuxValuationRing.ValueGroup) := by
    rw [Units.val_mk0, ← unsignedValue_rv]
    change unsignedValue realPuiseuxValuationRing (rv realPuiseuxValuationRing r) =
      ((realPuiseuxGammaEquivSignedValueGroup
        (realPuiseuxGammaEquivSignedValueGroup.symm
          (realPuiseuxSignedLabel (rv realPuiseuxValuationRing r)))).2 :
        realPuiseuxValuationRing.ValueGroup)
    rw [MulEquiv.apply_symm_apply]
    exact unsignedValue_of_signedLabel realPuiseuxValuationRing
      realPuiseuxValuationRing_isOrderConvex _ hs
  change unsignedGammaToAmbient (realPuiseuxGammaToUnsigned (realPuiseuxVrvLabel _)) = _
  rw [unsignedGammaToAmbient_apply_unit ru _ hg]
  apply Subtype.ext
  change Values.vfValueHom (realVFToAmbient r) =
    Values.vrv (realRVToAmbient (rv realPuiseuxValuationRing r))
  rw [realRVToAmbient_rv r]
  rfl

theorem unsignedGammaToAmbient_signedLabel (s : RealPuiseuxRV0) (hs : s ≠ 0) :
    unsignedGammaToAmbient (realPuiseuxSignedLabel s).2 =
      Values.gammaOf (realRVToAmbient s) (realRVToAmbient_ne_zero hs) := by
  have h := signedGammaToAmbient_vrvLabel s hs
  change unsignedGammaToAmbient
    ((realPuiseuxGammaEquivSignedValueGroup
      (realPuiseuxGammaEquivSignedValueGroup.symm (realPuiseuxSignedLabel s))).2) = _ at h
  rwa [MulEquiv.apply_symm_apply] at h

/-! ### Part 2: Definability of real traces via `ComplexPairs` -/

namespace Remark49Maps

/-- General relabeling for `SortedDefinableOver` allowing variables to be mapped either to
named parameters in `A` or to variables of a new variable family `W`. -/
theorem sortedDefinableOver_pullback_param_or_var
    {L : Language} {E : Type} {X : TCsort → Type}
    {M : SortedStructure L E X} {A : ∀ s, Set (X s)}
    {Var W : TCsort → Type} {D : Set (SortedAssignment X Var)}
    (hD : SortedDefinableOver M A D)
    (f : ∀ s, Var s → A s ⊕ W s) :
    SortedDefinableOver M A
      {x : SortedAssignment X W | (fun s i => Sum.elim Subtype.val (x s) (f s i)) ∈ D} := by
  obtain ⟨φ, hφ⟩ := hD
  let rename (s : TCsort) : A s ⊕ Var s → A s ⊕ W s := Sum.elim Sum.inl (f s)
  refine ⟨φ.relabel rename, fun x => (hφ _).trans ?_⟩
  rw [φ.realize_relabel]
  have hr : (fun s => Sum.elim Subtype.val (x s) ∘ rename s) =
      (fun s => Sum.elim Subtype.val (fun i => Sum.elim Subtype.val (x s) (f s i))) := by
    funext s i
    cases i <;> rfl
  rw [hr]

/-- Reindex `MixedVariables n (Fin r)` into the even coordinates of
`MixedVariables (2 * n) (Fin (2 * r))`, placing the zero parameter at odd coordinates. -/
def realSliceRename (n r : ℕ) :
    ∀ s : TCsort, MixedVariables (2 * n) (Fin (2 * r)) s →
      realPuiseuxOrdFullBase.carrier s ⊕ MixedVariables n (Fin r) s
  | .vf, k =>
      if k.val % 2 = 0 then Sum.inr ⟨k.val / 2, by omega⟩
      else Sum.inl ⟨(0 : RealPuiseux), Set.mem_univ _⟩
  | .rv, k =>
      if k.val % 2 = 0 then Sum.inr ⟨k.val / 2, by omega⟩
      else Sum.inl ⟨(0 : RealPuiseuxRV0), Set.mem_univ _⟩

theorem realSliceRename_eval_vf {n r : ℕ}
    (x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin r))) :
    (fun k : Fin (2 * n) =>
      Sum.elim Subtype.val (x .vf) (realSliceRename n r .vf k)) =
      vfTupleEquiv n (realPuiseuxToComplexPuiseux ∘ x .vf) := by
  funext k
  dsimp only [realSliceRename, vfTupleEquiv, Equiv.coe_fn_mk, Function.comp_apply]
  split_ifs with h
  · change x .vf ⟨k.val / 2, _⟩ =
      complexPuiseuxRe (realPuiseuxToComplexPuiseux (x .vf ⟨k.val / 2, _⟩))
    rw [realPuiseuxToComplexPuiseux_eq_pair, complexPuiseuxRe_pair]
  · change (0 : RealPuiseux) =
      complexPuiseuxIm (realPuiseuxToComplexPuiseux (x .vf ⟨k.val / 2, _⟩))
    rw [realPuiseuxToComplexPuiseux_eq_pair, complexPuiseuxIm_pair]

theorem realSliceRename_eval_rv {n r : ℕ}
    (x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin r))) :
    (fun k : Fin (2 * r) =>
      Sum.elim Subtype.val (x .rv) (realSliceRename n r .rv k)) =
      rvTupleEmbed r (realRVToComplexRV ∘ x .rv) := by
  funext k
  dsimp only [realSliceRename, rvTupleEmbed, Function.comp_apply]
  rw [rvComplexToRealPair_realRVToComplexRV]
  split_ifs <;> rfl

/-- Embed a `remark49Ground`-definable set into `closedPuiseuxPaperGround` with the same carrier. -/
def realToComplexDefSet {Q : Space LRV remark49Ambient.N}
    (D : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ Q) :
    GammaGroundDefSet closedPuiseuxPaperGround.hc closedPuiseuxPaperGround.B_Γ Q where
  carrier := D.carrier
  definable := closedRealGammaGroundDefinable_to_closedComplex Q D.definable

end Remark49Maps

/-- The real-Puiseux reading of a subset `A ⊆ VF(U)^n × RV(U)^r`, as a subset of
`SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin r))`. -/
def realTraceMixedSet {n r : ℕ}
    (A : Set (rawMixedSpace (M := remark49Ambient.N) n r).Carrier) :
    Set (SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin r))) :=
  {x | realMixedToAmbient (x .vf) (x .rv) ∈ A}

theorem realTraceMixedSet_eq_slice {n r : ℕ}
    (A : Set (rawMixedSpace (M := remark49Ambient.N) n r).Carrier) :
    realTraceMixedSet A =
      {x : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n (Fin r)) |
        (fun s i => Sum.elim Subtype.val (x s) (Remark49Maps.realSliceRename n r s i)) ∈
          interpMixedSet remark49Ambient A} := by
  ext x
  simp only [realTraceMixedSet, interpMixedSet, Set.mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨realPuiseuxToComplexPuiseux ∘ x .vf, realRVToComplexRV ∘ x .rv,
      Remark49Maps.realSliceRename_eval_vf x, Remark49Maps.realSliceRename_eval_rv x, hx⟩
  · rintro ⟨c, t, hvf, hrv, hmem⟩
    have hc : c = realPuiseuxToComplexPuiseux ∘ x .vf := by
      apply (vfTupleEquiv n).injective
      exact hvf.symm.trans (Remark49Maps.realSliceRename_eval_vf x)
    have ht : t = realRVToComplexRV ∘ x .rv :=
      rvTupleEmbed_injective r (hrv.symm.trans (Remark49Maps.realSliceRename_eval_rv x))
    subst hc; subst ht
    exact hmem

/-- Every `ℝ((t))`-definable mixed set has `L_T^RV`-definable real trace in `puR`. -/
theorem realTraceMixedSet_definable {n r : ℕ}
    (D : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawMixedSpace (M := remark49Ambient.N) n r)) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (realTraceMixedSet D.carrier) := by
  rw [realTraceMixedSet_eq_slice]
  exact Remark49Maps.sortedDefinableOver_pullback_param_or_var
    (complexDefinable_to_realDefinable remark49Ambient (Remark49Maps.realToComplexDefSet D))
    (Remark49Maps.realSliceRename n r)

theorem realTraceMixedSet_finiteFibers {n r : ℕ}
    (A : Set (rawMixedSpace (M := remark49Ambient.N) n r).Carrier)
    (hfin : ∀ a : Fin n → VF remark49Ambient.N, {t | (a, t) ∈ A}.Finite) :
    ∀ b : Fin n → RealPuiseux,
      {s : Fin r → RealPuiseuxRV0 | (b, s) ∈ mixedTuple '' realTraceMixedSet A}.Finite := by
  intro b
  have hfib := hfin (realVFToAmbient ∘ b)
  have hpre : {s : Fin r → RealPuiseuxRV0 | realMixedToAmbient b s ∈ A}.Finite := by
    refine hfib.preimage ?_
    intro s₁ _ s₂ _ h
    funext j
    exact realRVToAmbient_injective (congrFun h j)
  refine hpre.subset ?_
  rintro s ⟨x, hx, hpair⟩
  have hb : x .vf = b := congrArg Prod.fst hpair
  have hs : x .rv = s := congrArg Prod.snd hpair
  rw [← hb, ← hs]
  exact hx

/-- Canonical equivalence between `realTraceMixedSet A` and the `M₀`-trace `M₀.trace A`. -/
def realTraceMixedEquivTrace {n r : ℕ}
    (A : Set (rawMixedSpace (M := remark49Ambient.N) n r).Carrier) :
    realTraceMixedSet A ≃ M₀.toTraceSubstructure.trace A where
  toFun x := ⟨realMixedToAmbient (x.val .vf) (x.val .rv),
    ⟨x.property, (mem_realPuiseuxMixedPoints_iff _).mpr ⟨x.val .vf, x.val .rv, rfl⟩⟩⟩
  invFun y :=
    let hpts := (mem_realPuiseuxMixedPoints_iff y.val).mp y.property.2
    let a := Classical.choose hpts
    let s := Classical.choose (Classical.choose_spec hpts)
    ⟨fun sort => match sort with | .vf => a | .rv => s, by
      change realMixedToAmbient a s ∈ A
      rw [Classical.choose_spec (Classical.choose_spec hpts)]
      exact y.property.1⟩
  left_inv x := by
    apply Subtype.ext
    funext sort
    have hpts := (mem_realPuiseuxMixedPoints_iff (realMixedToAmbient (x.val .vf) (x.val .rv))).mp
      ((mem_realPuiseuxMixedPoints_iff _).mpr ⟨x.val .vf, x.val .rv, rfl⟩)
    have hpair := realMixedToAmbient_injective (Classical.choose_spec (Classical.choose_spec hpts))
    cases sort with
    | vf => exact hpair.1
    | rv => exact hpair.2
  right_inv y := by
    apply Subtype.ext
    have hpts := (mem_realPuiseuxMixedPoints_iff y.val).mp y.property.2
    exact Classical.choose_spec (Classical.choose_spec hpts)

/-- Every `ℝ((t))`-definable mixed bijection restricts to a `puR`-definable mixed bijection
between real traces. -/
def realTraceMixedBijection {n₁ r₁ n₂ r₂ : ℕ}
    {A : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawMixedSpace (M := remark49Ambient.N) n₁ r₁)}
    {B : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawMixedSpace (M := remark49Ambient.N) n₂ r₂)}
    (F : GammaGroundBijection A B) :
    ModelTransfer.MixedDefBij realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (realTraceMixedSet A.carrier) (realTraceMixedSet B.carrier) where
  equiv :=
    (realTraceMixedEquivTrace A.carrier).trans
      ((M₀.traceEquivOfMixedBijection F).trans
        (realTraceMixedEquivTrace B.carrier).symm)
  graph := by
    let F_c : GammaGroundBijection (Remark49Maps.realToComplexDefSet A)
        (Remark49Maps.realToComplexDefSet B) :=
      { map :=
          { toFun := F.map.toFun
            graph_definable :=
              closedRealGammaGroundDefinable_to_closedComplex _ F.map.graph_definable }
        bijective := F.bijective }
    have hC := (complexBijection_to_realDefBij remark49Ambient F_c).graph
    let ren : ∀ s : TCsort,
        SumVariables (MixedVariables (2 * n₁) (Fin (2 * r₁)))
          (MixedVariables (2 * n₂) (Fin (2 * r₂))) s →
        realPuiseuxOrdFullBase.carrier s ⊕
          SumVariables (MixedVariables n₁ (Fin r₁)) (MixedVariables n₂ (Fin r₂)) s := fun s w =>
      match w with
      | .inl i =>
          match Remark49Maps.realSliceRename n₁ r₁ s i with
          | .inl c => .inl c
          | .inr j => .inr (.inl j)
      | .inr i =>
          match Remark49Maps.realSliceRename n₂ r₂ s i with
          | .inl c => .inl c
          | .inr j => .inr (.inr j)
    have hpull := Remark49Maps.sortedDefinableOver_pullback_param_or_var hC ren
    unfold DefinableRelation
    convert hpull using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    set aL : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n₁ (Fin r₁)) :=
      fun s => z s ∘ Sum.inl
    set aR : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables n₂ (Fin r₂)) :=
      fun s => z s ∘ Sum.inr
    set zC : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
        (SumVariables (MixedVariables (2 * n₁) (Fin (2 * r₁)))
          (MixedVariables (2 * n₂) (Fin (2 * r₂)))) :=
      fun s i => Sum.elim Subtype.val (z s) (ren s i)
    have hL_vf : (fun i => zC .vf (.inl i)) =
        vfTupleEquiv n₁ (realPuiseuxToComplexPuiseux ∘ aL .vf) := by
      have h := Remark49Maps.realSliceRename_eval_vf aL
      rw [← h]
      funext i
      dsimp only [zC, ren]
      cases Remark49Maps.realSliceRename n₁ r₁ .vf i <;> rfl
    have hL_rv : (fun i => zC .rv (.inl i)) =
        rvTupleEmbed r₁ (realRVToComplexRV ∘ aL .rv) := by
      have h := Remark49Maps.realSliceRename_eval_rv aL
      rw [← h]
      funext i
      dsimp only [zC, ren]
      cases Remark49Maps.realSliceRename n₁ r₁ .rv i <;> rfl
    have hR_vf : (fun i => zC .vf (.inr i)) =
        vfTupleEquiv n₂ (realPuiseuxToComplexPuiseux ∘ aR .vf) := by
      have h := Remark49Maps.realSliceRename_eval_vf aR
      rw [← h]
      funext i
      dsimp only [zC, ren]
      cases Remark49Maps.realSliceRename n₂ r₂ .vf i <;> rfl
    have hR_rv : (fun i => zC .rv (.inr i)) =
        rvTupleEmbed r₂ (realRVToComplexRV ∘ aR .rv) := by
      have h := Remark49Maps.realSliceRename_eval_rv aR
      rw [← h]
      funext i
      dsimp only [zC, ren]
      cases Remark49Maps.realSliceRename n₂ r₂ .rv i <;> rfl
    change (∃ ha : aL ∈ realTraceMixedSet A.carrier,
        ((realTraceMixedEquivTrace B.carrier).symm
          (M₀.traceEquivOfMixedBijection F (realTraceMixedEquivTrace A.carrier ⟨aL, ha⟩))).val = aR) ↔
      (∃ haC : (fun s => zC s ∘ Sum.inl) ∈ interpMixedSet remark49Ambient A.carrier,
        ((complexBijection_to_realDefBij remark49Ambient F_c).equiv
          ⟨fun s => zC s ∘ Sum.inl, haC⟩).val = (fun s => zC s ∘ Sum.inr))
    have hmem_iff : aL ∈ realTraceMixedSet A.carrier ↔
        (fun s => zC s ∘ Sum.inl) ∈ interpMixedSet remark49Ambient A.carrier := by
      rw [realTraceMixedSet_eq_slice]
      have heq : (fun s => zC s ∘ Sum.inl) =
          (fun s i => Sum.elim Subtype.val (aL s) (Remark49Maps.realSliceRename n₁ r₁ s i)) := by
        funext s i
        dsimp only [zC, ren, Function.comp_apply]
        cases Remark49Maps.realSliceRename n₁ r₁ s i <;> rfl
      rw [heq]
      exact Iff.rfl
    constructor
    · rintro ⟨ha, heq⟩
      have haC : (fun s => zC s ∘ Sum.inl) ∈ interpMixedSet remark49Ambient A.carrier :=
        hmem_iff.mp ha
      refine ⟨haC, ?_⟩
      have haR : aR ∈ realTraceMixedSet B.carrier :=
        heq ▸ ((realTraceMixedEquivTrace B.carrier).symm
          (M₀.traceEquivOfMixedBijection F (realTraceMixedEquivTrace A.carrier ⟨aL, ha⟩))).property
      have hFa : (F.map ⟨realMixedToAmbient (aL .vf) (aL .rv), ha⟩).val =
          realMixedToAmbient (aR .vf) (aR .rv) := by
        have hsub : (realTraceMixedEquivTrace B.carrier).symm
            (M₀.traceEquivOfMixedBijection F (realTraceMixedEquivTrace A.carrier ⟨aL, ha⟩)) =
            ⟨aR, haR⟩ := Subtype.ext heq
        have h1 := congrArg (realTraceMixedEquivTrace B.carrier) hsub
        rw [Equiv.apply_symm_apply] at h1
        exact congrArg Subtype.val h1
      have hC_app : (ComplexPairs.interpMixedEquivTrace remark49Ambient B.carrier
          ((complexBijection_to_realDefBij remark49Ambient F_c).equiv
            ⟨fun s => zC s ∘ Sum.inl, haC⟩)).val =
          realMixedToAmbient (aR .vf) (aR .rv) := by
        change (ComplexPairs.interpMixedEquivTrace remark49Ambient B.carrier
          ((ComplexPairs.interpMixedEquivTrace remark49Ambient B.carrier).symm _)).val = _
        rw [Equiv.apply_symm_apply]
        have htr := ComplexPairs.interpMixedEquivTrace_apply remark49Ambient
          ⟨fun s => zC s ∘ Sum.inl, haC⟩
          (realPuiseuxToComplexPuiseux ∘ aL .vf) (realRVToComplexRV ∘ aL .rv) hL_vf hL_rv
        change (F_c.map ⟨(ComplexPairs.interpMixedEquivTrace remark49Ambient A.carrier
          ⟨fun s => zC s ∘ Sum.inl, haC⟩).val, _⟩).val = _
        have hsub : (⟨(ComplexPairs.interpMixedEquivTrace remark49Ambient A.carrier
            ⟨fun s => zC s ∘ Sum.inl, haC⟩).val,
            (ComplexPairs.interpMixedEquivTrace remark49Ambient A.carrier
              ⟨fun s => zC s ∘ Sum.inl, haC⟩).property.1⟩ : A) =
            ⟨realMixedToAmbient (aL .vf) (aL .rv), ha⟩ := Subtype.ext htr
        exact (congrArg (fun u : A => (F.map u).val) hsub).trans hFa
      have hR_in : (fun s => zC s ∘ Sum.inr) ∈ interpMixedSet remark49Ambient B.carrier :=
        ⟨realPuiseuxToComplexPuiseux ∘ aR .vf, realRVToComplexRV ∘ aR .rv, hR_vf, hR_rv, by
          change realMixedToAmbient (aR .vf) (aR .rv) ∈ B.carrier
          rw [← hFa]
          exact (F.map ⟨realMixedToAmbient (aL .vf) (aL .rv), ha⟩).property⟩
      have hR_tr := ComplexPairs.interpMixedEquivTrace_apply remark49Ambient
        ⟨fun s => zC s ∘ Sum.inr, hR_in⟩
        (realPuiseuxToComplexPuiseux ∘ aR .vf) (realRVToComplexRV ∘ aR .rv) hR_vf hR_rv
      exact congrArg Subtype.val ((ComplexPairs.interpMixedEquivTrace remark49Ambient B.carrier).injective
        (Subtype.ext (hC_app.trans hR_tr.symm)))
    · rintro ⟨haC, heqC⟩
      have ha : aL ∈ realTraceMixedSet A.carrier := hmem_iff.mpr haC
      refine ⟨ha, ?_⟩
      have htrL := ComplexPairs.interpMixedEquivTrace_apply remark49Ambient
        ⟨fun s => zC s ∘ Sum.inl, haC⟩
        (realPuiseuxToComplexPuiseux ∘ aL .vf) (realRVToComplexRV ∘ aL .rv) hL_vf hL_rv
      have hR_in : (fun s => zC s ∘ Sum.inr) ∈ interpMixedSet remark49Ambient B.carrier :=
        heqC ▸ ((complexBijection_to_realDefBij remark49Ambient F_c).equiv
          ⟨fun s => zC s ∘ Sum.inl, haC⟩).property
      have htrR := ComplexPairs.interpMixedEquivTrace_apply remark49Ambient
        ⟨fun s => zC s ∘ Sum.inr, hR_in⟩
        (realPuiseuxToComplexPuiseux ∘ aR .vf) (realRVToComplexRV ∘ aR .rv) hR_vf hR_rv
      have hsubC : (complexBijection_to_realDefBij remark49Ambient F_c).equiv
          ⟨fun s => zC s ∘ Sum.inl, haC⟩ = ⟨fun s => zC s ∘ Sum.inr, hR_in⟩ := Subtype.ext heqC
      have hEqTr := congrArg (ComplexPairs.interpMixedEquivTrace remark49Ambient B.carrier) hsubC
      have hFa : (F.map ⟨realMixedToAmbient (aL .vf) (aL .rv), ha⟩).val =
          realMixedToAmbient (aR .vf) (aR .rv) := by
        have h1 : (F_c.map ⟨(ComplexPairs.interpMixedEquivTrace remark49Ambient A.carrier
            ⟨fun s => zC s ∘ Sum.inl, haC⟩).val,
            (ComplexPairs.interpMixedEquivTrace remark49Ambient A.carrier
              ⟨fun s => zC s ∘ Sum.inl, haC⟩).property.1⟩).val =
            (ComplexPairs.interpMixedEquivTrace remark49Ambient B.carrier
              ⟨fun s => zC s ∘ Sum.inr, hR_in⟩).val := by
          have h2 : ((ComplexPairs.interpMixedEquivTrace remark49Ambient
              (Remark49Maps.realToComplexDefSet B).carrier)
                ((ComplexPairs.interpMixedEquivTrace remark49Ambient
                  (Remark49Maps.realToComplexDefSet B).carrier).symm
                  (((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure remark49Ambient).traceEquivOfMixedBijection F_c)
                    ((ComplexPairs.interpMixedEquivTrace remark49Ambient
                      (Remark49Maps.realToComplexDefSet A).carrier)
                      ⟨fun s => zC s ∘ Sum.inl, haC⟩)))).val =
              (ComplexPairs.interpMixedEquivTrace remark49Ambient B.carrier
                ⟨fun s => zC s ∘ Sum.inr, hR_in⟩).val :=
            congrArg Subtype.val hEqTr
          rw [Equiv.apply_symm_apply] at h2
          exact h2
        have hsub : (⟨(ComplexPairs.interpMixedEquivTrace remark49Ambient A.carrier
            ⟨fun s => zC s ∘ Sum.inl, haC⟩).val,
            (ComplexPairs.interpMixedEquivTrace remark49Ambient A.carrier
              ⟨fun s => zC s ∘ Sum.inl, haC⟩).property.1⟩ : A) =
            ⟨realMixedToAmbient (aL .vf) (aL .rv), ha⟩ := Subtype.ext htrL
        rw [← hsub]
        exact h1.trans htrR
      have haR : aR ∈ realTraceMixedSet B.carrier := by
        change realMixedToAmbient (aR .vf) (aR .rv) ∈ B.carrier
        rw [← hFa]
        exact (F.map ⟨realMixedToAmbient (aL .vf) (aL .rv), ha⟩).property
      have hback : M₀.traceEquivOfMixedBijection F (realTraceMixedEquivTrace A.carrier ⟨aL, ha⟩) =
          realTraceMixedEquivTrace B.carrier ⟨aR, haR⟩ := Subtype.ext hFa
      rw [hback, Equiv.symm_apply_apply]

/-- The real-Puiseux reading of an RV subset `A ⊆ RV(U)^r`, as a subset of `RV₀(puR)^r`. -/
def realTraceRVSet {r : ℕ} (A : Set (Fin r → CanonicalRV.RVSort remark49Ambient.N)) :
    Set (Fin r → RealPuiseuxRV0) :=
  {s | realRVToAmbient ∘ s ∈ A}

/-- Every `ℝ((t))`-definable RV set has `L_T^RV`-definable real trace in `puR`. -/
theorem realTraceRVSet_definable {r : ℕ}
    (D : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawRVSpace (M := remark49Ambient.N) r)) :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase (realTraceRVSet D.carrier) := by
  let D_mix : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawMixedSpace (M := remark49Ambient.N) 0 r) :=
    { carrier := {q | q.2 ∈ D.carrier}
      definable := by
        have hreal : (remark49Ground.S : Set remark49Ambient.N).Definable LRV
            ((rawRVSpace (M := remark49Ambient.N) r).preimage D.carrier) :=
          Trace.gammaGroundDefinable_to_real remark49Ground D.definable
        rw [Bounded.gammaGroundDefinable_B_Γ_iff_real remark49Ground]
        have hpre := hreal.preimage_comp (fun j : Fin r => (Sum.inr j : Fin 0 ⊕ Fin r))
        have hset : (rawMixedSpace (M := remark49Ambient.N) 0 r).preimage {q | q.2 ∈ D.carrier} =
            (fun g : Fin 0 ⊕ Fin r → remark49Ambient.N => g ∘ Sum.inr) ⁻¹'
              (rawRVSpace (M := remark49Ambient.N) r).preimage D.carrier := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Space.preimage]
          constructor
          · rintro ⟨⟨_, hrv⟩, hmem⟩
            exact ⟨hrv, hmem⟩
          · rintro ⟨hrv, hmem⟩
            have hvf : z ∘ Sum.inl ∈ (rawVFSpace (M := remark49Ambient.N) 0).domain :=
              ⟨Fin.elim0, funext fun i => i.elim0⟩
            exact ⟨⟨hvf, hrv⟩, hmem⟩
        change (remark49Ground.S : Set remark49Ambient.N).Definable LRV _
        rw [hset]
        exact hpre }
  have hdef := realTraceMixedSet_definable D_mix
  have hrel := hdef.pullback_relabel (W := RVVariables (Fin r))
    (fun s => match s with | .vf => Fin.elim0 | .rv => id)
  unfold isRVSet
  convert hrel using 1
  ext a
  simp only [realTraceMixedSet, realTraceRVSet, D_mix, realMixedToAmbient, Set.mem_ofPred_eq]
  rfl

/-- Canonical equivalence between `realTraceRVSet A` and the `M₀`-trace `M₀.rvTrace A`. -/
def realTraceRVEquivTrace {r : ℕ} (A : Set (Fin r → CanonicalRV.RVSort remark49Ambient.N)) :
    realTraceRVSet A ≃ M₀.toTraceSubstructure.rvTrace A where
  toFun s := ⟨realRVToAmbient ∘ s.val,
    ⟨s.property, (mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩⟩⟩
  invFun t :=
    let hpts := (mem_realPuiseuxRVPoints_iff t.val).mp t.property.2
    ⟨Classical.choose hpts, by
      change realRVToAmbient ∘ Classical.choose hpts ∈ A
      rw [Classical.choose_spec hpts]
      exact t.property.1⟩
  left_inv s := by
    apply Subtype.ext
    have hpts := (mem_realPuiseuxRVPoints_iff (realRVToAmbient ∘ s.val)).mp
      ((mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩)
    funext j
    exact realRVToAmbient_injective (congrFun (Classical.choose_spec hpts) j)
  right_inv t := by
    apply Subtype.ext
    exact Classical.choose_spec ((mem_realPuiseuxRVPoints_iff t.val).mp t.property.2)

/-- For any `ℝ((t))`-definable map `f : D → E` between RV sets, the real-Puiseux graph of
its restriction to `realTraceRVSet D.carrier` is `L_T^RV`-definable over `puR`. -/
theorem realTraceRVGraph_definable {r₁ r₂ : ℕ}
    {D : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawRVSpace (M := remark49Ambient.N) r₁)}
    {E : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawRVSpace (M := remark49Ambient.N) r₂)}
    (f : GammaGroundMap D E) :
    let g : realTraceRVSet D.carrier → Fin r₂ → RealPuiseuxRV0 := fun s =>
      (realTraceRVEquivTrace E.carrier |>.symm
        ⟨(f ⟨realRVToAmbient ∘ s.val, s.property⟩).val,
          (f ⟨realRVToAmbient ∘ s.val, s.property⟩).property,
          M₀.map_rv_mem_trace f ⟨realRVToAmbient ∘ s.val, s.property⟩
            ((mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩)⟩).val
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier (rvGraph g) := by
  intro g
  let G_rv : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawRVSpace (M := remark49Ambient.N) (r₁ + r₂)) :=
    { carrier := {t | ∃ a : D, a.val = t ∘ Fin.castAdd r₂ ∧ (f a).val = t ∘ Fin.natAdd r₁}
      definable := by
        have hreal : (remark49Ground.S : Set remark49Ambient.N).Definable LRV
            (((rawRVSpace (M := remark49Ambient.N) r₁).prod
              (rawRVSpace (M := remark49Ambient.N) r₂)).preimage
              {z | ∃ a : D, a.val = z.1 ∧ (f a).val = z.2}) :=
          Trace.gammaGroundDefinable_to_real remark49Ground f.graph_definable
        rw [Bounded.gammaGroundDefinable_B_Γ_iff_real remark49Ground]
        have hpre := hreal.preimage_comp finSumFinEquiv
        have hset : (rawRVSpace (M := remark49Ambient.N) (r₁ + r₂)).preimage
            {t | ∃ a : D, a.val = t ∘ Fin.castAdd r₂ ∧ (f a).val = t ∘ Fin.natAdd r₁} =
            (fun g : Fin (r₁ + r₂) → remark49Ambient.N => g ∘ finSumFinEquiv) ⁻¹'
              ((rawRVSpace (M := remark49Ambient.N) r₁).prod
                (rawRVSpace (M := remark49Ambient.N) r₂)).preimage
                {z | ∃ a : D, a.val = z.1 ∧ (f a).val = z.2} := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Space.preimage]
          constructor
          · rintro ⟨hdom, a, ha1, ha2⟩
            obtain ⟨t, ht⟩ := hdom
            have htdec : (rawRVSpace (M := remark49Ambient.N) (r₁ + r₂)).decode ⟨z, ⟨t, ht⟩⟩ = t :=
              rvValues_injective ((Classical.choose_spec (⟨t, ht⟩ : z ∈ Set.range rvValues)).trans ht.symm)
            have h1 : (z ∘ finSumFinEquiv) ∘ Sum.inl ∈ (rawRVSpace (M := remark49Ambient.N) r₁).domain :=
              ⟨t ∘ Fin.castAdd r₂, by
                funext i; exact congrFun ht (Fin.castAdd r₂ i)⟩
            have h2 : (z ∘ finSumFinEquiv) ∘ Sum.inr ∈ (rawRVSpace (M := remark49Ambient.N) r₂).domain :=
              ⟨t ∘ Fin.natAdd r₁, by
                funext j; exact congrFun ht (Fin.natAdd r₁ j)⟩
            have hd1 : (rawRVSpace (M := remark49Ambient.N) r₁).decode ⟨(z ∘ finSumFinEquiv) ∘ Sum.inl, h1⟩ =
                t ∘ Fin.castAdd r₂ := by
              apply rvValues_injective
              funext i
              exact (congrFun (Classical.choose_spec h1) i).trans (congrFun ht (Fin.castAdd r₂ i)).symm
            have hd2 : (rawRVSpace (M := remark49Ambient.N) r₂).decode ⟨(z ∘ finSumFinEquiv) ∘ Sum.inr, h2⟩ =
                t ∘ Fin.natAdd r₁ := by
              apply rvValues_injective
              funext j
              exact (congrFun (Classical.choose_spec h2) j).trans (congrFun ht (Fin.natAdd r₁ j)).symm
            refine ⟨⟨h1, h2⟩, a, ?_, ?_⟩
            · rw [ha1, htdec]; exact hd1.symm
            · rw [ha2, htdec]; exact hd2.symm
          · rintro ⟨⟨h1, h2⟩, a, ha1, ha2⟩
            obtain ⟨t₁, ht₁⟩ := h1
            obtain ⟨t₂, ht₂⟩ := h2
            let t : Fin (r₁ + r₂) → CanonicalRV.RVSort remark49Ambient.N :=
              Fin.addCases t₁ t₂
            have ht : rvValues t = z := by
              funext k
              refine Fin.addCases (fun i => ?_) (fun j => ?_) k
              · change (t (Fin.castAdd r₂ i)).val = z (Fin.castAdd r₂ i)
                simp only [t, Fin.addCases_left]
                exact congrFun ht₁ i
              · change (t (Fin.natAdd r₁ j)).val = z (Fin.natAdd r₁ j)
                simp only [t, Fin.addCases_right]
                exact congrFun ht₂ j
            have hdom : z ∈ (rawRVSpace (M := remark49Ambient.N) (r₁ + r₂)).domain := ⟨t, ht⟩
            have htdec : (rawRVSpace (M := remark49Ambient.N) (r₁ + r₂)).decode ⟨z, hdom⟩ = t :=
              rvValues_injective ((Classical.choose_spec hdom).trans ht.symm)
            have hd1 : (rawRVSpace (M := remark49Ambient.N) r₁).decode ⟨(z ∘ finSumFinEquiv) ∘ Sum.inl, ⟨t₁, ht₁⟩⟩ =
                t₁ :=
              rvValues_injective ((Classical.choose_spec (⟨t₁, ht₁⟩ : _ ∈ Set.range rvValues)).trans ht₁.symm)
            have hd2 : (rawRVSpace (M := remark49Ambient.N) r₂).decode ⟨(z ∘ finSumFinEquiv) ∘ Sum.inr, ⟨t₂, ht₂⟩⟩ =
                t₂ :=
              rvValues_injective ((Classical.choose_spec (⟨t₂, ht₂⟩ : _ ∈ Set.range rvValues)).trans ht₂.symm)
            refine ⟨hdom, a, ?_, ?_⟩
            · rw [ha1, htdec]
              change (rawRVSpace (M := remark49Ambient.N) r₁).decode ⟨(z ∘ finSumFinEquiv) ∘ Sum.inl, ⟨t₁, ht₁⟩⟩ =
                t ∘ Fin.castAdd r₂
              rw [hd1]; funext i; simp only [Function.comp_apply, t, Fin.addCases_left]
            · rw [ha2, htdec]
              change (rawRVSpace (M := remark49Ambient.N) r₂).decode ⟨(z ∘ finSumFinEquiv) ∘ Sum.inr, ⟨t₂, ht₂⟩⟩ =
                t ∘ Fin.natAdd r₁
              rw [hd2]; funext j; simp only [Function.comp_apply, t, Fin.addCases_right]
        change (remark49Ground.S : Set remark49Ambient.N).Definable LRV _
        rw [hset]
        exact hpre }
  have hdef := realTraceRVSet_definable G_rv
  have hrel := hdef.pullback_relabel (W := RVVariables (Fin r₁ ⊕ Fin r₂))
    (fun s => match s with | .vf => PEmpty.elim | .rv => finSumFinEquiv.symm)
  convert hrel using 1
  ext a
  simp only [rvGraph, realTraceRVSet, G_rv, Set.mem_ofPred_eq]
  have hfg : ∀ s : realTraceRVSet D.carrier,
      realRVToAmbient ∘ g s = (f ⟨realRVToAmbient ∘ s.val, s.property⟩).val := fun s =>
    congrArg Subtype.val ((realTraceRVEquivTrace E.carrier).apply_symm_apply _)
  constructor
  · rintro ⟨s, hs1, hs2⟩
    refine ⟨⟨realRVToAmbient ∘ s.val, s.property⟩, ?_, ?_⟩
    · funext i
      change realRVToAmbient (s.val i) =
        realRVToAmbient (a .rv (finSumFinEquiv.symm (Fin.castAdd r₂ i)))
      have h1 : finSumFinEquiv.symm (Fin.castAdd r₂ i) = Sum.inl i :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [h1]
      exact congrArg realRVToAmbient (congrFun hs1 i)
    · rw [← hfg s]
      funext j
      change realRVToAmbient (g s j) =
        realRVToAmbient (a .rv (finSumFinEquiv.symm (Fin.natAdd r₁ j)))
      have h2 : finSumFinEquiv.symm (Fin.natAdd r₁ j) = Sum.inr j :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [h2]
      exact congrArg realRVToAmbient (congrFun hs2 j)
  · rintro ⟨d, hd1, hd2⟩
    have hd1' : d.val = realRVToAmbient ∘ (a .rv ∘ Sum.inl) := by
      rw [hd1]; funext i
      have h1 : finSumFinEquiv.symm (Fin.castAdd r₂ i) = Sum.inl i :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      simp [h1]
    have hd2' : (f d).val = realRVToAmbient ∘ (a .rv ∘ Sum.inr) := by
      rw [hd2]; funext j
      have h2 : finSumFinEquiv.symm (Fin.natAdd r₁ j) = Sum.inr j :=
        finSumFinEquiv.symm_apply_eq.mpr rfl
      simp [h2]
    have hmem : a .rv ∘ Sum.inl ∈ realTraceRVSet D.carrier := by
      change realRVToAmbient ∘ (a .rv ∘ Sum.inl) ∈ D.carrier
      rw [← hd1']
      exact d.property
    refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, ?_⟩
    funext j
    apply realRVToAmbient_injective
    have hsub : (⟨realRVToAmbient ∘ (a .rv ∘ Sum.inl), hmem⟩ : D) = d := Subtype.ext hd1'.symm
    exact (congrFun (hfg ⟨a .rv ∘ Sum.inl, hmem⟩) j).trans
      ((congrArg (fun u : D => (f u).val j) hsub).trans (congrFun hd2' j))

/-- The preimage `I_T ⊆ RealPuiseuxGamma^l` of a value-group set `I ⊆ Γ(U)^l` under
`signedGammaToAmbient`. -/
def realTraceGammaSet {l : ℕ} (I : Set (Fin l → Values.Gamma (M := remark49Ambient.N))) :
    Set (Fin l → RealPuiseuxGamma) :=
  {g | signedGammaToAmbient ∘ g ∈ I}

theorem tGammaSharp_realTraceGammaSet {l : ℕ}
    (I : Set (Fin l → Values.Gamma (M := remark49Ambient.N))) :
    tGammaSharp (realTraceGammaSet I) =
      realTraceRVSet {t : Fin l → CanonicalRV.RVSort remark49Ambient.N |
        ∃ hnz : ∀ i, (t i).val ≠ iRVZero, (fun i => Values.gammaOf (t i) (hnz i)) ∈ I} := by
  ext s
  simp only [tGammaSharp, realTraceGammaSet, realTraceRVSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hg⟩
    refine ⟨fun i => realRVToAmbient_ne_zero (hs i), ?_⟩
    convert hg using 1
    funext i
    exact (signedGammaToAmbient_vrvLabel (s i) (hs i)).symm
  · rintro ⟨hnz, hg⟩
    have hs : ∀ i, s i ≠ 0 := fun i h => hnz i ((realRVToAmbient_eq_zero_iff _).mpr h)
    refine ⟨hs, ?_⟩
    convert hg using 1
    funext i
    exact signedGammaToAmbient_vrvLabel (s i) (hs i)

/-- Every `ℝ((t))`-definable value-group piece `D ⊆ Γ(U)^l` has `TGammaDefinable` preimage
`D_T ⊆ RealPuiseuxGamma^l`. -/
theorem realTraceGammaSet_definable {l : ℕ}
    (D : GammaGroundGammaPiece remark49Ground.hc remark49Ground.B_Γ l) :
    TGammaDefinable (realTraceGammaSet D.carrier) := by
  unfold TGammaDefinable
  rw [tGammaSharp_realTraceGammaSet]
  have heq : {t : Fin l → CanonicalRV.RVSort remark49Ambient.N |
      ∃ hnz : ∀ i, (t i).val ≠ iRVZero, (fun i => Values.gammaOf (t i) (hnz i)) ∈ D.carrier} =
      (gammaGroundGammaRVCodeLift D).domain.carrier := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnz, hD⟩
      let raw : (Fin l × Fin 1) → remark49Ambient.N := fun ij => (t ij.1).val
      have hdom : raw ∈ ((volumeGammaSpace remark49Ground.hc).power (Fin l)).domain := fun i =>
        ⟨(t i).property, hnz i⟩
      have hdec : ((volumeGammaSpace remark49Ground.hc).power (Fin l)).decode ⟨raw, hdom⟩ =
          fun i => Values.gammaOf (t i) (hnz i) := by
        funext i
        apply Subtype.ext
        rfl
      have hmem : (⟨raw, hdom⟩ : ((volumeGammaSpace remark49Ground.hc).power (Fin l)).domain) ∈
          (gammaGroundCodePreimage D).carrier := by
        change ((volumeGammaSpace remark49Ground.hc).power (Fin l)).decode ⟨raw, hdom⟩ ∈ D.carrier
        rw [hdec]
        exact hD
      exact ⟨⟨⟨raw, hdom⟩, hmem⟩, rfl⟩
    · rintro ⟨c, hc⟩
      have hnz : ∀ i, (t i).val ≠ iRVZero := fun i => by
        rw [← hc]
        exact (c.val.property i).2
      refine ⟨hnz, ?_⟩
      have hdec : (fun i => Values.gammaOf (t i) (hnz i)) =
          ((volumeGammaSpace remark49Ground.hc).power (Fin l)).decode c.val := by
        funext i
        apply Subtype.ext
        change Values.vrv (t i) = Values.vrv ⟨c.val.val (i, (0 : Fin 1)), (c.val.property i).1⟩
        congr 1
        apply Subtype.ext
        rw [← hc]
        rfl
      rw [hdec]
      exact c.property
  rw [heq]
  exact realTraceRVSet_definable (gammaGroundGammaRVCodeLift D).domain

namespace Remark49Maps

/-- Same-sign relation on `Fin l ⊕ Fin l → RealPuiseuxGamma`: every coordinate `a` has the
same sign on the left and right halves. -/
theorem tGammaDefinable_sameSign (l : ℕ) :
    TGammaDefinable {w : Fin l ⊕ Fin l → RealPuiseuxGamma |
      ∀ a : Fin l, (realPuiseuxGammaEquivSignedValueGroup (w (.inl a))).1 =
        (realPuiseuxGammaEquivSignedValueGroup (w (.inr a))).1} := by
  letI := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let S := realPuiseuxOrdFullBase
  let W := RVVariables (Fin l ⊕ Fin l)
  have hnz_all : isRVSet realPuiseuxTCVFStructure S
      {s : Fin l ⊕ Fin l → RealPuiseuxRV0 | ∀ k, s k ≠ 0} := by
    have h1 : SortedDefinableOver realPuiseuxTCVFStructure S.carrier
        (⋂ k : Fin l ⊕ Fin l, {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
          a .rv k ≠ 0}) :=
      SortedDefinableOver.iInter fun k =>
        (SortedDefinableOver.coordinate_eq_parameter (M := realPuiseuxTCVFStructure)
          (A := S.carrier) (Var := W) .rv k ⟨0, Set.mem_univ _⟩).compl
    unfold isRVSet
    convert h1 using 1
    ext a
    simp only [Set.mem_iInter]
    rfl
  have hpair (a : Fin l) : isRVSet realPuiseuxTCVFStructure S
      {s : Fin l ⊕ Fin l → RealPuiseuxRV0 |
        (0 ≤ s (.inl a) ∧ 0 ≤ s (.inr a)) ∨ (s (.inl a) ≤ 0 ∧ s (.inr a) ≤ 0)} := by
    let z0 : SortedTerm orderedFieldLanguage ℚ (fun s => S.carrier s ⊕ W s) .rv :=
      .var (.inl ⟨0, Set.mem_univ _⟩)
    let xL : SortedTerm orderedFieldLanguage ℚ (fun s => S.carrier s ⊕ W s) .rv :=
      .var (.inr (.inl a))
    let xR : SortedTerm orderedFieldLanguage ℚ (fun s => S.carrier s ⊕ W s) .rv :=
      .var (.inr (.inr a))
    have hleL0 : isRVSet realPuiseuxTCVFStructure S
        {s : Fin l ⊕ Fin l → RealPuiseuxRV0 | 0 ≤ s (.inl a)} :=
      ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .rvLE
        (Fin.cases z0 (Fin.cases xL fun j => j.elim0)), fun _ => Iff.rfl⟩
    have hleR0 : isRVSet realPuiseuxTCVFStructure S
        {s : Fin l ⊕ Fin l → RealPuiseuxRV0 | 0 ≤ s (.inr a)} :=
      ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .rvLE
        (Fin.cases z0 (Fin.cases xR fun j => j.elim0)), fun _ => Iff.rfl⟩
    have hgeL0 : isRVSet realPuiseuxTCVFStructure S
        {s : Fin l ⊕ Fin l → RealPuiseuxRV0 | s (.inl a) ≤ 0} :=
      ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .rvLE
        (Fin.cases xL (Fin.cases z0 fun j => j.elim0)), fun _ => Iff.rfl⟩
    have hgeR0 : isRVSet realPuiseuxTCVFStructure S
        {s : Fin l ⊕ Fin l → RealPuiseuxRV0 | s (.inr a) ≤ 0} :=
      ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .rvLE
        (Fin.cases xR (Fin.cases z0 fun j => j.elim0)), fun _ => Iff.rfl⟩
    exact (hleL0.inter hleR0).union (hgeL0.inter hgeR0)
  have hall : isRVSet realPuiseuxTCVFStructure S
      (⋂ a : Fin l, {s : Fin l ⊕ Fin l → RealPuiseuxRV0 |
        (0 ≤ s (.inl a) ∧ 0 ≤ s (.inr a)) ∨ (s (.inl a) ≤ 0 ∧ s (.inr a) ≤ 0)}) := by
    have h := SortedDefinableOver.iInter (fun a : Fin l => hpair a)
    unfold isRVSet
    convert h using 1
    ext a; simp
  have htot := hnz_all.inter hall
  unfold TGammaDefinable isRVSet
  convert htot using 1
  ext a
  simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨hnz, hsign⟩
    refine ⟨hnz, fun i => ?_⟩
    have hi := hsign i
    simp only [realPuiseuxVrvLabel, Function.comp_apply, MulEquiv.apply_symm_apply] at hi
    rcases le_total (0 : RealPuiseuxRV0) (a .rv (.inl i)) with hL | hL
    · left
      have hposL : IsPositiveRV realPuiseuxValuationRing (a .rv (.inl i)) :=
        (isPositiveRV_iff_pos realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex).mpr
          (lt_of_le_of_ne hL (hnz (.inl i)).symm)
      have h1L : (realPuiseuxSignedLabel (a .rv (.inl i))).1 = 1 :=
        (signedLabel_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex (hnz (.inl i))).mpr hposL
      have hposR : IsPositiveRV realPuiseuxValuationRing (a .rv (.inr i)) :=
        (signedLabel_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex (hnz (.inr i))).mp (hi.symm.trans h1L)
      exact ⟨hL, ((isPositiveRV_iff_pos realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex).mp hposR).le⟩
    · right
      have hnotL : ¬ IsPositiveRV realPuiseuxValuationRing (a .rv (.inl i)) := fun hp =>
        not_lt.mpr hL ((isPositiveRV_iff_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex).mp hp)
      have hnotR : ¬ IsPositiveRV realPuiseuxValuationRing (a .rv (.inr i)) := fun hp => by
        have h1R := (signedLabel_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex (hnz (.inr i))).mpr hp
        exact hnotL ((signedLabel_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex (hnz (.inl i))).mp (hi.trans h1R))
      have hleR : a .rv (.inr i) ≤ 0 := by
        rcases le_total (a .rv (.inr i)) 0 with h | h
        · exact h
        · exact False.elim (hnotR ((isPositiveRV_iff_pos realPuiseuxValuationRing
            realPuiseuxValuationRing_isOrderConvex).mpr (lt_of_le_of_ne h (hnz (.inr i)).symm)))
      exact ⟨hL, hleR⟩
  · rintro ⟨hnz, hord⟩
    refine ⟨hnz, fun i => ?_⟩
    simp only [realPuiseuxVrvLabel, Function.comp_apply, MulEquiv.apply_symm_apply]
    rcases hord i with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have h1L := (signedLabel_pos realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex (hnz (.inl i))).mpr
        ((isPositiveRV_iff_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex).mpr (lt_of_le_of_ne hL (hnz (.inl i)).symm))
      have h1R := (signedLabel_pos realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex (hnz (.inr i))).mpr
        ((isPositiveRV_iff_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex).mpr (lt_of_le_of_ne hR (hnz (.inr i)).symm))
      exact h1L.trans h1R.symm
    · have hnotL : (realPuiseuxSignedLabel (a .rv (.inl i))).1 ≠ 1 := fun h1 =>
        not_lt.mpr hL ((isPositiveRV_iff_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex).mp
          ((signedLabel_pos realPuiseuxValuationRing
            realPuiseuxValuationRing_isOrderConvex (hnz (.inl i))).mp h1))
      have hnotR : (realPuiseuxSignedLabel (a .rv (.inr i))).1 ≠ 1 := fun h1 =>
        not_lt.mpr hR ((isPositiveRV_iff_pos realPuiseuxValuationRing
          realPuiseuxValuationRing_isOrderConvex).mp
          ((signedLabel_pos realPuiseuxValuationRing
            realPuiseuxValuationRing_isOrderConvex (hnz (.inr i))).mp h1))
      have hne_one : ∀ u : SignTypeˣ, u ≠ 1 → u = -1 := fun u hu => by
        rcases u with ⟨v, inv, h1, h2⟩
        cases v with
        | zero => simp at h1
        | pos => exact False.elim (hu (Units.ext rfl))
        | neg => exact Units.ext rfl
      have hneL : (realPuiseuxSignedLabel (a .rv (.inl i))).1 = -1 := hne_one _ hnotL
      have hneR : (realPuiseuxSignedLabel (a .rv (.inr i))).1 = -1 := hne_one _ hnotR
      exact hneL.trans hneR.symm

/-- Reconstruct a signed value tuple from its sign tuple and unsigned ambient value tuple. -/
def signedGammaTupleOfSignAndAmbient {l : ℕ}
    (ε : Fin l → SignTypeˣ) (γ : Fin l → Values.Gamma (M := remark49Ambient.N))
    (hγ : γ ∈ M₀.toTraceSubstructure.gammaPoints l) : Fin l → RealPuiseuxGamma :=
  fun i =>
    have hi : γ i ∈ Set.range unsignedGammaToAmbient := by
      rw [unsignedGammaToAmbient_range]; exact hγ i
    realPuiseuxGammaEquivSignedValueGroup.symm (ε i, Classical.choose hi)

theorem signedGammaTupleOfSignAndAmbient_sign {l : ℕ}
    (ε : Fin l → SignTypeˣ) (γ : Fin l → Values.Gamma (M := remark49Ambient.N))
    (hγ : γ ∈ M₀.toTraceSubstructure.gammaPoints l) (i : Fin l) :
    (realPuiseuxGammaEquivSignedValueGroup (signedGammaTupleOfSignAndAmbient ε γ hγ i)).1 =
      ε i := by
  change (realPuiseuxGammaEquivSignedValueGroup
    (realPuiseuxGammaEquivSignedValueGroup.symm (ε i, _))).1 = ε i
  rw [MulEquiv.apply_symm_apply]

theorem signedGammaTupleOfSignAndAmbient_ambient {l : ℕ}
    (ε : Fin l → SignTypeˣ) (γ : Fin l → Values.Gamma (M := remark49Ambient.N))
    (hγ : γ ∈ M₀.toTraceSubstructure.gammaPoints l) :
    signedGammaToAmbient ∘ signedGammaTupleOfSignAndAmbient ε γ hγ = γ := by
  funext i
  have hi : γ i ∈ Set.range unsignedGammaToAmbient := by
    rw [unsignedGammaToAmbient_range]; exact hγ i
  change unsignedGammaToAmbient
    ((realPuiseuxGammaEquivSignedValueGroup
      (realPuiseuxGammaEquivSignedValueGroup.symm (ε i, Classical.choose hi))).2) = γ i
  rw [MulEquiv.apply_symm_apply]
  exact Classical.choose_spec hi

theorem signedGammaTuple_eq_of_sign_ambient {l : ℕ} {g₁ g₂ : Fin l → RealPuiseuxGamma}
    (hsign : ∀ i, (realPuiseuxGammaEquivSignedValueGroup (g₁ i)).1 =
      (realPuiseuxGammaEquivSignedValueGroup (g₂ i)).1)
    (hamb : signedGammaToAmbient ∘ g₁ = signedGammaToAmbient ∘ g₂) : g₁ = g₂ := by
  funext i
  apply realPuiseuxGammaEquivSignedValueGroup.injective
  apply Prod.ext (hsign i)
  exact unsignedGammaToAmbient_injective (congrFun hamb i)

end Remark49Maps

/-! ### Part 3: Object maps and subcategory functors -/

/-- Object map `VF_{M₀} → TVF_*` reading a trace VF-object as a `T`-convex VF-object over `puR`. -/
def traceVFObjToTVF (T : TraceVFObj M₀) : TVFStar := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  refine ⟨⟨T.vfArity,
    { vfArity := T.vfArity
      rvArity := T.rvArity
      carrier := realTraceMixedSet T.carrier
      definable := by
        obtain ⟨A, rfl⟩ := T.exists_lift
        have hCar : realTraceMixedSet (M₀.vfTraceObj A).carrier =
            realTraceMixedSet A.domain.carrier := by
          ext x
          simp only [realTraceMixedSet, HenselianSubstructure.vfTraceObj, TraceSubstructure.trace,
            Set.mem_inter_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, (mem_realPuiseuxMixedPoints_iff _).mpr ⟨x .vf, x .rv, rfl⟩⟩⟩
        rw [hCar]
        exact realTraceMixedSet_definable A.domain
      dimension := ComplexPairs.vfDimension_le_arity (realTraceMixedSet T.carrier)
      finiteFibers := by
        obtain ⟨A, rfl⟩ := T.exists_lift
        have hCar : realTraceMixedSet (M₀.vfTraceObj A).carrier =
            realTraceMixedSet A.domain.carrier := by
          ext x
          simp only [realTraceMixedSet, HenselianSubstructure.vfTraceObj, TraceSubstructure.trace,
            Set.mem_inter_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, (mem_realPuiseuxMixedPoints_iff _).mpr ⟨x .vf, x .rv, rfl⟩⟩⟩
        rw [hCar]
        exact realTraceMixedSet_finiteFibers A.domain.carrier A.finite }⟩⟩

/-- Canonical equivalence between `realTraceMixedSet T.carrier` and `T.carrier` for `T ∈ VF_{M₀}`. -/
def traceVFObjEquivCarrier (T : TraceVFObj M₀) :
    realTraceMixedSet T.carrier ≃ T.carrier where
  toFun x := ⟨realMixedToAmbient (x.val .vf) (x.val .rv), x.property⟩
  invFun y :=
    have hy : y.val ∈ M₀.toTraceSubstructure.mixedPoints T.vfArity T.rvArity := by
      obtain ⟨A, rfl⟩ := T.exists_lift
      exact y.property.2
    let hpts := (mem_realPuiseuxMixedPoints_iff y.val).mp hy
    let a := Classical.choose hpts
    let s := Classical.choose (Classical.choose_spec hpts)
    ⟨fun sort => match sort with | .vf => a | .rv => s, by
      change realMixedToAmbient a s ∈ T.carrier
      rw [Classical.choose_spec (Classical.choose_spec hpts)]
      exact y.property⟩
  left_inv x := by
    apply Subtype.ext
    funext sort
    have hx : realMixedToAmbient (x.val .vf) (x.val .rv) ∈
        M₀.toTraceSubstructure.mixedPoints T.vfArity T.rvArity :=
      (mem_realPuiseuxMixedPoints_iff _).mpr ⟨x.val .vf, x.val .rv, rfl⟩
    have hpts := (mem_realPuiseuxMixedPoints_iff _).mp hx
    have hpair := realMixedToAmbient_injective (Classical.choose_spec (Classical.choose_spec hpts))
    cases sort with
    | vf => exact hpair.1
    | rv => exact hpair.2
  right_inv y := by
    apply Subtype.ext
    have hy : y.val ∈ M₀.toTraceSubstructure.mixedPoints T.vfArity T.rvArity := by
      obtain ⟨A, rfl⟩ := T.exists_lift
      exact y.property.2
    exact Classical.choose_spec (Classical.choose_spec ((mem_realPuiseuxMixedPoints_iff y.val).mp hy))

/-- Morphism map `VF_{M₀} → TVF_*`: every `VF_{M₀}`-morphism induces a `puR`-definable
bijection between the real readings of the traces. -/
def traceVFHomToTVF {T₁ T₂ : TraceVFObj M₀} (f : T₁ ⟶ T₂) :
    traceVFObjToTVF T₁ ⟶ traceVFObjToTVF T₂ where
  equiv := (traceVFObjEquivCarrier T₁).trans (f.toEquiv.trans (traceVFObjEquivCarrier T₂).symm)
  graph := by
    obtain ⟨U', V', hU, hV, F, hF⟩ := f.exists_witness
    have hUcar : realTraceMixedSet U'.carrier = realTraceMixedSet T₁.carrier := by
      rw [← hU]
      ext x
      simp only [realTraceMixedSet, TraceSubstructure.trace, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h, (mem_realPuiseuxMixedPoints_iff _).mpr ⟨x .vf, x .rv, rfl⟩⟩, fun h => h.1⟩
    let hFbij := realTraceMixedBijection F
    have hgr : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
          (SumVariables (MixedVariables T₁.vfArity (Fin T₁.rvArity))
            (MixedVariables T₂.vfArity (Fin T₂.rvArity))) |
          ∃ ha : (fun s => z s ∘ Sum.inl) ∈ realTraceMixedSet U'.carrier,
            (hFbij.equiv ⟨fun s => z s ∘ Sum.inl, ha⟩).val = fun s => z s ∘ Sum.inr} :=
      hFbij.graph
    have hEq :
        {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
          (SumVariables (MixedVariables T₁.vfArity (Fin T₁.rvArity))
            (MixedVariables T₂.vfArity (Fin T₂.rvArity))) |
          ∃ ha : (fun s => z s ∘ Sum.inl) ∈ realTraceMixedSet T₁.carrier,
            (((traceVFObjEquivCarrier T₁).trans
              (f.toEquiv.trans (traceVFObjEquivCarrier T₂).symm))
                ⟨fun s => z s ∘ Sum.inl, ha⟩).val = fun s => z s ∘ Sum.inr} =
        {z | ∃ ha : (fun s => z s ∘ Sum.inl) ∈ realTraceMixedSet U'.carrier,
            (hFbij.equiv ⟨fun s => z s ∘ Sum.inl, ha⟩).val = fun s => z s ∘ Sum.inr} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ha, heq⟩
        have ha' : (fun s => z s ∘ Sum.inl) ∈ realTraceMixedSet U'.carrier := hUcar.symm ▸ ha
        refine ⟨ha', ?_⟩
        rw [← heq]
        have h1 := hF ⟨realMixedToAmbient (z .vf ∘ Sum.inl) (z .rv ∘ Sum.inl), ha⟩
        have h2 : (realTraceMixedEquivTrace V'.carrier
            (hFbij.equiv ⟨fun s => z s ∘ Sum.inl, ha'⟩)).val =
            (traceVFObjEquivCarrier T₂
              (((traceVFObjEquivCarrier T₁).trans
                (f.toEquiv.trans (traceVFObjEquivCarrier T₂).symm))
                ⟨fun s => z s ∘ Sum.inl, ha⟩)).val := by
          have hL : (realTraceMixedEquivTrace V'.carrier
              (hFbij.equiv ⟨fun s => z s ∘ Sum.inl, ha'⟩)).val =
              (F.map ⟨realMixedToAmbient (z .vf ∘ Sum.inl) (z .rv ∘ Sum.inl), ha'⟩).val := by
            change (realTraceMixedEquivTrace V'.carrier
              ((realTraceMixedEquivTrace V'.carrier).symm _)).val = _
            rw [Equiv.apply_symm_apply]; rfl
          have hR : (traceVFObjEquivCarrier T₂
              (((traceVFObjEquivCarrier T₁).trans
                (f.toEquiv.trans (traceVFObjEquivCarrier T₂).symm))
                ⟨fun s => z s ∘ Sum.inl, ha⟩)).val =
              (f.toEquiv ⟨realMixedToAmbient (z .vf ∘ Sum.inl) (z .rv ∘ Sum.inl), ha⟩).val := by
            change (traceVFObjEquivCarrier T₂ ((traceVFObjEquivCarrier T₂).symm _)).val = _
            rw [Equiv.apply_symm_apply]; rfl
          exact hL.trans (h1.trans hR.symm)
        have hp := realMixedToAmbient_injective h2
        funext s
        cases s with
        | vf => exact hp.1
        | rv => exact hp.2
      · rintro ⟨ha', heq⟩
        have ha : (fun s => z s ∘ Sum.inl) ∈ realTraceMixedSet T₁.carrier := hUcar ▸ ha'
        refine ⟨ha, ?_⟩
        rw [← heq]
        have h1 := hF ⟨realMixedToAmbient (z .vf ∘ Sum.inl) (z .rv ∘ Sum.inl), ha⟩
        have h2 : (traceVFObjEquivCarrier T₂
            (((traceVFObjEquivCarrier T₁).trans
              (f.toEquiv.trans (traceVFObjEquivCarrier T₂).symm))
              ⟨fun s => z s ∘ Sum.inl, ha⟩)).val =
            (realTraceMixedEquivTrace V'.carrier
              (hFbij.equiv ⟨fun s => z s ∘ Sum.inl, ha'⟩)).val := by
          have hL : (traceVFObjEquivCarrier T₂
              (((traceVFObjEquivCarrier T₁).trans
                (f.toEquiv.trans (traceVFObjEquivCarrier T₂).symm))
                ⟨fun s => z s ∘ Sum.inl, ha⟩)).val =
              (f.toEquiv ⟨realMixedToAmbient (z .vf ∘ Sum.inl) (z .rv ∘ Sum.inl), ha⟩).val := by
            change (traceVFObjEquivCarrier T₂ ((traceVFObjEquivCarrier T₂).symm _)).val = _
            rw [Equiv.apply_symm_apply]; rfl
          have hR : (realTraceMixedEquivTrace V'.carrier
              (hFbij.equiv ⟨fun s => z s ∘ Sum.inl, ha'⟩)).val =
              (F.map ⟨realMixedToAmbient (z .vf ∘ Sum.inl) (z .rv ∘ Sum.inl), ha'⟩).val := by
            change (realTraceMixedEquivTrace V'.carrier
              ((realTraceMixedEquivTrace V'.carrier).symm _)).val = _
            rw [Equiv.apply_symm_apply]; rfl
          exact hL.trans (h1.symm.trans hR.symm)
        have hp := realMixedToAmbient_injective h2
        funext s
        cases s with
        | vf => exact hp.1
        | rv => exact hp.2
    change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
        (SumVariables (MixedVariables T₁.vfArity (Fin T₁.rvArity))
          (MixedVariables T₂.vfArity (Fin T₂.rvArity))) |
        ∃ ha : (fun s => z s ∘ Sum.inl) ∈ realTraceMixedSet T₁.carrier,
          (((traceVFObjEquivCarrier T₁).trans
            (f.toEquiv.trans (traceVFObjEquivCarrier T₂).symm))
              ⟨fun s => z s ∘ Sum.inl, ha⟩).val = fun s => z s ∘ Sum.inr}
    rw [hEq]
    exact hgr

/-- The subcategory functor `VF_{M₀} ⥤ TVF_*`. -/
def traceVFFunctorToTVF : TraceVFObj M₀ ⥤ TVFStar where
  obj := traceVFObjToTVF
  map f := traceVFHomToTVF f
  map_id T := by
    apply ModelTransfer.MixedDefBij.ext
    intro x
    exact (traceVFObjEquivCarrier T).symm_apply_apply x
  map_comp {T₁ T₂ T₃} f g := by
    apply ModelTransfer.MixedDefBij.ext
    intro x
    change (traceVFObjEquivCarrier T₃).symm (g.toEquiv (f.toEquiv (traceVFObjEquivCarrier T₁ x))) =
      (traceVFObjEquivCarrier T₃).symm
        (g.toEquiv (traceVFObjEquivCarrier T₂ ((traceVFObjEquivCarrier T₂).symm
          (f.toEquiv (traceVFObjEquivCarrier T₁ x)))))
    rw [Equiv.apply_symm_apply]

/-- Canonical equivalence between `realTraceRVSet T.carrier` and `T.carrier` for `T ∈ RV_{M₀}[k]`. -/
def traceRVObjEquivCarrier {k : ℕ} (T : TraceRVObj M₀ k) :
    realTraceRVSet T.carrier ≃ T.carrier where
  toFun s := ⟨realRVToAmbient ∘ s.val, s.property⟩
  invFun t :=
    have ht : t.val ∈ M₀.toTraceSubstructure.rvPoints T.arity := by
      obtain ⟨V, rfl⟩ := T.exists_lift
      exact t.property.2
    let hpts := (mem_realPuiseuxRVPoints_iff t.val).mp ht
    ⟨Classical.choose hpts, by
      change realRVToAmbient ∘ Classical.choose hpts ∈ T.carrier
      rw [Classical.choose_spec hpts]
      exact t.property⟩
  left_inv s := by
    apply Subtype.ext
    have hs : realRVToAmbient ∘ s.val ∈ M₀.toTraceSubstructure.rvPoints T.arity :=
      (mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩
    have hpts := (mem_realPuiseuxRVPoints_iff _).mp hs
    funext j
    exact realRVToAmbient_injective (congrFun (Classical.choose_spec hpts) j)
  right_inv t := by
    apply Subtype.ext
    have ht : t.val ∈ M₀.toTraceSubstructure.rvPoints T.arity := by
      obtain ⟨V, rfl⟩ := T.exists_lift
      exact t.property.2
    exact Classical.choose_spec ((mem_realPuiseuxRVPoints_iff t.val).mp ht)

/-- Volume label of `T ∈ RV_{M₀}[k]` read in `puR`. -/
def traceRVObjLabel {k : ℕ} (T : TraceRVObj M₀ k)
    (s : realTraceRVSet T.carrier) : Fin k → RealPuiseuxRV0 :=
  have hmem : T.volume ⟨realRVToAmbient ∘ s.val, s.property⟩ ∈
      M₀.toTraceSubstructure.rvPoints k := by
    obtain ⟨V, rfl⟩ := T.exists_lift
    exact M₀.map_rv_mem_trace V.volume ⟨realRVToAmbient ∘ s.val, s.property.1⟩ s.property.2
  Classical.choose ((mem_realPuiseuxRVPoints_iff _).mp hmem)

theorem traceRVObjLabel_ambient {k : ℕ} (T : TraceRVObj M₀ k)
    (s : realTraceRVSet T.carrier) :
    realRVToAmbient ∘ traceRVObjLabel T s = T.volume ⟨realRVToAmbient ∘ s.val, s.property⟩ := by
  have hmem : T.volume ⟨realRVToAmbient ∘ s.val, s.property⟩ ∈
      M₀.toTraceSubstructure.rvPoints k := by
    obtain ⟨V, rfl⟩ := T.exists_lift
    exact M₀.map_rv_mem_trace V.volume ⟨realRVToAmbient ∘ s.val, s.property.1⟩ s.property.2
  dsimp only [traceRVObjLabel]
  exact Classical.choose_spec ((mem_realPuiseuxRVPoints_iff _).mp hmem)

/-- Object map `RV_{M₀}[k] → TRV[k]` reading a trace RV-object and its volume label over `puR`. -/
def traceRVObjToTRV {k : ℕ} (T : TraceRVObj M₀ k) : TRV k :=
  ⟨{
    arity := T.arity
    carrier := realTraceRVSet T.carrier
    definable := by
      obtain ⟨V, rfl⟩ := T.exists_lift
      have hCar : realTraceRVSet (M₀.rvTraceObj V).carrier = realTraceRVSet V.domain.carrier := by
        ext s
        simp only [realTraceRVSet, HenselianSubstructure.rvTraceObj, TraceSubstructure.rvTrace,
          Set.mem_inter_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, (mem_realPuiseuxRVPoints_iff _).mpr ⟨s, rfl⟩⟩⟩
      rw [hCar]
      exact realTraceRVSet_definable V.domain
    label := traceRVObjLabel T
    graph := by
      obtain ⟨V, rfl⟩ := T.exists_lift
      let g : realTraceRVSet V.domain.carrier → Fin k → RealPuiseuxRV0 := fun s =>
        (realTraceRVEquivTrace (GammaGroundDefSet.univ remark49Ground.hc remark49Ground.B_Γ
          (rawRVSpace (M := remark49Ambient.N) k)).carrier |>.symm
          ⟨(V.volume ⟨realRVToAmbient ∘ s.val, s.property⟩).val,
            (V.volume ⟨realRVToAmbient ∘ s.val, s.property⟩).property,
            M₀.map_rv_mem_trace V.volume ⟨realRVToAmbient ∘ s.val, s.property⟩
              ((mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩)⟩).val
      have hg : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
          (rvGraph (X := CanonicalSort realPuiseuxValuationRing) g) :=
        realTraceRVGraph_definable V.volume
      have hEq : rvGraph (X := CanonicalSort realPuiseuxValuationRing)
            (traceRVObjLabel (M₀.rvTraceObj V)) =
          rvGraph (X := CanonicalSort realPuiseuxValuationRing) g := by
        ext a
        simp only [rvGraph, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨s, hs1, hs2⟩
          refine ⟨⟨s.val, s.property.1⟩, hs1, ?_⟩
          rw [← hs2]
          funext j
          apply realRVToAmbient_injective
          have h1 := congrFun (traceRVObjLabel_ambient (M₀.rvTraceObj V) s) j
          have h2 := congrArg (fun q : M₀.toTraceSubstructure.rvTrace Set.univ => q.val j)
            ((realTraceRVEquivTrace Set.univ).apply_symm_apply
              ⟨(V.volume ⟨realRVToAmbient ∘ s.val, s.property.1⟩).val,
                Set.mem_univ _,
                M₀.map_rv_mem_trace V.volume ⟨realRVToAmbient ∘ s.val, s.property.1⟩
                  ((mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩)⟩)
          exact h1.trans h2.symm
        · rintro ⟨s, hs1, hs2⟩
          have hs' : s.val ∈ realTraceRVSet (M₀.rvTraceObj V).carrier :=
            ⟨s.property, (mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩⟩
          refine ⟨⟨s.val, hs'⟩, hs1, ?_⟩
          rw [← hs2]
          funext j
          apply realRVToAmbient_injective
          have h1 := congrFun (traceRVObjLabel_ambient (M₀.rvTraceObj V) ⟨s.val, hs'⟩) j
          have h2 := congrArg (fun q : M₀.toTraceSubstructure.rvTrace Set.univ => q.val j)
            ((realTraceRVEquivTrace Set.univ).apply_symm_apply
              ⟨(V.volume ⟨realRVToAmbient ∘ s.val, s.property⟩).val,
                Set.mem_univ _,
                M₀.map_rv_mem_trace V.volume ⟨realRVToAmbient ∘ s.val, s.property⟩
                  ((mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩)⟩)
          exact h1.trans h2.symm
      change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        (rvGraph (X := CanonicalSort realPuiseuxValuationRing) (traceRVObjLabel (M₀.rvTraceObj V)))
      rw [hEq]
      exact hg
    nonzero := by
      intro s j hj
      obtain ⟨V, rfl⟩ := T.exists_lift
      have h1 := congrArg Subtype.val (congrFun (traceRVObjLabel_ambient (M₀.rvTraceObj V) s) j)
      have h0 : (realRVToAmbient (traceRVObjLabel (M₀.rvTraceObj V) s j)).val = iRVZero :=
        (realRVToAmbient_eq_zero_iff _).mpr hj
      exact V.nonzero ⟨realRVToAmbient ∘ s.val, s.property.1⟩ j (h1.symm.trans h0)
    finiteFibers := by
      intro y
      obtain ⟨V, rfl⟩ := T.exists_lift
      have hfib := V.finite ⟨realRVToAmbient ∘ y, Set.mem_univ _⟩
      refine (hfib.preimage (f := fun s : realTraceRVSet (M₀.rvTraceObj V).carrier =>
          (⟨realRVToAmbient ∘ s.val, s.property.1⟩ : V.domain)) ?_).subset ?_
      · intro s₁ _ s₂ _ heq
        apply Subtype.ext
        funext i
        exact realRVToAmbient_injective (congrFun (congrArg Subtype.val heq) i)
      · intro s hs
        change V.volume ⟨realRVToAmbient ∘ s.val, s.property.1⟩ =
          ⟨realRVToAmbient ∘ y, Set.mem_univ _⟩
        apply Subtype.ext
        have hsy : traceRVObjLabel (M₀.rvTraceObj V) s = y := hs
        rw [← hsy]
        exact (traceRVObjLabel_ambient (M₀.rvTraceObj V) s).symm }⟩

theorem traceRVObjToTRV_label_ambient {k : ℕ} (T : TraceRVObj M₀ k)
    (s : (traceRVObjToTRV T).obj.carrier) :
    realRVToAmbient ∘ (traceRVObjToTRV T).obj.label s =
      T.volume ⟨realRVToAmbient ∘ s.val, s.property⟩ :=
  traceRVObjLabel_ambient T s

/-- Morphism map `RV_{M₀}[k] → TRV[k]`. -/
def traceRVHomToTRV {k : ℕ} {T₁ T₂ : TraceRVObj M₀ k} (f : T₁ ⟶ T₂) :
    traceRVObjToTRV T₁ ⟶ traceRVObjToTRV T₂ where
  equiv := (traceRVObjEquivCarrier T₁).trans (f.toEquiv.trans (traceRVObjEquivCarrier T₂).symm)
  graph := by
    obtain ⟨U', V', hU, hV, F, hF⟩ := f.exists_witness
    have hUcar : realTraceRVSet U'.carrier = realTraceRVSet T₁.carrier := by
      rw [← hU]
      ext s
      simp only [realTraceRVSet, TraceSubstructure.rvTrace, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h, (mem_realPuiseuxRVPoints_iff _).mpr ⟨s, rfl⟩⟩, fun h => h.1⟩
    let g : realTraceRVSet U'.carrier → Fin T₂.arity → RealPuiseuxRV0 := fun s =>
      (realTraceRVEquivTrace V'.carrier |>.symm
        ⟨(F.map ⟨realRVToAmbient ∘ s.val, s.property⟩).val,
          (F.map ⟨realRVToAmbient ∘ s.val, s.property⟩).property,
          M₀.map_rv_mem_trace F.map ⟨realRVToAmbient ∘ s.val, s.property⟩
            ((mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩)⟩).val
    have hg : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
        (rvGraph (X := CanonicalSort realPuiseuxValuationRing) g) :=
      realTraceRVGraph_definable F.map
    have hEq : rvGraph (X := CanonicalSort realPuiseuxValuationRing)
          (fun s : realTraceRVSet T₁.carrier =>
            (((traceRVObjEquivCarrier T₁).trans
              (f.toEquiv.trans (traceRVObjEquivCarrier T₂).symm)) s).val) =
        rvGraph (X := CanonicalSort realPuiseuxValuationRing) g := by
      ext a
      simp only [rvGraph, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, hs1, hs2⟩
        have hs' : s.val ∈ realTraceRVSet U'.carrier := hUcar.symm ▸ s.property
        refine ⟨⟨s.val, hs'⟩, hs1, ?_⟩
        rw [← hs2]
        funext j
        apply realRVToAmbient_injective
        have h1 : realRVToAmbient ((((traceRVObjEquivCarrier T₁).trans
              (f.toEquiv.trans (traceRVObjEquivCarrier T₂).symm)) s).val j) =
            (f.toEquiv ⟨realRVToAmbient ∘ s.val, s.property⟩).val j := by
          have h := congrArg Subtype.val ((traceRVObjEquivCarrier T₂).apply_symm_apply
            (f.toEquiv ⟨realRVToAmbient ∘ s.val, s.property⟩))
          exact congrFun h j
        have h2 := congrFun (hF ⟨realRVToAmbient ∘ s.val, s.property⟩) j
        have h3 := congrArg (fun q : M₀.toTraceSubstructure.rvTrace V'.carrier => q.val j)
          ((realTraceRVEquivTrace V'.carrier).apply_symm_apply
            ⟨(F.map ⟨realRVToAmbient ∘ s.val, hs'⟩).val,
              (F.map ⟨realRVToAmbient ∘ s.val, hs'⟩).property,
              M₀.map_rv_mem_trace F.map ⟨realRVToAmbient ∘ s.val, hs'⟩
                ((mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩)⟩)
        exact ((h1.trans h2.symm).trans h3.symm).symm
      · rintro ⟨s, hs1, hs2⟩
        have hs' : s.val ∈ realTraceRVSet T₁.carrier := hUcar ▸ s.property
        refine ⟨⟨s.val, hs'⟩, hs1, ?_⟩
        rw [← hs2]
        funext j
        apply realRVToAmbient_injective
        have h1 : realRVToAmbient ((((traceRVObjEquivCarrier T₁).trans
              (f.toEquiv.trans (traceRVObjEquivCarrier T₂).symm)) ⟨s.val, hs'⟩).val j) =
            (f.toEquiv ⟨realRVToAmbient ∘ s.val, hs'⟩).val j := by
          have h := congrArg Subtype.val ((traceRVObjEquivCarrier T₂).apply_symm_apply
            (f.toEquiv ⟨realRVToAmbient ∘ s.val, hs'⟩))
          exact congrFun h j
        have h2 := congrFun (hF ⟨realRVToAmbient ∘ s.val, hs'⟩) j
        have h3 := congrArg (fun q : M₀.toTraceSubstructure.rvTrace V'.carrier => q.val j)
          ((realTraceRVEquivTrace V'.carrier).apply_symm_apply
            ⟨(F.map ⟨realRVToAmbient ∘ s.val, s.property⟩).val,
              (F.map ⟨realRVToAmbient ∘ s.val, s.property⟩).property,
              M₀.map_rv_mem_trace F.map ⟨realRVToAmbient ∘ s.val, s.property⟩
                ((mem_realPuiseuxRVPoints_iff _).mpr ⟨s.val, rfl⟩)⟩)
        exact (h1.trans h2.symm).trans h3.symm
    change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (rvGraph (X := CanonicalSort realPuiseuxValuationRing)
        (fun s : realTraceRVSet T₁.carrier =>
          (((traceRVObjEquivCarrier T₁).trans
            (f.toEquiv.trans (traceRVObjEquivCarrier T₂).symm)) s).val))
    rw [hEq]
    exact hg

/-- The subcategory functor `RV_{M₀}[k] ⥤ TRV[k]`. -/
def traceRVFunctorToTRV (k : ℕ) : TraceRVObj M₀ k ⥤ TRV k where
  obj := traceRVObjToTRV
  map f := traceRVHomToTRV f
  map_id T := by
    apply ModelTransfer.RVDefBij.ext
    intro s
    exact (traceRVObjEquivCarrier T).symm_apply_apply s
  map_comp {T₁ T₂ T₃} f g := by
    apply ModelTransfer.RVDefBij.ext
    intro s
    change (traceRVObjEquivCarrier T₃).symm (g.toEquiv (f.toEquiv (traceRVObjEquivCarrier T₁ s))) =
      (traceRVObjEquivCarrier T₃).symm
        (g.toEquiv (traceRVObjEquivCarrier T₂ ((traceRVObjEquivCarrier T₂).symm
          (f.toEquiv (traceRVObjEquivCarrier T₁ s)))))
    rw [Equiv.apply_symm_apply]

/-- A trace residue object `T ∈ RES_{M₀}[k]` has finite signed-value image in `puR`. -/
theorem traceRESObj_isResidue {k : ℕ} (T : TraceRESObj M₀ k) :
    (traceRVObjToTRV T.obj).obj.IsResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      realPuiseuxSignedLabel := by
  rcases T with ⟨Tobj, V, hV⟩
  cases hV
  have hfin_vrv : ((fun t i => Values.vrv (t i)) '' V.obj.domain.carrier).Finite := V.property
  let P := (Fin V.obj.arity → SignTypeˣ) ×
    ((fun t i => Values.vrv (t i)) '' V.obj.domain.carrier)
  have hP_fin : Set.Finite (Set.univ : Set P) := by
    haveI : Finite (Fin V.obj.arity → SignTypeˣ) := inferInstance
    haveI : Finite ((fun t i => Values.vrv (t i)) '' V.obj.domain.carrier) := hfin_vrv.to_subtype
    exact Set.finite_univ
  let key : (traceRVObjToTRV (M₀.rvTraceObj V.obj)).obj.carrier → P := fun s =>
    (fun i => (realPuiseuxSignedLabel (s.val i)).1,
      ⟨fun i => Values.vrv (realRVToAmbient (s.val i)),
        ⟨realRVToAmbient ∘ s.val, s.property.1, rfl⟩⟩)
  have hkey_inj : ∀ s₁ s₂ : (traceRVObjToTRV (M₀.rvTraceObj V.obj)).obj.carrier,
      key s₁ = key s₂ →
        realPuiseuxSignedLabel ∘ s₁.val = realPuiseuxSignedLabel ∘ s₂.val := by
    intro s₁ s₂ hk
    have h1 := congrArg Prod.fst hk
    have h2 := congrArg (fun p : P => p.2.val) hk
    funext i
    apply Prod.ext (congrFun h1 i)
    by_cases hs₁ : s₁.val i = 0
    · have hs₂ : s₂.val i = 0 := by
        have hv : Values.vrv (realRVToAmbient (s₁.val i)) =
            Values.vrv (realRVToAmbient (s₂.val i)) := congrFun h2 i
        have hv1 : Values.vrv (realRVToAmbient (s₁.val i)) = Values.infinity := by
          rw [hs₁]
          exact (Values.vrv_eq_infinity_iff _).mpr realRVToAmbient_zero
        rw [hv1] at hv
        exact (realRVToAmbient_eq_zero_iff _).mp ((Values.vrv_eq_infinity_iff _).mp hv.symm)
      rw [hs₁, hs₂]
    · have hs₂ : s₂.val i ≠ 0 := by
        intro h0
        have hv : Values.vrv (realRVToAmbient (s₁.val i)) =
            Values.vrv (realRVToAmbient (s₂.val i)) := congrFun h2 i
        have hv2 : Values.vrv (realRVToAmbient (s₂.val i)) = Values.infinity := by
          rw [h0]
          exact (Values.vrv_eq_infinity_iff _).mpr realRVToAmbient_zero
        rw [hv2] at hv
        exact hs₁ ((realRVToAmbient_eq_zero_iff _).mp ((Values.vrv_eq_infinity_iff _).mp hv))
      apply unsignedGammaToAmbient_injective
      rw [unsignedGammaToAmbient_signedLabel _ hs₁, unsignedGammaToAmbient_signedLabel _ hs₂]
      apply Subtype.ext
      exact congrFun h2 i
  have hrange : Set.range (fun s : (traceRVObjToTRV (M₀.rvTraceObj V.obj)).obj.carrier =>
      realPuiseuxSignedLabel ∘ s.val) ⊆
      (fun p : P => if hp : ∃ s, key s = p then realPuiseuxSignedLabel ∘ (Classical.choose hp).val
        else fun _ => 1) '' (Set.univ : Set P) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨key s, Set.mem_univ _, ?_⟩
    have hex : ∃ s', key s' = key s := ⟨s, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    exact hkey_inj (Classical.choose hex) s (Classical.choose_spec hex)
  exact (hP_fin.image _).subset hrange

/-- Object map `RES_{M₀}[k] → TRES[k]`. -/
def traceRESObjToTRES {k : ℕ} (T : TraceRESObj M₀ k) : TRESGraded k :=
  ⟨(traceRVObjToTRV T.obj).obj, traceRESObj_isResidue T⟩

/-- The subcategory functor `RES_{M₀}[k] ⥤ TRES[k]`. -/
def traceRESFunctorToTRES (k : ℕ) : TraceRESObj M₀ k ⥤ TRESGraded k where
  obj := traceRESObjToTRES
  map f := traceRVHomToTRV f.hom
  map_id T := (traceRVFunctorToTRV k).map_id T.obj
  map_comp f g := (traceRVFunctorToTRV k).map_comp f.hom g.hom

/-- The composite functor `RES[k] ⥤ TRES[k]` sending an `S`-definable residue object to the
real reading of its `M₀`-trace. -/
def resToTRESFunctor (k : ℕ) :
    GammaGroundRESObject remark49Ground.hc remark49Ground.B_Γ k ⥤ TRESGraded k :=
  M₀.resTraceFunctor ⋙ traceRESFunctorToTRES k

/-- Object map `Γ_{M₀}[l] → TΓ[l]` sending each piece `I` to its preimage `I_T` in the
signed value group `RealPuiseuxGamma^l`. -/
def traceGammaObjToTGamma {l : ℕ} (T : TraceGammaObj M₀ l) : TGamma l where
  Tag := Fin T.tags
  piece i := realTraceGammaSet (T.piece i)
  isDefinable i := by
    obtain ⟨A, rfl⟩ := T.exists_lift
    have hpiece : realTraceGammaSet ((M₀.gammaTraceObj A).piece i) =
        realTraceGammaSet (A.piece i).carrier := by
      ext g
      simp only [realTraceGammaSet, HenselianSubstructure.gammaTraceObj, TraceSubstructure.gammaTrace,
        Set.mem_inter_iff]
      refine ⟨fun h => h.1, fun h => ⟨h, fun j => ?_⟩⟩
      change signedGammaToAmbient (g j) ∈ M₀.toTraceSubstructure.gamma
      rw [← SetLike.mem_coe, ← signedGammaToAmbient_range]
      exact ⟨g j, rfl⟩
    rw [hpiece]
    exact realTraceGammaSet_definable (A.piece i)

namespace Remark49Maps

theorem tGammaPoints_ext {l : ℕ} {U : TGamma l} {p q : U.Points}
    (h1 : p.1 = q.1) (h2 : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨i, ⟨x, hx⟩⟩
  rcases q with ⟨j, ⟨y, hy⟩⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

theorem traceGammaCarrier_ext {l : ℕ} {T : TraceGammaObj M₀ l} {p q : T.Carrier}
    (h1 : p.1 = q.1) (h2 : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨i, ⟨x, hx⟩⟩
  rcases q with ⟨j, ⟨y, hy⟩⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- Pointwise forward map lifting a `Γ_{M₀}[l]`-morphism to `TΓ[l]` sign-component by
sign-component. -/
def traceGammaHomToFun {l : ℕ} {T₁ T₂ : TraceGammaObj M₀ l} (f : T₁ ⟶ T₂)
    (p : (traceGammaObjToTGamma T₁).Points) : (traceGammaObjToTGamma T₂).Points :=
  let q : T₁.Carrier := ⟨p.1, ⟨signedGammaToAmbient ∘ p.2.val, p.2.property⟩⟩
  let r := f.toEquiv q
  have hr_mem : r.2.val ∈ M₀.toTraceSubstructure.gammaPoints l := by
    obtain ⟨A, rfl⟩ := T₂.exists_lift
    exact r.2.property.2
  let ε : Fin l → SignTypeˣ := fun a => (realPuiseuxGammaEquivSignedValueGroup (p.2.val a)).1
  let g' := signedGammaTupleOfSignAndAmbient ε r.2.val hr_mem
  ⟨r.1, ⟨g', by
    change signedGammaToAmbient ∘ g' ∈ T₂.piece r.1
    rw [signedGammaTupleOfSignAndAmbient_ambient]
    exact r.2.property⟩⟩

theorem traceGammaHomToFun_fst {l : ℕ} {T₁ T₂ : TraceGammaObj M₀ l} (f : T₁ ⟶ T₂)
    (p : (traceGammaObjToTGamma T₁).Points) :
    (traceGammaHomToFun f p).1 =
      (f.toEquiv ⟨p.1, ⟨signedGammaToAmbient ∘ p.2.val, p.2.property⟩⟩).1 := rfl

theorem traceGammaHomToFun_sign {l : ℕ} {T₁ T₂ : TraceGammaObj M₀ l} (f : T₁ ⟶ T₂)
    (p : (traceGammaObjToTGamma T₁).Points) (a : Fin l) :
    (realPuiseuxGammaEquivSignedValueGroup ((traceGammaHomToFun f p).2.val a)).1 =
      (realPuiseuxGammaEquivSignedValueGroup (p.2.val a)).1 := by
  dsimp only [traceGammaHomToFun]
  exact signedGammaTupleOfSignAndAmbient_sign _ _ _ a

theorem traceGammaHomToFun_ambient {l : ℕ} {T₁ T₂ : TraceGammaObj M₀ l} (f : T₁ ⟶ T₂)
    (p : (traceGammaObjToTGamma T₁).Points) :
    signedGammaToAmbient ∘ (traceGammaHomToFun f p).2.val =
      (f.toEquiv ⟨p.1, ⟨signedGammaToAmbient ∘ p.2.val, p.2.property⟩⟩).2.val := by
  dsimp only [traceGammaHomToFun]
  exact signedGammaTupleOfSignAndAmbient_ambient _ _ _

theorem traceGammaHomToFun_inv_left {l : ℕ} {T₁ T₂ : TraceGammaObj M₀ l} (f : T₁ ⟶ T₂) :
    Function.LeftInverse (traceGammaHomToFun f.symm) (traceGammaHomToFun f) := by
  intro p
  have hsub : (⟨(traceGammaHomToFun f p).1,
      ⟨signedGammaToAmbient ∘ (traceGammaHomToFun f p).2.val,
        (traceGammaHomToFun f p).2.property⟩⟩ : T₂.Carrier) =
      f.toEquiv ⟨p.1, ⟨signedGammaToAmbient ∘ p.2.val, p.2.property⟩⟩ :=
    traceGammaCarrier_ext (traceGammaHomToFun_fst f p) (traceGammaHomToFun_ambient f p)
  have hback : f.symm.toEquiv ⟨(traceGammaHomToFun f p).1,
      ⟨signedGammaToAmbient ∘ (traceGammaHomToFun f p).2.val,
        (traceGammaHomToFun f p).2.property⟩⟩ =
      ⟨p.1, ⟨signedGammaToAmbient ∘ p.2.val, p.2.property⟩⟩ := by
    rw [hsub]
    exact f.toEquiv.symm_apply_apply _
  refine tGammaPoints_ext ((traceGammaHomToFun_fst f.symm _).trans (congrArg Sigma.fst hback)) ?_
  apply signedGammaTuple_eq_of_sign_ambient
  · intro a
    exact (traceGammaHomToFun_sign f.symm _ a).trans (traceGammaHomToFun_sign f p a)
  · exact (traceGammaHomToFun_ambient f.symm _).trans (congrArg (fun u : T₁.Carrier => u.2.val) hback)

end Remark49Maps

/-- Morphism map `Γ_{M₀}[l] → TΓ[l]`, lifting a bijection on unsigned value tuples
sign-component by sign-component. -/
def traceGammaHomToTGamma {l : ℕ} {T₁ T₂ : TraceGammaObj M₀ l} (f : T₁ ⟶ T₂) :
    traceGammaObjToTGamma T₁ ⟶ traceGammaObjToTGamma T₂ where
  equiv :=
    { toFun := Remark49Maps.traceGammaHomToFun f
      invFun := Remark49Maps.traceGammaHomToFun f.symm
      left_inv := Remark49Maps.traceGammaHomToFun_inv_left f
      right_inv := Remark49Maps.traceGammaHomToFun_inv_left f.symm }
  definable i j := by
    obtain ⟨D₁, D₂, h₁, h₂, F, hF⟩ := f.exists_witness
    have hgraph_def : GammaGroundDefinable remark49Ground.hc remark49Ground.B_Γ
        (((volumeGammaSpace remark49Ground.hc).power (Fin l)).prod
          ((volumeGammaSpace remark49Ground.hc).power (Fin l)))
        {p | gammaGroundFamilyGraph ⟨T₁.tags, D₁⟩ ⟨T₂.tags, D₂⟩ F.bijection.equiv i j p.1 p.2} :=
      F.bijection.definable i j
    have hreal_gr : (remark49Ground.S : Set remark49Ambient.N).Definable LRV
        ((((volumeGammaSpace remark49Ground.hc).power (Fin l)).prod
          ((volumeGammaSpace remark49Ground.hc).power (Fin l))).preimage
          {p | gammaGroundFamilyGraph ⟨T₁.tags, D₁⟩ ⟨T₂.tags, D₂⟩ F.bijection.equiv i j p.1 p.2}) :=
      Trace.gammaGroundDefinable_to_real remark49Ground hgraph_def
    let G_rv : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
        (rawRVSpace (M := remark49Ambient.N) (l + l)) :=
      { carrier := {t | ∃ hnz : ∀ k, (t k).val ≠ iRVZero,
          gammaGroundFamilyGraph ⟨T₁.tags, D₁⟩ ⟨T₂.tags, D₂⟩ F.bijection.equiv i j
            (fun a => Values.gammaOf (t (Fin.castAdd l a)) (hnz (Fin.castAdd l a)))
            (fun a => Values.gammaOf (t (Fin.natAdd l a)) (hnz (Fin.natAdd l a)))}
        definable := by
          rw [Bounded.gammaGroundDefinable_B_Γ_iff_real remark49Ground]
          let idx : (Fin l × Fin 1) ⊕ (Fin l × Fin 1) → Fin (l + l) :=
            Sum.elim (fun p => Fin.castAdd l p.1) (fun p => Fin.natAdd l p.1)
          have hpre := hreal_gr.preimage_comp idx
          have hset : (rawRVSpace (M := remark49Ambient.N) (l + l)).preimage
              {t | ∃ hnz : ∀ k, (t k).val ≠ iRVZero,
                gammaGroundFamilyGraph ⟨T₁.tags, D₁⟩ ⟨T₂.tags, D₂⟩ F.bijection.equiv i j
                  (fun a => Values.gammaOf (t (Fin.castAdd l a)) (hnz (Fin.castAdd l a)))
                  (fun a => Values.gammaOf (t (Fin.natAdd l a)) (hnz (Fin.natAdd l a)))} =
              (fun z : Fin (l + l) → remark49Ambient.N => z ∘ idx) ⁻¹'
                ((((volumeGammaSpace remark49Ground.hc).power (Fin l)).prod
                  ((volumeGammaSpace remark49Ground.hc).power (Fin l))).preimage
                  {p | gammaGroundFamilyGraph ⟨T₁.tags, D₁⟩ ⟨T₂.tags, D₂⟩
                    F.bijection.equiv i j p.1 p.2}) := by
            ext z
            simp only [Set.mem_preimage, Space.preimage, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨hdom, hnz, hgr⟩
              obtain ⟨t, ht⟩ := hdom
              have htdec : (rawRVSpace (M := remark49Ambient.N) (l + l)).decode ⟨z, ⟨t, ht⟩⟩ = t :=
                rvValues_injective
                  ((Classical.choose_spec (⟨t, ht⟩ : z ∈ Set.range rvValues)).trans ht.symm)
              have hdom1 : (z ∘ idx) ∘ Sum.inl ∈
                  ((volumeGammaSpace remark49Ground.hc).power (Fin l)).domain := fun a =>
                ⟨by
                   change iRV (z (Fin.castAdd l a))
                   rw [← congrFun ht (Fin.castAdd l a)]
                   exact (t (Fin.castAdd l a)).property,
                 by
                   change z (Fin.castAdd l a) ≠ iRVZero
                   rw [← congrFun ht (Fin.castAdd l a), ← htdec]
                   exact hnz (Fin.castAdd l a)⟩
              have hdom2 : (z ∘ idx) ∘ Sum.inr ∈
                  ((volumeGammaSpace remark49Ground.hc).power (Fin l)).domain := fun a =>
                ⟨by
                   change iRV (z (Fin.natAdd l a))
                   rw [← congrFun ht (Fin.natAdd l a)]
                   exact (t (Fin.natAdd l a)).property,
                 by
                   change z (Fin.natAdd l a) ≠ iRVZero
                   rw [← congrFun ht (Fin.natAdd l a), ← htdec]
                   exact hnz (Fin.natAdd l a)⟩
              refine ⟨⟨hdom1, hdom2⟩, ?_⟩
              convert hgr using 1
              · funext a
                apply Subtype.ext
                change Values.vrv ⟨z (Fin.castAdd l a), (hdom1 a).1⟩ =
                  Values.vrv (((rawRVSpace (M := remark49Ambient.N) (l + l)).decode ⟨z, ⟨t, ht⟩⟩)
                    (Fin.castAdd l a))
                congr 1; apply Subtype.ext
                rw [htdec]
                exact (congrFun ht (Fin.castAdd l a)).symm
              · funext a
                apply Subtype.ext
                change Values.vrv ⟨z (Fin.natAdd l a), (hdom2 a).1⟩ =
                  Values.vrv (((rawRVSpace (M := remark49Ambient.N) (l + l)).decode ⟨z, ⟨t, ht⟩⟩)
                    (Fin.natAdd l a))
                congr 1; apply Subtype.ext
                rw [htdec]
                exact (congrFun ht (Fin.natAdd l a)).symm
            · rintro ⟨⟨hdom1, hdom2⟩, hgr⟩
              let t : Fin (l + l) → CanonicalRV.RVSort remark49Ambient.N :=
                Fin.addCases (fun a => ⟨z (Fin.castAdd l a), (hdom1 a).1⟩)
                  (fun a => ⟨z (Fin.natAdd l a), (hdom2 a).1⟩)
              have ht : rvValues t = z := by
                funext k
                refine Fin.addCases (fun a => ?_) (fun a => ?_) k
                · change (t (Fin.castAdd l a)).val = z (Fin.castAdd l a)
                  simp only [t, Fin.addCases_left]
                · change (t (Fin.natAdd l a)).val = z (Fin.natAdd l a)
                  simp only [t, Fin.addCases_right]
              have hdom : z ∈ (rawRVSpace (M := remark49Ambient.N) (l + l)).domain := ⟨t, ht⟩
              have htdec : (rawRVSpace (M := remark49Ambient.N) (l + l)).decode ⟨z, hdom⟩ = t :=
                rvValues_injective ((Classical.choose_spec hdom).trans ht.symm)
              have hnz : ∀ k : Fin (l + l),
                  (((rawRVSpace (M := remark49Ambient.N) (l + l)).decode ⟨z, hdom⟩) k).val ≠
                    iRVZero := fun k => by
                rw [htdec]
                refine Fin.addCases (fun a => ?_) (fun a => ?_) k
                · simp only [t, Fin.addCases_left]; exact (hdom1 a).2
                · simp only [t, Fin.addCases_right]; exact (hdom2 a).2
              refine ⟨hdom, hnz, ?_⟩
              convert hgr using 1
              · funext a
                apply Subtype.ext
                change Values.vrv (((rawRVSpace (M := remark49Ambient.N) (l + l)).decode ⟨z, hdom⟩)
                    (Fin.castAdd l a)) = Values.vrv ⟨z (Fin.castAdd l a), (hdom1 a).1⟩
                congr 1; apply Subtype.ext
                rw [htdec]
                simp only [t, Fin.addCases_left]
              · funext a
                apply Subtype.ext
                change Values.vrv (((rawRVSpace (M := remark49Ambient.N) (l + l)).decode ⟨z, hdom⟩)
                    (Fin.natAdd l a)) = Values.vrv ⟨z (Fin.natAdd l a), (hdom2 a).1⟩
                congr 1; apply Subtype.ext
                rw [htdec]
                simp only [t, Fin.addCases_right]
          change (remark49Ground.S : Set remark49Ambient.N).Definable LRV _
          rw [hset]
          exact hpre }
    have hG_rv_def := realTraceRVSet_definable G_rv
    have hG_sum : TGammaDefinable {w : Fin l ⊕ Fin l → RealPuiseuxGamma |
        gammaGroundFamilyGraph ⟨T₁.tags, D₁⟩ ⟨T₂.tags, D₂⟩ F.bijection.equiv i j
          (signedGammaToAmbient ∘ w ∘ Sum.inl) (signedGammaToAmbient ∘ w ∘ Sum.inr)} := by
      unfold TGammaDefinable isRVSet
      have hrel := hG_rv_def.pullback_relabel (W := RVVariables (Fin l ⊕ Fin l))
        (fun s => match s with | .vf => PEmpty.elim | .rv => finSumFinEquiv.symm)
      convert hrel using 1
      ext a
      simp only [tGammaSharp, realTraceRVSet, G_rv, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hs, hgr⟩
        have hnz : ∀ k : Fin (l + l),
            (realRVToAmbient (a .rv (finSumFinEquiv.symm k))).val ≠ iRVZero :=
          fun k => realRVToAmbient_ne_zero (hs (finSumFinEquiv.symm k))
        refine ⟨hnz, ?_⟩
        convert hgr using 1
        · funext b
          have h1 : finSumFinEquiv.symm (Fin.castAdd l b) = Sum.inl b :=
            finSumFinEquiv.symm_apply_eq.mpr rfl
          apply Subtype.ext
          change Values.vrv (realRVToAmbient (a .rv (finSumFinEquiv.symm (Fin.castAdd l b)))) =
            (signedGammaToAmbient (realPuiseuxVrvLabel (a .rv (.inl b)))).val
          rw [h1, signedGammaToAmbient_vrvLabel _ (hs (.inl b))]
          rfl
        · funext b
          have h2 : finSumFinEquiv.symm (Fin.natAdd l b) = Sum.inr b :=
            finSumFinEquiv.symm_apply_eq.mpr rfl
          apply Subtype.ext
          change Values.vrv (realRVToAmbient (a .rv (finSumFinEquiv.symm (Fin.natAdd l b)))) =
            (signedGammaToAmbient (realPuiseuxVrvLabel (a .rv (.inr b)))).val
          rw [h2, signedGammaToAmbient_vrvLabel _ (hs (.inr b))]
          rfl
      · rintro ⟨hnz, hgr⟩
        have hs : ∀ k : Fin l ⊕ Fin l, a .rv k ≠ 0 := fun k hk => by
          have h := hnz (finSumFinEquiv k)
          simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
          exact h ((realRVToAmbient_eq_zero_iff _).mpr hk)
        refine ⟨hs, ?_⟩
        convert hgr using 1
        · funext b
          have h1 : finSumFinEquiv.symm (Fin.castAdd l b) = Sum.inl b :=
            finSumFinEquiv.symm_apply_eq.mpr rfl
          apply Subtype.ext
          change (signedGammaToAmbient (realPuiseuxVrvLabel (a .rv (.inl b)))).val =
            Values.vrv (realRVToAmbient (a .rv (finSumFinEquiv.symm (Fin.castAdd l b))))
          rw [h1, signedGammaToAmbient_vrvLabel _ (hs (.inl b))]
          rfl
        · funext b
          have h2 : finSumFinEquiv.symm (Fin.natAdd l b) = Sum.inr b :=
            finSumFinEquiv.symm_apply_eq.mpr rfl
          apply Subtype.ext
          change (signedGammaToAmbient (realPuiseuxVrvLabel (a .rv (.inr b)))).val =
            Values.vrv (realRVToAmbient (a .rv (finSumFinEquiv.symm (Fin.natAdd l b))))
          rw [h2, signedGammaToAmbient_vrvLabel _ (hs (.inr b))]
          rfl
    have hinter : TGammaDefinable
        ({w : Fin l ⊕ Fin l → RealPuiseuxGamma |
          ∀ a : Fin l, (realPuiseuxGammaEquivSignedValueGroup (w (.inl a))).1 =
            (realPuiseuxGammaEquivSignedValueGroup (w (.inr a))).1} ∩
         {w : Fin l ⊕ Fin l → RealPuiseuxGamma |
          gammaGroundFamilyGraph ⟨T₁.tags, D₁⟩ ⟨T₂.tags, D₂⟩ F.bijection.equiv i j
            (signedGammaToAmbient ∘ w ∘ Sum.inl) (signedGammaToAmbient ∘ w ∘ Sum.inr)}) := by
      unfold TGammaDefinable isRVSet at *
      have h := (Remark49Maps.tGammaDefinable_sameSign l).inter hG_sum
      convert h using 1
      ext a
      simp only [tGammaSharp, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    convert hinter using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      have hx_eq : x.val = w ∘ Sum.inl := hx
      have hy_eq : y.val = w ∘ Sum.inr := hy
      have hfst : (f.toEquiv ⟨i, ⟨signedGammaToAmbient ∘ x.val, x.property⟩⟩).1 = j :=
        (Remark49Maps.traceGammaHomToFun_fst f ⟨i, x⟩).symm.trans (congrArg Sigma.fst hxy)
      have hsnd : (Remark49Maps.traceGammaHomToFun f ⟨i, x⟩).2.val = y.val := by
        change Remark49Maps.traceGammaHomToFun f ⟨i, x⟩ = ⟨j, y⟩ at hxy
        cases hfe : Remark49Maps.traceGammaHomToFun f ⟨i, x⟩ with
        | mk j' y' =>
          rw [hfe] at hxy
          have hj : j' = j := congrArg Sigma.fst hxy
          subst hj
          exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
      refine ⟨fun a => ?_, ?_⟩
      · have hxa : w (.inl a) = x.val a := (congrFun hx_eq a).symm
        have hya : w (.inr a) = y.val a := (congrFun hy_eq a).symm
        rw [hxa, hya, ← congrFun hsnd a]
        exact (Remark49Maps.traceGammaHomToFun_sign f ⟨i, x⟩ a).symm
      · have hxD : signedGammaToAmbient ∘ x.val ∈ (D₁ i).carrier :=
          (Trace.mem_of_eq (h₁ i).symm x.property).1
        have hyD : signedGammaToAmbient ∘ y.val ∈ (D₂ j).carrier :=
          (Trace.mem_of_eq (h₂ j).symm y.property).1
        have hFx := hF ⟨i, ⟨signedGammaToAmbient ∘ x.val, x.property⟩⟩
        refine ⟨⟨signedGammaToAmbient ∘ x.val, hxD⟩, ⟨signedGammaToAmbient ∘ y.val, hyD⟩,
          congrArg (signedGammaToAmbient ∘ ·) hx_eq,
          congrArg (signedGammaToAmbient ∘ ·) hy_eq, ?_⟩
        have hF1 : (F.bijection.equiv ⟨i, ⟨signedGammaToAmbient ∘ x.val, hxD⟩⟩).1 = j :=
          hFx.1.trans hfst
        have hF2 : (F.bijection.equiv ⟨i, ⟨signedGammaToAmbient ∘ x.val, hxD⟩⟩).2.val =
            signedGammaToAmbient ∘ y.val := by
          rw [hFx.2, ← hsnd]
          exact (Remark49Maps.traceGammaHomToFun_ambient f ⟨i, x⟩).symm
        rcases hFval : F.bijection.equiv ⟨i, ⟨signedGammaToAmbient ∘ x.val, hxD⟩⟩ with ⟨j', ⟨v', hv'⟩⟩
        rw [hFval] at hF1 hF2
        dsimp only at hF1 hF2
        subst hF1
        subst hF2
        rfl
    · rintro ⟨hsign, a, b, ha, hb, hab⟩
      have hx_mem : w ∘ Sum.inl ∈ (traceGammaObjToTGamma T₁).piece i := by
        change signedGammaToAmbient ∘ w ∘ Sum.inl ∈ T₁.piece i
        rw [← h₁ i]
        refine ⟨ha ▸ a.property, fun k => ?_⟩
        change signedGammaToAmbient (w (.inl k)) ∈ M₀.toTraceSubstructure.gamma
        rw [← SetLike.mem_coe, ← signedGammaToAmbient_range]
        exact ⟨w (.inl k), rfl⟩
      have hy_mem : w ∘ Sum.inr ∈ (traceGammaObjToTGamma T₂).piece j := by
        change signedGammaToAmbient ∘ w ∘ Sum.inr ∈ T₂.piece j
        rw [← h₂ j]
        refine ⟨hb ▸ b.property, fun k => ?_⟩
        change signedGammaToAmbient (w (.inr k)) ∈ M₀.toTraceSubstructure.gamma
        rw [← SetLike.mem_coe, ← signedGammaToAmbient_range]
        exact ⟨w (.inr k), rfl⟩
      refine ⟨⟨w ∘ Sum.inl, hx_mem⟩, ⟨w ∘ Sum.inr, hy_mem⟩, rfl, rfl, ?_⟩
      have hFx := hF ⟨i, ⟨signedGammaToAmbient ∘ w ∘ Sum.inl, hx_mem⟩⟩
      have ha_sub : (⟨signedGammaToAmbient ∘ w ∘ Sum.inl,
          (Trace.mem_of_eq (h₁ i).symm hx_mem).1⟩ : D₁ i) = a := Subtype.ext ha.symm
      have hF_eq : F.bijection.equiv ⟨i, ⟨signedGammaToAmbient ∘ w ∘ Sum.inl,
          (Trace.mem_of_eq (h₁ i).symm hx_mem).1⟩⟩ = ⟨j, b⟩ := by
        rw [ha_sub]; exact hab
      have hj_eq : (f.toEquiv ⟨i, ⟨signedGammaToAmbient ∘ w ∘ Sum.inl, hx_mem⟩⟩).1 = j :=
        hFx.1.symm.trans (congrArg Sigma.fst hF_eq)
      have hval_eq : (f.toEquiv ⟨i, ⟨signedGammaToAmbient ∘ w ∘ Sum.inl, hx_mem⟩⟩).2.val =
          signedGammaToAmbient ∘ w ∘ Sum.inr := by
        rw [← hFx.2, hF_eq]; exact hb
      refine Remark49Maps.tGammaPoints_ext
        ((Remark49Maps.traceGammaHomToFun_fst f _).trans hj_eq) ?_
      apply Remark49Maps.signedGammaTuple_eq_of_sign_ambient
      · intro k
        exact (Remark49Maps.traceGammaHomToFun_sign f _ k).trans (hsign k)
      · exact (Remark49Maps.traceGammaHomToFun_ambient f _).trans hval_eq

/-- The subcategory functor `Γ_{M₀}[l] ⥤ TΓ[l]`. -/
def traceGammaFunctorToTGamma (l : ℕ) : TraceGammaObj M₀ l ⥤ TGamma l where
  obj := traceGammaObjToTGamma
  map f := traceGammaHomToTGamma f
  map_id T := by
    apply TGammaHom.ext
    apply Equiv.ext
    rintro ⟨i, g⟩
    have hL : (traceGammaHomToTGamma (𝟙 T)).equiv ⟨i, g⟩ =
        Remark49Maps.traceGammaHomToFun (𝟙 T) ⟨i, g⟩ := rfl
    have hR : TGammaHom.equiv (𝟙 (traceGammaObjToTGamma T)) ⟨i, g⟩ = ⟨i, g⟩ := rfl
    rw [hL, hR]
    refine Remark49Maps.tGammaPoints_ext (Remark49Maps.traceGammaHomToFun_fst (𝟙 T) ⟨i, g⟩) ?_
    apply Remark49Maps.signedGammaTuple_eq_of_sign_ambient
    · intro a; exact Remark49Maps.traceGammaHomToFun_sign (𝟙 T) ⟨i, g⟩ a
    · exact Remark49Maps.traceGammaHomToFun_ambient (𝟙 T) ⟨i, g⟩
  map_comp {T₁ T₂ T₃} f g := by
    apply TGammaHom.ext
    apply Equiv.ext
    rintro ⟨i, x⟩
    have hL : (traceGammaHomToTGamma (f ≫ g)).equiv ⟨i, x⟩ =
        Remark49Maps.traceGammaHomToFun (f ≫ g) ⟨i, x⟩ := rfl
    have hR : TGammaHom.equiv (traceGammaHomToTGamma f ≫ traceGammaHomToTGamma g) ⟨i, x⟩ =
        Remark49Maps.traceGammaHomToFun g (Remark49Maps.traceGammaHomToFun f ⟨i, x⟩) := rfl
    rw [hL, hR]
    have hf_sub : (⟨(Remark49Maps.traceGammaHomToFun f ⟨i, x⟩).1,
        ⟨signedGammaToAmbient ∘ (Remark49Maps.traceGammaHomToFun f ⟨i, x⟩).2.val,
          (Remark49Maps.traceGammaHomToFun f ⟨i, x⟩).2.property⟩⟩ : T₂.Carrier) =
        f.toEquiv ⟨i, ⟨signedGammaToAmbient ∘ x.val, x.property⟩⟩ :=
      Remark49Maps.traceGammaCarrier_ext
        (Remark49Maps.traceGammaHomToFun_fst f ⟨i, x⟩)
        (Remark49Maps.traceGammaHomToFun_ambient f ⟨i, x⟩)
    refine Remark49Maps.tGammaPoints_ext ?_ ?_
    · rw [Remark49Maps.traceGammaHomToFun_fst, Remark49Maps.traceGammaHomToFun_fst]
      change (g.toEquiv (f.toEquiv _)).1 = (g.toEquiv _).1
      rw [hf_sub]
    · apply Remark49Maps.signedGammaTuple_eq_of_sign_ambient
      · intro a
        rw [Remark49Maps.traceGammaHomToFun_sign, Remark49Maps.traceGammaHomToFun_sign,
          Remark49Maps.traceGammaHomToFun_sign]
      · rw [Remark49Maps.traceGammaHomToFun_ambient, Remark49Maps.traceGammaHomToFun_ambient]
        change (g.toEquiv (f.toEquiv _)).2.val = (g.toEquiv _).2.val
        rw [hf_sub]

/-! ### Part 4: Vertical Grothendieck ring homomorphisms and residue values -/

/-! #### Part 4A: `traceVFToTVF : K VF_{M₀} →+* K TVF_*` -/

namespace Remark49Maps

theorem traceVF_empty_carrier :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    (traceVFObjToTVF (TraceVFObj.empty M₀)).obj.2.carrier = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hx.1

theorem traceVF_unit_carrier :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    ∃ a₀, (traceVFObjToTVF (TraceVFObj.unit M₀)).obj.2.carrier = {a₀} := by
  let pt : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
      (MixedVariables 0 (Fin 0)) :=
    fun s => match s with | .vf => Fin.elim0 | .rv => Fin.elim0
  refine ⟨pt, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro _
    funext s i
    cases s <;> exact i.elim0
  · rintro rfl
    change realMixedToAmbient Fin.elim0 Fin.elim0 ∈
      (M₀.vfTraceObj (GammaGroundFiniteVFObject.unit remark49Ground.hc remark49Ground.B_Γ)).carrier
    exact ⟨Set.mem_univ _, (mem_realPuiseuxMixedPoints_iff _).mpr ⟨Fin.elim0, Fin.elim0, rfl⟩⟩

theorem traceVF_product_equiv (T₁ T₂ : TraceVFObj M₀) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (mixedProduct (traceVFObjToTVF T₁).obj.2.carrier (traceVFObjToTVF T₂).obj.2.carrier)
      (traceVFObjToTVF (T₁.product T₂)).obj.2.carrier := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  let n₁ := T₁.vfArity; let r₁ := T₁.rvArity
  let n₂ := T₂.vfArity; let r₂ := T₂.rvArity
  let VU := SumVariables (MixedVariables n₁ (Fin r₁)) (MixedVariables n₂ (Fin r₂))
  let W := MixedVariables (n₁ + n₂) (Fin (r₁ + r₂))
  let e_sort : ∀ s : TCsort, VU s ≃ W s
    | .vf => finSumFinEquiv
    | .rv => finSumFinEquiv
  let fwd : SortedAssignment (CanonicalSort realPuiseuxValuationRing) VU →
      SortedAssignment (CanonicalSort realPuiseuxValuationRing) W :=
    fun a s i => a s ((e_sort s).symm i)
  let bwd : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W →
      SortedAssignment (CanonicalSort realPuiseuxValuationRing) VU :=
    fun b s i => b s (e_sort s i)
  have hmem_iff : ∀ b : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W,
      b ∈ realTraceMixedSet (T₁.product T₂).carrier ↔
        bwd b ∈ mixedProduct (realTraceMixedSet T₁.carrier) (realTraceMixedSet T₂.carrier) := by
    intro b
    change ((realVFToAmbient ∘ b .vf) ∘ Fin.castAdd n₂,
            (realRVToAmbient ∘ b .rv) ∘ Fin.castAdd r₂) ∈ T₁.carrier ∧
          ((realVFToAmbient ∘ b .vf) ∘ Fin.natAdd n₁,
            (realRVToAmbient ∘ b .rv) ∘ Fin.natAdd r₁) ∈ T₂.carrier ↔
        (realVFToAmbient ∘ (fun i => b .vf (finSumFinEquiv (.inl i))),
          realRVToAmbient ∘ (fun j => b .rv (finSumFinEquiv (.inl j)))) ∈ T₁.carrier ∧
        (realVFToAmbient ∘ (fun i => b .vf (finSumFinEquiv (.inr i))),
          realRVToAmbient ∘ (fun j => b .rv (finSumFinEquiv (.inr j)))) ∈ T₂.carrier
    rfl
  have hfb : ∀ a, bwd (fwd a) = a := fun a => by
    funext s i; simp only [bwd, fwd, Equiv.symm_apply_apply]
  have hbf : ∀ b, fwd (bwd b) = b := fun b => by
    funext s i; simp only [bwd, fwd, Equiv.apply_symm_apply]
  let e : mixedProduct (realTraceMixedSet T₁.carrier) (realTraceMixedSet T₂.carrier) ≃
      realTraceMixedSet (T₁.product T₂).carrier :=
    { toFun := fun a => ⟨fwd a.val, (hmem_iff (fwd a.val)).mpr (by rw [hfb]; exact a.property)⟩
      invFun := fun b => ⟨bwd b.val, (hmem_iff b.val).mp b.property⟩
      left_inv := fun a => Subtype.ext (hfb a.val)
      right_inv := fun b => Subtype.ext (hbf b.val) }
  refine ⟨e, ?_⟩
  let Z := SumVariables VU W
  have hB : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        (fun s => z s ∘ Sum.inr) ∈ realTraceMixedSet (T₁.product T₂).carrier} :=
    ((traceVFObjToTVF (T₁.product T₂)).obj.2.definable).pullback_relabel (W := Z) (fun _ => Sum.inr)
  have hVF : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (⋂ i : VU .vf, {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        z .vf (.inl i) = z .vf (.inr (e_sort .vf i))}) :=
    SortedDefinableOver.iInter fun i =>
      SortedDefinableOver.coordinate_eq (M := realPuiseuxTCVFStructure)
        (A := realPuiseuxOrdFullBase.carrier) (Var := Z) .vf (.inl i) (.inr (e_sort .vf i))
  have hRV : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (⋂ j : VU .rv, {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        z .rv (.inl j) = z .rv (.inr (e_sort .rv j))}) :=
    SortedDefinableOver.iInter fun j =>
      SortedDefinableOver.coordinate_eq (M := realPuiseuxTCVFStructure)
        (A := realPuiseuxOrdFullBase.carrier) (Var := Z) .rv (.inl j) (.inr (e_sort .rv j))
  have hgr := hB.inter (hVF.inter hRV)
  have hEq :
      {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        ∃ ha : (fun s => z s ∘ Sum.inl) ∈
            mixedProduct (realTraceMixedSet T₁.carrier) (realTraceMixedSet T₂.carrier),
          (e ⟨fun s => z s ∘ Sum.inl, ha⟩).val = fun s => z s ∘ Sum.inr} =
      {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        (fun s => z s ∘ Sum.inr) ∈ realTraceMixedSet (T₁.product T₂).carrier} ∩
      ((⋂ i : VU .vf, {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        z .vf (.inl i) = z .vf (.inr (e_sort .vf i))}) ∩
       (⋂ j : VU .rv, {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        z .rv (.inl j) = z .rv (.inr (e_sort .rv j))})) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨ha, heq⟩
      have hmem : (fun s => z s ∘ Sum.inr) ∈ realTraceMixedSet (T₁.product T₂).carrier :=
        heq ▸ (e ⟨fun s => z s ∘ Sum.inl, ha⟩).property
      refine ⟨hmem, fun i => ?_, fun j => ?_⟩
      · have h := congrFun (congrFun heq .vf) (e_sort .vf i)
        change z .vf (.inl ((e_sort .vf).symm (e_sort .vf i))) = z .vf (.inr (e_sort .vf i)) at h
        rwa [Equiv.symm_apply_apply] at h
      · have h := congrFun (congrFun heq .rv) (e_sort .rv j)
        change z .rv (.inl ((e_sort .rv).symm (e_sort .rv j))) = z .rv (.inr (e_sort .rv j)) at h
        rwa [Equiv.symm_apply_apply] at h
    · rintro ⟨hmem, hvf, hrv⟩
      have ha_eq : (fun s => z s ∘ Sum.inl) = bwd (fun s => z s ∘ Sum.inr) := by
        funext s i
        cases s with
        | vf => exact hvf i
        | rv => exact hrv i
      have ha : (fun s => z s ∘ Sum.inl) ∈
          mixedProduct (realTraceMixedSet T₁.carrier) (realTraceMixedSet T₂.carrier) := by
        rw [ha_eq]
        exact (hmem_iff _).mp hmem
      refine ⟨ha, ?_⟩
      change fwd (fun s => z s ∘ Sum.inl) = fun s => z s ∘ Sum.inr
      rw [ha_eq, hbf]
  change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
    {z : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
      ∃ ha : (fun s => z s ∘ Sum.inl) ∈
          mixedProduct (realTraceMixedSet T₁.carrier) (realTraceMixedSet T₂.carrier),
        (e ⟨fun s => z s ∘ Sum.inl, ha⟩).val = fun s => z s ∘ Sum.inr}
  rw [hEq]
  exact hgr

def traceVFToTVFPlusInvariant :
    PositiveGrothendieck.Invariant (traceVFSemiringPresentation M₀) (R := KPlusTVFStar) := by
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
  refine
    { toFun := fun T =>
        fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (traceVFObjToTVF T).obj
      iso := fun {T₁ T₂} h => by
        obtain ⟨e⟩ := h
        apply fieldClass_of_iso
        have hbij := traceVFHomToTVF e.hom
        exact ⟨hbij.equiv, hbij.graph⟩
      empty :=
        field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.zero _ traceVF_empty_carrier)
      unit :=
        field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.one _ traceVF_unit_carrier)
      product := fun T₁ T₂ =>
        field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.product _ _ _ (traceVF_product_equiv T₁ T₂))
      scissor := fun {A B D E} h => by
        rcases h with ⟨V, X, hX, rfl, rfl, rfl, rfl⟩
        have hE : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            (traceVFObjToTVF (TraceVFObj.empty M₀)).obj = 0 :=
          field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            (.zero _ traceVF_empty_carrier)
        have hdisj : Disjoint (traceVFObjToTVF (M₀.vfTraceObj (V.restrict X hX))).obj.2.carrier
            (traceVFObjToTVF (M₀.vfTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj.2.carrier := by
          rw [Set.disjoint_left]
          intro a ha hb
          exact hb.1.2 ha.1
        have hcov : (traceVFObjToTVF (M₀.vfTraceObj (V.restrict X hX))).obj.2.carrier ∪
            (traceVFObjToTVF (M₀.vfTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj.2.carrier =
            (traceVFObjToTVF (M₀.vfTraceObj V)).obj.2.carrier := by
          ext a
          simp only [Set.mem_union]
          constructor
          · rintro (h | h)
            · exact ⟨hX h.1, h.2⟩
            · exact ⟨h.1.1, h.2⟩
          · intro h
            by_cases ha : realMixedToAmbient (a .vf) (a .rv) ∈ X.carrier
            · exact Or.inl ⟨ha, h.2⟩
            · exact Or.inr ⟨⟨h.1, ha⟩, h.2⟩
        have hcut : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              (traceVFObjToTVF (M₀.vfTraceObj V)).obj =
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              (traceVFObjToTVF (M₀.vfTraceObj (V.restrict X hX))).obj +
            fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
              (traceVFObjToTVF (M₀.vfTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj :=
          field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            (.cut (traceVFObjToTVF (M₀.vfTraceObj V)).obj
              (traceVFObjToTVF (M₀.vfTraceObj (V.restrict X hX))).obj
              (traceVFObjToTVF (M₀.vfTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj
              _ _
              (traceVFObjToTVF (M₀.vfTraceObj (V.restrict X hX))).obj.2.definable
              (traceVFObjToTVF (M₀.vfTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj.2.definable
              hdisj hcov
              (MixedDefinablyEquivalent.refl
                (traceVFObjToTVF (M₀.vfTraceObj (V.restrict X hX))).obj.2.definable)
              (MixedDefinablyEquivalent.refl
                (traceVFObjToTVF (M₀.vfTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj.2.definable))
        rw [hE, add_zero, hcut] }

end Remark49Maps

/-- Positive Grothendieck semiring homomorphism `K₊ VF_{M₀} →+* K₊ TVF_*` reading each
trace VF-object over `puR`. -/
def traceVFToTVFPlus : TraceVFPositiveSemiring M₀ →+* KPlusTVFStar :=
  PositiveGrothendieck.lift (traceVFSemiringPresentation M₀)
    Remark49Maps.traceVFToTVFPlusInvariant

@[simp] theorem traceVFToTVFPlus_class (T : TraceVFObj M₀) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    traceVFToTVFPlus (traceVFSemiringClass T) =
      fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (traceVFObjToTVF T).obj :=
  PositiveGrothendieck.lift_of (traceVFSemiringPresentation M₀)
    Remark49Maps.traceVFToTVFPlusInvariant T

/-- The left vertical Grothendieck ring homomorphism `K VF_{M₀} →+* K TVF_*` of diagram (4.1). -/
def traceVFToTVF : TraceVFGrothendieckRing M₀ →+* KTVFStar :=
  Algebra.GrothendieckAddGroup.liftRingHom
    ((SemiringGroupification.of KPlusTVFStar).comp traceVFToTVFPlus)

@[simp] theorem traceVFToTVF_of (x : TraceVFPositiveSemiring M₀) :
    traceVFToTVF (Algebra.GrothendieckAddGroup.of x) =
      SemiringGroupification.of KPlusTVFStar (traceVFToTVFPlus x) :=
  Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ _

@[simp] theorem traceVFToTVF_class (T : TraceVFObj M₀) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) := Preorder.topology RealPuiseux
    traceVFToTVF (Algebra.GrothendieckAddGroup.of (traceVFSemiringClass T)) =
      SemiringGroupification.of KPlusTVFStar
        (fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase (traceVFObjToTVF T).obj) := by
  rw [traceVFToTVF_of, traceVFToTVFPlus_class]

/-! #### Part 4B: `traceRVToTRV : K RV_{M₀}[*] →+* K TRV[*]`, `P ↦ P`, and quotient map -/

namespace Remark49Maps

theorem traceRV_empty_carrier (k : ℕ) :
    (traceRVObjToTRV (TraceRVObj.empty M₀ k)).obj.carrier = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hs
  exact hs.1

theorem traceRV_unit_carrier :
    ∃ x, (traceRVObjToTRV (TraceRVObj.unit M₀)).obj.carrier = {x} := by
  refine ⟨Fin.elim0, ?_⟩
  ext s
  simp only [Set.mem_singleton_iff]
  constructor
  · intro _; funext i; exact i.elim0
  · rintro rfl
    exact ⟨Set.mem_univ _, (mem_realPuiseuxRVPoints_iff _).mpr ⟨Fin.elim0, rfl⟩⟩

theorem traceRV_product_equiv {k l : ℕ} (T₁ : TraceRVObj M₀ k) (T₂ : TraceRVObj M₀ l) :
    RVDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (productSet (traceRVObjToTRV T₁).obj.carrier (traceRVObjToTRV T₂).obj.carrier)
      (traceRVObjToTRV (T₁.product T₂)).obj.carrier := by
  let r₁ := T₁.arity; let r₂ := T₂.arity
  let fwd : (Fin r₁ ⊕ Fin r₂ → RealPuiseuxRV0) → (Fin (r₁ + r₂) → RealPuiseuxRV0) :=
    fun s i => s (finSumFinEquiv.symm i)
  let bwd : (Fin (r₁ + r₂) → RealPuiseuxRV0) → (Fin r₁ ⊕ Fin r₂ → RealPuiseuxRV0) :=
    fun t i => t (finSumFinEquiv i)
  have hmem_iff : ∀ t : Fin (r₁ + r₂) → RealPuiseuxRV0,
      t ∈ realTraceRVSet (T₁.product T₂).carrier ↔
        bwd t ∈ productSet (realTraceRVSet T₁.carrier) (realTraceRVSet T₂.carrier) := by
    intro t
    rfl
  have hfb : ∀ s, bwd (fwd s) = s := fun s => by
    funext i; simp only [bwd, fwd, Equiv.symm_apply_apply]
  have hbf : ∀ t, fwd (bwd t) = t := fun t => by
    funext i; simp only [bwd, fwd, Equiv.apply_symm_apply]
  let e : productSet (realTraceRVSet T₁.carrier) (realTraceRVSet T₂.carrier) ≃
      realTraceRVSet (T₁.product T₂).carrier :=
    { toFun := fun s => ⟨fwd s.val, (hmem_iff (fwd s.val)).mpr (by rw [hfb]; exact s.property)⟩
      invFun := fun t => ⟨bwd t.val, (hmem_iff t.val).mp t.property⟩
      left_inv := fun s => Subtype.ext (hfb s.val)
      right_inv := fun t => Subtype.ext (hbf t.val) }
  refine ⟨e, ?_⟩
  let Z := RVVariables ((Fin r₁ ⊕ Fin r₂) ⊕ Fin (r₁ + r₂))
  have hB : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        a .rv ∘ Sum.inr ∈ realTraceRVSet (T₁.product T₂).carrier} :=
    ((traceRVObjToTRV (T₁.product T₂)).obj.definable).pullback_relabel (W := Z)
      (fun s => match s with | .vf => PEmpty.elim | .rv => Sum.inr)
  have hCoord : SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (⋂ j : Fin r₁ ⊕ Fin r₂, {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        a .rv (.inl j) = a .rv (.inr (finSumFinEquiv j))}) :=
    SortedDefinableOver.iInter fun j =>
      SortedDefinableOver.coordinate_eq (M := realPuiseuxTCVFStructure)
        (A := realPuiseuxOrdFullBase.carrier) (Var := Z) .rv (.inl j) (.inr (finSumFinEquiv j))
  have hgr := hB.inter hCoord
  have hEq : rvGraph (X := CanonicalSort realPuiseuxValuationRing) (fun s => (e s).val) =
      {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        a .rv ∘ Sum.inr ∈ realTraceRVSet (T₁.product T₂).carrier} ∩
      (⋂ j : Fin r₁ ⊕ Fin r₂, {a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) Z |
        a .rv (.inl j) = a .rv (.inr (finSumFinEquiv j))}) := by
    ext a
    simp only [rvGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨s, hs1, hs2⟩
      have hmem : a .rv ∘ Sum.inr ∈ realTraceRVSet (T₁.product T₂).carrier := by
        rw [← hs2]; exact (e s).property
      refine ⟨hmem, fun j => ?_⟩
      have h1 := congrFun hs1 j
      have h2 := congrFun hs2 (finSumFinEquiv j)
      change s.val (finSumFinEquiv.symm (finSumFinEquiv j)) = a .rv (.inr (finSumFinEquiv j)) at h2
      rw [Equiv.symm_apply_apply] at h2
      exact h1.symm.trans h2
    · rintro ⟨hmem, hcoord⟩
      have hs_eq : a .rv ∘ Sum.inl = bwd (a .rv ∘ Sum.inr) := funext fun j => hcoord j
      have hs : a .rv ∘ Sum.inl ∈
          productSet (realTraceRVSet T₁.carrier) (realTraceRVSet T₂.carrier) := by
        rw [hs_eq]
        exact (hmem_iff _).mp hmem
      refine ⟨⟨a .rv ∘ Sum.inl, hs⟩, rfl, ?_⟩
      change fwd (a .rv ∘ Sum.inl) = a .rv ∘ Sum.inr
      rw [hs_eq, hbf]
  change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
    (rvGraph (X := CanonicalSort realPuiseuxValuationRing) (fun s => (e s).val))
  rw [hEq]
  exact hgr

theorem traceRV_scissor_parts {k : ℕ}
    (V : GammaGroundRVObject remark49Ground.hc remark49Ground.B_Γ k)
    (X : GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      (rawRVSpace (M := remark49Ambient.N) V.arity))
    (hX : X.carrier ⊆ V.domain.carrier) :
    Disjoint (traceRVObjToTRV (M₀.rvTraceObj (V.restrict X hX))).obj.carrier
      (traceRVObjToTRV (M₀.rvTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj.carrier ∧
    (traceRVObjToTRV (M₀.rvTraceObj (V.restrict X hX))).obj.carrier ∪
      (traceRVObjToTRV (M₀.rvTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj.carrier =
      (traceRVObjToTRV (M₀.rvTraceObj V)).obj.carrier := by
  constructor
  · rw [Set.disjoint_left]
    intro s hs1 hs2
    exact hs2.1.2 hs1.1
  · ext s
    simp only [Set.mem_union]
    constructor
    · rintro (h | h)
      · exact ⟨hX h.1, h.2⟩
      · exact ⟨h.1.1, h.2⟩
    · intro h
      by_cases hs : realRVToAmbient ∘ s ∈ X.carrier
      · exact Or.inl ⟨hs, h.2⟩
      · exact Or.inr ⟨⟨h.1, hs⟩, h.2⟩

theorem rvDefinablyEquivalent_of_carrier_eq {n : ℕ}
    {A B : Set (Fin n → RealPuiseuxRV0)} (hA : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase A)
    (hEq : A = B) :
    RVDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier A B := by
  subst hEq
  exact ⟨Equiv.refl _, definable_identity_label realPuiseuxTCVFStructure realPuiseuxOrdFullBase hA⟩

def traceRVToTRVPlusInvariant :
    PositiveGrothendieck.Invariant (traceRVSemiringPresentation M₀) (R := KPlusTRVStar) where
  toFun := fun A =>
    objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase ⟨A.1, (traceRVObjToTRV A.2).obj⟩
  iso := by
    rintro _ _ ⟨k, a, b, ⟨e⟩, rfl, rfl⟩
    exact scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (.iso (traceRVObjToTRV a).obj (traceRVObjToTRV b).obj
        ⟨(traceRVHomToTRV e.hom).equiv, (traceRVHomToTRV e.hom).graph⟩)
  empty :=
    scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (.zero _ (traceRV_empty_carrier 0))
  unit :=
    scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (.one _ traceRV_unit_carrier)
  product := fun A B =>
    scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (.prod (traceRVObjToTRV A.2).obj (traceRVObjToTRV B.2).obj
        (traceRVObjToTRV (A.2.product B.2)).obj
        (traceRV_product_equiv A.2 B.2))
  scissor := fun {A B D E} h => by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ |
      ⟨k, rfl, rfl, rfl, rfl⟩
    · have hE : objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          ⟨k, (traceRVObjToTRV (TraceRVObj.empty M₀ k)).obj⟩ = 0 :=
        scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.zero _ (traceRV_empty_carrier k))
      have hparts := traceRV_scissor_parts V X hX
      have hcut : objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            ⟨k, (traceRVObjToTRV (M₀.rvTraceObj V)).obj⟩ =
          objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            ⟨k, (traceRVObjToTRV (M₀.rvTraceObj (V.restrict X hX))).obj⟩ +
          objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
            ⟨k, (traceRVObjToTRV (M₀.rvTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj⟩ :=
        scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.cut (traceRVObjToTRV (M₀.rvTraceObj V)).obj
            (traceRVObjToTRV (M₀.rvTraceObj (V.restrict X hX))).obj
            (traceRVObjToTRV (M₀.rvTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj
            _ _
            (traceRVObjToTRV (M₀.rvTraceObj (V.restrict X hX))).obj.definable
            (traceRVObjToTRV (M₀.rvTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj.definable
            hparts.1 hparts.2
            (rvDefinablyEquivalent_of_carrier_eq
              (traceRVObjToTRV (M₀.rvTraceObj (V.restrict X hX))).obj.definable rfl)
            (rvDefinablyEquivalent_of_carrier_eq
              (traceRVObjToTRV (M₀.rvTraceObj (V.restrict (V.domain.sdiff X) (fun _ h => h.1)))).obj.definable rfl))
      rw [hE, add_zero, hcut]
    · have hEk : objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          ⟨k, (traceRVObjToTRV (TraceRVObj.empty M₀ k)).obj⟩ = 0 :=
        scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.zero _ (traceRV_empty_carrier k))
      have hE0 : objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          ⟨0, (traceRVObjToTRV (TraceRVObj.empty M₀ 0)).obj⟩ = 0 :=
        scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
          (.zero _ (traceRV_empty_carrier 0))
      rw [hEk, hE0, add_zero]

end Remark49Maps

/-- Positive Grothendieck semiring homomorphism `K₊ RV_{M₀}[*] →+* K₊ TRV[*]`. -/
def traceRVToTRVPlus : TraceRVPositiveSemiring M₀ →+* KPlusTRVStar :=
  PositiveGrothendieck.lift (traceRVSemiringPresentation M₀)
    Remark49Maps.traceRVToTRVPlusInvariant

@[simp] theorem traceRVToTRVPlus_class {k : ℕ} (T : TraceRVObj M₀ k) :
    traceRVToTRVPlus (traceRVSemiringClass T) =
      objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase ⟨k, (traceRVObjToTRV T).obj⟩ :=
  PositiveGrothendieck.lift_of (traceRVSemiringPresentation M₀)
    Remark49Maps.traceRVToTRVPlusInvariant ⟨k, T⟩

/-- The middle vertical Grothendieck ring homomorphism `K RV_{M₀}[*] →+* K TRV[*]`. -/
def traceRVToTRV : TraceRVGrothendieckRing M₀ →+* KTRVStar :=
  Algebra.GrothendieckAddGroup.liftRingHom
    ((SemiringGroupification.of KPlusTRVStar).comp traceRVToTRVPlus)

@[simp] theorem traceRVToTRV_of (x : TraceRVPositiveSemiring M₀) :
    traceRVToTRV (Algebra.GrothendieckAddGroup.of x) =
      SemiringGroupification.of KPlusTRVStar (traceRVToTRVPlus x) :=
  Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ _

@[simp] theorem traceRVToTRV_class {k : ℕ} (T : TraceRVObj M₀ k) :
    traceRVToTRV (Algebra.GrothendieckAddGroup.of (traceRVSemiringClass T)) =
      SemiringGroupification.of KPlusTRVStar
        (objectClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase ⟨k, (traceRVObjToTRV T).obj⟩) := by
  rw [traceRVToTRV_of, traceRVToTRVPlus_class]

theorem traceRVObjToTRV_rvOneObjM_carrier :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    (traceRVObjToTRV (rvOneObjM M₀)).obj.carrier =
      (residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase).carrier := by
  apply Set.ext
  intro (s : Fin 1 → RealPuiseuxRV0)
  change (realRVToAmbient ∘ s ∈ (rvOneObj remark49Ground).domain.carrier ∧
      realRVToAmbient ∘ s ∈ M₀.toTraceSubstructure.rvPoints 1) ↔
    s = (1 : Fin 1 → RealPuiseuxRV0)
  constructor
  · rintro ⟨⟨u, hu⟩, _⟩
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h0 := congrFun hu 0
    have h1 : (realRVToAmbient (s 0)).val = iRVOne := (congrArg Subtype.val h0).symm
    exact realRVToAmbient_injective (Subtype.ext (h1.trans realRVToAmbient_one.symm))
  · rintro rfl
    refine ⟨⟨⟨Fin.elim0, Set.mem_univ _⟩, ?_⟩, (mem_realPuiseuxRVPoints_iff _).mpr ⟨1, rfl⟩⟩
    funext (i : Fin 1)
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    apply Subtype.ext
    exact realRVToAmbient_one.symm

theorem traceRVObjToTRV_rvPositiveObjM_carrier :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    (traceRVObjToTRV (rvPositiveObjM M₀)).obj.carrier =
      (multiplierObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg).carrier := by
  have h1nz : GammaParameters.NonzeroRV (iRVOne : remark49Ambient.N) :=
    ⟨realRVToAmbient_one ▸ (realRVToAmbient 1).property,
     realRVToAmbient_one ▸ realRVToAmbient_ne_zero (show (1 : RealPuiseuxRV0) ≠ 0 from Option.some_ne_none _)⟩
  have hcv1 : GammaParameters.codeValue (iRVOne : remark49Ambient.N) = 1 := by
    rw [GammaParameters.codeValue, dite_eq_left h1nz]
    apply Subtype.ext
    change Values.vrv ⟨iRVOne, h1nz.1⟩ = (1 : Values.Gamma).val
    rw [show (⟨iRVOne, h1nz.1⟩ : CanonicalRV.RVSort remark49Ambient.N) = 1 from
      Subtype.ext RVOperations.one_val.symm]
    exact RVOperations.vrv_one
  have hcv (t : CanonicalRV.RVSort remark49Ambient.N) (ht : t.val ≠ iRVZero) :
      GammaParameters.codeValue t.val = Values.gammaOf t ht := by
    rw [GammaParameters.codeValue, dite_eq_left ⟨t.property, ht⟩]
    rfl
  apply Set.ext
  intro (s : Fin 1 → RealPuiseuxRV0)
  change (((realRVToAmbient (s 0)).val ≠ iRVZero ∧
      GammaParameters.EndpointLogic.codeLt iRVOne (realRVToAmbient (s 0)).val) ∧
      realRVToAmbient ∘ s ∈ M₀.toTraceSubstructure.rvPoints 1) ↔
    unsignedValue realPuiseuxValuationRing (s 0) < 1 ∧ s 0 ≠ 0
  constructor
  · rintro ⟨⟨hnz, hlt⟩, _⟩
    have hs0 : s 0 ≠ 0 := fun h => hnz ((realRVToAmbient_eq_zero_iff _).mpr h)
    refine ⟨?_, hs0⟩
    rw [GammaParameters.EndpointLogic.codeLt_iff (ha := h1nz)
      (hb := ⟨(realRVToAmbient (s 0)).property, hnz⟩),
      hcv1, hcv (realRVToAmbient (s 0)) hnz] at hlt
    have hlt' : 1 < unsignedGammaToAmbient (realPuiseuxSignedLabel (s 0)).2 := by
      rw [unsignedGammaToAmbient_signedLabel (s 0) hs0]
      exact hlt
    have hu_lt : (realPuiseuxSignedLabel (s 0)).2 < 1 :=
      (unsignedGammaToAmbient_lt_one_iff _).mpr hlt'
    rw [unsignedValue_of_signedLabel realPuiseuxValuationRing
      realPuiseuxValuationRing_isOrderConvex (s 0) hs0]
    exact hu_lt
  · rintro ⟨hlt, hs0⟩
    have hnz : (realRVToAmbient (s 0)).val ≠ iRVZero := realRVToAmbient_ne_zero hs0
    refine ⟨⟨hnz, ?_⟩, (mem_realPuiseuxRVPoints_iff _).mpr ⟨s, rfl⟩⟩
    rw [GammaParameters.EndpointLogic.codeLt_iff (ha := h1nz)
      (hb := ⟨(realRVToAmbient (s 0)).property, hnz⟩),
      hcv1, hcv (realRVToAmbient (s 0)) hnz,
      ← unsignedGammaToAmbient_signedLabel (s 0) hs0, ← unsignedGammaToAmbient_lt_one_iff]
    change ((realPuiseuxSignedLabel (s 0)).2 : realPuiseuxValuationRing.ValueGroup) <
      (1 : realPuiseuxValuationRing.ValueGroup)
    rw [← unsignedValue_of_signedLabel realPuiseuxValuationRing
      realPuiseuxValuationRing_isOrderConvex (s 0) hs0]
    exact hlt

theorem traceRVToTRVPlus_rvOneClassM :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    traceRVToTRVPlus (rvOneClassM M₀) =
      residuePointClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  rw [rvOneClassM, traceRVToTRVPlus_class]
  exact scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (.iso _ _ (Remark49Maps.rvDefinablyEquivalent_of_carrier_eq
      (traceRVObjToTRV (rvOneObjM M₀)).obj.definable traceRVObjToTRV_rvOneObjM_carrier))

theorem traceRVToTRVPlus_rvPositiveClassM :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    traceRVToTRVPlus (rvPositiveClassM M₀) =
      multiplierClass realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
        realPuiseuxRVPow realPuiseuxOrdFullBase realPuiseuxOrdNeg := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  rw [rvPositiveClassM, traceRVToTRVPlus_class]
  exact scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (.iso _ _ (Remark49Maps.rvDefinablyEquivalent_of_carrier_eq
      (traceRVObjToTRV (rvPositiveObjM M₀)).obj.definable traceRVObjToTRV_rvPositiveObjM_carrier))

/-- `traceRVToTRV` sends the Section 3 principal element `P = [1(M₀)] - [RV°°(M₀)]` to the
Section 4 principal element `tcvfClassP = [1] - [RV°°]`. -/
@[simp] theorem traceRVToTRV_rvPrincipalPM :
    traceRVToTRV (rvPrincipalPM M₀) = tcvfClassP := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  unfold rvPrincipalPM tcvfClassP tcvfPointClass tcvfMultiplierClass
  rw [map_sub, traceRVToTRV_of, traceRVToTRV_of,
    traceRVToTRVPlus_rvOneClassM, traceRVToTRVPlus_rvPositiveClassM]

/-- The middle vertical quotient homomorphism
`K RV_{M₀}[*] / (P - 1) →+* K TRV[*] / (P - 1)` of diagram (4.1). -/
def traceRVQuotToTRVQuot :
    (TraceRVGrothendieckRing M₀ ⧸ ispIdealM M₀) →+*
      (KTRVStar ⧸ Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) :=
  Ideal.Quotient.lift (ispIdealM M₀)
    ((Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar))).comp traceRVToTRV)
    (by
      intro z hz
      have hle : ispIdealM M₀ ≤ RingHom.ker
          ((Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar))).comp traceRVToTRV) := by
        apply Ideal.span_le.mpr
        rintro w hw
        rw [Set.mem_singleton_iff.mp hw]
        change Ideal.Quotient.mk _ (traceRVToTRV (rvPrincipalPM M₀ - 1)) = 0
        rw [map_sub, traceRVToTRV_rvPrincipalPM, map_one]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      exact hle hz)

@[simp] theorem traceRVQuotToTRVQuot_mk (z : TraceRVGrothendieckRing M₀) :
    traceRVQuotToTRVQuot (Ideal.Quotient.mk (ispIdealM M₀) z) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) (traceRVToTRV z) := rfl

/-! #### Part 4C: Graded RES map, unconditional positive-ray scissor identity, reduced RES map,
and evaluations `[G_m] ↦ -2`, `[𝔸] ↦ -1` -/

namespace Remark49Maps

/-- Presentation invariant for `traceRESToTRESPlus : K₊ RES_{M₀}[*] →+* K₊ TRES[*]`. -/
def traceRESToTRESPlusInvariant :
    PositiveGrothendieck.Invariant (traceRESSemiringPresentation M₀) (R := KPlusTRESStar) where
  toFun A := residueClass (traceRESObjToTRES A.2).obj (traceRESObjToTRES A.2).isResidue
  iso := by
    rintro _ _ ⟨k, a, b, ⟨e⟩, rfl, rfl⟩
    exact residue_class_iso _ _ _ _
      ⟨(traceRVHomToTRV e.hom.hom).equiv, (traceRVHomToTRV e.hom.hom).graph⟩
  empty :=
    residue_class_zero _ _ (Remark49Maps.traceRV_empty_carrier 0)
  unit :=
    residue_class_one _ _ Remark49Maps.traceRV_unit_carrier
  product A B :=
    residue_class_product _ _ _ _ _ _
      (Remark49Maps.traceRV_product_equiv A.2.obj B.2.obj)
  scissor {A B D E} h := by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ |
      ⟨k, rfl, rfl, rfl, rfl⟩
    · have hE : residueClass (traceRESObjToTRES (TraceRESObj.empty M₀ k)).obj
          (traceRESObjToTRES (TraceRESObj.empty M₀ k)).isResidue = 0 :=
        residue_class_zero _ _ (Remark49Maps.traceRV_empty_carrier k)
      have hparts := Remark49Maps.traceRV_scissor_parts V.obj X hX
      have hcut := residue_class_cut
        (traceRESObjToTRES (M₀.resTraceObj V)).obj
        (traceRESObjToTRES (M₀.resTraceObj (V.restrict X hX))).obj
        (traceRESObjToTRES (M₀.resTraceObj (V.restrict (V.obj.domain.sdiff X) (fun _ h => h.1)))).obj
        (traceRESObjToTRES (M₀.resTraceObj V)).isResidue
        (traceRESObjToTRES (M₀.resTraceObj (V.restrict X hX))).isResidue
        (traceRESObjToTRES (M₀.resTraceObj (V.restrict (V.obj.domain.sdiff X) (fun _ h => h.1)))).isResidue
        _ _
        (traceRESObjToTRES (M₀.resTraceObj (V.restrict X hX))).obj.definable
        (traceRESObjToTRES (M₀.resTraceObj (V.restrict (V.obj.domain.sdiff X) (fun _ h => h.1)))).obj.definable
        hparts.1 hparts.2
        (Remark49Maps.rvDefinablyEquivalent_of_carrier_eq
          (traceRESObjToTRES (M₀.resTraceObj (V.restrict X hX))).obj.definable rfl)
        (Remark49Maps.rvDefinablyEquivalent_of_carrier_eq
          (traceRESObjToTRES (M₀.resTraceObj (V.restrict (V.obj.domain.sdiff X) (fun _ h => h.1)))).obj.definable rfl)
      rw [hE, add_zero, hcut]
    · have hEk : residueClass (traceRESObjToTRES (TraceRESObj.empty M₀ k)).obj
          (traceRESObjToTRES (TraceRESObj.empty M₀ k)).isResidue = 0 :=
        residue_class_zero _ _ (Remark49Maps.traceRV_empty_carrier k)
      have hE0 : residueClass (traceRESObjToTRES (TraceRESObj.empty M₀ 0)).obj
          (traceRESObjToTRES (TraceRESObj.empty M₀ 0)).isResidue = 0 :=
        residue_class_zero _ _ (Remark49Maps.traceRV_empty_carrier 0)
      rw [hEk, hE0, add_zero]

end Remark49Maps

/-- Positive Grothendieck semiring homomorphism `K₊ RES_{M₀}[*] →+* K₊ TRES[*]`. -/
def traceRESToTRESPlus : TraceRESPositiveSemiring M₀ →+* KPlusTRESStar :=
  PositiveGrothendieck.lift (traceRESSemiringPresentation M₀)
    Remark49Maps.traceRESToTRESPlusInvariant

@[simp] theorem traceRESToTRESPlus_class {k : ℕ} (T : TraceRESObj M₀ k) :
    traceRESToTRESPlus (traceRESSemiringClass T) =
      residueClass (traceRESObjToTRES T).obj (traceRESObjToTRES T).isResidue :=
  PositiveGrothendieck.lift_of (traceRESSemiringPresentation M₀)
    Remark49Maps.traceRESToTRESPlusInvariant ⟨k, T⟩

/-- Graded residue Grothendieck ring homomorphism `K RES_{M₀}[*] →+* K TRES[*]`. -/
def traceRESToTRES : TraceRESGrothendieckRing M₀ →+* KTRESStar :=
  Algebra.GrothendieckAddGroup.liftRingHom
    ((SemiringGroupification.of KPlusTRESStar).comp traceRESToTRESPlus)

@[simp] theorem traceRESToTRES_of (x : TraceRESPositiveSemiring M₀) :
    traceRESToTRES (Algebra.GrothendieckAddGroup.of x) =
      SemiringGroupification.of KPlusTRESStar (traceRESToTRESPlus x) :=
  Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ _

@[simp] theorem traceRESToTRES_class {k : ℕ} (T : TraceRESObj M₀ k) :
    traceRESToTRES (Algebra.GrothendieckAddGroup.of (traceRESSemiringClass T)) =
      SemiringGroupification.of KPlusTRESStar
        (residueClass (traceRESObjToTRES T).obj (traceRESObjToTRES T).isResidue) := by
  rw [traceRESToTRES_of, traceRESToTRESPlus_class]

/-- `traceRESToTRES` preserves degree: it maps `K RES_{M₀}[k]` into `K TRES[k]`. -/
theorem traceRESToTRES_mem_graded {k : ℕ} {x : TraceRESGrothendieckRing M₀}
    (hx : x ∈ traceRESDegreeSubgroup M₀ k) :
    traceRESToTRES x ∈ KTRESGraded k := by
  obtain ⟨x₀, rfl⟩ := hx
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x₀
  obtain ⟨U, rfl⟩ := gammaGroundRESClass_surjective a
  obtain ⟨V, rfl⟩ := gammaGroundRESClass_surjective b
  change traceRESToTRES (resTraceRingHom M₀ (Retraction.resDegreeHom remark49Ground k
    (Algebra.GrothendieckAddGroup.of (gammaGroundRESClass U) -
      Algebra.GrothendieckAddGroup.of (gammaGroundRESClass V)))) ∈ KTRESGraded k
  rw [map_sub, map_sub, map_sub, Retraction.resDegreeHom_of_object,
    Retraction.resDegreeHom_of_object, resTraceRingHom_of, resTraceRingHom_of,
    resTraceHom_class, resTraceHom_class, traceRESToTRES_class, traceRESToTRES_class]
  exact AddSubgroup.sub_mem _
    (AddSubgroup.subset_closure ⟨_, _, rfl⟩)
    (AddSubgroup.subset_closure ⟨_, _, rfl⟩)

/-- Compatibility of `traceRESToTRESPlus` and `traceRVToTRVPlus` with the inclusions
`RES → RV` on the positive semiring level. -/
theorem includeResidue_comp_traceRESToTRESPlus :
    (includeResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel).comp
        traceRESToTRESPlus =
      traceRVToTRVPlus.comp (resTraceToRV M₀) := by
  apply positivePresentationHom_ext (traceRESSemiringPresentation M₀)
  rintro ⟨k, T⟩
  change includeResidue realPuiseuxTCVFStructure realPuiseuxOrdFullBase realPuiseuxSignedLabel
      (traceRESToTRESPlus (traceRESSemiringClass T)) =
    traceRVToTRVPlus (resTraceToRV M₀ (traceRESSemiringClass T))
  rw [traceRESToTRESPlus_class, includeResidue_class, resTraceToRV_class, traceRVToTRVPlus_class]
  rfl

/-- Compatibility of `traceRESToTRES` and `traceRVToTRV` with the inclusions `K RES[*] → K RV[*]`. -/
theorem includeResidueRingHom_comp_traceRESToTRES :
    includeResidueRingHom.comp traceRESToTRES =
      traceRVToTRV.comp (Algebra.GrothendieckAddGroup.liftRingHom
        (Algebra.GrothendieckAddGroup.ofRingHom.comp (resTraceToRV M₀))) := by
  apply Algebra.GrothendieckAddGroup.ringHom_ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, traceRESToTRES_of,
    Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply]
  change includeResidueRingHom (SemiringGroupification.of KPlusTRESStar (traceRESToTRESPlus x)) =
    traceRVToTRV (Algebra.GrothendieckAddGroup.of (resTraceToRV M₀ x))
  rw [includeResidueRingHom, SemiringGroupification.map_of, traceRVToTRV_of]
  exact congrArg (SemiringGroupification.of KPlusTRVStar)
    (RingHom.congr_fun includeResidue_comp_traceRESToTRESPlus x)

namespace Remark49Maps

/-- Unconditional scissor decomposition `[K⁺] = [1] + [K⁺] + [K⁺]` in `K₊ TRES[*]`, obtained
by cutting `K⁺ = (0, ∞)` at `1` into `{1} ⊔ (0, 1) ⊔ (1, ∞)` and using `x ↦ x⁻¹` on `(0, 1)`
and `x ↦ x - 1` on `(1, ∞)`. -/
theorem kPlusTRESStarPosRay_eq_point_add_two_posRay :
    kPlusTRESStarPosRay =
      kPlusTRESStarPointClass + kPlusTRESStarPosRay + kPlusTRESStarPosRay := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : IsOrderedRing (Residue realPuiseuxValuationRing) :=
    residue_isOrderedRing realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  letI := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let O := realPuiseuxValuationRing
  let hO := realPuiseuxValuationRing_isOrderConvex
  let S := realPuiseuxOrdFullBase
  let Kpos : Set (Fin 1 → RealPuiseuxRV0) := realPuiseuxPosRayObject.carrier
  have hKpos_iff (x : Fin 1 → RealPuiseuxRV0) :
      x ∈ Kpos ↔ ∃ r : Residue O, 0 < r ∧ x 0 = residueRV O r := by
    change x ∈ sharp realPuiseuxTCVFStructure realPuiseuxSignedLabel
      ({1} : Set (Fin 1 → SignedValueGroup O)) ↔ _
    simp only [sharp, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnz, hlab⟩
      have h1 : realPuiseuxSignedLabel (x 0) = 1 := congrFun hlab 0
      have hpos : IsPositiveRV O (x 0) :=
        (signedLabel_pos O hO (hnz 0)).mp (congrArg Prod.fst h1)
      have hu : unsignedValue O (x 0) = 1 := by
        rw [unsignedValue_of_signedLabel O hO (x 0) (hnz 0)]
        exact congrArg (fun p : SignedValueGroup O => (p.2 : O.ValueGroup)) h1
      obtain ⟨r, hr⟩ := (Set.ext_iff.mp (range_residueRV O) (x 0)).mpr (Or.inr hu)
      refine ⟨r, ?_, hr.symm⟩
      have h0lt : (0 : RealPuiseuxRV0) < residueRV O r :=
        hr.symm ▸ (isPositiveRV_iff_pos O hO).mp hpos
      rw [← residueRV_zero O] at h0lt
      exact (residueRV_strictMono O hO).lt_iff_lt.mp h0lt
    · rintro ⟨r, hr, hx⟩
      have hpos : IsPositiveRV O (x 0) := by
        rw [isPositiveRV_iff_pos O hO, hx, ← residueRV_zero O]
        exact residueRV_strictMono O hO hr
      refine ⟨fun i => (Subsingleton.elim i 0).symm ▸ hpos.ne_zero O, funext fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      apply Prod.ext
      · exact (signedLabel_pos O hO (hpos.ne_zero O)).mpr hpos
      · apply Units.ext
        change ((signedLabel O hO (x 0)).2 : O.ValueGroup) = 1
        rw [← unsignedValue_of_signedLabel O hO _ (hpos.ne_zero O), hx]
        exact unsignedValue_residueRV_of_ne_zero O hr.ne'
  let P1 : Set (Fin 1 → RealPuiseuxRV0) := {x | x 0 = 1}
  let P01 : Set (Fin 1 → RealPuiseuxRV0) := {x | x ∈ Kpos ∧ x 0 < 1}
  let P1inf : Set (Fin 1 → RealPuiseuxRV0) := {x | x ∈ Kpos ∧ 1 < x 0}
  let Pne1 : Set (Fin 1 → RealPuiseuxRV0) := {x | x ∈ Kpos ∧ x 0 ≠ 1}
  let x0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => S.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inr 0)
  let p1 : SortedTerm orderedFieldLanguage ℚ
      (fun s => S.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inl ⟨1, Set.mem_univ _⟩)
  have hP1_def : isRVSet realPuiseuxTCVFStructure S P1 :=
    ⟨SortedFormula.equal x0 p1, fun _ => Iff.rfl⟩
  have hne1_def : isRVSet realPuiseuxTCVFStructure S {x : Fin 1 → RealPuiseuxRV0 | x 0 ≠ 1} :=
    ⟨(SortedFormula.equal x0 p1).neg, fun _ => by
      simp only [SortedFormula.realize_neg, SortedFormula.realize, Set.mem_ofPred_eq]; rfl⟩
  have hPne1_def : isRVSet realPuiseuxTCVFStructure S Pne1 :=
    isRVSet_inter realPuiseuxPosRayObject.definable hne1_def
  have hP01_eq_def : isRVSet realPuiseuxTCVFStructure S P01 := by
    have hEq : P01 = Kpos ∩ ({x : Fin 1 → RealPuiseuxRV0 | x 0 ≤ 1} ∩ {x | x 0 ≠ 1}) := by
      ext x; simp only [P01, Set.mem_ofPred_eq, Set.mem_inter_iff, lt_iff_le_and_ne]
    rw [hEq]
    exact isRVSet_inter realPuiseuxPosRayObject.definable
      (isRVSet_inter
        ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .rvLE
          (Fin.cases x0 (Fin.cases p1 fun j => j.elim0)), fun _ => Iff.rfl⟩
        hne1_def)
  have hP1inf_eq_def : isRVSet realPuiseuxTCVFStructure S P1inf := by
    have hEq : P1inf = Kpos ∩ ({x : Fin 1 → RealPuiseuxRV0 | 1 ≤ x 0} ∩ {x | x 0 ≠ 1}) := by
      ext x
      simp only [P1inf, Set.mem_ofPred_eq, Set.mem_inter_iff, lt_iff_le_and_ne]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.symm⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.symm⟩⟩
    rw [hEq]
    exact isRVSet_inter realPuiseuxPosRayObject.definable
      (isRVSet_inter
        ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .rvLE
          (Fin.cases p1 (Fin.cases x0 fun j => j.elim0)), fun _ => Iff.rfl⟩
        hne1_def)
  -- Bijection `P1inf ≃ Kpos` via `x ↦ x - 1` (using `.residue Func.sub`)
  have hP1inf_equiv : RVDefinablyEquivalent realPuiseuxTCVFStructure S.carrier P1inf Kpos := by
    have hsub_mem : ∀ x ∈ P1inf,
        (fun _ : Fin 1 => residueRV O (rvResidue O (x 0) - 1)) ∈ Kpos := by
      intro x ⟨hxK, h1x⟩
      obtain ⟨r, hr0, hxr⟩ := (hKpos_iff x).mp hxK
      rw [hxr, ← residueRV_one O] at h1x
      have h1r : (1 : Residue O) < r := (residueRV_strictMono O hO).lt_iff_lt.mp h1x
      rw [hKpos_iff]
      refine ⟨r - 1, sub_pos.mpr h1r, ?_⟩
      rw [hxr, rvResidue_residueRV O r]
    have hadd_mem : ∀ y ∈ Kpos,
        (fun _ : Fin 1 => residueRV O (rvResidue O (y 0) + 1)) ∈ P1inf := by
      intro y hyK
      obtain ⟨r, hr0, hyr⟩ := (hKpos_iff y).mp hyK
      have hr1 : (1 : Residue O) < r + 1 := lt_add_of_pos_left 1 hr0
      refine ⟨(hKpos_iff _).mpr ⟨r + 1, lt_trans zero_lt_one hr1, ?_⟩, ?_⟩
      · rw [hyr, rvResidue_residueRV O r]
      · change (1 : RealPuiseuxRV0) < residueRV O (rvResidue O (y 0) + 1)
        rw [hyr, rvResidue_residueRV O r, ← residueRV_one O]
        exact residueRV_strictMono O hO hr1
    let e : P1inf ≃ Kpos :=
      { toFun := fun x => ⟨fun _ => residueRV O (rvResidue O (x.val 0) - 1),
          hsub_mem x.val x.property⟩
        invFun := fun y => ⟨fun _ => residueRV O (rvResidue O (y.val 0) + 1),
          hadd_mem y.val y.property⟩
        left_inv := fun x => by
          apply Subtype.ext; funext i
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          obtain ⟨r, _, hxr⟩ := (hKpos_iff x.val).mp x.property.1
          change residueRV O (rvResidue O (residueRV O (rvResidue O (x.val 0) - 1)) + 1) = x.val 0
          rw [rvResidue_residueRV, sub_add_cancel, hxr, rvResidue_residueRV]
        right_inv := fun y => by
          apply Subtype.ext; funext i
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          obtain ⟨r, _, hyr⟩ := (hKpos_iff y.val).mp y.property
          change residueRV O (rvResidue O (residueRV O (rvResidue O (y.val 0) + 1)) - 1) = y.val 0
          rw [rvResidue_residueRV, add_sub_cancel_right, hyr, rvResidue_residueRV] }
    refine ⟨e, ?_⟩
    let xi : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inl 0))
    let yi : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inr 0))
    let q1 : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inl ⟨1, Set.mem_univ _⟩)
    let subTerm : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv :=
      .app (.residue Func.sub) (expandHomogeneousArgs ![xi, q1])
    have hDom : isRVSet realPuiseuxTCVFStructure S
        {w : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 | w ∘ Sum.inl ∈ P1inf} :=
      isRVSet_precomp Sum.inl hP1inf_eq_def
    have hSub : isRVSet realPuiseuxTCVFStructure S
        {w : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 |
          w (.inr 0) = extendResidueOperation O (fun a : Fin 2 → Residue O => a 0 - a 1)
            ![w (.inl 0), 1]} :=
      ⟨SortedFormula.equal yi subTerm, fun a => by
        let v : ∀ s, (S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) → CanonicalSort O s :=
          fun s => Sum.elim (fun p => (p : CanonicalSort O s)) (a s)
        have hargs : homogeneousArgs (s := .rv) (n := 2)
            (fun i => (expandHomogeneousArgs ![xi, q1] i).realize realPuiseuxTCVFStructure v) =
            ![a .rv (.inl 0), 1] := by
          rw [show (fun i => (expandHomogeneousArgs ![xi, q1] i).realize realPuiseuxTCVFStructure v) =
            expandHomogeneousArgs (fun j => (![xi, q1] j).realize realPuiseuxTCVFStructure v) by
            funext i; fin_cases i <;> rfl]
          rw [homogeneousArgs_expand]
          funext j; fin_cases j <;> rfl
        change a .rv (.inr 0) = extendResidueOperation O (fun t : Fin 2 → Residue O => t 0 - t 1)
            ![a .rv (.inl 0), 1] ↔
          a .rv (.inr 0) = extendResidueOperation O (fun t : Fin 2 → Residue O => t 0 - t 1)
            (homogeneousArgs (s := .rv) (n := 2)
              (fun i => (expandHomogeneousArgs ![xi, q1] i).realize realPuiseuxTCVFStructure v))
        rw [hargs]⟩
    have hEq : rvGraph (X := CanonicalSort O) (fun x : P1inf => (e x).val) =
        {a : ∀ s, RVVariables (Fin 1 ⊕ Fin 1) s → CanonicalSort O s |
          a .rv ∈ ({w | w ∘ Sum.inl ∈ P1inf} ∩
            {w | w (.inr 0) = extendResidueOperation O (fun t : Fin 2 → Residue O => t 0 - t 1)
              ![w (.inl 0), 1]})} := by
      ext a
      simp only [rvGraph, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨x, hx, hy⟩
        have hx0 : a .rv (.inl 0) = x.val 0 := (congrFun hx 0).symm
        have hy0 : a .rv (.inr 0) = residueRV O (rvResidue O (x.val 0) - 1) := (congrFun hy 0).symm
        refine ⟨show a .rv ∘ Sum.inl ∈ P1inf from hx ▸ x.property, ?_⟩
        change a .rv (.inr 0) = extendResidueOperation O (fun t : Fin 2 → Residue O => t 0 - t 1)
          ![a .rv (.inl 0), 1]
        obtain ⟨r, _, hxr⟩ := (hKpos_iff x.val).mp x.property.1
        have hmem2 : ∀ i : Fin 2, (![a .rv (.inl 0), (1 : RealPuiseuxRV0)] : Fin 2 → RealPuiseuxRV0) i ∈
            Set.range (residueRV O) := fun i => by
          fin_cases i
          · exact ⟨r, hxr.symm.trans hx0.symm⟩
          · exact ⟨1, residueRV_one O⟩
        rw [extendResidueOperation_of_mem_range O _ hmem2, hy0, hx0]
        congr 1
        change rvResidue O (x.val 0) - 1 = rvResidue O (x.val 0) - rvResidue O 1
        rw [← residueRV_one O, rvResidue_residueRV]
      · rintro ⟨hmem, hsub⟩
        change a .rv (.inr 0) = extendResidueOperation O (fun t : Fin 2 → Residue O => t 0 - t 1)
          ![a .rv (.inl 0), 1] at hsub
        refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, funext fun j => ?_⟩
        have hj : j = 0 := Subsingleton.elim j 0; subst hj
        obtain ⟨r, _, hxr⟩ := (hKpos_iff (a .rv ∘ Sum.inl)).mp hmem.1
        have hmem2 : ∀ i : Fin 2, (![a .rv (.inl 0), (1 : RealPuiseuxRV0)] : Fin 2 → RealPuiseuxRV0) i ∈
            Set.range (residueRV O) := fun i => by
          fin_cases i
          · exact ⟨r, hxr.symm⟩
          · exact ⟨1, residueRV_one O⟩
        rw [extendResidueOperation_of_mem_range O _ hmem2] at hsub
        change residueRV O (rvResidue O (a .rv (.inl 0)) - 1) = a .rv (.inr 0)
        rw [hsub]
        congr 1
        change rvResidue O (a .rv (.inl 0)) - 1 = rvResidue O (a .rv (.inl 0)) - rvResidue O 1
        rw [← residueRV_one O, rvResidue_residueRV]
    rw [hEq]
    exact isRVSet_inter hDom hSub
  -- Bijection `P01 ≃ P1inf` via `x ↦ x⁻¹` (using `.rvInv`)
  have hP01_equiv : RVDefinablyEquivalent realPuiseuxTCVFStructure S.carrier P01 P1inf := by
    have hinv_pos_of_pos {r : Residue O} (hr : (0 : Residue O) < r) : (0 : Residue O) < r⁻¹ := by
      by_contra h
      have hle : r⁻¹ ≤ 0 := not_lt.mp h
      have h1 : (1 : Residue O) ≤ 0 := by
        calc (1 : Residue O) = r * r⁻¹ := (mul_inv_cancel₀ hr.ne').symm
          _ ≤ r * 0 := mul_le_mul_of_nonneg_left hle hr.le
          _ = 0 := mul_zero r
      exact not_lt.mpr h1 zero_lt_one
    have hinv_01 : ∀ x ∈ P01, (fun i : Fin 1 => (x i)⁻¹) ∈ P1inf := by
      intro x ⟨hxK, hx1⟩
      obtain ⟨r, hr0, hxr⟩ := (hKpos_iff x).mp hxK
      rw [hxr, ← residueRV_one O] at hx1
      have hrlt1 : r < 1 := (residueRV_strictMono O hO).lt_iff_lt.mp hx1
      have hr_inv_gt1 : (1 : Residue O) < r⁻¹ := by
        by_contra h
        have hle : r⁻¹ ≤ 1 := not_lt.mp h
        have h1 : (1 : Residue O) ≤ r := by
          calc (1 : Residue O) = r * r⁻¹ := (mul_inv_cancel₀ hr0.ne').symm
            _ ≤ r * 1 := mul_le_mul_of_nonneg_left hle hr0.le
            _ = r := mul_one r
        exact not_lt.mpr h1 hrlt1
      have hxinv : (x 0)⁻¹ = residueRV O r⁻¹ := by
        rw [hxr, ← residueRV_inv O r]
      refine ⟨(hKpos_iff _).mpr ⟨r⁻¹, hinv_pos_of_pos hr0, hxinv⟩, ?_⟩
      change (1 : RealPuiseuxRV0) < (x 0)⁻¹
      rw [hxinv, ← residueRV_one O]
      exact residueRV_strictMono O hO hr_inv_gt1
    have hinv_1inf : ∀ y ∈ P1inf, (fun i : Fin 1 => (y i)⁻¹) ∈ P01 := by
      intro y ⟨hyK, h1y⟩
      obtain ⟨r, hr0, hyr⟩ := (hKpos_iff y).mp hyK
      rw [hyr, ← residueRV_one O] at h1y
      have h1r : (1 : Residue O) < r := (residueRV_strictMono O hO).lt_iff_lt.mp h1y
      have hr_inv_lt1 : r⁻¹ < 1 := by
        by_contra h
        have hle : 1 ≤ r⁻¹ := not_lt.mp h
        have h1 : r ≤ 1 := by
          calc r = r * 1 := (mul_one r).symm
            _ ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left hle hr0.le
            _ = 1 := mul_inv_cancel₀ hr0.ne'
        exact not_lt.mpr h1 h1r
      have hyinv : (y 0)⁻¹ = residueRV O r⁻¹ := by
        rw [hyr, ← residueRV_inv O r]
      refine ⟨(hKpos_iff _).mpr ⟨r⁻¹, hinv_pos_of_pos hr0, hyinv⟩, ?_⟩
      change (y 0)⁻¹ < (1 : RealPuiseuxRV0)
      rw [hyinv, ← residueRV_one O]
      exact residueRV_strictMono O hO hr_inv_lt1
    let e : P01 ≃ P1inf :=
      { toFun := fun x => ⟨fun i => (x.val i)⁻¹, hinv_01 x.val x.property⟩
        invFun := fun y => ⟨fun i => (y.val i)⁻¹, hinv_1inf y.val y.property⟩
        left_inv := fun x => Subtype.ext (funext fun i => inv_inv (x.val i))
        right_inv := fun y => Subtype.ext (funext fun i => inv_inv (y.val i)) }
    refine ⟨e, ?_⟩
    let xi : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inl 0))
    let yi : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inr 0))
    let invTerm : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv :=
      .app .rvInv (Fin.cases xi fun j => j.elim0)
    have hDom : isRVSet realPuiseuxTCVFStructure S
        {w : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 | w ∘ Sum.inl ∈ P01} :=
      isRVSet_precomp Sum.inl hP01_eq_def
    have hInv : isRVSet realPuiseuxTCVFStructure S
        {w : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 | w (.inr 0) = (w (.inl 0))⁻¹} :=
      ⟨SortedFormula.equal yi invTerm, fun _ => Iff.rfl⟩
    have hEq : rvGraph (X := CanonicalSort O) (fun x : P01 => (e x).val) =
        {a : ∀ s, RVVariables (Fin 1 ⊕ Fin 1) s → CanonicalSort O s |
          a .rv ∈ ({w | w ∘ Sum.inl ∈ P01} ∩ {w | w (.inr 0) = (w (.inl 0))⁻¹})} := by
      ext a
      simp only [rvGraph, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨x, hx, hy⟩
        exact ⟨show a .rv ∘ Sum.inl ∈ P01 from hx ▸ x.property,
          (congrFun hy 0).symm.trans (congrArg Inv.inv (congrFun hx 0))⟩
      · rintro ⟨hmem, hinv⟩
        refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, funext fun j => ?_⟩
        have hj : j = 0 := Subsingleton.elim j 0; subst hj
        exact hinv.symm
    rw [hEq]
    exact isRVSet_inter hDom hInv
  have hP01_Kpos : RVDefinablyEquivalent realPuiseuxTCVFStructure S.carrier P01 Kpos :=
    RVDefinablyEquivalent.trans hP01_equiv hP1inf_equiv
  have hP1_eq : P1 = (residuePointObject O hO realPuiseuxRVPow S).carrier := by
    ext x
    change x 0 = 1 ↔ x = (1 : Fin 1 → RealPuiseuxRV0)
    constructor
    · intro h; funext i; exact (Subsingleton.elim i 0).symm ▸ h
    · intro h; exact congrFun h 0
  have hdisj1 : Disjoint P1 Pne1 := by
    rw [Set.disjoint_left]; intro x hx1 hxne; exact hxne.2 hx1
  have hcov1 : P1 ∪ Pne1 = Kpos := by
    ext x
    simp only [Set.mem_union, P1, Pne1, Set.mem_ofPred_eq]
    constructor
    · rintro (h1 | ⟨hK, _⟩)
      · exact (hKpos_iff x).mpr ⟨1, zero_lt_one, h1.trans (residueRV_one O).symm⟩
      · exact hK
    · intro hK
      by_cases h1 : x 0 = 1
      · exact Or.inl h1
      · exact Or.inr ⟨hK, h1⟩
  have hdisj2 : Disjoint P01 P1inf := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact lt_asymm hx1.2 hx2.2
  have hcov2 : P01 ∪ P1inf = Pne1 := by
    ext x
    simp only [Set.mem_union, P01, P1inf, Pne1, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hK, hlt⟩ | ⟨hK, hgt⟩)
      · exact ⟨hK, ne_of_lt hlt⟩
      · exact ⟨hK, ne_of_gt hgt⟩
    · rintro ⟨hK, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hK, hlt⟩
      · exact Or.inr ⟨hK, hgt⟩
  let Une1 : RVObject realPuiseuxTCVFStructure S 1 :=
    realPuiseuxPosRayObject.restrict
      (show Pne1 ⊆ realPuiseuxPosRayObject.carrier from fun _ h => h.1) hPne1_def
  have hUne1_res : Une1.IsResidue realPuiseuxTCVFStructure S realPuiseuxSignedLabel :=
    realPuiseuxPosRayObject.restrict_residue realPuiseuxSignedLabel
      (by
        change (Set.range fun x : sharp realPuiseuxTCVFStructure realPuiseuxSignedLabel
            ({1} : Set (Fin 1 → SignedValueGroup O)) => realPuiseuxSignedLabel ∘ x.val).Finite
        exact (Set.finite_singleton (1 : Fin 1 → SignedValueGroup O)).subset
          fun _ ⟨x, hx⟩ => hx ▸ x.2.2) _ _
  have hcut1 : kPlusTRESStarPosRay = kPlusTRESStarPointClass + residueClass Une1 hUne1_res :=
    residue_class_cut realPuiseuxPosRayObject
      (residuePointObject O hO realPuiseuxRVPow S) Une1 _
      (residuePoint_finite O hO realPuiseuxRVPow S realPuiseuxSignedLabel) hUne1_res
      P1 Pne1 hP1_def hPne1_def hdisj1 hcov1
      (rvDefinablyEquivalent_of_carrier_eq hP1_def hP1_eq)
      (rvDefinablyEquivalent_of_carrier_eq hPne1_def rfl)
  have hcut2 : residueClass Une1 hUne1_res = kPlusTRESStarPosRay + kPlusTRESStarPosRay :=
    residue_class_cut Une1 realPuiseuxPosRayObject realPuiseuxPosRayObject hUne1_res _ _
      P01 P1inf hP01_eq_def hP1inf_eq_def hdisj2 hcov2 hP01_Kpos hP1inf_equiv
  calc kPlusTRESStarPosRay
      = kPlusTRESStarPointClass + residueClass Une1 hUne1_res := hcut1
    _ = kPlusTRESStarPointClass + (kPlusTRESStarPosRay + kPlusTRESStarPosRay) := by rw [hcut2]
    _ = kPlusTRESStarPointClass + kPlusTRESStarPosRay + kPlusTRESStarPosRay :=
      (add_assoc _ _ _).symm

/-- Unconditionally in `K TRES`, the class of the positive residue ray `K⁺` equals `-1`. -/
theorem forgetDegreeRingHom_posRay :
    forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) =
      (-1 : KTRES) := by
  have h1 := congrArg (fun z => forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar z))
    kPlusTRESStarPosRay_eq_point_add_two_posRay
  rw [RingHom.map_add (SemiringGroupification.of KPlusTRESStar),
    RingHom.map_add (SemiringGroupification.of KPlusTRESStar),
    RingHom.map_add forgetDegreeRingHom, RingHom.map_add forgetDegreeRingHom] at h1
  change forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) =
    forgetDegreeRingHom kTRESStarPointClass +
      forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) +
      forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) at h1
  rw [forgetDegreeRingHom_point] at h1
  calc forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay)
      = (1 + forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) +
          forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay)) -
          forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) - 1 := by ring
    _ = forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) -
          forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) - 1 := by
        rw [← h1]
    _ = -1 := by ring

/-- Carrier of the real trace of `Section3RVChartBridge.nativeRES ... (RESFibreObjects.fibre ... α 1 ...)`:
all nonzero elements `s ∈ RV₀(puR)` whose image in `Γ(U)` equals `α`. -/
theorem realTraceRVSet_nativeFibre (α : Values.Gamma (M := remark49Ambient.N))
    (hα : GammaParameters.GammaDefinableClosureAtBase remark49Ground.B_Γ α) :
    (traceRESObjToTRES (M₀.resTraceObj
      (Section3RVChartBridge.nativeRES remark49Ground.hc
        (RESFibreObjects.fibre remark49Ground.B_Γ α 1 hα
          (GammaGroupNames.one_definable_base remark49Ground.B_Γ))))).obj.carrier =
    {s : Fin 1 → RealPuiseuxRV0 |
      s 0 ≠ 0 ∧ signedGammaToAmbient (realPuiseuxVrvLabel (s 0)) = α} := by
  apply Set.ext
  intro (s : Fin 1 → RealPuiseuxRV0)
  change (realRVToAmbient ∘ s ∈
      (Section3RVChartBridge.native remark49Ground.hc
        (RESFibreObjects.fibre remark49Ground.B_Γ α 1 hα
          (GammaGroupNames.one_definable_base remark49Ground.B_Γ)).toChart).domain.carrier ∧
      realRVToAmbient ∘ s ∈ M₀.toTraceSubstructure.rvPoints 1) ↔
    s 0 ≠ 0 ∧ signedGammaToAmbient (realPuiseuxVrvLabel (s 0)) = α
  constructor
  · rintro ⟨⟨hvalid, hval⟩, _⟩
    have hnz : (realRVToAmbient (s 0)).val ≠ iRVZero := (hvalid 0).2
    have hs0 : s 0 ≠ 0 := fun h => hnz ((realRVToAmbient_eq_zero_iff _).mpr h)
    refine ⟨hs0, ?_⟩
    rw [signedGammaToAmbient_vrvLabel (s 0) hs0]
    have hcv : GammaParameters.codeValue (realRVToAmbient (s 0)).val =
        Values.gammaOf (realRVToAmbient (s 0)) hnz := by
      rw [GammaParameters.codeValue, dite_eq_left ⟨(realRVToAmbient (s 0)).property, hnz⟩]
      rfl
    exact hcv.symm.trans hval
  · rintro ⟨hs0, hval⟩
    refine ⟨⟨fun i => ?_, ?_⟩, (mem_realPuiseuxRVPoints_iff _).mpr ⟨s, rfl⟩⟩
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi
      exact ⟨(realRVToAmbient (s 0)).property, realRVToAmbient_ne_zero hs0⟩
    · have hnz := realRVToAmbient_ne_zero hs0
      change GammaParameters.codeValue (realRVToAmbient (s 0)).val = α
      rw [GammaParameters.codeValue, dite_eq_left ⟨(realRVToAmbient (s 0)).property, hnz⟩]
      change Values.gammaOf (realRVToAmbient (s 0)) hnz = α
      rw [← signedGammaToAmbient_vrvLabel (s 0) hs0]
      exact hval

/-- Carrier of the real trace of `RESFibreObjects.torus`: `{s | unsignedValue O (s 0) = 1}`. -/
theorem realTraceRVSet_nativeTorus :
    (traceRESObjToTRES (M₀.resTraceObj
      (Section3RVChartBridge.nativeRES remark49Ground.hc
        (RESFibreObjects.torus remark49Ground.B_Γ)))).obj.carrier =
    {s : Fin 1 → RealPuiseuxRV0 | unsignedValue realPuiseuxValuationRing (s 0) = 1} := by
  unfold RESFibreObjects.torus
  rw [realTraceRVSet_nativeFibre]
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs0, hval⟩
    rw [signedGammaToAmbient_vrvLabel (s 0) hs0] at hval
    have h1 : unsignedGammaToAmbient (realPuiseuxSignedLabel (s 0)).2 = unsignedGammaToAmbient 1 := by
      rw [unsignedGammaToAmbient_signedLabel (s 0) hs0, map_one]; exact hval
    have hu := unsignedGammaToAmbient_injective h1
    rw [unsignedValue_of_signedLabel realPuiseuxValuationRing
      realPuiseuxValuationRing_isOrderConvex (s 0) hs0, hu]
    rfl
  · intro hu
    have hs0 : s 0 ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
    refine ⟨hs0, ?_⟩
    rw [signedGammaToAmbient_vrvLabel (s 0) hs0, ← unsignedGammaToAmbient_signedLabel (s 0) hs0]
    have h2 : (realPuiseuxSignedLabel (s 0)).2 = 1 := by
      apply Units.ext
      change ((realPuiseuxSignedLabel (s 0)).2 : realPuiseuxValuationRing.ValueGroup) = 1
      rw [← unsignedValue_of_signedLabel realPuiseuxValuationRing
        realPuiseuxValuationRing_isOrderConvex (s 0) hs0]
      exact hu
    rw [h2, map_one]

/-- Carrier of the real trace of `RESFibreObjects.point`: `{fun _ => 1}`. -/
theorem realTraceRVSet_nativePoint :
    letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
    letI : LinearOrder (Residue realPuiseuxValuationRing) :=
      residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
      standardStructure (Residue realPuiseuxValuationRing)
    (traceRESObjToTRES (M₀.resTraceObj
      (Section3RVChartBridge.nativeRES remark49Ground.hc
        (RESFibreObjects.point remark49Ground.B_Γ)))).obj.carrier =
    (residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      realPuiseuxRVPow realPuiseuxOrdFullBase).carrier := by
  apply Set.ext
  intro (s : Fin 1 → RealPuiseuxRV0)
  change (realRVToAmbient ∘ s ∈
      (Section3RVChartBridge.native remark49Ground.hc
        (RESFibreObjects.point remark49Ground.B_Γ).toChart).domain.carrier ∧
      realRVToAmbient ∘ s ∈ M₀.toTraceSubstructure.rvPoints 1) ↔
    s = (1 : Fin 1 → RealPuiseuxRV0)
  constructor
  · rintro ⟨hdom, _⟩
    funext i
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    have h0 : (realRVToAmbient (s 0)).val = (1 : CanonicalRV.RVSort remark49Ambient.N).val :=
      congrFun hdom (0 : Fin 1)
    exact realRVToAmbient_injective (Subtype.ext (h0.trans (RVOperations.one_val.trans realRVToAmbient_one.symm)))
  · rintro rfl
    refine ⟨?_, (mem_realPuiseuxRVPoints_iff _).mpr ⟨1, rfl⟩⟩
    funext (i : Fin 1)
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    change (realRVToAmbient 1).val = (1 : CanonicalRV.RVSort remark49Ambient.N).val
    exact realRVToAmbient_one.trans RVOperations.one_val.symm

/-- For every `B_Γ`-definable `α ∈ Γ(U)`, the real trace of `α^♯` is definably equivalent
over `puR` (with all parameters allowed) to the real trace of `G_m`, via multiplication by
an element `c ∈ RV(puR)` of value `α`. -/
theorem fibre_realTrace_equiv_torus (α : Values.Gamma (M := remark49Ambient.N))
    (hα : GammaParameters.GammaDefinableClosureAtBase remark49Ground.B_Γ α) :
    RVDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (traceRESObjToTRES (M₀.resTraceObj
        (Section3RVChartBridge.nativeRES remark49Ground.hc
          (RESFibreObjects.fibre remark49Ground.B_Γ α 1 hα
            (GammaGroupNames.one_definable_base remark49Ground.B_Γ))))).obj.carrier
      (traceRESObjToTRES (M₀.resTraceObj
        (Section3RVChartBridge.nativeRES remark49Ground.hc
          (RESFibreObjects.torus remark49Ground.B_Γ)))).obj.carrier := by
  have hαM : α ∈ M₀.toTraceSubstructure.gamma := hdiv₀.gammaDefinable_mem_gamma hα
  have hα_range : α ∈ Set.range signedGammaToAmbient := by
    rw [signedGammaToAmbient_range]; exact hαM
  obtain ⟨g, hg⟩ := hα_range
  obtain ⟨c, hc0, hcg_signed⟩ := signedLabel_rep realPuiseuxValuationRing
    realPuiseuxValuationRing_isOrderConvex (realPuiseuxGammaEquivSignedValueGroup g)
  have hcg : realPuiseuxVrvLabel c = g := by
    change realPuiseuxGammaEquivSignedValueGroup.symm (realPuiseuxSignedLabel c) = g
    rw [show realPuiseuxSignedLabel c = realPuiseuxGammaEquivSignedValueGroup g from hcg_signed,
      MulEquiv.symm_apply_apply]
  let cInv : RealPuiseuxRV0 := c⁻¹
  have hcInv0 : cInv ≠ 0 := by
    cases c with
    | none => exact absurd rfl hc0
    | some u => exact Option.some_ne_none _
  have hc_mul_inv : c * cInv = 1 := by
    cases c with
    | none => exact absurd rfl hc0
    | some u => exact congrArg some (mul_inv_cancel u)
  have hc_inv_mul : cInv * c = 1 := by
    cases c with
    | none => exact absurd rfl hc0
    | some u => exact congrArg some (inv_mul_cancel u)
  have hval_mul (t : RealPuiseuxRV0) (ht : t ≠ 0) :
      signedGammaToAmbient (realPuiseuxVrvLabel (c * t)) =
        α * signedGammaToAmbient (realPuiseuxVrvLabel t) := by
    rw [signedGammaToAmbient_vrvLabel _ (mul_ne_zero hc0 ht),
      signedGammaToAmbient_vrvLabel _ ht, ← hg, ← hcg,
      signedGammaToAmbient_vrvLabel _ hc0]
    apply Subtype.ext
    change Values.vrv (realRVToAmbient (c * t)) =
      Values.vrv (realRVToAmbient c) * Values.vrv (realRVToAmbient t)
    rw [realRVToAmbient_mul]
    exact RVOperations.vrv_mul (realRVToAmbient c) (realRVToAmbient t)
  have h1ne0 : (1 : RealPuiseuxRV0) ≠ 0 := Option.some_ne_none _
  have hval_cInv : signedGammaToAmbient (realPuiseuxVrvLabel cInv) = α⁻¹ := by
    have h1 := hval_mul cInv hcInv0
    rw [hc_mul_inv, signedGammaToAmbient_vrvLabel 1 h1ne0] at h1
    have h1eq : Values.gammaOf (realRVToAmbient 1) (realRVToAmbient_ne_zero h1ne0) = 1 := by
      apply Subtype.ext
      change Values.vrv (realRVToAmbient 1) = (1 : Values.Gamma).val
      rw [show realRVToAmbient 1 = 1 from Subtype.ext (realRVToAmbient_one.trans RVOperations.one_val.symm)]
      exact RVOperations.vrv_one
    rw [h1eq] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  let A : Set (Fin 1 → RealPuiseuxRV0) := (traceRESObjToTRES (M₀.resTraceObj
    (Section3RVChartBridge.nativeRES remark49Ground.hc
      (RESFibreObjects.fibre remark49Ground.B_Γ α 1 hα
        (GammaGroupNames.one_definable_base remark49Ground.B_Γ))))).obj.carrier
  let B : Set (Fin 1 → RealPuiseuxRV0) := (traceRESObjToTRES (M₀.resTraceObj
    (Section3RVChartBridge.nativeRES remark49Ground.hc
      (RESFibreObjects.torus remark49Ground.B_Γ)))).obj.carrier
  have hA_eq : A = {s : Fin 1 → RealPuiseuxRV0 |
      s 0 ≠ 0 ∧ signedGammaToAmbient (realPuiseuxVrvLabel (s 0)) = α} :=
    realTraceRVSet_nativeFibre α hα
  have hB_eq : B = {s : Fin 1 → RealPuiseuxRV0 |
      s 0 ≠ 0 ∧ signedGammaToAmbient (realPuiseuxVrvLabel (s 0)) = 1} :=
    realTraceRVSet_nativeFibre 1 (GammaGroupNames.one_definable_base remark49Ground.B_Γ)
  have htoB : ∀ s ∈ A, (fun i => cInv * s i) ∈ B := by
    intro s hs
    rw [hA_eq] at hs
    rw [hB_eq]
    refine ⟨mul_ne_zero hcInv0 hs.1, ?_⟩
    rw [signedGammaToAmbient_vrvLabel _ (mul_ne_zero hcInv0 hs.1)]
    have hmul : Values.gammaOf (realRVToAmbient (cInv * s 0))
        (realRVToAmbient_ne_zero (mul_ne_zero hcInv0 hs.1)) =
        Values.gammaOf (realRVToAmbient cInv) (realRVToAmbient_ne_zero hcInv0) *
        Values.gammaOf (realRVToAmbient (s 0)) (realRVToAmbient_ne_zero hs.1) := by
      apply Subtype.ext
      change Values.vrv (realRVToAmbient (cInv * s 0)) =
        Values.vrv (realRVToAmbient cInv) * Values.vrv (realRVToAmbient (s 0))
      rw [realRVToAmbient_mul]
      exact RVOperations.vrv_mul (realRVToAmbient cInv) (realRVToAmbient (s 0))
    rw [hmul, ← signedGammaToAmbient_vrvLabel cInv hcInv0,
      ← signedGammaToAmbient_vrvLabel (s 0) hs.1, hval_cInv, hs.2, inv_mul_cancel]
  have htoA : ∀ t ∈ B, (fun i => c * t i) ∈ A := by
    intro t ht
    rw [hB_eq] at ht
    rw [hA_eq]
    refine ⟨mul_ne_zero hc0 ht.1, ?_⟩
    rw [hval_mul (t 0) ht.1, ht.2, mul_one]
  have hcancel_left (x : RealPuiseuxRV0) : c * (cInv * x) = x := by
    cases c with
    | none => exact absurd rfl hc0
    | some u =>
      cases x with
      | none => rfl
      | some v => exact congrArg some (mul_inv_cancel_left u v)
  have hcancel_right (x : RealPuiseuxRV0) : cInv * (c * x) = x := by
    cases c with
    | none => exact absurd rfl hc0
    | some u =>
      cases x with
      | none => rfl
      | some v => exact congrArg some (inv_mul_cancel_left u v)
  let e : A ≃ B :=
    { toFun := fun s => ⟨fun i => cInv * s.val i, htoB s.val s.property⟩
      invFun := fun t => ⟨fun i => c * t.val i, htoA t.val t.property⟩
      left_inv := fun s => Subtype.ext (funext fun i => hcancel_left (s.val i))
      right_inv := fun t => Subtype.ext (funext fun i => hcancel_right (t.val i)) }
  change RVDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier A B
  refine ⟨e, ?_⟩
  let S := realPuiseuxOrdFullBase
  have hA_def : isRVSet realPuiseuxTCVFStructure S A :=
    (traceRESObjToTRES (M₀.resTraceObj
      (Section3RVChartBridge.nativeRES remark49Ground.hc
        (RESFibreObjects.fibre remark49Ground.B_Γ α 1 hα
          (GammaGroupNames.one_definable_base remark49Ground.B_Γ))))).obj.definable
  let xi : SortedTerm orderedFieldLanguage ℚ
      (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inl 0))
  let yi : SortedTerm orderedFieldLanguage ℚ
      (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inr 0))
  let pc : SortedTerm orderedFieldLanguage ℚ
      (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inl ⟨cInv, Set.mem_univ _⟩)
  have hDom : isRVSet realPuiseuxTCVFStructure S {w : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 | w ∘ Sum.inl ∈ A} :=
    isRVSet_precomp Sum.inl hA_def
  have hMul : isRVSet realPuiseuxTCVFStructure S
      {w : Fin 1 ⊕ Fin 1 → RealPuiseuxRV0 | w (.inr 0) = cInv * w (.inl 0)} :=
    ⟨SortedFormula.equal yi (rvMulTerm pc xi), fun _ => Iff.rfl⟩
  have hEq : rvGraph (X := CanonicalSort realPuiseuxValuationRing) (fun s : A => (e s).val) =
      {a : ∀ s, RVVariables (Fin 1 ⊕ Fin 1) s → CanonicalSort realPuiseuxValuationRing s |
        a .rv ∈ ({w | w ∘ Sum.inl ∈ A} ∩ {w | w (.inr 0) = cInv * w (.inl 0)})} := by
    ext a
    simp only [rvGraph, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨s, hs1, hs2⟩
      exact ⟨show a .rv ∘ Sum.inl ∈ A from hs1 ▸ s.property,
        (congrFun hs2 0).symm.trans (congrArg (cInv * ·) (congrFun hs1 0))⟩
    · rintro ⟨hmem, hmul⟩
      refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, funext fun j => ?_⟩
      have hj : j = 0 := Subsingleton.elim j 0; subst hj
      exact hmul.symm
  rw [hEq]
  exact isRVSet_inter hDom hMul

/-- The class of the real trace of `RESFibreObjects.torus` in `K₊ TRES[*]` equals
`[K⁺] + [K⁺]`. -/
theorem traceRESToTRESPlus_nativeTorus :
    traceRESToTRESPlus (traceRESSemiringClass (M₀.resTraceObj
      (Section3RVChartBridge.nativeRES remark49Ground.hc
        (RESFibreObjects.torus remark49Ground.B_Γ)))) =
      kPlusTRESStarPosRay + kPlusTRESStarPosRay := by
  letI := rvLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let O := realPuiseuxValuationRing
  let S := realPuiseuxOrdFullBase
  rw [traceRESToTRESPlus_class]
  let T := traceRESObjToTRES (M₀.resTraceObj
    (Section3RVChartBridge.nativeRES remark49Ground.hc
      (RESFibreObjects.torus remark49Ground.B_Γ)))
  have hT_car : T.obj.carrier = {s : Fin 1 → RealPuiseuxRV0 | unsignedValue O (s 0) = 1} :=
    realTraceRVSet_nativeTorus
  let Apos : Set (Fin 1 → RealPuiseuxRV0) := {s | unsignedValue O (s 0) = 1 ∧ 0 ≤ s 0}
  let Aneg : Set (Fin 1 → RealPuiseuxRV0) := {s | unsignedValue O (s 0) = 1 ∧ s 0 ≤ 0}
  let x0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => S.carrier s ⊕ RVVariables (Fin 1) s) .rv := .var (.inr 0)
  let z0 : SortedTerm orderedFieldLanguage ℚ
      (fun s => S.carrier s ⊕ RVVariables (Fin 1) s) .rv := rvZeroTerm
  have hAnz_def : isRVSet realPuiseuxTCVFStructure S {s : Fin 1 → RealPuiseuxRV0 | unsignedValue O (s 0) = 1} :=
    ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .residueNonzero
      (Fin.cases x0 fun j => j.elim0), fun _ => Iff.rfl⟩
  have hApos_def : isRVSet realPuiseuxTCVFStructure S Apos :=
    isRVSet_inter hAnz_def
      ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .rvLE
        (Fin.cases z0 (Fin.cases x0 fun j => j.elim0)), fun _ => Iff.rfl⟩
  have hAneg_def : isRVSet realPuiseuxTCVFStructure S Aneg :=
    isRVSet_inter hAnz_def
      ⟨SortedFormula.rel (L := orderedFieldLanguage) (E := ℚ) .rvLE
        (Fin.cases x0 (Fin.cases z0 fun j => j.elim0)), fun _ => Iff.rfl⟩
  have hApos_eq : Apos = realPuiseuxPosRayObject.carrier := by
    ext s
    change (unsignedValue O (s 0) = 1 ∧ 0 ≤ s 0) ↔
      s ∈ sharp realPuiseuxTCVFStructure realPuiseuxSignedLabel
        ({1} : Set (Fin 1 → SignedValueGroup O))
    simp only [sharp, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hle⟩
      have hne : s 0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      have hpos : IsPositiveRV O (s 0) :=
        (isPositiveRV_iff_pos O realPuiseuxValuationRing_isOrderConvex).mpr
          (lt_of_le_of_ne hle hne.symm)
      refine ⟨fun i => (Subsingleton.elim i 0).symm ▸ hne, funext fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      apply Prod.ext
      · exact (signedLabel_pos O realPuiseuxValuationRing_isOrderConvex hne).mpr hpos
      · apply Units.ext
        change ((signedLabel O realPuiseuxValuationRing_isOrderConvex (s 0)).2 : O.ValueGroup) = 1
        rw [← unsignedValue_of_signedLabel O realPuiseuxValuationRing_isOrderConvex _ hne]
        exact hu
    · rintro ⟨hnz, hlab⟩
      have h1 : realPuiseuxSignedLabel (s 0) = 1 := congrFun hlab 0
      have hpos : IsPositiveRV O (s 0) :=
        (signedLabel_pos O realPuiseuxValuationRing_isOrderConvex (hnz 0)).mp (congrArg Prod.fst h1)
      refine ⟨?_, ((isPositiveRV_iff_pos O realPuiseuxValuationRing_isOrderConvex).mp hpos).le⟩
      rw [unsignedValue_of_signedLabel O realPuiseuxValuationRing_isOrderConvex (s 0) (hnz 0)]
      exact congrArg (fun p : SignedValueGroup O => (p.2 : O.ValueGroup)) h1
  have hneg_equiv : RVDefinablyEquivalent realPuiseuxTCVFStructure S.carrier Aneg Apos := by
    let m1 : RealPuiseuxRV0 := rv O (-1)
    have hm1_val : unsignedValue O m1 = 1 := by
      change unsignedValue O (rv O (-1)) = 1
      rw [unsignedValue_rv, O.valuation.map_neg, map_one]
    have hm1_inv (t : RealPuiseuxRV0) : m1 * (m1 * t) = t := by
      obtain ⟨x, rfl⟩ := rv_surjective O t
      change rv O (-1) * (rv O (-1) * rv O x) = rv O x
      rw [← map_mul, ← map_mul, neg_one_mul, neg_one_mul, neg_neg]
    have hm1_neg (t : RealPuiseuxRV0) (ht : t ≠ 0) : (0 : RealPuiseuxRV0) ≤ m1 * t ↔ t ≤ 0 := by
      obtain ⟨x, rfl⟩ := rv_surjective O t
      have hx0 : x ≠ 0 := fun h => ht (by rw [h, map_zero])
      have hm : m1 * rv O x = rv O (-x) := by
        change rv O (-1) * rv O x = rv O (-x); rw [← map_mul, neg_one_mul]
      rw [hm]
      have hpos_iff (y : RealPuiseux) (hy : y ≠ 0) : (0 : RealPuiseuxRV0) ≤ rv O y ↔ 0 < y := by
        have hne : rv O y ≠ 0 := fun h => hy ((rv_eq_zero_iff O).mp h)
        constructor
        · intro hle; by_contra hyn
          have hle0 : rv O y ≤ rv O 0 :=
            (rv_le_rv_iff O realPuiseuxValuationRing_isOrderConvex).mpr
              (Or.inl (lt_of_le_of_ne (not_lt.mp hyn) hy).le)
          rw [map_zero] at hle0
          exact not_lt.mpr hle (lt_of_le_of_ne hle0 hne)
        · intro hypos
          exact ((isPositiveRV_iff_pos O realPuiseuxValuationRing_isOrderConvex).mp
            ⟨⟨y, hypos⟩, rfl⟩).le
      have hle_iff (y : RealPuiseux) (hy : y ≠ 0) : rv O y ≤ (0 : RealPuiseuxRV0) ↔ y < 0 := by
        have hne : rv O y ≠ 0 := fun h => hy ((rv_eq_zero_iff O).mp h)
        constructor
        · intro hle; by_contra hyn
          have h0lt : (0 : RealPuiseuxRV0) < rv O y :=
            (isPositiveRV_iff_pos O realPuiseuxValuationRing_isOrderConvex).mp
              ⟨⟨y, lt_of_le_of_ne (not_lt.mp hyn) hy.symm⟩, rfl⟩
          exact not_lt.mpr hle h0lt
        · intro hylt
          have hle0 : rv O y ≤ rv O 0 :=
            (rv_le_rv_iff O realPuiseuxValuationRing_isOrderConvex).mpr (Or.inl hylt.le)
          rwa [map_zero] at hle0
      rw [hpos_iff (-x) (neg_ne_zero.mpr hx0), hle_iff x hx0, neg_pos]
    have h1 : ∀ s ∈ Aneg, (fun i => m1 * s i) ∈ Apos := fun s ⟨hu, hle⟩ => by
      have hne : s 0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      exact ⟨by rw [map_mul, hm1_val, hu, one_mul], (hm1_neg (s 0) hne).mpr hle⟩
    have h2 : ∀ s ∈ Apos, (fun i => m1 * s i) ∈ Aneg := fun s ⟨hu, hle⟩ => by
      have hne : s 0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      have hm_ne : m1 * s 0 ≠ 0 := fun h0 => by
        have h' : unsignedValue O (m1 * s 0) = 0 := by rw [h0, map_zero]
        rw [map_mul, hm1_val, hu, one_mul] at h'; exact one_ne_zero h'
      refine ⟨by rw [map_mul, hm1_val, hu, one_mul], ?_⟩
      exact (hm1_neg (m1 * s 0) hm_ne).mp (by rw [hm1_inv]; exact hle)
    let e : Aneg ≃ Apos :=
      { toFun := fun s => ⟨fun i => m1 * s.val i, h1 s.val s.property⟩
        invFun := fun s => ⟨fun i => m1 * s.val i, h2 s.val s.property⟩
        left_inv := fun s => Subtype.ext (funext fun i => hm1_inv (s.val i))
        right_inv := fun s => Subtype.ext (funext fun i => hm1_inv (s.val i)) }
    refine ⟨e, ?_⟩
    let xi : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inl 0))
    let yi : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inr (.inr 0))
    let pm1 : SortedTerm orderedFieldLanguage ℚ
        (fun s => S.carrier s ⊕ RVVariables (Fin 1 ⊕ Fin 1) s) .rv := .var (.inl ⟨m1, Set.mem_univ _⟩)
    have hEq : rvGraph (X := CanonicalSort O) (fun s : Aneg => (e s).val) =
        {a : ∀ s, RVVariables (Fin 1 ⊕ Fin 1) s → CanonicalSort O s |
          a .rv ∈ ({w | w ∘ Sum.inl ∈ Aneg} ∩ {w | w (.inr 0) = m1 * w (.inl 0)})} := by
      ext a
      simp only [rvGraph, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨s, hs1, hs2⟩
        exact ⟨show a .rv ∘ Sum.inl ∈ Aneg from hs1 ▸ s.property,
          (congrFun hs2 0).symm.trans (congrArg (m1 * ·) (congrFun hs1 0))⟩
      · rintro ⟨hmem, hmul⟩
        refine ⟨⟨a .rv ∘ Sum.inl, hmem⟩, rfl, funext fun j => ?_⟩
        have hj : j = 0 := Subsingleton.elim j 0; subst hj
        exact hmul.symm
    rw [hEq]
    exact isRVSet_inter (isRVSet_precomp Sum.inl hAneg_def)
      ⟨SortedFormula.equal yi (rvMulTerm pm1 xi), fun _ => Iff.rfl⟩
  have hdisj : Disjoint Apos Aneg := by
    rw [Set.disjoint_left]
    intro s ⟨hu, h0le⟩ ⟨_, hle0⟩
    have h0 : s 0 = 0 := le_antisymm hle0 h0le
    rw [h0, map_zero] at hu; exact zero_ne_one hu
  have hcov : Apos ∪ Aneg = T.obj.carrier := by
    rw [hT_car]; ext s; simp only [Set.mem_union, Set.mem_ofPred_eq, Apos, Aneg]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      rcases le_total (0 : RealPuiseuxRV0) (s 0) with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
  exact residue_class_cut T.obj realPuiseuxPosRayObject realPuiseuxPosRayObject T.isResidue _ _
    Apos Aneg hApos_def hAneg_def hdisj hcov
    (rvDefinablyEquivalent_of_carrier_eq hApos_def hApos_eq)
    (hApos_eq ▸ hneg_equiv)

/-- Intermediate homomorphism from the ordinary RES ring `RESOrdinaryRing.Ring B_Γ` to `K TRES`. -/
def ordinaryRESToTRES :
    RESOrdinaryRing.Ring remark49Ground.B_Γ →+* KTRES :=
  (forgetDegreeRingHom.comp (traceRESToTRES.comp (resTraceRingHom M₀))).comp
    (Section3RESRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ).toRingHom

theorem ordinaryRESToTRES_kills_kernel :
    RingHom.ker (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ) ≤
      RingHom.ker ordinaryRESToTRES := by
  rw [RESDimensionFreeReduction.kernel_fromOrdinary]
  refine sup_le ?_ ?_
  · rw [RESDimensionFreeRing.degreeIdeal_eq_pointIdeal,
      RESDimensionFreeRing.pointIdeal_eq_manuscript]
    apply Ideal.span_le.mpr
    rintro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change ordinaryRESToTRES
        (RESOrdinaryRing.objectClass (RESFibreObjects.point remark49Ground.B_Γ) - 1) = 0
    rw [map_sub, map_one]
    have hpt : ordinaryRESToTRES
        (RESOrdinaryRing.objectClass (RESFibreObjects.point remark49Ground.B_Γ)) = 1 := by
      letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
      letI : LinearOrder (Residue realPuiseuxValuationRing) :=
        residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
      letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
        standardStructure (Residue realPuiseuxValuationRing)
      change forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
        ((Section3RESRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ)
          (RESOrdinaryRing.objectClass (RESFibreObjects.point remark49Ground.B_Γ))))) = 1
      rw [Section3RESRingEquivalences.ordinary_class]
      change forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
        (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass
          (Section3RVChartBridge.nativeRES remark49Ground.hc
            (RESFibreObjects.point remark49Ground.B_Γ)))))) = 1
      rw [resTraceRingHom_of, resTraceHom_class, traceRESToTRES_class]
      have heq : residueClass (traceRESObjToTRES (M₀.resTraceObj
            (Section3RVChartBridge.nativeRES remark49Ground.hc
              (RESFibreObjects.point remark49Ground.B_Γ)))).obj
          (traceRESObjToTRES (M₀.resTraceObj
            (Section3RVChartBridge.nativeRES remark49Ground.hc
              (RESFibreObjects.point remark49Ground.B_Γ)))).isResidue =
          kPlusTRESStarPointClass :=
        residue_class_iso _ _ _ _
          (rvDefinablyEquivalent_of_carrier_eq
            (traceRESObjToTRES _).obj.definable realTraceRVSet_nativePoint)
      rw [heq]
      exact forgetDegreeRingHom_point
    rw [hpt, sub_self]
  · apply Ideal.span_le.mpr
    rintro x ⟨α, hα, rfl⟩
    change ordinaryRESToTRES
      (RESOrdinaryRing.objectClass
        (RESFibreObjects.fibre remark49Ground.B_Γ α 1 hα
          (GammaGroupNames.one_definable_base remark49Ground.B_Γ)) -
        RESOrdinaryRing.objectClass (RESFibreObjects.torus remark49Ground.B_Γ)) = 0
    rw [map_sub]
    apply sub_eq_zero.mpr
    change forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
      ((Section3RESRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ)
        (RESOrdinaryRing.objectClass _)))) =
      forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
      ((Section3RESRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ)
        (RESOrdinaryRing.objectClass _))))
    rw [Section3RESRingEquivalences.ordinary_class, Section3RESRingEquivalences.ordinary_class]
    change forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
        (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass _)))) =
      forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
        (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass _))))
    rw [resTraceRingHom_of, resTraceRingHom_of, resTraceHom_class, resTraceHom_class,
      traceRESToTRES_class, traceRESToTRES_class]
    congr 2
    exact residue_class_iso _ _ _ _ (fibre_realTrace_equiv_torus α hα)

end Remark49Maps

/-- Ring homomorphism `!K RES →+* K TRES` descended from `forgetDegree ∘ traceRESToTRES ∘ trace`. -/
def reducedRESToTRES : ReducedRESRing remark49Ground →+* KTRES :=
  let hsurj : Function.Surjective (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ) := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, rfl⟩
  let e := RingHom.quotientKerEquivOfSurjective hsurj
  (Ideal.Quotient.lift (RingHom.ker (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ))
    Remark49Maps.ordinaryRESToTRES
    (fun _ hz => Remark49Maps.ordinaryRESToTRES_kills_kernel hz)).comp e.symm.toRingHom

theorem reducedRESToTRES_comp_fromOrdinary :
    reducedRESToTRES.comp (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ) =
      Remark49Maps.ordinaryRESToTRES := by
  apply RingHom.ext
  intro x
  let hsurj : Function.Surjective (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ) := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨w, rfl⟩
  have hq : (RingHom.quotientKerEquivOfSurjective hsurj).symm
      (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ x) =
      Ideal.Quotient.mk (RingHom.ker (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ)) x :=
    (RingHom.quotientKerEquivOfSurjective hsurj).symm_apply_eq.mpr rfl
  dsimp only [reducedRESToTRES, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [hq]
  rfl

theorem reducedRESToTRES_comp_resToReducedRES :
    reducedRESToTRES.comp (Retraction.resToReducedRES remark49Ground) =
      forgetDegreeRingHom.comp (traceRESToTRES.comp (resTraceRingHom M₀)) := by
  apply RingHom.ext
  intro x
  change (reducedRESToTRES.comp (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ))
    ((Section3RESRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ).symm x) = _
  rw [reducedRESToTRES_comp_fromOrdinary]
  change forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
    ((Section3RESRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ)
      ((Section3RESRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ).symm x)))) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- The right vertical Grothendieck ring homomorphism `!K RES_{M₀} →+* K TRES` of diagram (4.1),
descended from `reducedRESToTRES` modulo `R_{M₀}`. -/
def reducedRESTraceToTRES : ReducedRESTraceRing M₀ →+* KTRES :=
  Ideal.Quotient.lift (reducedRESTraceIdeal M₀) reducedRESToTRES (by
    intro z hz
    have hle : reducedRESTraceIdeal M₀ ≤ RingHom.ker reducedRESToTRES := by
      unfold reducedRESTraceIdeal
      rw [Ideal.map_le_iff_le_comap]
      apply Ideal.span_le.mpr
      rintro w ⟨x, y, hxy, rfl⟩
      change reducedRESToTRES (Retraction.resToReducedRES remark49Ground
        (Algebra.GrothendieckAddGroup.of x - Algebra.GrothendieckAddGroup.of y)) = 0
      have hc := RingHom.congr_fun reducedRESToTRES_comp_resToReducedRES
        (Algebra.GrothendieckAddGroup.of x - Algebra.GrothendieckAddGroup.of y)
      change reducedRESToTRES (Retraction.resToReducedRES remark49Ground _) =
        forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀ _)) at hc
      rw [hc, map_sub, resTraceRingHom_of, resTraceRingHom_of]
      have hxy' : resTraceHom M₀ x = resTraceHom M₀ y := hxy
      rw [hxy', sub_self, map_zero, map_zero]
    exact hle hz)

@[simp] theorem reducedRESTraceToTRES_mk (z : ReducedRESRing remark49Ground) :
    reducedRESTraceToTRES (reducedRESTraceQuotient M₀ z) = reducedRESToTRES z := rfl

/-- Compatibility of the graded and reduced residue trace homomorphisms:
`reducedRESTraceToTRES ∘ resTraceToReducedRESTrace M₀ = forgetDegreeRingHom ∘ traceRESToTRES`. -/
theorem reducedRESTraceToTRES_comp_resTraceToReducedRESTrace :
    reducedRESTraceToTRES.comp (resTraceToReducedRESTrace M₀) =
      forgetDegreeRingHom.comp traceRESToTRES := by
  apply RingHom.ext
  intro z
  obtain ⟨w, rfl⟩ := resTraceRingHom_surjective M₀ z
  change reducedRESTraceToTRES (resTraceToReducedRESTrace M₀ (resTraceRingHom M₀ w)) =
    forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀ w))
  have h1 := RingHom.congr_fun (resTraceToReducedRESTrace_comp_resTraceRingHom M₀) w
  change resTraceToReducedRESTrace M₀ (resTraceRingHom M₀ w) =
    reducedRESTraceQuotient M₀ (Retraction.resToReducedRES remark49Ground w) at h1
  rw [h1, reducedRESTraceToTRES_mk]
  exact RingHom.congr_fun reducedRESToTRES_comp_resToReducedRES w

/-- Evaluation on the multiplicative torus class: `[G_m] ↦ -2` in `K TRES`. -/
@[simp] theorem reducedRESTraceToTRES_torus :
    reducedRESTraceToTRES (reducedRESTraceTorusClass M₀) = (-2 : KTRES) := by
  unfold reducedRESTraceTorusClass
  rw [reducedRESTraceToTRES_mk]
  have htor : Retraction.reducedRESTorusClass remark49Ground =
      RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ
        (RESOrdinaryRing.objectClass (RESFibreObjects.torus remark49Ground.B_Γ)) := rfl
  rw [htor]
  have h1 := RingHom.congr_fun reducedRESToTRES_comp_fromOrdinary
    (RESOrdinaryRing.objectClass (RESFibreObjects.torus remark49Ground.B_Γ))
  change reducedRESToTRES (RESDimensionFreeReduction.fromOrdinary remark49Ground.B_Γ _) =
    Remark49Maps.ordinaryRESToTRES _ at h1
  rw [h1]
  change forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
    ((Section3RESRingEquivalences.ordinary remark49Ground.hc remark49Ground.B_Γ)
      (RESOrdinaryRing.objectClass (RESFibreObjects.torus remark49Ground.B_Γ))))) = -2
  rw [Section3RESRingEquivalences.ordinary_class]
  change forgetDegreeRingHom (traceRESToTRES (resTraceRingHom M₀
    (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass
      (Section3RVChartBridge.nativeRES remark49Ground.hc
        (RESFibreObjects.torus remark49Ground.B_Γ)))))) = -2
  rw [resTraceRingHom_of, resTraceHom_class, traceRESToTRES_of,
    Remark49Maps.traceRESToTRESPlus_nativeTorus,
    RingHom.map_add (SemiringGroupification.of KPlusTRESStar),
    RingHom.map_add forgetDegreeRingHom,
    Remark49Maps.forgetDegreeRingHom_posRay]
  ring

/-- Evaluation on the affine line class: `[𝔸] ↦ -1` in `K TRES`. -/
@[simp] theorem reducedRESTraceToTRES_affine :
    reducedRESTraceToTRES (reducedRESTraceAffineClass M₀) = (-1 : KTRES) := by
  rw [reducedRESTraceAffineClass_eq M₀, RingHom.map_add reducedRESTraceToTRES,
    reducedRESTraceToTRES_torus, RingHom.map_one reducedRESTraceToTRES]
  ring

/-- Under any ring isomorphism `eK : K TRES ≃+* ℤ` (for instance `kTRESEquivInt`),
`[G_m]` maps to `-2`. -/
@[simp] theorem reducedRESTraceToTRES_torus_int (eK : KTRES ≃+* ℤ) :
    eK (reducedRESTraceToTRES (reducedRESTraceTorusClass M₀)) = -2 := by
  change eK.toRingHom (reducedRESTraceToTRES (reducedRESTraceTorusClass M₀)) = -2
  have h2 : (-2 : KTRES) = -(1 + 1) := by ring
  rw [reducedRESTraceToTRES_torus, h2, RingHom.map_neg eK.toRingHom,
    RingHom.map_add eK.toRingHom, RingHom.map_one eK.toRingHom]
  rfl

/-- Under any ring isomorphism `eK : K TRES ≃+* ℤ` (for instance `kTRESEquivInt`),
`[𝔸]` maps to `-1`. -/
@[simp] theorem reducedRESTraceToTRES_affine_int (eK : KTRES ≃+* ℤ) :
    eK (reducedRESTraceToTRES (reducedRESTraceAffineClass M₀)) = -1 := by
  change eK.toRingHom (reducedRESTraceToTRES (reducedRESTraceAffineClass M₀)) = -1
  rw [reducedRESTraceToTRES_affine, RingHom.map_neg eK.toRingHom, RingHom.map_one eK.toRingHom]

/-- Extension of `reducedRESTraceToTRES` to the localization `!K RES_{M₀}[[𝔸]^{-1}] →+* K TRES`,
using that `[𝔸]` maps to the unit `-1`. -/
def reducedRESTraceAffineLocToTRES : ReducedRESTraceAffineLoc M₀ →+* KTRES :=
  IsLocalization.Away.lift (reducedRESTraceAffineClass M₀) (g := reducedRESTraceToTRES) (by
    rw [reducedRESTraceToTRES_affine]
    exact (isUnit_one (M := KTRES)).neg)

@[simp] theorem reducedRESTraceAffineLocToTRES_algebraMap (x : ReducedRESTraceRing M₀) :
    reducedRESTraceAffineLocToTRES
        (algebraMap (ReducedRESTraceRing M₀) (ReducedRESTraceAffineLoc M₀) x) =
      reducedRESTraceToTRES x :=
  IsLocalization.Away.lift_eq (reducedRESTraceAffineClass M₀) (g := reducedRESTraceToTRES) _ x

@[simp] theorem reducedRESTraceAffineLocToTRES_inv :
    reducedRESTraceAffineLocToTRES (reducedRESTraceAffineInv M₀) = (-1 : KTRES) := by
  have h1 := congrArg reducedRESTraceAffineLocToTRES (reducedRESTraceAffineClass_mul_inv M₀)
  rw [RingHom.map_mul reducedRESTraceAffineLocToTRES,
    RingHom.map_one reducedRESTraceAffineLocToTRES,
    reducedRESTraceAffineLocToTRES_algebraMap, reducedRESTraceToTRES_affine] at h1
  calc reducedRESTraceAffineLocToTRES (reducedRESTraceAffineInv M₀)
      = -((-1 : KTRES) * reducedRESTraceAffineLocToTRES (reducedRESTraceAffineInv M₀)) := by ring
    _ = -1 := congrArg (- ·) h1

/-! #### Part 4D: `gammaTraceToTGamma : K Γ_{M₀}[*] →+* K TΓ[*]` -/

namespace Remark49Maps

theorem tGammaDefinable_diag_on {l : ℕ} {D : Set (Fin l → RealPuiseuxGamma)}
    (hD : TGammaDefinable D) :
    TGammaDefinable {w : Fin l ⊕ Fin l → RealPuiseuxGamma |
      w ∘ Sum.inl ∈ D ∧ w ∘ Sum.inl = w ∘ Sum.inr} := by
  have hid := TGammaHom.definable (𝟙 (tGammaSingle D hD)) PUnit.unit PUnit.unit
  have hEq : {w : Fin l ⊕ Fin l → RealPuiseuxGamma |
        w ∘ Sum.inl ∈ D ∧ w ∘ Sum.inl = w ∘ Sum.inr} =
      {w : Fin l ⊕ Fin l → RealPuiseuxGamma |
        ∃ (x : (tGammaSingle D hD).piece PUnit.unit)
          (y : (tGammaSingle D hD).piece PUnit.unit),
          x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
          TGammaHom.equiv (𝟙 (tGammaSingle D hD)) ⟨PUnit.unit, x⟩ = ⟨PUnit.unit, y⟩} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hw, heq⟩
      exact ⟨⟨w ∘ Sum.inl, hw⟩, ⟨w ∘ Sum.inl, hw⟩, rfl, heq, rfl⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      have hxy' : x = y := eq_of_heq (Sigma.mk.inj hxy).2
      subst hxy'
      exact ⟨hx ▸ x.property, hx.symm.trans hy⟩
  rw [hEq]
  exact hid

theorem tGammaDefinable_empty_sum (l : ℕ) :
    TGammaDefinable (∅ : Set (Fin l ⊕ Fin l → RealPuiseuxGamma)) := by
  let U : TGamma l :=
    { Tag := Bool
      piece _ := Set.univ
      isDefinable _ := by
        have h : (Set.univ : Set (Fin l → RealPuiseuxGamma)) = realTraceGammaSet Set.univ := rfl
        rw [h]
        exact realTraceGammaSet_definable
          (GammaGroundDefSet.univ remark49Ground.hc remark49Ground.B_Γ
            ((volumeGammaSpace remark49Ground.hc).power (Fin l))) }
  have h := TGammaHom.definable (𝟙 U) false true
  have hEq : (∅ : Set (Fin l ⊕ Fin l → RealPuiseuxGamma)) =
      {w : Fin l ⊕ Fin l → RealPuiseuxGamma |
        ∃ (x : U.piece false) (y : U.piece true),
          x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
          TGammaHom.equiv (𝟙 U) ⟨false, x⟩ = ⟨true, y⟩} := by
    ext w
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
    rintro ⟨_, _, _, _, hxy⟩
    exact Bool.false_ne_true (congrArg Sigma.fst hxy)
  rw [hEq]
  exact h

theorem traceGamma_empty_isEmpty (k : ℕ) :
    IsEmpty (traceGammaObjToTGamma (TraceGammaObj.empty M₀ k)).Points :=
  ⟨fun p => p.1.elim0⟩

theorem traceGamma_unit_unique :
    Nonempty (Unique (traceGammaObjToTGamma (TraceGammaObj.unit M₀)).Points) := by
  have hmem : (Fin.elim0 : Fin 0 → RealPuiseuxGamma) ∈
      (traceGammaObjToTGamma (TraceGammaObj.unit M₀)).piece (0 : Fin 1) :=
    ⟨Set.mem_univ _, fun i => i.elim0⟩
  refine ⟨{ default := ⟨(0 : Fin 1), ⟨Fin.elim0, hmem⟩⟩, uniq := fun p => ?_ }⟩
  let tag : Fin 1 := p.1
  have hp1 : tag = 0 := Subsingleton.elim tag 0
  refine tGammaPoints_ext hp1 ?_
  funext i
  exact i.elim0

def traceGamma_product_hom {k l : ℕ} (T₁ : TraceGammaObj M₀ k) (T₂ : TraceGammaObj M₀ l) :
    (traceGammaObjToTGamma T₁).prod (traceGammaObjToTGamma T₂) ⟶
      traceGammaObjToTGamma (T₁.product T₂) where
  equiv :=
    { toFun := fun p => ⟨finProdFinEquiv p.1, ⟨p.2.val, by
        change (signedGammaToAmbient ∘ p.2.val) ∘ Fin.castAdd l ∈
            T₁.piece (finProdFinEquiv.symm (finProdFinEquiv p.1)).1 ∧
          (signedGammaToAmbient ∘ p.2.val) ∘ Fin.natAdd k ∈
            T₂.piece (finProdFinEquiv.symm (finProdFinEquiv p.1)).2
        rw [Equiv.symm_apply_apply]
        exact p.2.property⟩⟩
      invFun := fun q => ⟨finProdFinEquiv.symm q.1, ⟨q.2.val, q.2.property⟩⟩
      left_inv := fun p => tGammaPoints_ext (Equiv.symm_apply_apply _ _) rfl
      right_inv := fun q => tGammaPoints_ext (Equiv.apply_symm_apply _ _) rfl }
  definable ij m := by
    have hmem_prod (x : ((traceGammaObjToTGamma T₁).prod (traceGammaObjToTGamma T₂)).piece ij) :
        x.val ∈ (traceGammaObjToTGamma (T₁.product T₂)).piece (finProdFinEquiv ij) := by
      change (signedGammaToAmbient ∘ x.val) ∘ Fin.castAdd l ∈
          T₁.piece (finProdFinEquiv.symm (finProdFinEquiv ij)).1 ∧
        (signedGammaToAmbient ∘ x.val) ∘ Fin.natAdd k ∈
          T₂.piece (finProdFinEquiv.symm (finProdFinEquiv ij)).2
      rw [Equiv.symm_apply_apply]
      exact x.property
    by_cases h : finProdFinEquiv ij = m
    · subst h
      have hD := ((traceGammaObjToTGamma T₁).prod (traceGammaObjToTGamma T₂)).isDefinable ij
      have hEq : {w : Fin (k + l) ⊕ Fin (k + l) → RealPuiseuxGamma |
            ∃ (x : ((traceGammaObjToTGamma T₁).prod (traceGammaObjToTGamma T₂)).piece ij)
              (y : (traceGammaObjToTGamma (T₁.product T₂)).piece (finProdFinEquiv ij)),
              x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
              (⟨finProdFinEquiv ij, ⟨x.val, hmem_prod x⟩⟩ :
                (traceGammaObjToTGamma (T₁.product T₂)).Points) = ⟨finProdFinEquiv ij, y⟩} =
          {w : Fin (k + l) ⊕ Fin (k + l) → RealPuiseuxGamma |
            w ∘ Sum.inl ∈ ((traceGammaObjToTGamma T₁).prod (traceGammaObjToTGamma T₂)).piece ij ∧
            w ∘ Sum.inl = w ∘ Sum.inr} := by
        ext w
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, y, hx, hy, hxy⟩
          have hxy' : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
          exact ⟨hx ▸ x.property, hx.symm.trans (hxy'.trans hy)⟩
        · rintro ⟨hw, heq⟩
          refine ⟨⟨w ∘ Sum.inl, hw⟩, ⟨w ∘ Sum.inl, hmem_prod ⟨w ∘ Sum.inl, hw⟩⟩, rfl, heq, rfl⟩
      dsimp only [Equiv.coe_fn_mk]
      rw [hEq]
      exact tGammaDefinable_diag_on hD
    · have hEq : {w : Fin (k + l) ⊕ Fin (k + l) → RealPuiseuxGamma |
            ∃ (x : ((traceGammaObjToTGamma T₁).prod (traceGammaObjToTGamma T₂)).piece ij)
              (y : (traceGammaObjToTGamma (T₁.product T₂)).piece m),
              x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
              (⟨finProdFinEquiv ij, ⟨x.val, hmem_prod x⟩⟩ :
                (traceGammaObjToTGamma (T₁.product T₂)).Points) = ⟨m, y⟩} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, _, _, hxy⟩
        exact h (congrArg Sigma.fst hxy)
      dsimp only [Equiv.coe_fn_mk]
      rw [hEq]
      exact tGammaDefinable_empty_sum (k + l)

def traceGamma_scissor_hom {k : ℕ}
    (V : GammaGroundGammaObject remark49Ground.hc remark49Ground.B_Γ k)
    (X : Fin V.tags → GammaGroundDefSet remark49Ground.hc remark49Ground.B_Γ
      ((volumeGammaSpace remark49Ground.hc).power (Fin k)))
    (hX : ∀ i, (X i).carrier ⊆ (V.piece i).carrier) :
    traceGammaObjToTGamma (M₀.gammaTraceObj V) ⟶
      (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
        (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X)))) where
  equiv :=
    { toFun := fun p =>
        if h : signedGammaToAmbient ∘ p.2.val ∈ (X p.1).carrier
        then ⟨.inl p.1, ⟨p.2.val, ⟨h, p.2.property.2⟩⟩⟩
        else ⟨.inr p.1, ⟨p.2.val, ⟨⟨p.2.property.1, h⟩, p.2.property.2⟩⟩⟩
      invFun := fun q => match q with
        | ⟨.inl i, ⟨g, hg⟩⟩ => ⟨i, ⟨g, ⟨hX i hg.1, hg.2⟩⟩⟩
        | ⟨.inr i, ⟨g, hg⟩⟩ => ⟨i, ⟨g, ⟨hg.1.1, hg.2⟩⟩⟩
      left_inv := fun p => by
        dsimp only
        split_ifs <;> exact tGammaPoints_ext rfl rfl
      right_inv := fun q => by
        rcases q with ⟨i | i, ⟨g, hg⟩⟩
        · dsimp only
          exact dite_eq_left (show signedGammaToAmbient ∘ g ∈ (X i).carrier from hg.1)
        · dsimp only
          exact dite_eq_right (show signedGammaToAmbient ∘ g ∉ (X i).carrier from hg.1.2) }
  definable := fun (i : Fin V.tags) t => by
    dsimp only [Equiv.coe_fn_mk]
    rcases t with (j : Fin V.tags) | (j : Fin V.tags)
    · by_cases hij : i = j
      · subst hij
        have hD := (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).isDefinable i
        have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              ∃ (x : (traceGammaObjToTGamma (M₀.gammaTraceObj V)).piece i)
                (y : ((traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
                  (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X))))).piece (.inl i)),
                x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                (if h : signedGammaToAmbient ∘ x.val ∈ (X i).carrier
                  then (⟨.inl i, ⟨x.val, ⟨h, x.property.2⟩⟩⟩ :
                    ((traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
                      (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X))))).Points)
                  else ⟨.inr i, ⟨x.val, ⟨⟨x.property.1, h⟩, x.property.2⟩⟩⟩) = ⟨.inl i, y⟩} =
            {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              w ∘ Sum.inl ∈ (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).piece i ∧
              w ∘ Sum.inl = w ∘ Sum.inr} := by
          ext w
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, y, hx, hy, hxy⟩
            split_ifs at hxy with h
            · have hxy' : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
              exact ⟨hx ▸ ⟨h, x.property.2⟩, hx.symm.trans (hxy'.trans hy)⟩
            · exact False.elim (Sum.inr_ne_inl (congrArg Sigma.fst hxy))
          · rintro ⟨hw, heq⟩
            refine ⟨⟨w ∘ Sum.inl, ⟨hX i hw.1, hw.2⟩⟩, ⟨w ∘ Sum.inl, hw⟩, rfl, heq, ?_⟩
            exact dite_eq_left (show signedGammaToAmbient ∘ w ∘ Sum.inl ∈ (X i).carrier from hw.1)
        exact hEq ▸ tGammaDefinable_diag_on hD
      · have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              ∃ (x : (traceGammaObjToTGamma (M₀.gammaTraceObj V)).piece i)
                (y : ((traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
                  (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X))))).piece (.inl j)),
                x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                (if h : signedGammaToAmbient ∘ x.val ∈ (X i).carrier
                  then (⟨.inl i, ⟨x.val, ⟨h, x.property.2⟩⟩⟩ :
                    ((traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
                      (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X))))).Points)
                  else ⟨.inr i, ⟨x.val, ⟨⟨x.property.1, h⟩, x.property.2⟩⟩⟩) = ⟨.inl j, y⟩} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, _, _, _, hxy⟩
          split_ifs at hxy
          · exact hij (Sum.inl.inj (congrArg Sigma.fst hxy))
          · exact Sum.inr_ne_inl (congrArg Sigma.fst hxy)
        exact hEq ▸ tGammaDefinable_empty_sum k
    · by_cases hij : i = j
      · subst hij
        have hD := (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X)))).isDefinable i
        have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              ∃ (x : (traceGammaObjToTGamma (M₀.gammaTraceObj V)).piece i)
                (y : ((traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
                  (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X))))).piece (.inr i)),
                x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                (if h : signedGammaToAmbient ∘ x.val ∈ (X i).carrier
                  then (⟨.inl i, ⟨x.val, ⟨h, x.property.2⟩⟩⟩ :
                    ((traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
                      (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X))))).Points)
                  else ⟨.inr i, ⟨x.val, ⟨⟨x.property.1, h⟩, x.property.2⟩⟩⟩) = ⟨.inr i, y⟩} =
            {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              w ∘ Sum.inl ∈ (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X)))).piece i ∧
              w ∘ Sum.inl = w ∘ Sum.inr} := by
          ext w
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, y, hx, hy, hxy⟩
            split_ifs at hxy with h
            · exact False.elim (Sum.inl_ne_inr (congrArg Sigma.fst hxy))
            · have hxy' : x.val = y.val := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hxy).2)
              exact ⟨hx ▸ ⟨⟨x.property.1, h⟩, x.property.2⟩, hx.symm.trans (hxy'.trans hy)⟩
          · rintro ⟨hw, heq⟩
            refine ⟨⟨w ∘ Sum.inl, ⟨hw.1.1, hw.2⟩⟩, ⟨w ∘ Sum.inl, hw⟩, rfl, heq, ?_⟩
            exact dite_eq_right (show signedGammaToAmbient ∘ w ∘ Sum.inl ∉ (X i).carrier from hw.1.2)
        exact hEq ▸ tGammaDefinable_diag_on hD
      · have hEq : {w : Fin k ⊕ Fin k → RealPuiseuxGamma |
              ∃ (x : (traceGammaObjToTGamma (M₀.gammaTraceObj V)).piece i)
                (y : ((traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
                  (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X))))).piece (.inr j)),
                x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧
                (if h : signedGammaToAmbient ∘ x.val ∈ (X i).carrier
                  then (⟨.inl i, ⟨x.val, ⟨h, x.property.2⟩⟩⟩ :
                    ((traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))).sum
                      (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X))))).Points)
                  else ⟨.inr i, ⟨x.val, ⟨⟨x.property.1, h⟩, x.property.2⟩⟩⟩) = ⟨.inr j, y⟩} = ∅ := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, _, _, _, hxy⟩
          split_ifs at hxy
          · exact Sum.inl_ne_inr (congrArg Sigma.fst hxy)
          · exact hij (Sum.inr.inj (congrArg Sigma.fst hxy))
        exact hEq ▸ tGammaDefinable_empty_sum k

/-- Presentation invariant for `gammaTraceToTGammaPlus : K₊ Γ_{M₀}[*] →+* K₊ TΓ[*]`. -/
def gammaTraceToTGammaPlusInvariant :
    PositiveGrothendieck.Invariant (traceGammaSemiringPresentation M₀) (R := KPlusTGammaStar) where
  toFun A := tGammaClass (traceGammaObjToTGamma A.2)
  iso := by
    rintro _ _ ⟨k, a, b, ⟨e⟩, rfl, rfl⟩
    exact Quotient.sound (RingConGen.Rel.of _ _ (.iso _ _ ⟨traceGammaHomToTGamma e.hom⟩))
  empty :=
    Quotient.sound (RingConGen.Rel.of _ _ (.empty _ (traceGamma_empty_isEmpty 0)))
  unit :=
    Quotient.sound (RingConGen.Rel.of _ _ (.one _ traceGamma_unit_unique))
  product A B :=
    Quotient.sound (RingConGen.Rel.of _ _
      (.prod (traceGammaObjToTGamma A.2) (traceGammaObjToTGamma B.2)
        (traceGammaObjToTGamma (A.2.product B.2))
        ⟨traceGamma_product_hom A.2 B.2⟩))
  scissor {A B D E} h := by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ |
      ⟨k, rfl, rfl, rfl, rfl⟩
    · have hE : tGammaClass (traceGammaObjToTGamma (TraceGammaObj.empty M₀ k)) = 0 :=
        Quotient.sound (RingConGen.Rel.of _ _
          (.empty _ (traceGamma_empty_isEmpty k)))
      have hcut : tGammaClass (traceGammaObjToTGamma (M₀.gammaTraceObj V)) =
          tGammaClass (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict X))) +
          tGammaClass (traceGammaObjToTGamma (M₀.gammaTraceObj (V.restrict (V.difference X)))) :=
        Quotient.sound (RingConGen.Rel.of _ _
          (.cut _ _ _ ⟨traceGamma_scissor_hom V X hX⟩))
      rw [hE, add_zero, hcut]
    · have hEk : tGammaClass (traceGammaObjToTGamma (TraceGammaObj.empty M₀ k)) = 0 :=
        Quotient.sound (RingConGen.Rel.of _ _
          (.empty _ (traceGamma_empty_isEmpty k)))
      have hE0 : tGammaClass (traceGammaObjToTGamma (TraceGammaObj.empty M₀ 0)) = 0 :=
        Quotient.sound (RingConGen.Rel.of _ _
          (.empty _ (traceGamma_empty_isEmpty 0)))
      rw [hEk, hE0, add_zero]

end Remark49Maps

/-- Positive Grothendieck semiring homomorphism `K₊ Γ_{M₀}[*] →+* K₊ TΓ[*]` sending
`[I]` to `[I_T]`. -/
def gammaTraceToTGammaPlus : TraceGammaPositiveSemiring M₀ →+* KPlusTGammaStar :=
  PositiveGrothendieck.lift (traceGammaSemiringPresentation M₀)
    Remark49Maps.gammaTraceToTGammaPlusInvariant

@[simp] theorem gammaTraceToTGammaPlus_class {l : ℕ} (T : TraceGammaObj M₀ l) :
    gammaTraceToTGammaPlus (traceGammaSemiringClass T) =
      tGammaClass (traceGammaObjToTGamma T) :=
  PositiveGrothendieck.lift_of (traceGammaSemiringPresentation M₀)
    Remark49Maps.gammaTraceToTGammaPlusInvariant ⟨l, T⟩

/-- Value-group Grothendieck ring homomorphism `K Γ_{M₀}[*] →+* K TΓ[*]` sending `[I] ↦ [I_T]`. -/
def gammaTraceToTGamma : TraceGammaGrothendieckRing M₀ →+* KTGammaStar :=
  Algebra.GrothendieckAddGroup.liftRingHom
    ((SemiringGroupification.of KPlusTGammaStar).comp gammaTraceToTGammaPlus)

@[simp] theorem gammaTraceToTGamma_of (x : TraceGammaPositiveSemiring M₀) :
    gammaTraceToTGamma (Algebra.GrothendieckAddGroup.of x) =
      SemiringGroupification.of KPlusTGammaStar (gammaTraceToTGammaPlus x) :=
  Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ _

@[simp] theorem gammaTraceToTGamma_class {l : ℕ} (T : TraceGammaObj M₀ l) :
    gammaTraceToTGamma (Algebra.GrothendieckAddGroup.of (traceGammaSemiringClass T)) =
      SemiringGroupification.of KPlusTGammaStar (tGammaClass (traceGammaObjToTGamma T)) := by
  rw [gammaTraceToTGamma_of, gammaTraceToTGammaPlus_class]

/-- `gammaTraceToTGamma` preserves degree: it maps `K Γ_{M₀}[l]` into `K TΓ[l]`. -/
theorem gammaTraceToTGamma_mem_graded {l : ℕ} {y : TraceGammaGrothendieckRing M₀}
    (hy : y ∈ traceGammaDegreeSubgroup M₀ l) :
    gammaTraceToTGamma y ∈ KTGamma l := by
  obtain ⟨y₀, rfl⟩ := hy
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of y₀
  obtain ⟨A, rfl⟩ := gammaGroundGammaClass_surjective a
  obtain ⟨B, rfl⟩ := gammaGroundGammaClass_surjective b
  change gammaTraceToTGamma (gammaTraceRingHom M₀ (Retraction.gammaDegreeHom remark49Ground l
    (Algebra.GrothendieckAddGroup.of (gammaGroundGammaClass A) -
      Algebra.GrothendieckAddGroup.of (gammaGroundGammaClass B)))) ∈ KTGamma l
  rw [map_sub, map_sub, map_sub, Retraction.gammaDegreeHom_of_object,
    Retraction.gammaDegreeHom_of_object, gammaTraceRingHom_of, gammaTraceRingHom_of,
    gammaTraceHom_class, gammaTraceHom_class, gammaTraceToTGamma_class, gammaTraceToTGamma_class]
  exact AddSubgroup.sub_mem _
    (AddSubgroup.subset_closure ⟨_, rfl⟩)
    (AddSubgroup.subset_closure ⟨_, rfl⟩)

end MotivicMilnor.Section4
