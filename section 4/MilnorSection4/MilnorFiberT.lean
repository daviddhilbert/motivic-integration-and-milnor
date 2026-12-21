import MilnorSection4.TopologicalMilnor
import MilnorSection4.Remark49

/-!
# Section 4.2.1 · Real nonarchimedean Milnor fibre, Lemma 4.16, Theorem 4.15, and Corollary 4.18

This module formalizes the second part of Section 4.2.1 (the real case) of G. Fichou and Y. Yin,
*Motivic integration and Milnor fiber*:

1. **Ambient real nonarchimedean Milnor fibre `𝒳¹_T`** (`realNonarchimedeanMilnorFiber`,
   `realNonarchimedeanMilnorFiberVF`, `realNonarchimedeanMilnorFiberClass`):
   for a polynomial germ chart `C`, the definable subset of `RealPuiseux^N` cut out by `F(x) = 0`,
   coordinatewise membership in the maximal ideal `𝓜`, and `rv(f(x)) = rv(t)`, together with its
   `TVF_*` object and class in `K TVF_*`.
2. **Lemma 4.16 (`lemma_4_16`)**:
   for every `C : GermChart` and `I : RealPuiseuxIntegrationAndEulerData`,
   `∫^T [𝒳¹_T] = [1] · ∫^T [𝓕]` in `K TRV[*] / (P - 1)`, proved by applying Lemma 3.27A over
   `ℝ((t))` with `B = ℝ`, `a₀ = t`, and `Y = {y ∈ VF(U)^N | y ∈ 𝓜^N, F(y) = 0}`, transporting
   along the real-Puiseux trace and `traceVFToTVF`, and computing `∫^T [t(1 + 𝓜)] = [1]`.
3. **Theorem 4.15 (`theorem_4_15`)**:
   combining Lemma 4.16 with Proposition 4.12 and the evaluations `E^T_b([1]) = 1`,
   `E^T_g([1]) = -1`, shows that for sufficiently small `0 < a ≪ r ≪ 1`,
   `eK (χ^T_b([𝒳¹_T])) = χ([F̄_{a, r}])` and `eK (χ^T_g([𝒳¹_T])) = -χ([F_{a, r}])`.
4. **Comparison with Section 3's chart-coordinate fibre (`traceVFToTVF_realMilnorVFObject`)**:
   for an étale chart `hC : C.EtaleAtOrigin`, the chart map induces an `ℝ((t))`-definable
   bijection between the ambient and chart-coordinate nonarchimedean Milnor fibres, so
   `traceVFToTVF` sends the class of `realMilnorVFObject C hC` to `[𝒳¹_T]`.
5. **Corollary 4.18 (`corollary_4_18_of_values`)**:
   for an étale chart `hC : C.EtaleAtOrigin` of dimension `d = C.dim`, combining Remark 2.8,
   diagram (3.1), and diagram (4.1) (under the value-group double-cover hypotheses `hχb` and
   `hχg`) gives `eK (χ^T_g([𝒳¹_T])) = (-1)^d · eK (χ^T_b([𝒳¹_T]))`, and hence by Theorem 4.15,
   `χ([F̄_{a, r}]) = (-1)^(d - 1) · χ([F_{a, r}])` for sufficiently small `0 < a ≪ r ≪ 1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section6
open DiamondIntegral.Section8.Milnor
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-! ### Part 1: Ambient ACVF comparison helpers and `B`-definability over `ℝ` -/

namespace MilnorFiberT

private abbrev A₀ : PuiseuxAmbient := remark49Ambient
private abbrev K₀ : KummerGround A₀.N := closedRealLaurentKummerGround
private abbrev P₀ : PaperGround A₀.N := remark49Ground
private abbrev B₀ : Subfield (VF A₀.N) := ambientRealSubfield A₀
private abbrev a₀ : VF A₀.N := K₀.uniformizer.val

theorem realVFToAmbient_realToRealPuiseux (r : ℝ) :
    realVFToAmbient (realToRealPuiseux r) = ambientRealFieldHom A₀ r := by
  change ambientComplexPuiseuxHom A₀ (realPuiseuxToComplexPuiseux (puiseuxConstant r)) =
    ambientComplexPuiseuxHom A₀ (puiseuxConstant (r : ℂ))
  congr 1
  apply Subtype.ext
  ext q
  rw [realPuiseuxToComplexPuiseux_eq_pair, pairToComplexPuiseux_coeff]
  rw [puiseuxConstant_coe, puiseuxConstant_coe, Subfield.coe_zero, HahnSeries.coeff_zero,
    Complex.ofReal_zero, mul_zero, add_zero, HahnSeries.C_apply, HahnSeries.C_apply]
  by_cases hq : q = 0
  · subst hq
    simp
  · simp [HahnSeries.coeff_single_of_ne hq]

theorem realVFToAmbient_realToRealPuiseux_etale (r : ℝ) :
    realVFToAmbient (realToRealPuiseux r) = EtaleChart.ambientRealFieldHom A₀ r := by
  rw [realVFToAmbient_realToRealPuiseux, EtaleChart.ambientRealFieldHom_eq_complex]
  rfl

theorem realVFToAmbient_eval_map {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → RealPuiseux) :
    MvPolynomial.eval (realVFToAmbient ∘ x) (EtaleChart.realPolyN A₀ p) =
      realVFToAmbient (MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux p)) := by
  dsimp only [EtaleChart.realPolyN]
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
  have hcomp : realVFToAmbient.comp realToRealPuiseux = EtaleChart.ambientRealFieldHom A₀ :=
    RingHom.ext realVFToAmbient_realToRealPuiseux_etale
  rw [hcomp]
  rfl

theorem realVFToAmbient_puiseuxUniformizer_eq_tN :
    realVFToAmbient puiseuxUniformizer = tN A₀ := by
  change ambientComplexPuiseuxHom A₀ (realPuiseuxToComplexPuiseux (puiseuxRoot (k := ℝ) 1)) =
    ambientComplexPuiseuxHom A₀ DiamondIntegral.Section8.PuiseuxValues.tSeries
  congr 1
  apply Subtype.ext
  ext q
  rw [realPuiseuxToComplexPuiseux_eq_pair, pairToComplexPuiseux_coeff]
  rw [puiseuxRoot_coe, Subfield.coe_zero, HahnSeries.coeff_zero, Complex.ofReal_zero, mul_zero,
    add_zero, DiamondIntegral.Section8.PuiseuxValues.tSeries_coe]
  norm_num
  by_cases hq : q = 1
  · subst hq
    simp
  · simp [HahnSeries.coeff_single_of_ne hq]

theorem realVFToAmbient_puiseuxUniformizer :
    realVFToAmbient puiseuxUniformizer = a₀ :=
  realVFToAmbient_puiseuxUniformizer_eq_tN.trans (MilnorFiber.realUniformizer_eq_tN A₀).symm

theorem one_lt_vfValueHom_zero :
    (1 : Values.GammaTop (M := A₀.N)) < Values.vfValueHom (0 : VF A₀.N) := by
  rw [map_zero, ← Values.infinity_eq_zero]
  exact lt_of_le_of_ne (Values.le_infinity _) (1 : Values.Gamma (M := A₀.N)).property

theorem mem_nonunits_iff_one_lt_vfValueHom (a : RealPuiseux) :
    a ∈ realPuiseuxValuationRing.nonunits ↔ 1 < Values.vfValueHom (realVFToAmbient a) := by
  by_cases ha : a = 0
  · subst ha
    rw [map_zero]
    constructor
    · intro _
      exact one_lt_vfValueHom_zero
    · intro _
      rw [ValuationSubring.mem_nonunits_iff, map_zero]
      exact zero_lt_one
  · let u : RealPuiseuxˣ := Units.mk0 a ha
    have hval0 : realPuiseuxValuationRing.valuation a ≠ 0 :=
      (Valuation.ne_zero_iff realPuiseuxValuationRing.valuation).mpr ha
    let g : realPuiseuxValuationRing.ValueGroupˣ := Units.mk0 _ hval0
    have hmem : a ∈ realPuiseuxValuationRing.nonunits ↔ g < 1 := by
      rw [ValuationSubring.mem_nonunits_iff, ← Units.val_lt_val, Units.val_one]
      rfl
    rw [hmem, unsignedGammaToAmbient_lt_one_iff g, unsignedGammaToAmbient_apply_unit u g rfl]
    rfl

theorem one_lt_vfValueHom_iff_v_lt_one (x : VF A₀.N) :
    1 < Values.vfValueHom x ↔ P₀.v x < 1 := by
  have h1 : ¬ VFValued.predV (1 : VF A₀.N) x ↔ 1 < Values.vfValueHom x := by
    rw [Values.vf_pred_iff_gamma_le, map_one, not_le]
  have h2 : ¬ VFValued.predV (1 : VF A₀.N) x ↔ P₀.v x < 1 := by
    rw [P₀.hv 1 x, map_one, not_le]
  exact h1.symm.trans h2

theorem rv_eq_iff_ambient (a b : RealPuiseux) :
    rv realPuiseuxValuationRing a = rv realPuiseuxValuationRing b ↔
      DiamondIntegral.Section2.rv A₀.N (realVFToAmbient a) =
        DiamondIntegral.Section2.rv A₀.N (realVFToAmbient b) := by
  rw [← realRVToAmbient_rv a, ← realRVToAmbient_rv b]
  exact realRVToAmbient_injective.eq_iff.symm

/-! #### `B₀`-definability of the real tube `Y` and polynomial map `f` -/

private theorem realPoly_exists_term {n : ℕ} {α : Type}
    (vars : Fin n → (LRV[[vfFieldNames B₀]]).Term α) (p : MvPolynomial (Fin n) ℝ) :
    ∃ t : (LRV[[vfFieldNames B₀]]).Term α,
      ∀ (x : Fin n → VF A₀.N) (v : α → A₀.N),
        (∀ i, (vars i).realize v = (x i).val) →
        t.realize v = (MvPolynomial.eval x (EtaleChart.realPolyN A₀ p)).val := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hrB : EtaleChart.ambientRealFieldHom A₀ r ∈ B₀ := by
      refine ⟨r, ?_⟩
      rw [← realVFToAmbient_realToRealPuiseux, realVFToAmbient_realToRealPuiseux_etale]
    let c : (LRV[[vfFieldNames B₀]]).Constants :=
      Sum.inr ⟨(EtaleChart.ambientRealFieldHom A₀ r).val,
        ⟨EtaleChart.ambientRealFieldHom A₀ r, hrB, rfl⟩⟩
    refine ⟨Term.func (l := 0) c Fin.elim0, fun x v _ => ?_⟩
    dsimp only [EtaleChart.realPolyN]
    rw [MvPolynomial.map_C, MvPolynomial.eval_C]
    rfl
  | add p q ihp ihq =>
    obtain ⟨tp, htp⟩ := ihp
    obtain ⟨tq, htq⟩ := ihq
    refine ⟨Term.func (Sum.inl Fn.vfAdd) ![tp, tq], fun x v hv => ?_⟩
    dsimp only [EtaleChart.realPolyN]
    rw [RingHom.map_add (MvPolynomial.map (EtaleChart.ambientRealFieldHom A₀)),
      RingHom.map_add (MvPolynomial.eval x)]
    change Structure.funMap (L := LRV) Fn.vfAdd (fun i => (![tp, tq] i).realize v) =
      iVFAdd (MvPolynomial.eval x (EtaleChart.realPolyN A₀ p)).val
        (MvPolynomial.eval x (EtaleChart.realPolyN A₀ q)).val
    have heq : (fun i : Fin 2 => (![tp, tq] i).realize v) =
        ![(MvPolynomial.eval x (EtaleChart.realPolyN A₀ p)).val,
          (MvPolynomial.eval x (EtaleChart.realPolyN A₀ q)).val] := by
      funext i
      fin_cases i
      · exact htp x v hv
      · exact htq x v hv
    rw [heq]
    rfl
  | mul_X p i ihp =>
    obtain ⟨tp, htp⟩ := ihp
    refine ⟨Term.func (Sum.inl Fn.vfMul) ![tp, vars i], fun x v hv => ?_⟩
    dsimp only [EtaleChart.realPolyN]
    rw [RingHom.map_mul (MvPolynomial.map (EtaleChart.ambientRealFieldHom A₀)),
      MvPolynomial.map_X, RingHom.map_mul (MvPolynomial.eval x), MvPolynomial.eval_X]
    change Structure.funMap (L := LRV) Fn.vfMul (fun j => (![tp, vars i] j).realize v) =
      iVFMul (MvPolynomial.eval x (EtaleChart.realPolyN A₀ p)).val (x i).val
    have heq : (fun j : Fin 2 => (![tp, vars i] j).realize v) =
        ![(MvPolynomial.eval x (EtaleChart.realPolyN A₀ p)).val, (x i).val] := by
      funext j
      fin_cases j
      · exact htp x v hv
      · exact hv i
    rw [heq]
    rfl

private theorem exists_conjFormula {α : Type} :
    ∀ {m : ℕ} (φ : Fin m → (LRV[[vfFieldNames B₀]]).Formula α),
      ∃ ψ : (LRV[[vfFieldNames B₀]]).Formula α,
        ∀ v : α → A₀.N, ψ.Realize v ↔ ∀ j : Fin m, (φ j).Realize v
  | 0, _ => ⟨⊤, fun _ => by simp⟩
  | m + 1, φ => by
    obtain ⟨ψ, hψ⟩ := exists_conjFormula (fun j : Fin m => φ j.succ)
    refine ⟨φ 0 ⊓ ψ, fun v => ?_⟩
    simp only [Formula.realize_inf, hψ, Fin.forall_fin_succ]

/-- The real tube `Y = {y ∈ 𝓜^N | C.F(y) = 0}` is definable with parameters from `B₀ = ℝ` alone. -/
theorem realTube_definableOver (C : GermChart) :
    VFSetDefinableOver (vfFieldNames B₀) (realTube A₀ C) := by
  let incl := LRV.lhomWithConstants (vfFieldNames B₀)
  let h0B : (0 : VF A₀.N) ∈ B₀ := B₀.zero_mem
  let c0 : (LRV[[vfFieldNames B₀]]).Constants :=
    Sum.inr ⟨(0 : VF A₀.N).val, ⟨(0 : VF A₀.N), h0B, rfl⟩⟩
  let tZero : (LRV[[vfFieldNames B₀]]).Term (Fin C.ambient) :=
    Term.func (l := 0) c0 Fin.elim0
  let ballF : Fin C.ambient → (LRV[[vfFieldNames B₀]]).Formula (Fin C.ambient) :=
    fun l => incl.onFormula (FiberDisc.formulaInMaximal (Term.var l))
  have hF_ex : ∀ j : Fin C.equations,
      ∃ t : (LRV[[vfFieldNames B₀]]).Term (Fin C.ambient),
        ∀ (x : Fin C.ambient → VF A₀.N) (v : Fin C.ambient → A₀.N),
          (∀ i, (Term.var i : (LRV[[vfFieldNames B₀]]).Term (Fin C.ambient)).realize v =
            (x i).val) →
          t.realize v = (MvPolynomial.eval x (EtaleChart.realPolyN A₀ (C.F j))).val :=
    fun j => realPoly_exists_term (fun i => Term.var i) (C.F j)
  choose tF htF using hF_ex
  let eqF : Fin C.equations → (LRV[[vfFieldNames B₀]]).Formula (Fin C.ambient) :=
    fun j => (tF j).equal tZero
  obtain ⟨ψBall, hψBall⟩ := exists_conjFormula ballF
  obtain ⟨ψEq, hψEq⟩ := exists_conjFormula eqF
  refine ⟨ψBall ⊓ ψEq, fun x => ?_⟩
  simp only [Formula.realize_inf, hψBall, hψEq, ballF, eqF, LHom.realize_onFormula,
    Formula.realize_equal]
  constructor
  · rintro ⟨hball, heq⟩
    refine ⟨fun l => ?_, fun j => ?_⟩
    · rw [FiberDisc.realize_formulaInMaximal P₀ _ (Term.var l) (x l) rfl,
        ← one_lt_vfValueHom_iff_v_lt_one]
      exact hball l
    · rw [htF j x (fun i => (x i).val) (fun _ => rfl), heq j]
      rfl
  · rintro ⟨hball, heq⟩
    refine ⟨fun l => ?_, fun j => ?_⟩
    · have hl := hball l
      rw [FiberDisc.realize_formulaInMaximal P₀ _ (Term.var l) (x l) rfl,
        ← one_lt_vfValueHom_iff_v_lt_one] at hl
      exact hl
    · have hj := heq j
      rw [htF j x (fun i => (x i).val) (fun _ => rfl)] at hj
      exact Subtype.ext hj

/-- The polynomial function `C.f` restricted to the real tube `realTube A₀ C`. -/
def chartMapOnTube (C : GermChart) : realTube A₀ C → VF A₀.N :=
  fun y => MvPolynomial.eval y.val (EtaleChart.realPolyN A₀ C.f)

/-- The restricted function `C.f : realTube A₀ C → VF` is definable over `B₀ = ℝ`. -/
theorem chartMapOnTube_definableOver (C : GermChart) :
    VFFunDefinableOver (vfFieldNames B₀) (chartMapOnTube C) := by
  obtain ⟨φY, hφY⟩ := realTube_definableOver C
  obtain ⟨tf, htf⟩ := realPoly_exists_term
    (α := Fin C.ambient ⊕ Fin 1) (fun i => Term.var (.inl i)) C.f
  let φY' : (LRV[[vfFieldNames B₀]]).Formula (Fin C.ambient ⊕ Fin 1) :=
    φY.relabel Sum.inl
  let φf : (LRV[[vfFieldNames B₀]]).Formula (Fin C.ambient ⊕ Fin 1) :=
    tf.equal (Term.var (.inr 0))
  refine ⟨φY' ⊓ φf, fun x y => ?_⟩
  simp only [Formula.realize_inf, φY', φf, Formula.realize_relabel, Formula.realize_equal]
  have hcomp : Sum.elim (fun i => (x i).val) ![y.val] ∘ Sum.inl = fun i => (x i).val := by
    funext i; rfl
  rw [hcomp, ← hφY x, htf x (Sum.elim (fun i => (x i).val) ![y.val]) (fun _ => rfl)]
  change (∃ hx : x ∈ realTube A₀ C, MvPolynomial.eval x (EtaleChart.realPolyN A₀ C.f) = y) ↔
    x ∈ realTube A₀ C ∧ (MvPolynomial.eval x (EtaleChart.realPolyN A₀ C.f)).val = y.val
  constructor
  · rintro ⟨hx, hfy⟩
    exact ⟨hx, congrArg Subtype.val hfy⟩
  · rintro ⟨hx, hfy⟩
    exact ⟨hx, Subtype.ext hfy⟩

/-- Section 3 `VF_*` object `f⁻¹(rv(t)^♯)` on the real tube over `ℝ((t))`. -/
abbrev ambientFiberDiscObj (C : GermChart) : GammaGroundFiniteVFObject P₀.hc P₀.B_Γ :=
  fiberDiscVFObj P₀ B₀ (ambientRealSubfield_le_realLaurent A₀) a₀ K₀.uniformizer.property
    (chartMapOnTube C) (chartMapOnTube_definableOver C)

/-- Section 3 `VF_*` object `f⁻¹(t)` on the real tube over `ℝ((t))`. -/
abbrev ambientFiberPointObj (C : GermChart) : GammaGroundFiniteVFObject P₀.hc P₀.B_Γ :=
  fiberPointVFObj P₀ B₀ (ambientRealSubfield_le_realLaurent A₀) a₀ K₀.uniformizer.property
    (chartMapOnTube C) (chartMapOnTube_definableOver C)

/-- Section 3 `VF_*` object `rv(t)^♯` over `ℝ((t))`. -/
abbrev ambientRvDiscObj : GammaGroundFiniteVFObject P₀.hc P₀.B_Γ :=
  rvDiscVFObj P₀ a₀ K₀.uniformizer.property

end MilnorFiberT

/-! ### Part 2: The real nonarchimedean Milnor fibre `𝒳¹_T` as a `TVF_*` object -/

/-- The real nonarchimedean Milnor fibre in ambient coordinates:
`𝒳¹_T = {x ∈ X(puR) | ∀ i, x i ∈ 𝓜 ∧ rv(f(x)) = rv(t)}`. -/
def realNonarchimedeanMilnorFiber (C : GermChart) : Set (Fin C.ambient → RealPuiseux) :=
  {x | (∀ j : Fin C.equations,
      MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
    (∀ i : Fin C.ambient, x i ∈ realPuiseuxValuationRing.nonunits) ∧
    rv realPuiseuxValuationRing
      (MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f)) =
      rv realPuiseuxValuationRing puiseuxUniformizer}

theorem mem_realNonarchimedeanMilnorFiber_iff_sqNorm (C : GermChart)
    (x : Fin C.ambient → RealPuiseux) :
    x ∈ realNonarchimedeanMilnorFiber C ↔
      (∀ j : Fin C.equations,
        MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
      sqNorm x ∈ realPuiseuxValuationRing.nonunits ∧
      rv realPuiseuxValuationRing
        (MvPolynomial.eval x (MvPolynomial.map realToRealPuiseux C.f)) =
        rv realPuiseuxValuationRing puiseuxUniformizer := by
  simp only [realNonarchimedeanMilnorFiber, Set.mem_ofPred_eq, sqNorm_mem_nonunits_iff]

namespace MilnorFiberT

theorem realTraceMixedSet_ambientFiberDiscObj (C : GermChart) :
    realTraceMixedSet (M₀.vfTraceObj (ambientFiberDiscObj C)).carrier =
      semialgebraicVFCarrier (realNonarchimedeanMilnorFiber C) := by
  apply Set.ext
  intro (a : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
      (MixedVariables C.ambient (Fin 0)))
  change (realMixedToAmbient (a .vf) (a .rv) ∈ (ambientFiberDiscObj C).domain.carrier ∧
      realMixedToAmbient (a .vf) (a .rv) ∈ M₀.toTraceSubstructure.mixedPoints C.ambient 0) ↔
    a .vf ∈ realNonarchimedeanMilnorFiber C
  have hpts : realMixedToAmbient (a .vf) (a .rv) ∈
      M₀.toTraceSubstructure.mixedPoints C.ambient 0 :=
    (mem_realPuiseuxMixedPoints_iff _).mpr ⟨a .vf, a .rv, rfl⟩
  simp only [hpts, and_true]
  change (∃ hx : (∀ l, 1 < Values.vfValueHom (realVFToAmbient (a .vf l))) ∧
        ∀ j, MvPolynomial.eval (realVFToAmbient ∘ a .vf) (EtaleChart.realPolyN A₀ (C.F j)) = 0,
      DiamondIntegral.Section2.rv A₀.N
        (MvPolynomial.eval (realVFToAmbient ∘ a .vf) (EtaleChart.realPolyN A₀ C.f)) =
        DiamondIntegral.Section2.rv A₀.N a₀) ↔
    (∀ j, MvPolynomial.eval (a .vf) (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
    (∀ i, a .vf i ∈ realPuiseuxValuationRing.nonunits) ∧
    rv realPuiseuxValuationRing
      (MvPolynomial.eval (a .vf) (MvPolynomial.map realToRealPuiseux C.f)) =
      rv realPuiseuxValuationRing puiseuxUniformizer
  simp only [realVFToAmbient_eval_map, ← realVFToAmbient_puiseuxUniformizer, ← rv_eq_iff_ambient,
    ← mem_nonunits_iff_one_lt_vfValueHom, exists_prop]
  have hzero (j : Fin C.equations) :
      realVFToAmbient (MvPolynomial.eval (a .vf) (MvPolynomial.map realToRealPuiseux (C.F j))) = 0 ↔
        MvPolynomial.eval (a .vf) (MvPolynomial.map realToRealPuiseux (C.F j)) = 0 := by
    rw [← map_zero realVFToAmbient]
    exact realVFToAmbient_injective.eq_iff
  simp only [hzero]
  tauto

theorem realTraceMixedSet_ambientFiberPointObj (C : GermChart) :
    realTraceMixedSet (M₀.vfTraceObj (ambientFiberPointObj C)).carrier =
      semialgebraicVFCarrier (infinitesimalMilnorFiber C) := by
  apply Set.ext
  intro (a : SortedAssignment (CanonicalSort realPuiseuxValuationRing)
      (MixedVariables C.ambient (Fin 0)))
  change (realMixedToAmbient (a .vf) (a .rv) ∈ (ambientFiberPointObj C).domain.carrier ∧
      realMixedToAmbient (a .vf) (a .rv) ∈ M₀.toTraceSubstructure.mixedPoints C.ambient 0) ↔
    a .vf ∈ infinitesimalMilnorFiber C
  have hpts : realMixedToAmbient (a .vf) (a .rv) ∈
      M₀.toTraceSubstructure.mixedPoints C.ambient 0 :=
    (mem_realPuiseuxMixedPoints_iff _).mpr ⟨a .vf, a .rv, rfl⟩
  simp only [hpts, and_true]
  change (∃ hx : (∀ l, 1 < Values.vfValueHom (realVFToAmbient (a .vf l))) ∧
        ∀ j, MvPolynomial.eval (realVFToAmbient ∘ a .vf) (EtaleChart.realPolyN A₀ (C.F j)) = 0,
      MvPolynomial.eval (realVFToAmbient ∘ a .vf) (EtaleChart.realPolyN A₀ C.f) = a₀) ↔
    (∀ j, MvPolynomial.eval (a .vf) (MvPolynomial.map realToRealPuiseux (C.F j)) = 0) ∧
    (∀ i, a .vf i ∈ realPuiseuxValuationRing.nonunits) ∧
    MvPolynomial.eval (a .vf) (MvPolynomial.map realToRealPuiseux C.f) = puiseuxUniformizer
  simp only [realVFToAmbient_eval_map, ← realVFToAmbient_puiseuxUniformizer,
    ← mem_nonunits_iff_one_lt_vfValueHom, exists_prop, realVFToAmbient_injective.eq_iff]
  have hzero (j : Fin C.equations) :
      realVFToAmbient (MvPolynomial.eval (a .vf) (MvPolynomial.map realToRealPuiseux (C.F j))) = 0 ↔
        MvPolynomial.eval (a .vf) (MvPolynomial.map realToRealPuiseux (C.F j)) = 0 := by
    rw [← map_zero realVFToAmbient]
    exact realVFToAmbient_injective.eq_iff
  simp only [hzero]
  tauto

theorem realTraceMixedSet_ambientRvDiscObj :
    realTraceMixedSet (M₀.vfTraceObj ambientRvDiscObj).carrier =
      TConvexIntegral.unaryVFCarrier
        {x : RealPuiseux |
          rv realPuiseuxValuationRing x = rv realPuiseuxValuationRing puiseuxUniformizer} := by
  apply Set.ext
  intro (a : SortedAssignment (CanonicalSort realPuiseuxValuationRing) (MixedVariables 1 (Fin 0)))
  change (realMixedToAmbient (a .vf) (a .rv) ∈ ambientRvDiscObj.domain.carrier ∧
      realMixedToAmbient (a .vf) (a .rv) ∈ M₀.toTraceSubstructure.mixedPoints 1 0) ↔
    rv realPuiseuxValuationRing (a .vf 0) = rv realPuiseuxValuationRing puiseuxUniformizer
  have hpts : realMixedToAmbient (a .vf) (a .rv) ∈ M₀.toTraceSubstructure.mixedPoints 1 0 :=
    (mem_realPuiseuxMixedPoints_iff _).mpr ⟨a .vf, a .rv, rfl⟩
  simp only [hpts, and_true]
  change DiamondIntegral.Section2.rv A₀.N (realVFToAmbient (a .vf 0)) =
      DiamondIntegral.Section2.rv A₀.N a₀ ↔ _
  rw [← realVFToAmbient_puiseuxUniformizer, ← rv_eq_iff_ambient]

end MilnorFiberT

/-- The real nonarchimedean Milnor fibre `𝒳¹_T` is definable in `realPuiseuxTCVFStructure`
over `realPuiseuxOrdFullBase`. -/
theorem realNonarchimedeanMilnorFiber_definable (C : GermChart) :
    SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (semialgebraicVFCarrier (realNonarchimedeanMilnorFiber C)) := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  rw [← MilnorFiberT.realTraceMixedSet_ambientFiberDiscObj C]
  exact (traceVFObjToTVF (M₀.vfTraceObj (MilnorFiberT.ambientFiberDiscObj C))).obj.2.definable

/-- The real nonarchimedean Milnor fibre `𝒳¹_T` as an object of `TVF_*`. -/
def realNonarchimedeanMilnorFiberVF (C : GermChart) :
    letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
      Preorder.topology RealPuiseux
    VFObject realPuiseuxTCVFStructure realPuiseuxOrdFullBase :=
  letI : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  ⟨C.ambient,
    { vfArity := C.ambient
      rvArity := 0
      carrier := semialgebraicVFCarrier (realNonarchimedeanMilnorFiber C)
      definable := realNonarchimedeanMilnorFiber_definable C
      dimension := ambient_vf_dimension_bound _
      finiteFibers := fun _ => Set.toFinite _ }⟩

/-- The class `[𝒳¹_T] ∈ K TVF_*` of the real nonarchimedean Milnor fibre. -/
def realNonarchimedeanMilnorFiberClass (C : GermChart) : KTVFStar :=
  kTVFClass (realNonarchimedeanMilnorFiberVF C)

/-! ### Part 3: Lemma 4.16 -/

namespace MilnorFiberT

theorem traceVFToTVF_ambientFiberDiscObj (C : GermChart) :
    traceVFToTVF (vfTraceRingHom M₀
        (Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass (ambientFiberDiscObj C)))) =
      realNonarchimedeanMilnorFiberClass C := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  rw [vfTraceRingHom_of, vfTraceHom_class, traceVFToTVF_class]
  unfold realNonarchimedeanMilnorFiberClass kTVFClass
  congr 1
  apply fieldClass_of_iso realPuiseuxTCVFStructure realPuiseuxOrdFullBase
  change MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (realTraceMixedSet (M₀.vfTraceObj (ambientFiberDiscObj C)).carrier)
    (semialgebraicVFCarrier (realNonarchimedeanMilnorFiber C))
  rw [realTraceMixedSet_ambientFiberDiscObj C]
  exact MixedDefinablyEquivalent.refl (realNonarchimedeanMilnorFiber_definable C)

theorem traceVFToTVF_ambientFiberPointObj (C : GermChart) :
    traceVFToTVF (vfTraceRingHom M₀
        (Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass (ambientFiberPointObj C)))) =
      infinitesimalMilnorFiberClass C := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  rw [vfTraceRingHom_of, vfTraceHom_class, traceVFToTVF_class]
  unfold infinitesimalMilnorFiberClass kTVFClass
  congr 1
  apply fieldClass_of_iso realPuiseuxTCVFStructure realPuiseuxOrdFullBase
  change MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (realTraceMixedSet (M₀.vfTraceObj (ambientFiberPointObj C)).carrier)
    (semialgebraicVFCarrier (infinitesimalMilnorFiber C))
  rw [realTraceMixedSet_ambientFiberPointObj C]
  exact MixedDefinablyEquivalent.refl (infinitesimalMilnorFiber_definable C)

theorem rv_eq_uniformizer_iff_mem_nonunits (x : RealPuiseux) :
    rv realPuiseuxValuationRing x = rv realPuiseuxValuationRing puiseuxUniformizer ↔
      puiseuxUniformizer⁻¹ * x - 1 ∈ realPuiseuxValuationRing.nonunits := by
  have ht0 : puiseuxUniformizer ≠ 0 := puiseuxUniformizer_pos.ne'
  rw [TConvexIntegral.mem_nonunits_iff_rv_add_one, sub_add_cancel]
  constructor
  · intro h
    rw [map_mul, h, ← map_mul, inv_mul_cancel₀ ht0, map_one]
  · intro h
    calc rv realPuiseuxValuationRing x
        = rv realPuiseuxValuationRing (puiseuxUniformizer * (puiseuxUniformizer⁻¹ * x)) := by
          rw [mul_inv_cancel_left₀ ht0]
      _ = rv realPuiseuxValuationRing puiseuxUniformizer *
            rv realPuiseuxValuationRing (puiseuxUniformizer⁻¹ * x) := map_mul _ _ _
      _ = rv realPuiseuxValuationRing puiseuxUniformizer *
            rv realPuiseuxValuationRing 1 := by rw [h, map_one]
      _ = rv realPuiseuxValuationRing (puiseuxUniformizer * 1) := (map_mul _ _ _).symm
      _ = rv realPuiseuxValuationRing puiseuxUniformizer := by rw [mul_one]

theorem traceVFToTVF_ambientRvDiscObj :
    traceVFToTVF (vfTraceRingHom M₀
        (Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass ambientRvDiscObj))) =
      kTVFClass maximalIdealTVF := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  rw [vfTraceRingHom_of, vfTraceHom_class, traceVFToTVF_class]
  unfold kTVFClass
  congr 1
  apply fieldClass_of_iso realPuiseuxTCVFStructure realPuiseuxOrdFullBase
  change MixedDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (realTraceMixedSet (M₀.vfTraceObj ambientRvDiscObj).carrier)
    (TConvexIntegral.unaryVFCarrier realPuiseuxValuationRing.nonunits)
  rw [realTraceMixedSet_ambientRvDiscObj]
  let t : RealPuiseux := puiseuxUniformizer
  have ht0 : t ≠ 0 := puiseuxUniformizer_pos.ne'
  let Dom := TConvexIntegral.unaryVFCarrier
    {x : RealPuiseux |
      rv realPuiseuxValuationRing x = rv realPuiseuxValuationRing puiseuxUniformizer}
  let Cod := TConvexIntegral.unaryVFCarrier realPuiseuxValuationRing.nonunits
  have hDom_def :
      SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier Dom := by
    change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (TConvexIntegral.unaryVFCarrier
        {x : RealPuiseux |
          rv realPuiseuxValuationRing x = rv realPuiseuxValuationRing puiseuxUniformizer})
    rw [← realTraceMixedSet_ambientRvDiscObj]
    exact (traceVFObjToTVF (M₀.vfTraceObj ambientRvDiscObj)).obj.2.definable
  let e : Dom ≃ Cod :=
    { toFun := fun a =>
        ⟨fun s => match s with
          | .vf => fun _ => t⁻¹ * a.val .vf 0 - 1
          | .rv => Fin.elim0,
         (rv_eq_uniformizer_iff_mem_nonunits (a.val .vf 0)).mp a.property⟩
      invFun := fun b =>
        ⟨fun s => match s with
          | .vf => fun _ => t * (b.val .vf 0 + 1)
          | .rv => Fin.elim0,
         (rv_eq_uniformizer_iff_mem_nonunits (t * (b.val .vf 0 + 1))).mpr (by
          rw [inv_mul_cancel_left₀ ht0, add_sub_cancel_right]
          exact b.property)⟩
      left_inv := fun a => by
        apply Subtype.ext
        funext s i
        cases s with
        | rv => exact i.elim0
        | vf =>
          rw [Fin.fin_one_eq_zero i]
          change t * ((t⁻¹ * a.val .vf 0 - 1) + 1) = a.val .vf 0
          rw [sub_add_cancel, mul_inv_cancel_left₀ ht0]
      right_inv := fun b => by
        apply Subtype.ext
        funext s i
        cases s with
        | rv => exact i.elim0
        | vf =>
          rw [Fin.fin_one_eq_zero i]
          change t⁻¹ * (t * (b.val .vf 0 + 1)) - 1 = b.val .vf 0
          rw [inv_mul_cancel_left₀ ht0, add_sub_cancel_right] }
  refine ⟨e, ?_⟩
  let W := SumVariables (MixedVariables 1 (Fin 0)) (MixedVariables 1 (Fin 0))
  have hEq :
      {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
        ∃ ha : (fun s => w s ∘ Sum.inl) ∈ Dom,
          (e ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr} =
      {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
        (fun s => w s ∘ Sum.inl) ∈ Dom} ∩
      {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
        w .vf (.inr 0) = t⁻¹ * w .vf (.inl 0) - 1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨ha, heq⟩
      refine ⟨ha, ?_⟩
      exact (congrFun (congrFun heq .vf) (0 : Fin 1)).symm
    · rintro ⟨ha, hcoord⟩
      refine ⟨ha, ?_⟩
      funext s i
      cases s with
      | rv => exact i.elim0
      | vf =>
        rw [Fin.fin_one_eq_zero i]
        exact hcoord.symm
  change SortedDefinableOver realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
    {w : SortedAssignment (CanonicalSort realPuiseuxValuationRing) W |
      ∃ ha : (fun s => w s ∘ Sum.inl) ∈ Dom,
        (e ⟨fun s => w s ∘ Sum.inl, ha⟩).val = fun s => w s ∘ Sum.inr}
  rw [hEq]
  refine (hDom_def.pullback_relabel (fun _ => Sum.inl)).inter ?_
  let Var := fun s => (realPuiseuxOrdFullBase.carrier s : Type 0) ⊕ W s
  let xL : SortedTerm orderedFieldLanguage ℚ Var .vf := .var (.inr (.inl (0 : Fin 1)))
  let xR : SortedTerm orderedFieldLanguage ℚ Var .vf := .var (.inr (.inr (0 : Fin 1)))
  let pInv : SortedTerm orderedFieldLanguage ℚ Var .vf := .var (.inl ⟨t⁻¹, Set.mem_univ _⟩)
  let tOne : SortedTerm orderedFieldLanguage ℚ Var .vf :=
    .app (.vf Func.one) (fun i => i.elim0)
  let tMul : SortedTerm orderedFieldLanguage ℚ Var .vf :=
    .app (.vf Func.mul) (expandHomogeneousArgs ![pInv, xL])
  let tSub : SortedTerm orderedFieldLanguage ℚ Var .vf :=
    .app (.vf Func.sub) (expandHomogeneousArgs ![tMul, tOne])
  exact ⟨.equal xR tSub, fun _ => Iff.rfl⟩

theorem ringIntegralT_maximalIdeal (I : RealPuiseuxIntegrationAndEulerData) :
    ringIntegralT I (kTVFClass maximalIdealTVF) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  let : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  let : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let ptObj := residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    realPuiseuxRVPow realPuiseuxOrdFullBase
  rw [kTVFClass, maximalIdealTVF, TConvexIntegral.fieldClass_maximalIdeal_eq_lift_point,
    ← liftClassHom_class I.liftsRV ⟨1, ptObj⟩, ringIntegralT_lift]
  rfl

end MilnorFiberT

/-- In `K TVF_*`, the ambient real nonarchimedean Milnor fibre factors as
`[𝒳¹_T] = [𝓜] · [𝓕]`. -/
theorem realNonarchimedeanMilnorFiberClass_eq_mul (C : GermChart) :
    realNonarchimedeanMilnorFiberClass C =
      kTVFClass maximalIdealTVF * infinitesimalMilnorFiberClass C := by
  have h327 := lemma_3_27A_vfClass
    MilnorFiberT.P₀ MilnorFiberT.B₀ (ambientRealSubfield_le_realLaurent MilnorFiberT.A₀)
    MilnorFiberT.a₀ MilnorFiberT.K₀.uniformizer.property
    (FiberDisc.kummerUniformizer_val_ne_zero MilnorFiberT.K₀)
    (FiberDisc.kummerUniformizer_val_ne_one MilnorFiberT.K₀)
    (MilnorFiberT.chartMapOnTube C)
    (MilnorFiberT.realTube_definableOver C)
    (MilnorFiberT.chartMapOnTube_definableOver C)
    closedRealLaurent_conditionII
  have hmap := congrArg (fun z => traceVFToTVF (vfTraceRingHom M₀ z)) h327
  rw [map_mul, map_mul] at hmap
  simpa only [MilnorFiberT.traceVFToTVF_ambientFiberDiscObj,
    MilnorFiberT.traceVFToTVF_ambientRvDiscObj,
    MilnorFiberT.traceVFToTVF_ambientFiberPointObj] using hmap

/-- **Lemma 4.16**: For every polynomial germ chart `C` and `T`-convex integration data `I`,
`∫^T [𝒳¹_T] = [1] · ∫^T [𝓕]` in `K TRV[*] / (P - 1)`. -/
theorem lemma_4_16 (I : RealPuiseuxIntegrationAndEulerData) (C : GermChart) :
    ringIntegralT I (realNonarchimedeanMilnorFiberClass C) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass *
        ringIntegralT I (infinitesimalMilnorFiberClass C) := by
  rw [realNonarchimedeanMilnorFiberClass_eq_mul C, map_mul,
    MilnorFiberT.ringIntegralT_maximalIdeal I]

/-! ### Part 4: Theorem 4.15 -/

/-- Bounded Euler characteristic comparison `χ^T_b([𝒳¹_T]) = χ^T_b([𝓕])` in `K TRES`. -/
theorem chiTb_realNonarchimedeanMilnorFiber (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) (C : GermChart) :
    chiTb I T (realNonarchimedeanMilnorFiberClass C) =
      chiTb I T (infinitesimalMilnorFiberClass C) := by
  unfold chiTb
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    lemma_4_16 I C, map_mul, T.ETbQuot_mk, T.ETb_point, one_mul]

/-- Geometric Euler characteristic comparison `χ^T_g([𝒳¹_T]) = -χ^T_g([𝓕])` in `K TRES`. -/
theorem chiTg_realNonarchimedeanMilnorFiber (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) (C : GermChart) :
    chiTg I T (realNonarchimedeanMilnorFiberClass C) =
      -chiTg I T (infinitesimalMilnorFiberClass C) := by
  unfold chiTg
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    lemma_4_16 I C, map_mul, T.ETgQuot_mk, T.ETg_point]
  ring

/-- **Theorem 4.15**: For every polynomial germ chart `C`, there is a positive real `r₀` such that
for every real `r ∈ (0, r₀)` there is a positive real `a₀` with, for all real `a ∈ (0, a₀)`:
`eK (χ^T_b([𝒳¹_T])) = χ([F̄_{a, r}])` and `eK (χ^T_g([𝒳¹_T])) = -χ([F_{a, r}])`. -/
theorem theorem_4_15
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ)
    (C : GermChart) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        eK (chiTb I T (realNonarchimedeanMilnorFiberClass C)) =
          ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r) ∧
        eK (chiTg I T (realNonarchimedeanMilnorFiberClass C)) =
          -ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) := by
  obtain ⟨r₀, hr₀, h412⟩ := proposition_4_12 hQE hcell heuler htriv I T eK C
  refine ⟨r₀, hr₀, fun r hr hrl => ?_⟩
  obtain ⟨a₀, ha₀, h⟩ := h412 r hr hrl
  refine ⟨a₀, ha₀, fun a ha hal => ?_⟩
  obtain ⟨hb, hg⟩ := h a ha hal
  rw [chiTb_realNonarchimedeanMilnorFiber I T C, chiTg_realNonarchimedeanMilnorFiber I T C,
    eK.map_neg, hb, hg]
  exact ⟨rfl, rfl⟩

/-! ### Part 5: Chart-coordinate comparison and Corollary 4.18 -/

namespace MilnorFiberT

/-- For an étale chart `hC : C.EtaleAtOrigin`, the chart map `q` gives an `ℝ((t))`-definable
bijection from the ambient Milnor fibre `ambientFiberDiscObj C` onto Section 3's chart-coordinate
Milnor fibre `RealMilnorFiber.ordinaryObject C hC`. -/
def chartMilnorBijection (C : GermChart) (hC : C.EtaleAtOrigin) :
    GammaGroundBijection
      (ambientFiberDiscObj C).domain
      (RealMilnorFiber.ordinaryObject C hC).domain where
  map := GammaGroundMap.ofGlobal _ _
    (universalVFPolynomialMap A₀.hc (P₀.S : Set A₀.N)
      (fun i => EtaleChart.realPolyN A₀ (C.q i))
      (fun i c => EtaleChart.realPolyN_coeff_mem_S A₀ (C.q i) c))
    (fun q => by
      obtain ⟨hy, hrv⟩ := q.property
      change (realChartMap A₀ C q.val.1, (Fin.elim0 : Fin 0 → RVInfinity A₀.N)) ∈ milnorSetReal A₀ C
      rw [mem_milnorSetReal_iff]
      have ha₀ : a₀ = tN A₀ := MilnorFiber.realUniformizer_eq_tN A₀
      refine ⟨q.val.1, hy, ?_, rfl⟩
      have hrv' : DiamondIntegral.Section2.rv A₀.N
          (MvPolynomial.eval q.val.1 (EtaleChart.realPolyN A₀ C.f)) =
          DiamondIntegral.Section2.rv A₀.N a₀ := hrv
      rwa [ha₀] at hrv')
  bijective := by
    constructor
    · intro q₁ q₂ hq
      have h1 : realChartMap A₀ C q₁.val.1 = realChartMap A₀ C q₂.val.1 :=
        congrArg (fun p => p.val.1) hq
      have hy₁ : q₁.val.1 ∈ realTube A₀ C := q₁.property.1
      have hy₂ : q₂.val.1 ∈ realTube A₀ C := q₂.property.1
      have hvf : q₁.val.1 = q₂.val.1 :=
        C.etale_inj A₀ hC hy₁.1 hy₂.1 (fun j => by rw [hy₁.2 j, hy₂.2 j]) h1
      exact Subtype.ext (Prod.ext hvf (funext fun i => i.elim0))
    · intro p
      have hp : p.val ∈ milnorSetReal A₀ C := p.property
      rcases p with ⟨⟨x, t⟩, hp⟩
      obtain ⟨y, hy, hrv, hq⟩ := (mem_milnorSetReal_iff A₀ C x t).mp hp
      have ha₀ : a₀ = tN A₀ := MilnorFiber.realUniformizer_eq_tN A₀
      have hmem :
          (y, (Fin.elim0 : Fin 0 → RVInfinity A₀.N)) ∈ (ambientFiberDiscObj C).domain.carrier := by
        refine ⟨hy, ?_⟩
        change DiamondIntegral.Section2.rv A₀.N
          (MvPolynomial.eval y (EtaleChart.realPolyN A₀ C.f)) =
          DiamondIntegral.Section2.rv A₀.N a₀
        rw [ha₀]
        exact hrv
      refine ⟨⟨(y, Fin.elim0), hmem⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext hq (funext fun i => i.elim0)

theorem ordinaryClass_eq_ambientFiberDiscObj (C : GermChart) (hC : C.EtaleAtOrigin) :
    RealMilnorFiber.ordinaryClass C hC =
      Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass (ambientFiberDiscObj C)) := by
  unfold RealMilnorFiber.ordinaryClass
  congr 1
  exact (gammaGroundVFSemiringClass_iso
    (asIso (show ambientFiberDiscObj C ⟶ RealMilnorFiber.ordinaryObject C hC from
      chartMilnorBijection C hC))).symm

theorem infinitesimalMilnorFiber_eq_empty_of_dim_zero (C : GermChart) (hC : C.EtaleAtOrigin)
    (hd : C.dim = 0) :
    infinitesimalMilnorFiber C = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hF, hxM, hf⟩
  have htube : realVFToAmbient ∘ x ∈ realTube A₀ C := by
    refine ⟨fun l => (mem_nonunits_iff_one_lt_vfValueHom (x l)).mp (hxM l), fun j => ?_⟩
    rw [realVFToAmbient_eval_map, hF j, map_zero]
  have h0ball : ∀ l : Fin C.ambient, 1 < Values.vfValueHom (0 : VF A₀.N) :=
    fun _ => one_lt_vfValueHom_zero
  have h0F (j : Fin C.equations) :
      MvPolynomial.eval (0 : Fin C.ambient → VF A₀.N) (EtaleChart.realPolyN A₀ (C.F j)) = 0 := by
    dsimp only [EtaleChart.realPolyN]
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂Hom_zero_apply, C.origin_F j, map_zero]
  have hq : realChartMap A₀ C (realVFToAmbient ∘ x) = realChartMap A₀ C 0 := by
    funext i
    exact Fin.elim0 (hd ▸ i)
  have hy0 : realVFToAmbient ∘ x = (0 : Fin C.ambient → VF A₀.N) :=
    C.etale_inj A₀ hC htube.1 h0ball (fun j => by rw [htube.2 j, h0F j]) hq
  have hx0 : x = 0 := by
    funext l
    apply realVFToAmbient_injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun hy0 l
  rw [hx0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_map, C.origin_f, map_zero] at hf
  exact puiseuxUniformizer_pos.ne hf

theorem infinitesimalMilnorFiberClass_eq_zero_of_dim_zero (C : GermChart) (hC : C.EtaleAtOrigin)
    (hd : C.dim = 0) :
    infinitesimalMilnorFiberClass C = 0 := by
  let : TopologicalSpace (CanonicalSort realPuiseuxValuationRing .vf) :=
    Preorder.topology RealPuiseux
  unfold infinitesimalMilnorFiberClass kTVFClass
  have h0 : fieldClass realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      (infinitesimalMilnorFiberVF C) = 0 := by
    apply field_scissors_sound realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    apply VFRelation.zero
    change semialgebraicVFCarrier (infinitesimalMilnorFiber C) = ∅
    rw [infinitesimalMilnorFiber_eq_empty_of_dim_zero C hC hd]
    ext a
    simp [semialgebraicVFCarrier]
  rw [h0, map_zero]

end MilnorFiberT

/-- For an étale polynomial germ chart `hC : C.EtaleAtOrigin`, the vertical map `traceVFToTVF`
sends the class of Section 3's chart-coordinate Milnor fibre `realMilnorVFObject C hC` to the
class `[𝒳¹_T]` of the ambient real nonarchimedean Milnor fibre. -/
theorem traceVFToTVF_realMilnorVFObject (C : GermChart) (hC : C.EtaleAtOrigin) :
    traceVFToTVF
        (Algebra.GrothendieckAddGroup.of (traceVFSemiringClass (realMilnorVFObject C hC))) =
      realNonarchimedeanMilnorFiberClass C := by
  have htr : Algebra.GrothendieckAddGroup.of (traceVFSemiringClass (realMilnorVFObject C hC)) =
      vfTraceRingHom M₀ (RealMilnorFiber.ordinaryClass C hC) := by
    unfold RealMilnorFiber.ordinaryClass realMilnorVFObject
    rw [vfTraceRingHom_of, vfTraceHom_class]
  rw [htr, MilnorFiberT.ordinaryClass_eq_ambientFiberDiscObj C hC,
    MilnorFiberT.traceVFToTVF_ambientFiberDiscObj C]

/-- Intermediate identity of Corollary 4.18 in `K TRES`: conditional on the value-group
double-cover hypotheses `hχb` and `hχg`, for an étale chart `hC : C.EtaleAtOrigin` of dimension
`d = C.dim`, `χ^T_g([𝒳¹_T]) = (-1)^d · χ^T_b([𝒳¹_T])`. -/
theorem chiTg_realNonarchimedeanMilnorFiber_eq_of_values
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (hχb : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y)
    (hχg : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y)
    (C : GermChart) (hC : C.EtaleAtOrigin) :
    chiTg I T (realNonarchimedeanMilnorFiberClass C) =
      (-1 : KTRES) ^ C.dim * chiTb I T (realNonarchimedeanMilnorFiberClass C) := by
  have h28 := remark_2_8_diamondVFObject MilnorFiberT.P₀ (milnorVFObject MilnorFiberT.A₀ C hC)
  rw [← RealMilnorFiber.ordinaryClass_eq_forget C hC] at h28
  let φ : ReducedRESAffineLoc MilnorFiberT.P₀ →+* KTRES :=
    reducedRESTraceAffineLocToTRES.comp (reducedRESAffineLocTraceHom M₀)
  have hφ := congrArg φ h28
  have hdiagG := (remark_4_9_extends_diagram_3_1_geometric I T hχg).2.2
  have hdiagB := (remark_4_9_extends_diagram_3_1_bounded I T hχb).2.2
  have hL : φ (retractionGOnQuotient MilnorFiberT.P₀
        (theorem_2_4_vfIntegral MilnorFiberT.P₀ (RealMilnorFiber.ordinaryClass C hC))) =
      chiTg I T (realNonarchimedeanMilnorFiberClass C) := by
    have h1 := RingHom.congr_fun hdiagG (RealMilnorFiber.ordinaryClass C hC)
    change chiTg I T (traceVFToTVF (vfTraceRingHom M₀ (RealMilnorFiber.ordinaryClass C hC))) =
      φ (retractionGOnQuotient MilnorFiberT.P₀
        (theorem_2_4_vfIntegral MilnorFiberT.P₀ (RealMilnorFiber.ordinaryClass C hC))) at h1
    rw [← h1]
    have htr : traceVFToTVF (vfTraceRingHom M₀ (RealMilnorFiber.ordinaryClass C hC)) =
        realNonarchimedeanMilnorFiberClass C := by
      rw [MilnorFiberT.ordinaryClass_eq_ambientFiberDiscObj C hC,
        MilnorFiberT.traceVFToTVF_ambientFiberDiscObj C]
    rw [htr]
  have hR1 : φ (algebraMap (ReducedRESRing MilnorFiberT.P₀) (ReducedRESAffineLoc MilnorFiberT.P₀)
        (retractionBOnQuotient MilnorFiberT.P₀
          (theorem_2_4_vfIntegral MilnorFiberT.P₀ (RealMilnorFiber.ordinaryClass C hC)))) =
      chiTb I T (realNonarchimedeanMilnorFiberClass C) := by
    dsimp only [φ]
    rw [RingHom.comp_apply, reducedRESAffineLocTraceHom_algebraMap,
      reducedRESTraceAffineLocToTRES_algebraMap]
    have h1 := RingHom.congr_fun hdiagB (RealMilnorFiber.ordinaryClass C hC)
    change chiTb I T (traceVFToTVF (vfTraceRingHom M₀ (RealMilnorFiber.ordinaryClass C hC))) =
      reducedRESTraceToTRES (reducedRESTraceQuotient M₀
        (retractionBOnQuotient MilnorFiberT.P₀
          (theorem_2_4_vfIntegral MilnorFiberT.P₀ (RealMilnorFiber.ordinaryClass C hC)))) at h1
    rw [← h1]
    have htr : traceVFToTVF (vfTraceRingHom M₀ (RealMilnorFiber.ordinaryClass C hC)) =
        realNonarchimedeanMilnorFiberClass C := by
      rw [MilnorFiberT.ordinaryClass_eq_ambientFiberDiscObj C hC,
        MilnorFiberT.traceVFToTVF_ambientFiberDiscObj C]
    rw [htr]
  have hR2 : φ (Retraction.reducedRESAffineInv MilnorFiberT.P₀) = (-1 : KTRES) := by
    dsimp only [φ]
    rw [RingHom.comp_apply, reducedRESAffineLocTraceHom_inv, reducedRESTraceAffineLocToTRES_inv]
  rw [hL, map_mul, map_pow, hR1, hR2, mul_comm] at hφ
  exact hφ

/-- Intermediate identity of Corollary 4.18 in `ℤ`: conditional on the value-group double-cover
hypotheses `hχb` and `hχg`, for an étale chart `hC : C.EtaleAtOrigin` of dimension `d = C.dim`,
`eK (χ^T_g([𝒳¹_T])) = (-1)^d · eK (χ^T_b([𝒳¹_T]))`. -/
theorem eK_chiTg_realNonarchimedeanMilnorFiber_eq_of_values
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ)
    (hχb : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y)
    (hχg : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y)
    (C : GermChart) (hC : C.EtaleAtOrigin) :
    eK (chiTg I T (realNonarchimedeanMilnorFiberClass C)) =
      (-1 : ℤ) ^ C.dim * eK (chiTb I T (realNonarchimedeanMilnorFiberClass C)) := by
  have h := congrArg eK (chiTg_realNonarchimedeanMilnorFiber_eq_of_values I T hχb hχg C hC)
  rw [eK.map_mul, eK.map_pow, eK.map_neg, eK.map_one] at h
  exact h

/-- **Corollary 4.18 (conditional on the value-group double-cover identities `hχb`, `hχg`)**:
for an étale polynomial germ chart `hC : C.EtaleAtOrigin` of dimension `d = C.dim`, there is a
positive real `r₀` such that for every real `r ∈ (0, r₀)` there is a positive real `a₀` with, for
all real `a ∈ (0, a₀)`: `χ([F̄_{a, r}]) = (-1)^(d - 1) · χ([F_{a, r}])`. -/
theorem corollary_4_18_of_values
    (hQE : RealClosedQuantifierElimination)
    (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence)
    (htriv : SemialgebraicTrivialization)
    (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData)
    (eK : KTRES ≃+* ℤ)
    (hχb : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiB (gammaTraceToTGamma y) = 2 ^ l * chiBM M₀ hdiv₀ y)
    (hχg : ∀ (l : ℕ) (y : TraceGammaGrothendieckRing M₀), y ∈ traceGammaDegreeSubgroup M₀ l →
      T.tGammaChiG (gammaTraceToTGamma y) = 2 ^ l * chiGM M₀ hdiv₀ y)
    (C : GermChart) (hC : C.EtaleAtOrigin) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r) =
          (-1 : ℤ) ^ (C.dim - 1) *
            ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) := by
  have hrel := eK_chiTg_realNonarchimedeanMilnorFiber_eq_of_values I T eK hχb hχg C hC
  obtain ⟨r₀, hr₀, h415⟩ := theorem_4_15 hQE hcell heuler htriv I T eK C
  refine ⟨r₀, hr₀, fun r hr hrl => ?_⟩
  obtain ⟨a₀, ha₀, h⟩ := h415 r hr hrl
  refine ⟨a₀, ha₀, fun a ha hal => ?_⟩
  obtain ⟨hb, hg⟩ := h a ha hal
  rcases Nat.eq_zero_or_pos C.dim with hd0 | hdpos
  · have hF0 := MilnorFiberT.infinitesimalMilnorFiberClass_eq_zero_of_dim_zero C hC hd0
    have hX0 : realNonarchimedeanMilnorFiberClass C = 0 := by
      rw [realNonarchimedeanMilnorFiberClass_eq_mul C, hF0, mul_zero]
    rw [hX0, map_zero, map_zero] at hb hg
    have hopen0 : ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) = 0 := by
      omega
    rw [← hb, hopen0, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, C.dim = k + 1 := ⟨C.dim - 1, (Nat.sub_add_cancel hdpos).symm⟩
    rw [hb, hg] at hrel
    have hmul := congrArg (fun z : ℤ => (-1 : ℤ) ^ (k + 1) * z) hrel
    have hsq : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    have hstep : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) = (-1 : ℤ) ^ k := by
      rw [pow_succ]
      ring
    rw [hk, Nat.add_sub_cancel]
    rw [hk] at hmul
    calc ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r)
        = ((-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1)) *
            ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r) := by
          rw [hsq, one_mul]
      _ = (-1 : ℤ) ^ (k + 1) *
            ((-1 : ℤ) ^ (k + 1) *
              ominimalEuler hcell heuler ℝ (closedRealMilnorFiberClass C a r)) := by
          rw [mul_assoc]
      _ = (-1 : ℤ) ^ (k + 1) *
            (-ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r)) := hmul.symm
      _ = ((-1 : ℤ) ^ (k + 1) * (-1 : ℤ)) *
            ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) := by
          ring
      _ = (-1 : ℤ) ^ k * ominimalEuler hcell heuler ℝ (openRealMilnorFiberClass C a r) := by
          rw [hstep]

end MotivicMilnor.Section4
