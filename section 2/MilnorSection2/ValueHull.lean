import MilnorSection2.Setting
import «section 3».GammaDivisibleHull
import Section3.GammaClosureLaws
import Section3.GammaParameterBridge
import Section8.GammaRadiusBase

/-!
# Section 2 · Remark 2.1 (divisible hull of `Γ(S)` and definable points of `γ^♯`)

Formalization of the second paragraph of Remark 2.1 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

## Conventions and encodings

* **Setting**: every theorem is stated in the standing setting `P : PaperGround M` of Section 2
  (`MilnorSection2/Setting.lean`), where `M` is a sufficiently saturated model of `ACVF₀₀` in the
  canonical totalization, `P.S` is the VF-generated parameter substructure `S` with underlying
  valued field `P.field = VF(S)`, `P.gamma` is its nontrivial value group `Γ(S) = vfFieldGamma
  P.field` (`P.gamma_eq`), and `P.dcl_closed : definableClosure (P.S : Set M) = (P.S : Set M)`.
* **Multiplicative value group**: the paper writes `Γ` additively (`0`, `γ + δ`, `nγ`); the Lean
  libraries write `Gamma M = Values.Gamma (M := M)` multiplicatively (`1`, `γ * δ`, `γ ^ n`).
  Since `Γ` is torsion-free and divisible, membership of `γ ∈ Γ` in the divisible hull `ℚ ⊗ Γ(S)`
  is `∃ n : ℕ, n ≠ 0 ∧ γ ^ n ∈ P.gamma` (equivalently `∃ n : ℤ, n ≠ 0 ∧ γ ^ n ∈ P.gamma`).
* **`S`-definability of `γ ∈ Γ`**: in the paper (first paragraph of Remark 2.1), `Γ` is an
  imaginary sort realized as the quotient of `RV` by equality of values (`vrv : RV → Γ`), so an
  element `γ ∈ Γ` is `S`-definable (`γ ∈ dcl^{eq}(S) ∩ Γ`) iff its full `RV`-preimage
  `γ^♯ = vrv⁻¹(γ) = Values.gammaPullback {γ}` is `S`-definable in `LRV`. In `diamond_integral`,
  this is encoded as `GammaParameters.GammaDefinableClosureAtBase P.BT γ` (over `P.BT = (S, ∅)`,
  as in `remark_3_14_converse`, `PaperGround.gamma_names`, and `PaperGround.hΓ`) or as raw
  first-order definability `(P.S : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback
  {γ}}` (as in `remark_3_14` and Sections 6–7). We prove in `gammaDefinable_BT_iff_raw` and
  `gammaDefinable_B_Γ_iff_BT` that these notions, as well as `GammaDefinableClosureAtBase P.B_Γ γ`
  over `P.B_Γ = (S, Γ(S))`, all coincide over `PaperGround M`.
* **`γ^♯` and `S`-definable points**: Notation 2.7 of [Forey–Yin] defines `γ^♯ = vrv⁻¹(γ) ⊆ RV`,
  represented in `M` by `Values.gammaPullback {γ}` and in the typed sort `RV M` by
  `{t : RV M | rvFiniteValue t = γ}` (`mem_gammaPullback_singleton_iff`). An `S`-definable point
  `t ∈ γ^♯` is an element of `definableClosure (P.S : Set M)` — equivalently `t ∈ P.S` by
  `P.dcl_closed`, equivalently `DefinableClosureAt (P.S : Set M) .rv t`,
  `(P.S : Set M).Definable₁ LRV {t}`, `GammaParameters.DefinableClosureAtBase P.BT .rv t`, or
  `GammaParameters.DefinableClosureAtBase P.B_Γ .rv t`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3
open SpecialTransformations.Section8
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5

namespace MotivicMilnor.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Equivalences between encodings of `S`-definability over `PaperGround` -/

/-- Over `PaperGround M`, `GammaParameters.GammaDefinableClosureAtBase P.BT γ` (the sorted
imaginary-closure predicate over `BT = (S, ∅)` used in `diamond_integral` Sections 3–5 and in
`PaperGround.gamma_names`) is equivalent to raw `LRV`-definability over `S` of the value fibre
`γ^♯ = Values.gammaPullback {γ}` (used in `remark_3_14` and `diamond_integral` Sections 6–7).

Both formalize that `γ ∈ Γ` is `S`-definable in the imaginary sort `Γ = RV / ~`. -/
theorem gammaDefinable_BT_iff_raw (P : PaperGround M) (γ : Gamma M) :
    GammaParameters.GammaDefinableClosureAtBase P.BT γ ↔
      (P.S : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} := by
  change GammaParameters.DefinableAtBase ⟨(P.S : Set M), ∅⟩ .rv (Values.gammaPullback {γ}) ↔ _
  rw [GammaParameters.at_base_empty_iff, definableAt_iff_normalized_raw]
  have hsub : Values.gammaPullback ({γ} : Set (Gamma M)) ⊆ {x | sortEval .rv x} :=
    fun _ hx => hx.1
  rw [and_iff_left hsub]
  change @Set.Definable M (P.S : Set M) LRV (CanonicalStructure.normalize (M := M)) (Fin 1)
      {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} ↔ _
  rw [normalize_eq_of_isCanonical P.canonical]

/-- Over `PaperGround M`, adjoining `Γ(S)` as named value-group parameters (`P.B_Γ = (S, Γ(S))`)
does not enlarge the definable elements of `Γ` beyond `P.BT = (S, ∅)`, because every element of
`Γ(S)` is already `S`-definable (`P.gamma_names`). -/
theorem gammaDefinable_B_Γ_iff_BT (P : PaperGround M) (γ : Gamma M) :
    GammaParameters.GammaDefinableClosureAtBase P.B_Γ γ ↔
      GammaParameters.GammaDefinableClosureAtBase P.BT γ := by
  constructor
  · intro hγ
    refine hγ.eliminate_definable_params ?_ P.gamma_names
    intro c hc
    rcases TypedModelMap.sort_cover (M := M) c with hVF | hRV
    · exact ⟨.vf, (GammaParameters.dcl_base_empty_iff (P.S : Set M) .vf c).mpr
        (definableClosureAt_of_mem hc hVF)⟩
    · exact ⟨.rv, (GammaParameters.dcl_base_empty_iff (P.S : Set M) .rv c).mpr
        (definableClosureAt_of_mem hc hRV)⟩
  · rintro ⟨k, δ, hδ, R, hR⟩
    exact ⟨k, δ, fun i => False.elim (hδ i), R, hR⟩

/-- Characterization of membership in `Γ(S) = P.gamma`: an element `γ ∈ Γ` lies in `Γ(S)` iff it
is the value `v(c)` of a nonzero element `c ∈ VF(S)`. -/
theorem mem_gamma_iff_exists_field (P : PaperGround M) (γ : Gamma M) :
    γ ∈ P.gamma ↔ ∃ c : P.field, c ≠ 0 ∧ γ.val = vfValue c.val := by
  constructor
  · intro hγ
    have hγ' : γ ∈ vfFieldGamma P.field := P.gamma_eq ▸ hγ
    obtain ⟨u, rfl⟩ := hγ'
    exact ⟨(u : P.field), u.ne_zero, vfFieldGammaMap_val P.field u⟩
  · rintro ⟨c, hc0, hγ⟩
    have hγ' : γ ∈ vfFieldGamma P.field := by
      refine ⟨Units.mk0 c hc0, ?_⟩
      apply Subtype.ext
      rw [vfFieldGammaMap_val]
      exact hγ.symm
    change γ ∈ P.context.gamma
    exact P.gamma_eq.symm ▸ hγ'

/-- Bridge between the ambient set `Values.gammaPullback {γ} ⊆ M` and the typed preimage
`rvFiniteValue ⁻¹' {γ} ⊆ RV M` representing `γ^♯ = vrv⁻¹(γ) ⊆ RV` ([Forey–Yin, Notation 2.7]). -/
theorem mem_gammaPullback_singleton_iff (γ : Gamma M) (t : M) :
    t ∈ Values.gammaPullback {γ} ↔ ∃ u : RV M, u.val.val = t ∧ rvFiniteValue u = γ := by
  constructor
  · rintro ⟨hRV, h0, hγ⟩
    have hne : (⟨t, hRV⟩ : RVInfinity M) ≠ rvZero M := fun h => h0 (congrArg Subtype.val h)
    refine ⟨⟨⟨t, hRV⟩, hne⟩, rfl, ?_⟩
    exact Set.mem_singleton_iff.mp hγ
  · rintro ⟨u, rfl, hu⟩
    have h0 : u.val.val ≠ iRVZero := fun h => u.property (Subtype.ext h)
    exact ⟨u.val.property, h0, Set.mem_singleton_iff.mpr hu⟩

/-- Under the standing assumption `dcl S = S` (`P.dcl_closed`), a point `t` is in `dcl(S)` iff it
lies in `S`. -/
theorem mem_definableClosure_iff_mem_S (P : PaperGround M) (t : M) :
    t ∈ definableClosure (P.S : Set M) ↔ t ∈ P.S := by
  rw [P.dcl_closed]
  rfl

/-- For an `RV`-sort element `t`, sorted definability over `S` (`DefinableClosureAt S .rv t`) is
equivalent to membership in `definableClosure S`. -/
theorem definableClosureAt_rv_iff_mem_definableClosure (P : PaperGround M) (t : M) (ht : iRV t) :
    DefinableClosureAt (P.S : Set M) .rv t ↔ t ∈ definableClosure (P.S : Set M) := by
  constructor
  · exact fun h => ⟨.rv, h⟩
  · rintro ⟨σ, hσ⟩
    cases σ with
    | vf => exact False.elim (TypedModelMap.not_rv_of_vf hσ.algebraic.sorted ht)
    | rv => exact hσ

/-- For an `RV`-sort element `t`, definability over `P.BT = (S, ∅)` is equivalent to membership in
`definableClosure S`. -/
theorem definableClosureAtBase_BT_rv_iff (P : PaperGround M) (t : M) (ht : iRV t) :
    GammaParameters.DefinableClosureAtBase P.BT .rv t ↔ t ∈ definableClosure (P.S : Set M) :=
  (GammaParameters.dcl_base_empty_iff (P.S : Set M) .rv t).trans
    (definableClosureAt_rv_iff_mem_definableClosure P t ht)

/-- Adjoining `Γ(S)` to the base (`P.B_Γ` vs `P.BT`) does not enlarge the definable `RV`-points,
because every element of `Γ(S)` is already `S`-definable (`P.gamma_names`). -/
theorem definableClosureAtBase_B_Γ_rv_iff (P : PaperGround M) (t : M) :
    GammaParameters.DefinableClosureAtBase P.B_Γ .rv t ↔
      GammaParameters.DefinableClosureAtBase P.BT .rv t := by
  constructor
  · intro ht
    refine ht.eliminate_definable_params ?_ P.gamma_names
    intro c hc
    rcases TypedModelMap.sort_cover (M := M) c with hVF | hRV
    · exact ⟨.vf, (GammaParameters.dcl_base_empty_iff (P.S : Set M) .vf c).mpr
        (definableClosureAt_of_mem hc hVF)⟩
    · exact ⟨.rv, (GammaParameters.dcl_base_empty_iff (P.S : Set M) .rv c).mpr
        (definableClosureAt_of_mem hc hRV)⟩
  · rintro ⟨k, δ, hδ, R, hR⟩
    exact ⟨k, δ, fun i => False.elim (hδ i), R, hR⟩

/-- Over `PaperGround M`, raw `LRV`-definability of `{t}` over `S` coincides with membership in
`definableClosure S` (and hence with `t ∈ P.S`). -/
theorem raw_definable_singleton_iff_mem_definableClosure (P : PaperGround M) (t : M) :
    (P.S : Set M).Definable₁ LRV {t} ↔ t ∈ definableClosure (P.S : Set M) :=
  (mem_definableClosure_iff_raw P.canonical (P.S : Set M) t).symm

/-! ### Remark 2.1, Sentence 1: definable elements of `Γ` and the divisible hull `ℚ ⊗ Γ(S)` -/

/-- **Remark 2.1 (first sentence of paragraph 2)**.

Formalized in the standing setting `P : PaperGround M`:
* `Γ` is written multiplicatively (`Gamma M`), so membership of `γ` in the divisible hull
  `ℚ ⊗ Γ(S)` of `Γ(S) = P.gamma` is `∃ n : ℕ, n ≠ 0 ∧ γ ^ n ∈ P.gamma` (equivalently over `ℤ`; see
  `remark_2_1_divisibleHull_zpow`).
* `S`-definability of `γ` is encoded by `GammaParameters.GammaDefinableClosureAtBase P.BT γ`,
  meaning the full `RV`-preimage `γ^♯ = vrv⁻¹(γ) = Values.gammaPullback {γ}` is `S`-definable over
  `P.BT = (S, ∅)`. Since `Γ` is an imaginary sort realized as `RV / ~` via `vrv`, this is the
  paper's notion of `S`-definability of `γ ∈ Γ`, and coincides with raw `LRV`-definability of `γ^♯`
  (`gammaDefinable_BT_iff_raw`) and with definability over `P.B_Γ = (S, Γ(S))`
  (`gammaDefinable_B_Γ_iff_BT`). -/
theorem remark_2_1_divisibleHull (P : PaperGround M) (γ : Gamma M) :
    GammaParameters.GammaDefinableClosureAtBase P.BT γ ↔
      ∃ n : ℕ, n ≠ 0 ∧ γ ^ n ∈ P.gamma := by
  constructor
  · intro hγ
    have hraw : (P.S : Set M).Definable LRV
        {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} :=
      (gammaDefinable_BT_iff_raw P γ).mp hγ
    let V : Set M := vfFieldNames P.field
    have hV : ∀ a ∈ V, iVF a := by
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have hS : (P.S : Set M) ⊆ algebraicClosureSet V := by
      intro x hx
      obtain ⟨σ, hd⟩ := P.B₀.definable_over_fieldNames x hx
      exact ⟨σ, hd.algebraic⟩
    have hnt : ∃ x : vfAlgebraicClosureField V, x ≠ 0 ∧ P.v x.val ≠ 1 := by
      obtain ⟨a, ha0, hav⟩ := P.hntB
      have haV : a.val.val ∈ V := ⟨a.val, a.property, rfl⟩
      have haAlg : a.val ∈ vfAlgebraicClosureField V :=
        (mem_vfAlgebraicClosureField V a.val).mpr
          (definableClosureAt_of_mem (σ := .vf) haV a.val.property).algebraic
      refine ⟨⟨a.val, haAlg⟩, ?_, hav⟩
      intro he
      exact ha0 (Subtype.ext (congrArg (fun x : vfAlgebraicClosureField V => x.val) he))
    obtain ⟨n, hn, c, hcField, hc0, hpow⟩ :=
      DiamondIntegral.Section3.remark_3_14 P.canonical P.h00 P.v P.hv V (P.S : Set M)
        hV hS hnt γ hraw
    have hsub : vfParameterField V ≤ P.field := by
      apply Subfield.closure_le.mpr
      rintro x ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx : y = x) ▸ hy
    have hcP : c ∈ P.field := hsub hcField
    refine ⟨n, hn, (mem_gamma_iff_exists_field P (γ ^ n)).mpr ?_⟩
    exact ⟨⟨c, hcP⟩, fun h => hc0 (congrArg Subtype.val h), hpow⟩
  · rintro ⟨n, hn, hpow⟩
    exact DiamondIntegral.Section3.remark_3_14_converse P.BT n hn γ (P.gamma_names (γ ^ n) hpow)

/-- **Remark 2.1 (first sentence of paragraph 2, `ℤ`-exponent form)**.

Equivalent form of `remark_2_1_divisibleHull` with an integer exponent `n : ℤ`, `n ≠ 0` (matching
the multiplicative version of `nγ ∈ Γ(S)` for a nonzero integer `n`), using that `P.gamma` is a
subgroup of `Gamma M`. -/
theorem remark_2_1_divisibleHull_zpow (P : PaperGround M) (γ : Gamma M) :
    GammaParameters.GammaDefinableClosureAtBase P.BT γ ↔
      ∃ n : ℤ, n ≠ 0 ∧ γ ^ n ∈ P.gamma := by
  rw [remark_2_1_divisibleHull]
  constructor
  · rintro ⟨n, hn, hpow⟩
    exact ⟨(n : ℤ), Int.natCast_ne_zero.mpr hn, by rwa [zpow_natCast]⟩
  · rintro ⟨n, hn, hpow⟩
    refine ⟨n.natAbs, Int.natAbs_ne_zero.mpr hn, ?_⟩
    rcases Int.natAbs_eq n with h | h
    · rw [h, zpow_natCast] at hpow
      exact hpow
    · rw [h, zpow_neg, zpow_natCast] at hpow
      simpa only [inv_inv] using P.gamma.inv_mem hpow

/-- **Remark 2.1 (first sentence of paragraph 2, raw `LRV`-definability form)**.

Equivalent form of `remark_2_1_divisibleHull` using raw first-order `LRV`-definability over `S` of
the `RV`-fibre `γ^♯ = Values.gammaPullback {γ}` (the encoding used in `remark_3_14` and
`diamond_integral` Sections 6–7). -/
theorem remark_2_1_divisibleHull_raw (P : PaperGround M) (γ : Gamma M) :
    (P.S : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} ↔
      ∃ n : ℕ, n ≠ 0 ∧ γ ^ n ∈ P.gamma :=
  (gammaDefinable_BT_iff_raw P γ).symm.trans (remark_2_1_divisibleHull P γ)

/-! ### Remark 2.1, Sentence 2: definable points of `γ^♯ = vrv⁻¹(γ) ⊆ RV` -/

/-- **Remark 2.1 (second sentence of paragraph 2)**.

Formalized in the standing setting `P : PaperGround M`:
* `γ^♯ = vrv⁻¹(γ) ⊆ RV` is represented in `M` by `Values.gammaPullback {γ}` (as in
  `remark_3_14_point`; see `remark_2_1_definablePoint_rv` for the typed `RV M` form).
* `S`-definability of a point `t` is encoded as `t ∈ definableClosure (P.S : Set M)` (equivalently
  `DefinableClosureAt (P.S : Set M) .rv t`, `GammaParameters.DefinableClosureAtBase P.BT .rv t`,
  `GammaParameters.DefinableClosureAtBase P.B_Γ .rv t`, `(P.S : Set M).Definable₁ LRV {t}`, or
  `t ∈ P.S` by `P.dcl_closed`).
* `γ^♯` contains an `S`-definable point if and only if `γ ∈ P.gamma = Γ(S)`. -/
theorem remark_2_1_definablePoint (P : PaperGround M) (γ : Gamma M) :
    (∃ t ∈ Values.gammaPullback {γ}, t ∈ definableClosure (P.S : Set M)) ↔ γ ∈ P.gamma := by
  constructor
  · rintro ⟨t, ht, htdcl⟩
    have htS : t ∈ P.S := (mem_definableClosure_iff_mem_S P t).mp htdcl
    obtain ⟨c, hc0, hγ⟩ := DiamondIntegral.Section3.remark_3_14_point P.B₀ γ t htS ht
    exact (mem_gamma_iff_exists_field P γ).mpr ⟨c, hc0, hγ⟩
  · intro hγ
    obtain ⟨c, hc0, hγc⟩ := (mem_gamma_iff_exists_field P γ).mp hγ
    have hcS : c.val.val ∈ P.S := (P.B₀.mem_iff c.val).mp c.property
    have hrvS : iRv c.val.val ∈ P.S :=
      P.S.fun_mem Fn.rvMap ![c.val.val] (by intro i; fin_cases i; exact hcS)
    have hcVal0 : c.val ≠ 0 := fun h => hc0 (Subtype.ext h)
    let r : RVInfinity M := rv M c.val
    have hr0 : r ≠ rvZero M := fun h => hcVal0 ((rv_eq_zero_iff c.val).mp h)
    let u : RV M := ⟨r, hr0⟩
    have huVal : rvFiniteValue u = γ := by
      apply Subtype.ext
      exact hγc.symm
    refine ⟨u.val.val, (mem_gammaPullback_singleton_iff γ u.val.val).mpr ⟨u, rfl, huVal⟩, ?_⟩
    exact (mem_definableClosure_iff_mem_S P u.val.val).mpr hrvS

/-- **Remark 2.1 (second sentence of paragraph 2, typed `RV` form)**.

Typed `RV M` form of `remark_2_1_definablePoint`, writing `γ^♯ = vrv⁻¹(γ) ⊆ RV` directly via
`rvFiniteValue : RV M → Gamma M`: there exists `t : RV M` with `rvFiniteValue t = γ` whose
underlying element lies in `definableClosure (P.S : Set M)` if and only if `γ ∈ P.gamma = Γ(S)`. -/
theorem remark_2_1_definablePoint_rv (P : PaperGround M) (γ : Gamma M) :
    (∃ t : RV M, rvFiniteValue t = γ ∧ t.val.val ∈ definableClosure (P.S : Set M)) ↔
      γ ∈ P.gamma := by
  rw [← remark_2_1_definablePoint P γ]
  constructor
  · rintro ⟨u, hu, hdcl⟩
    exact ⟨u.val.val, (mem_gammaPullback_singleton_iff γ u.val.val).mpr ⟨u, rfl, hu⟩, hdcl⟩
  · rintro ⟨t, ht, hdcl⟩
    obtain ⟨u, rfl, hu⟩ := (mem_gammaPullback_singleton_iff γ t).mp ht
    exact ⟨u, hu, hdcl⟩

/-- **Remark 2.1 (second sentence of paragraph 2, points of `S` form)**.

Equivalent form using points of `S` directly (as `dcl S = S`, `P.dcl_closed`): `γ^♯` contains a
point of `P.S` if and only if `γ ∈ P.gamma = Γ(S)`. -/
theorem remark_2_1_point_in_S (P : PaperGround M) (γ : Gamma M) :
    (∃ t ∈ Values.gammaPullback {γ}, t ∈ P.S) ↔ γ ∈ P.gamma := by
  rw [← remark_2_1_definablePoint P γ]
  exact exists_congr fun t => and_congr_right fun _ => (mem_definableClosure_iff_mem_S P t).symm

/-- **Remark 2.1 (second sentence of paragraph 2, typed `RV` points of `S` form)**.

Typed `RV M` form of `remark_2_1_point_in_S`: there exists `t : RV M` with `rvFiniteValue t = γ`
and `t.val.val ∈ P.S` if and only if `γ ∈ P.gamma = Γ(S)`. -/
theorem remark_2_1_point_in_S_rv (P : PaperGround M) (γ : Gamma M) :
    (∃ t : RV M, rvFiniteValue t = γ ∧ t.val.val ∈ P.S) ↔ γ ∈ P.gamma := by
  rw [← remark_2_1_definablePoint_rv P γ]
  exact exists_congr fun t =>
    and_congr_right fun _ => (mem_definableClosure_iff_mem_S P t.val.val).symm

end MotivicMilnor.Section2
