import MilnorSection3.Milnor.NegativeJets
import MilnorSection3.Zeta.Theorem319Theta

/-!
# Section 3 · Proposition 3.16: coefficients of `Z^1(T)` and `Z^{-1}(T)` as real truncated arcs

Formalization of Proposition 3.16 of the paper and its negative counterpart for `Z^{-1}(T)`:

1. **Truncation of the nonarchimedean Milnor fiber and its Kummer image**:
   For a polynomial étale chart `C` with `hC : C.EtaleAtOrigin` and every `m : ℕ+`, the real
   truncation `𝒳[m; 1]` (`milnorTruncRES C hC m`, at cutoff `β = (1, …, 1)`, i.e. integral
   numerators `b_i = m`) lies in the residue-line product `∏_{i, k ≤ m} L_{k/m}`
   (`milnorTruncRES_subset_valueLineProduct`).
   Its Kummer-coordinate complex image `kummerCoordComplexImage m (milnorTruncWeights C m) ...`
   consists precisely of the chart-coordinate truncated arcs `(c_{i,k}) ∈ (s ℂ[s]/s^{m+1})^d`
   satisfying `(f ∘ q⁻¹)(∑ c_{i,k} s^k) ≡ s^m mod s^{m+1}`
   (`mem_kummerCoordComplexImage_milnorTrunc_iff`), and the chart polynomial map
   `a ↦ (coeff_k (q_i(φ_a)))` induces an explicit dihedral constructible isomorphism
   `jetToMilnorTruncIso C hC m` between `jetConstructible C m 1` (the dihedral jet variety `𝒳_m`
   with weights `k/m`) and the Kummer-coordinate dihedral object of `𝒳[m; 1]`.

2. **Realization of the truncation class**:
   - `Theta_milnorTruncRES`: `Θ([𝒳[m; 1]]) = [𝒳_m]` in `K^{δ̂} Var_ℝ`;
   - `localizedTheta_Atilde_milnor`: `Θ(𝒳̃[m]) = [𝒳_m] [𝔸]^{-md}` in `K^{δ̂} Var_ℝ[[𝔸]⁻¹]`;
   - `integralAtZeroTheta_milnor` and `dihedralZetaCoeff_Theta`:
     `(η ∘ h_m ∘ ∫^◇)([𝒳]) = [𝒳_m] [𝔸]^{-md}` in `K^{δ̂} Var_ℝ[[𝔸]⁻¹]`.

3. **Proposition 3.16**:
   - `proposition_3_16_coeff`: the `m`-th coefficient of `Z^1(T)` (`positiveZetaTheta C hC`) in
     `K RVar[[𝔸]⁻¹]` equals `[𝒳_m^1] [𝔸]^{-md}`, where `[𝒳_m^1] = Ξ_ℝ([positiveJetVarietyReal C m])`;
   - `proposition_3_16`: `Z^1(T)` is obtained from the dihedral truncated-arc zeta series
     `∑_{m ≥ 1} [𝒳_m] [𝔸]^{-md} T^m` (`dihedralJetZeta C`) by applying the localized map `Ξ`
     termwise, and equals `∑_{m ≥ 1} [𝒳_m^1] [𝔸]^{-md} T^m` (`realJetZeta C`);
   - `PresentsGerm.proposition_3_16_coeff` and `PresentsGerm.proposition_3_16`: the same statements
     for a smooth real germ `g : SmoothGerm` presented by a certified chart `hP : PresentsGerm g C`,
     normalized by `[𝔸]^{-m · g.dim}`.

4. **The negative motivic zeta function `Z^{-1}(T)`**:
   - `negativeZetaTheta`: `Z^{-1}(T)` built with the canonical realization `Θ` by applying the
     Remark 3.5 involution before `Ξ`;
   - `negativeZetaTheta_coeff_eq_jet`, `negativeZetaTheta_eq_negativeRealJetZeta`, and
     `PresentsGerm.negativeZetaTheta_coeff_eq_jet`: for every `m : ℕ+`, the `m`-th coefficient of
     `Z^{-1}(T)` in `K RVar[[𝔸]⁻¹]` equals `[𝒳_m^{-1}] [𝔸]^{-md}`, where
     `[𝒳_m^{-1}] = Ξ_ℝ([negativeJetVarietyReal C m])`.

## Conventions and encodings

* **Multiplicative value group**: the paper writes `Γ` additively (`v(t) = 1`, cutoff `β = 1`);
  the libraries write `Γ` multiplicatively, so cutoff `1` is represented by `uniformizerValue C₀`
  and integral numerators `b_i = m` at level `m`.
* **Working category and `K RVar`**: `K^{δ̂} Var_ℝ` is built on the affine-orbit category and
  `K RVar` is presented as the quotient `K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩`.
* **Auxiliary namespace**: helper lemmas live in `MotivicMilnor.Section3.Proposition316`; paper-level
  definitions and theorems live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

open Classical FirstOrder FirstOrder.Language HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section8
open DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8.Truncation DiamondIntegral.Section8.Milnor
open MotivicMilnor.Section2
open MotivicMilnor.Section3.EtaleChart

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace MotivicMilnor.Section3

private abbrev C₀ := DiamondIntegral.Section8.Closed.ambient
private abbrev K₀ := closedRealLaurentKummerGround
private abbrev P₀ := closedRealLaurentKummerGround.toPaperGround
private abbrev π₀ := uniformizerValue C₀

/-! ### Auxiliary constructions and lemmas (`MotivicMilnor.Section3.Proposition316`) -/

namespace Proposition316

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-! #### 1. Truncation hypotheses and cutoff `β = (1, …, 1)` for `milnorDefSetReal C₀ C` -/

/-- The signed cutoff numerators `b_i = m` representing `β_i = 1` at level `m`. -/
abbrev bInt (C : GermChart) (m : ℕ+) : Fin C.dim → ℤ :=
  fun _ => (m : ℤ)

/-- The nonnegative cutoff numerators `b_i = m` representing `β_i = 1` at level `m`. -/
abbrev bNat (C : GermChart) (m : ℕ+) : Fin C.dim → ℕ :=
  fun _ => (m : ℕ)

theorem signedRadius_bInt (C : GermChart) (m : ℕ+) :
    RealTruncBounds.signedRadius C₀ m (bInt C m) = fun _ => π₀ := by
  funext i
  simp only [RealTruncBounds.signedRadius, bInt]
  have hm : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have h1 : (((m : ℤ) : ℚ) / ((m : ℕ) : ℚ)) = 1 := by
    rw [Int.cast_natCast, div_self hm]
  rw [h1]
  have hq := qpow_intCast π₀ 1
  simpa using hq

theorem milnor_integral (C : GermChart) :
    RealTruncBounds.Integral C₀ (milnorDefSetReal C₀ C).carrier := by
  intro a ha i
  have ha1 : a.1 ∈ milnorVFSet C₀ C := by
    have h2 : a.2 = Fin.elim0 := Subsingleton.elim _ _
    change (a.1, Fin.elim0) ∈ milnorSetReal C₀ C
    rwa [← h2]
  exact (milnorVFSet_subset_maxBall C₀ C ha1 i).le

theorem milnor_ambInvariant (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    AmbInvariant C₀ (RealTruncBounds.signedRadius C₀ m (bInt C m))
      (milnorDefSetReal C₀ C).carrier := by
  rw [signedRadius_bInt, RealTruncBounds.ambInvariant_iff_alphaInvariant]
  intro u
  have hu : u = Fin.elim0 := Subsingleton.elim _ _
  subst hu
  have hfib : vfFibre (milnorDefSetReal C₀ C).carrier Fin.elim0 = milnorVFSet C₀ C := rfl
  rw [hfib]
  exact (isGammaInvariant_iff_alphaInvariant P₀ (fun _ => π₀) (milnorVFSet C₀ C)).mp
    (milnorVFSet_isGammaInvariant_const C₀ C hC π₀ le_rfl)

theorem milnor_rvBounded (C : GermChart) :
    RVSupportDoublyBounded (milnorDefSetReal C₀ C).carrier :=
  ⟨1, fun _ _ i => i.elim0⟩

theorem milnor_finiteRV (C : GermChart) :
    ∀ x : Fin C.dim → VF C₀.N,
      {u : Fin 0 → RVInfinity C₀.N | (x, u) ∈ (milnorDefSetReal C₀ C).carrier}.Finite :=
  fun _ => Set.toFinite _

/-- The zero-form `DiamondVFObject` used by `lemma_3_15_Theta` coincides definitionally with
`milnorVFObject C₀ C hC`. -/
theorem milnor_zeroFormAtCutoff_eq (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    RealLemma315.zeroFormAtCutoff m (bInt C m) (milnorDefSetReal C₀ C)
        (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)
        (milnor_finiteRV C) =
      milnorVFObject C₀ C hC :=
  rfl

/-! #### 2. Coordinate indexing and weights for `𝒳[m; 1]` -/

/-- Canonical equivalence between chart jet pairs `(i, k) ∈ Fin C.dim × Fin (m + 1)` and the
flattened truncation index set `Fin (Kt (bNat C m) 0)`. -/
def truncIndexEquiv (C : GermChart) (m : ℕ+) :
    Fin C.dim × Fin ((m : ℕ) + 1) ≃ Fin (Kt (bNat C m) 0) :=
  let e1 : Fin C.dim × Fin ((m : ℕ) + 1) ≃ Idx (bNat C m) :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun k => (k.1, k.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : Idx (bNat C m) ≃ Idx (bNat C m) ⊕ Fin 0 :=
    { toFun := Sum.inl
      invFun := Sum.elim id Fin.elim0
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x with | inl _ => rfl | inr j => exact j.elim0 }
  (e1.trans e2).trans (εt (bNat C m) 0)

theorem truncIndexEquiv_apply (C : GermChart) (m : ℕ+)
    (i : Fin C.dim) (k : Fin ((m : ℕ) + 1)) :
    truncIndexEquiv C m (i, k) = εt (bNat C m) 0 (.inl ⟨i, k⟩) :=
  rfl

/-- Integer weights `a_j = k` for the truncation `𝒳[m; 1]`, giving rational weights `k / m`. -/
def milnorTruncWeights (C : GermChart) (m : ℕ+) : Fin (Kt (bNat C m) 0) → ℤ :=
  fun j => (((truncIndexEquiv C m).symm j).2 : ℤ)

@[simp]
theorem milnorTruncWeights_apply (C : GermChart) (m : ℕ+)
    (i : Fin C.dim) (k : Fin ((m : ℕ) + 1)) :
    milnorTruncWeights C m (truncIndexEquiv C m (i, k)) = (k : ℤ) := by
  simp [milnorTruncWeights]

theorem milnorTruncWeights_rat (C : GermChart) (m : ℕ+)
    (i : Fin C.dim) (k : Fin ((m : ℕ) + 1)) :
    ((milnorTruncWeights C m (truncIndexEquiv C m (i, k)) : ℚ) / (m : ℕ)) = lev m k := by
  simp [milnorTruncWeights, lev]

/-! #### 3. Residue-line product inclusion and reduced-class comparison -/

theorem linePoint_injective (γ : ℚ) : Function.Injective (linePoint γ) := by
  intro a b h
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · exact hb.symm
    · simp only [linePoint, dite_eq_right hb] at h
      exact absurd h (by simp)
  · by_cases hb : b = 0
    · subst hb
      simp only [linePoint, dite_eq_right ha] at h
      exact absurd h (by simp)
    · simp only [linePoint, dite_eq_right ha, dite_eq_right hb] at h
      have hpair := Option.some.inj h
      have hunit := congrArg Prod.snd hpair
      exact congrArg Units.val hunit

/-- `elementaryRVMap C₀.e` sends `rvTag (linePoint (k / m) c)` into `valueLineSet K₀ (k / m)`. -/
theorem elementaryRVMap_linePoint_mem_valueLine (m : ℕ+) (k : ℤ) (c : ℂ) :
    elementaryRVMap C₀.e (rvTag (linePoint ((k : ℚ) / (m : ℕ)) c)) ∈
      valueLineSet K₀ ((k : ℚ) / (m : ℕ)) := by
  by_cases hc : c = 0
  · left
    have h0 : rvTag (linePoint ((k : ℚ) / (m : ℕ)) c) = 0 := by
      apply Subtype.ext
      rw [RVOperations.zero_val, hc, linePoint, dite_eq_left rfl]
      rfl
    rw [h0]
    exact Theta.Realization.elementaryRVMap_zero C₀.e
  · right
    have hv1 := Theta.Realization.elementaryRVMap_linePoint_one_vrv C₀ m k
    have hveq : Values.vrv (rvTag (linePoint ((k : ℚ) / (m : ℕ)) c)) =
        Values.vrv (rvTag (linePoint ((k : ℚ) / (m : ℕ)) 1)) := by
      rw [vrv_eq_iff_value_eq]
      change PuiseuxOriginal.value (linePoint ((k : ℚ) / (m : ℕ)) c) =
        PuiseuxOriginal.value (linePoint ((k : ℚ) / (m : ℕ)) 1)
      rw [linePoint, dite_eq_right hc, linePoint, dite_eq_right one_ne_zero]
      rfl
    have hveq' : Values.vrv (elementaryRVMap C₀.e (rvTag (linePoint ((k : ℚ) / (m : ℕ)) c))) =
        Values.vrv (elementaryRVMap C₀.e (rvTag (linePoint ((k : ℚ) / (m : ℕ)) 1))) := by
      rw [← elementaryGammaTopMap_vrv C₀.e, ← elementaryGammaTopMap_vrv C₀.e, hveq]
    exact hveq'.trans hv1

/-- Any `S`-definable subset `U ⊆ RV^n` whose `puC`-points lie in `valueLineProductSet K₀ N a`
is contained in `valueLineProductSet K₀ N a` globally. -/
theorem subset_valueLineProduct_of_puCPoints {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : DefSet (rawRVSpace (M := C₀.N) n) (K₀.S : Set C₀.N))
    (hpuC : ∀ w : Fin n → CanonicalRV.RVSort Carrier,
      (elementaryRVMap C₀.e ∘ w) ∈ U.carrier →
      (elementaryRVMap C₀.e ∘ w) ∈ valueLineProductSet K₀ N a) :
    U.carrier ⊆ valueLineProductSet K₀ N a := by
  intro u hu
  by_contra hnot
  have hdef : (rawRVSpace (M := C₀.N) n).Definable (K₀.S : Set C₀.N)
      (U.carrier \ valueLineProductSet K₀ N a) :=
    Space.Definable.sdiff _ U.definable (valueLineProductSet_definable K₀ N a)
  obtain ⟨v, ⟨hvU, hvNot⟩, hvC⟩ := RealRESm.exists_puCPoint hdef ⟨u, hu, hnot⟩
  have hrange : ∀ j, (v j).val ∈ Set.range C₀.e := fun j => by
    rw [← KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range C₀]
    exact hvC j
  choose z hz using hrange
  have hsort : ∀ j, iRV (z j) := fun j =>
    (e_sort C₀ .rv (z j)).mp (by change iRV (C₀.e (z j)); rw [hz j]; exact (v j).property)
  let w : Fin n → CanonicalRV.RVSort Carrier := fun j => ⟨z j, hsort j⟩
  have hw : elementaryRVMap C₀.e ∘ w = v := funext fun j => Subtype.ext (hz j)
  exact hvNot (hw ▸ hpuC w (hw.symm ▸ hvU))

/-- `reducedClass` of a literal real-definable RV set coincides with `reducedRESClass` of its
`nativeRESObjectOfGammaSet`. -/
theorem reducedClass_eq_reducedRESClass {n : ℕ}
    (A : DefSet (rawRVSpace (M := C₀.N) n) (K₀.S : Set C₀.N))
    (hA : RealRESClasses.FiniteValues P₀ A)
    (hA' : ((fun t : Fin n → CanonicalRV.RVSort C₀.N => fun i => Values.vrv (t i)) ''
      A.carrier).Finite) :
    RealRESClasses.reducedClass P₀ A hA =
      reducedRESClass P₀
        (nativeRESObjectOfGammaSet K₀.hc K₀.B_Γ (GammaGroundDefSet.ofReal A) hA') := by
  rw [RealRESClasses.reducedClass_chart, reducedRESClass_eq_chart]
  let X := DiamondEuler.resChartExt (DiamondEuler.transferBTToBGamma P₀)
    (Section3RVChartBridge.chartRES (nativeRESObjectOfSet P₀.hc A hA))
  let Y := Section3RVChartBridge.chartRES
    (nativeRESObjectOfGammaSet K₀.hc K₀.B_Γ (GammaGroundDefSet.ofReal A) hA')
  apply nativeRESChartClass_iso X Y
  have hdom : X.domain = Y.domain := rfl
  refine RVUnderlyingIsomorphisms.ofMap _ _ (fun u => u ∘ id)
    (RVCoordinateMaps.coordinate_graph_definable _ _ X.domain_definable id) ?_
  rw [← hdom]
  exact Set.bijOn_id X.domain

/-! #### 4. Power-series and Puiseux-series coefficient helpers -/

theorem powerSeriesToPuiseux_coeff_lev (m : ℕ+) (F : PowerSeries ℂ) (k : ℕ) :
    cf (PowerSeriesHensel.powerSeriesToPuiseux m.pos F) (lev m k) = PowerSeries.coeff k F := by
  have hq : lev m k = rationalExponentMap (m : ℕ) (k : ℤ) := by
    simp [lev, rationalExponentMap]
  change (laurentToRational m.pos (HahnSeries.ofPowerSeries ℤ ℂ F)).coeff (lev m k) = _
  rw [hq, PowerSeriesHensel.laurentToRational_coeff_map]
  exact HahnSeries.ofPowerSeries_apply_coeff F k

theorem powerSeriesToPuiseux_coeff_of_not_lev (m : ℕ+) (F : PowerSeries ℂ) (γ : ℚ)
    (hγ : ∀ k : ℕ, γ ≠ lev m k) :
    cf (PowerSeriesHensel.powerSeriesToPuiseux m.pos F) γ = 0 := by
  change (laurentToRational m.pos (HahnSeries.ofPowerSeries ℤ ℂ F)).coeff γ = 0
  by_cases hmem : γ ∈ Set.range (rationalExponentMap (m : ℕ))
  · obtain ⟨z, rfl⟩ := hmem
    rw [PowerSeriesHensel.laurentToRational_coeff_map]
    cases z with
    | ofNat k =>
      exfalso
      apply hγ k
      simp [lev, rationalExponentMap]
    | negSucc k =>
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨r, hr⟩
      exact (Int.negSucc_lt_zero k).not_ge (hr ▸ Int.natCast_nonneg r)
  · exact HahnSeries.embDomain_of_notMem_range (by simpa using hmem)

theorem powerSeriesToPuiseux_poly_eq_sub (m : ℕ+) (g : Polynomial ℂ) :
    PowerSeriesHensel.powerSeriesToPuiseux m.pos (g : PowerSeries ℂ) = sub m g := by
  apply Subtype.ext
  ext γ
  change cf (PowerSeriesHensel.powerSeriesToPuiseux m.pos (g : PowerSeries ℂ)) γ = cf (sub m g) γ
  by_cases h : ∃ k : ℕ, γ = lev m k
  · obtain ⟨k, rfl⟩ := h
    rw [powerSeriesToPuiseux_coeff_lev, Polynomial.coeff_coe, cf_sub_lev]
  · push Not at h
    rw [powerSeriesToPuiseux_coeff_of_not_lev m _ γ h, cf_sub_of_not_lev m g γ h]

theorem polyRep_eq_sub_jetArcPoly {d : ℕ} (m : ℕ+) (x : JetTuple ℂ d m) (i : Fin d) :
    polyRep m (fun _ => (m : ℕ)) (fun idx : Idx (fun _ : Fin d => (m : ℕ)) => x idx.1 idx.2) i =
      sub m (jetArcPoly x i) := by
  apply Subtype.ext
  ext γ
  change cf (polyRep m (fun _ => (m : ℕ)) _ i) γ = cf (sub m (jetArcPoly x i)) γ
  by_cases h : ∃ k : Fin ((m : ℕ) + 1), γ = lev m k
  · obtain ⟨k, rfl⟩ := h
    rw [cf_polyRep_level, cf_sub_lev, Jets.jetArcPoly_coeff_fin]
  · push Not at h
    rw [cf_polyRep_of_not_level m _ _ i γ h]
    by_cases h2 : ∃ l : ℕ, γ = lev m l
    · obtain ⟨l, rfl⟩ := h2
      rw [cf_sub_lev, Jets.jetArcPoly_coeff]
      have hgt : ¬ l < (m : ℕ) + 1 := fun hlt => h ⟨l, hlt⟩ rfl
      simp [hgt]
    · push Not at h2
      rw [cf_sub_of_not_lev m _ γ h2]

theorem sub_evalJetPoly_eq_cev {n : ℕ} (m : ℕ+) (p : MvPolynomial (Fin n) ℝ)
    (a : JetTuple ℂ n m) :
    sub m (evalJetPoly p a) =
      cev (complexifyPoly p) (fun l => sub m (jetArcPoly a l)) := by
  rw [cev, complexifyPoly, MvPolynomial.map_map, evalJetPoly, MvPolynomial.eval_map]
  change sub m (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ)) (jetArcPoly a) p) = _
  rw [MvPolynomial.eval₂_comp_left (sub m) (Polynomial.C.comp (algebraMap ℝ ℂ)) (jetArcPoly a) p]
  congr 1
  apply RingHom.ext
  intro r
  simp only [RingHom.comp_apply]
  rw [← powerSeriesToPuiseux_poly_eq_sub, Polynomial.coe_C]
  exact PowerSeriesHensel.powerSeriesToPuiseux_C m.pos (algebraMap ℝ ℂ r)

theorem rvOfField_powerSeriesToPuiseux_iff (m : ℕ+) (F : PowerSeries ℂ) :
    rvOfField (PowerSeriesHensel.powerSeriesToPuiseux m.pos F) = rvOfField tS ↔
      (∀ k : Fin (m : ℕ), PowerSeries.coeff (k : ℕ) F = 0) ∧
        PowerSeries.coeff (m : ℕ) F = 1 := by
  set s := PowerSeriesHensel.powerSeriesToPuiseux m.pos F
  have h1 : rvOfField s = rvOfField tS ↔
      ((1 : ℚ) : WithTop ℚ) < ordS (s - tS) := by
    have h := rv_add_tS_iff (s - tS)
    rwa [add_sub_cancel] at h
  rw [h1, lt_ordS_iff]
  have hm : (0 : ℚ) < ((m : ℕ) : ℚ) := by exact_mod_cast m.pos
  have ht_cf : ∀ γ : ℚ, cf tS γ = if γ = 1 then 1 else 0 := fun γ => by
    change ((puiseuxRoot 1 : Ser) : HahnSeries ℚ ℂ).coeff γ = _
    rw [puiseuxRoot_coe, HahnSeries.coeff_single]
    simp [eq_comm]
  have hcf_sub : ∀ γ : ℚ, cf (s - tS) γ = cf s γ - cf tS γ := fun γ => rfl
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have hk_lt : lev m k < 1 := by
        rw [lev, div_lt_one hm]
        exact_mod_cast k.isLt
      have hk_ne : lev m k ≠ 1 := ne_of_lt hk_lt
      have h0 := h (lev m k) hk_lt.le
      rw [hcf_sub, powerSeriesToPuiseux_coeff_lev, ht_cf] at h0
      simp only [hk_ne, ↓reduceIte, sub_zero] at h0
      exact h0
    · have h0 := h 1 le_rfl
      have hlm : (1 : ℚ) = lev m (m : ℕ) := (lev_self m).symm
      rw [hcf_sub, ht_cf] at h0
      simp only [↓reduceIte] at h0
      rw [hlm, powerSeriesToPuiseux_coeff_lev, sub_eq_zero] at h0
      exact h0
  · rintro ⟨hlt, heq⟩ γ hγ
    rw [hcf_sub, ht_cf]
    by_cases hlev : ∃ k : ℕ, γ = lev m k
    · obtain ⟨k, rfl⟩ := hlev
      rw [powerSeriesToPuiseux_coeff_lev]
      have hk_le : k ≤ (m : ℕ) := by
        rw [lev, div_le_one hm] at hγ
        exact_mod_cast hγ
      rcases lt_or_eq_of_le hk_le with hk_lt | rfl
      · have hk_ne : lev m k ≠ 1 := by
          rw [lev, ne_eq, div_eq_one_iff_eq hm.ne']
          exact_mod_cast hk_lt.ne
        simp only [hk_ne, ↓reduceIte, sub_zero]
        exact hlt ⟨k, hk_lt⟩
      · rw [lev_self]
        simp only [↓reduceIte, heq, sub_self]
    · push Not at hlev
      rw [powerSeriesToPuiseux_coeff_of_not_lev m F γ hlev]
      have hne1 : γ ≠ 1 := fun h1 => hlev (m : ℕ) (h1.trans (lev_self m).symm)
      simp only [hne1, ↓reduceIte, sub_self]

/-- Agreement of power series up to degree `m` is preserved by multiplication. -/
theorem coeff_mul_eq_of_agree_le {K : Type*} [CommRing K] (m : ℕ)
    {f₁ f₂ g₁ g₂ : PowerSeries K}
    (hf : ∀ k ≤ m, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k ≤ m, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    ∀ k ≤ m, PowerSeries.coeff k (f₁ * g₁) = PowerSeries.coeff k (f₂ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 : p.1 ≤ m := le_trans (by omega) hk
  have h2 : p.2 ≤ m := le_trans (by omega) hk
  rw [hf p.1 h1, hg p.2 h2]

/-- Evaluating a real polynomial `p` at two tuples of power series agreeing up to degree `m` yields
power series agreeing up to degree `m`. -/
theorem coeff_aeval_eq_of_agree_le {n : ℕ} (m : ℕ)
    {v w : Fin n → PowerSeries ℂ}
    (hvw : ∀ l, ∀ k ≤ m, PowerSeries.coeff k (v l) = PowerSeries.coeff k (w l))
    (p : MvPolynomial (Fin n) ℝ) :
    ∀ k ≤ m, PowerSeries.coeff k (MvPolynomial.aeval v p) =
      PowerSeries.coeff k (MvPolynomial.aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    intro k _
    simp
  | add p q hp hq =>
    intro k hk
    simp only [map_add]
    rw [hp k hk, hq k hk]
  | mul_X p l hp =>
    intro k hk
    simp only [map_mul, MvPolynomial.aeval_X]
    exact coeff_mul_eq_of_agree_le m hp (hvw l) k hk

/-- Relating `MvPolynomial.aeval` on polynomial arcs (coerced to `PowerSeries ℂ`) to
`evalJetPoly`. -/
theorem aeval_jetArcPoly_coe {n : ℕ} {m : ℕ+} (a : JetTuple ℂ n m)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (fun l => (jetArcPoly a l : PowerSeries ℂ)) p =
      (evalJetPoly p a : PowerSeries ℂ) := by
  rw [evalJetPoly, MvPolynomial.aeval_def]
  change MvPolynomial.eval₂ (algebraMap ℝ (PowerSeries ℂ))
      (fun l => Polynomial.coeToPowerSeries.ringHom (jetArcPoly a l)) p =
    Polynomial.coeToPowerSeries.ringHom
      (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ)) (jetArcPoly a) p)
  rw [MvPolynomial.eval₂_comp_left (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
    (Polynomial.C.comp (algebraMap ℝ ℂ)) (jetArcPoly a) p]
  congr 1
  apply RingHom.ext
  intro r
  simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
  exact IsScalarTower.algebraMap_apply ℝ ℂ (PowerSeries ℂ) r

/-- Given `v : Fin n → PowerSeries ℂ`, truncating `v` to `a l k = coeff k (v l)` gives the
same coefficients up to degree `m` under any real polynomial `p`. -/
theorem evalJetPoly_coeff_eq_powerSeries_aeval {n : ℕ} (m : ℕ+)
    (v : Fin n → PowerSeries ℂ) (p : MvPolynomial (Fin n) ℝ) (k : ℕ) (hk : k ≤ (m : ℕ)) :
    (evalJetPoly (m := m) p (fun l r => PowerSeries.coeff (r : ℕ) (v l))).coeff k =
      PowerSeries.coeff k (MvPolynomial.aeval v p) := by
  rw [← Polynomial.coeff_coe, ← aeval_jetArcPoly_coe]
  apply coeff_aeval_eq_of_agree_le (m : ℕ)
  · intro l r hr
    rw [Polynomial.coeff_coe, Jets.jetArcPoly_coeff]
    have hlt : r < (m : ℕ) + 1 := Nat.lt_succ_of_le hr
    simp [hlt]
  · exact hk

/-! #### 5. Exact description of the Kummer image of `𝒳[m; 1]` -/

/-- Membership in `kummerCoordComplexImage` of `realTruncObjectSigned` at cutoff `bInt C m`
reduces directly to membership of the polynomial arc `sub m (jetArcPoly xTup)` in the concrete
trace of `milnorDefSetReal C₀ C`. -/
theorem mem_kummerCoordComplexImage_milnorTrunc_iff_trace (C : GermChart) (hC : C.EtaleAtOrigin)
    (m : ℕ+) (x : Fin (Kt (bNat C m) 0) → ℂ) :
    x ∈ kummerCoordComplexImage m (milnorTruncWeights C m)
        (realTruncObjectSigned m (bInt C m) (milnorDefSetReal C₀ C)
          (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)).carrier ↔
      (fun i => sub m (jetArcPoly (fun i' k => x (truncIndexEquiv C m (i', k))) i),
        (Fin.elim0 : Fin 0 → RV)) ∈
        mixedSet (RealTruncation.trace (milnorDefSetReal C₀ C)) := by
  let D := realTruncObjectSigned m (bInt C m) (milnorDefSetReal C₀ C)
    (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)
  let Dγ : GammaGroundDefSet K₀.hc K₀.B_Γ (rawRVSpace (M := C₀.N) (Kt (bNat C m) 0)) :=
    GammaGroundDefSet.ofReal D
  let q : Fin (Kt (bNat C m) 0) → ℚ := fun j => (milnorTruncWeights C m j : ℚ) / (m : ℕ)
  have hstep1 : x ∈ kummerCoordComplexImage m (milnorTruncWeights C m) D.carrier ↔
      rationalFrame q x ∈ fullTruncSet m (bNat C m)
        (mixedSet (RealTruncation.trace (milnorDefSetReal C₀ C))) := by
    change x ∈ kummerCoordComplexImage m (milnorTruncWeights C m) Dγ.carrier ↔ _
    rw [← Theta.Realization.framedRealObject_realConcreteTrace_domain m (milnorTruncWeights C m) Dγ]
    change rationalFrame q x ∈ (Theta.Realization.realConcreteTrace C₀ Dγ).carrier ↔ _
    rw [Theta.Realization.realConcreteTrace_mem C₀ Dγ (rationalFrame q x)]
    change elementaryRVMap C₀.e ∘ rationalFrame q x ∈
        (realTruncObject m (bNat C m) (milnorDefSetReal C₀ C)
          (RealSignedTruncation.invariant m (bInt C m) (milnorDefSetReal C₀ C)
            (milnor_integral C) (milnor_ambInvariant C hC m))
          (milnor_rvBounded C)).carrier ↔ _
    exact realTruncObject_mem_trace m (bNat C m) (milnorDefSetReal C₀ C) _ (milnor_rvBounded C) _
  rw [hstep1]
  let xTup : JetTuple ℂ C.dim m := fun i k => x (truncIndexEquiv C m (i, k))
  let cIdx : Idx (bNat C m) → ℂ := fun idx => xTup idx.1 idx.2
  have hpoly : polyRep m (bNat C m) cIdx = fun i => sub m (jetArcPoly xTup i) :=
    funext fun i => polyRep_eq_sub_jetArcPoly m xTup i
  have hframe_eq : rationalFrame q x = truncOf m (bNat C m) (polyRep m (bNat C m) cIdx, Fin.elim0) := by
    funext j
    obtain ⟨⟨i, k⟩, rfl⟩ := (truncIndexEquiv C m).surjective j
    change rvTag (linePoint (q (truncIndexEquiv C m (i, k))) (x (truncIndexEquiv C m (i, k)))) =
      truncOf m (bNat C m) (polyRep m (bNat C m) cIdx, Fin.elim0) (εt (bNat C m) 0 (.inl ⟨i, k⟩))
    simp only [truncOf, Equiv.symm_apply_apply, Sum.elim_inl]
    congr 1
    rw [truncPoint_polyRep]
    change linePoint (q (truncIndexEquiv C m (i, k))) (xTup i k) = linePoint (lev m k) (xTup i k)
    rw [show q (truncIndexEquiv C m (i, k)) = lev m k from milnorTruncWeights_rat C m i k]
  constructor
  · intro hx
    obtain ⟨p, hp, hRI, htr⟩ := (mem_fullTruncSet_iff m (bNat C m) _ _).mp hx
    have hcoeff : ∀ (i : Fin C.dim) (k : Fin ((m : ℕ) + 1)), cf (p.1 i) (lev m k) = xTup i k := by
      intro i k
      have hj := congrFun htr (truncIndexEquiv C m (i, k))
      have hL : taggedRVEquiv (truncOf m (bNat C m) p (truncIndexEquiv C m (i, k))) =
          linePoint (lev m k) (cf (p.1 i) (lev m k)) := by
        simp only [truncOf, truncIndexEquiv_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        exact taggedRVEquiv.apply_symm_apply _
      have hR : taggedRVEquiv (rationalFrame q x (truncIndexEquiv C m (i, k))) =
          linePoint (lev m k) (xTup i k) := by
        change taggedRVEquiv (taggedRVEquiv.symm (linePoint (q (truncIndexEquiv C m (i, k))) (xTup i k))) = _
        rw [taggedRVEquiv.apply_symm_apply, show q (truncIndexEquiv C m (i, k)) = lev m k from
          milnorTruncWeights_rat C m i k]
      have hline : linePoint (lev m k) (cf (p.1 i) (lev m k)) = linePoint (lev m k) (xTup i k) := by
        rw [← hL, ← hR, hj]
      exact linePoint_injective (lev m k) hline
    have hcongr : Congr m (bNat C m) p.1 (polyRep m (bNat C m) cIdx) := by
      have hc := congr_polyRep m (bNat C m) hRI.1
      have hce : (fun idx : Idx (bNat C m) => cf (p.1 idx.1) (lev m idx.2)) = cIdx := by
        funext idx
        exact hcoeff idx.1 idx.2
      rwa [hce] at hc
    have hinv : Truncation.Invariant m (bNat C m)
        (mixedSet (RealTruncation.trace (milnorDefSetReal C₀ C))) :=
      RealSignedTruncation.invariant m (bInt C m) (milnorDefSetReal C₀ C)
        (milnor_integral C) (milnor_ambInvariant C hC m)
    have hmem := hinv p.1 (polyRep m (bNat C m) cIdx) p.2 hp hcongr
    have hp2 : p.2 = Fin.elim0 := Subsingleton.elim _ _
    rw [hp2, hpoly] at hmem
    exact hmem
  · intro hx
    rw [← hpoly] at hx
    refine (mem_fullTruncSet_iff m (bNat C m) _ _).mpr ?_
    refine ⟨(polyRep m (bNat C m) cIdx, Fin.elim0), hx, ?_, hframe_eq⟩
    exact ⟨fun i => ⟨polyRep_rational m (bNat C m) cIdx i, polyRep_integral m (bNat C m) cIdx i⟩,
      fun j => j.elim0⟩

/-- `sub m (jetArcPoly x i)` has strictly positive order iff `x i 0 = 0`. -/
theorem ordS_pos_sub_jetArcPoly_iff {d : ℕ} (m : ℕ+) (x : JetTuple ℂ d m) (i : Fin d) :
    (0 : WithTop ℚ) < ordS (sub m (jetArcPoly x i)) ↔ x i 0 = 0 := by
  change ((0 : ℚ) : WithTop ℚ) < ordS (sub m (jetArcPoly x i)) ↔ x i 0 = 0
  rw [lt_ordS_iff]
  have hcoeff0 : (jetArcPoly x i).coeff 0 = x i 0 := by
    rw [Jets.jetArcPoly_coeff]
    simp
  constructor
  · intro h
    have h0 := h 0 le_rfl
    have hl0 : (0 : ℚ) = lev m 0 := by simp [lev]
    rw [hl0, cf_sub_lev, hcoeff0] at h0
    exact h0
  · intro hx0 γ hγ
    by_cases hlev : ∃ k : ℕ, γ = lev m k
    · obtain ⟨k, rfl⟩ := hlev
      have hk0 : k = 0 := by
        have hm : (0 : ℚ) < ((m : ℕ) : ℚ) := by exact_mod_cast m.pos
        have hq : ((k : ℚ) / (m : ℕ)) ≤ 0 := hγ
        have hk' : (k : ℚ) ≤ 0 := by simpa using (div_le_iff₀ hm).mp hq
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast hk')
      subst hk0
      rw [cf_sub_lev, hcoeff0]
      exact hx0
    · push Not at hlev
      exact cf_sub_of_not_lev m _ γ hlev

/-- Explicit power-series characterization of membership in the concrete trace of `𝒳` for a
truncated polynomial arc `sub m (jetArcPoly xTup)`: it holds iff `xTup i 0 = 0` for all `i` and
substituting `jetArcPoly xTup` into `C.chartFunctionSeries hC` equals `s^m mod s^{m+1}`. -/
theorem mem_trace_milnor_sub_jetArcPoly_iff (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+)
    (xTup : JetTuple ℂ C.dim m) :
    (fun i => sub m (jetArcPoly xTup i), (Fin.elim0 : Fin 0 → RV)) ∈
        mixedSet (RealTruncation.trace (milnorDefSetReal C₀ C)) ↔
      (∀ i : Fin C.dim, xTup i 0 = 0) ∧
      (∀ k : Fin (m : ℕ), PowerSeries.coeff (k : ℕ)
        (MvPowerSeries.subst (fun i => (jetArcPoly xTup i : PowerSeries ℂ))
          (C.chartFunctionSeries hC)) = 0) ∧
      PowerSeries.coeff (m : ℕ)
        (MvPowerSeries.subst (fun i => (jetArcPoly xTup i : PowerSeries ℂ))
          (C.chartFunctionSeries hC)) = 1 := by
  rw [RealTruncation.mem_trace]
  have hePoint :
      ePoint C₀ (fun i => sub m (jetArcPoly xTup i), (Fin.elim0 : Fin 0 → RV)) =
        (fun i => eVF C₀ (sub m (jetArcPoly xTup i)), Fin.elim0) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  rw [hePoint]
  change (fun i => eVF C₀ (sub m (jetArcPoly xTup i))) ∈ milnorVFSet C₀ C ↔ _
  rw [mem_milnorVFSet_iff_chartFunction C₀ C hC]
  let u : Fin C.dim → PowerSeries ℂ := fun i => (jetArcPoly xTup i : PowerSeries ℂ)
  have hu_eq : ∀ i, PowerSeriesHensel.powerSeriesToPuiseux m.pos (u i) =
      sub m (jetArcPoly xTup i) := fun i => powerSeriesToPuiseux_poly_eq_sub m (jetArcPoly xTup i)
  have hmax_iff : (fun i => eVF C₀ (sub m (jetArcPoly xTup i))) ∈ realMaxBall C₀ C.dim ↔
      ∀ i, xTup i 0 = 0 := by
    refine forall_congr' fun i => ?_
    rw [one_lt_value_eVF_iff, ordS_pos_sub_jetArcPoly_iff]
  have hchart_eval : ∀ (hball : (fun i => eVF C₀ (sub m (jetArcPoly xTup i))) ∈ realMaxBall C₀ C.dim),
      chartFunction C₀ C hC ⟨fun i => eVF C₀ (sub m (jetArcPoly xTup i)), hball⟩ =
        eVF C₀ (PowerSeriesHensel.powerSeriesToPuiseux m.pos
          (MvPowerSeries.subst u (C.chartFunctionSeries hC))) := by
    intro hball
    have hx0 : ∀ i, xTup i 0 = 0 := hmax_iff.mp hball
    have hu0 : ∀ i, PowerSeries.constantCoeff (u i) = 0 := fun i => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      change PowerSeries.coeff 0 (jetArcPoly xTup i : PowerSeries ℂ) = 0
      rw [Polynomial.coeff_coe, Jets.jetArcPoly_coeff]
      simp [hx0 i]
    have hu_subst : MvPowerSeries.HasSubst u := MvPowerSeries.hasSubst_of_constantCoeff_zero hu0
    let yPS : Fin C.ambient → PowerSeries ℂ :=
      fun l => MvPowerSeries.subst u (C.chartInverseSeries hC l)
    have hyPS0 : ∀ l, PowerSeries.constantCoeff (yPS l) = 0 := fun l =>
      MvPowerSeries.constantCoeff_subst_eq_zero hu_subst hu0 (C.chartInverseSeries_constantCoeff hC l)
    let y₀ : Fin C.ambient → Ser := fun l => PowerSeriesHensel.powerSeriesToPuiseux m.pos (yPS l)
    let y : Fin C.ambient → VFType (M := C₀.N) := fun l => eVF C₀ (y₀ l)
    have hcomp_eval : ∀ p : MvPolynomial (Fin C.ambient) ℝ,
        MvPolynomial.eval y (realPolyN C₀ p) =
          eVF C₀ (PowerSeriesHensel.powerSeriesToPuiseux m.pos
            (MvPowerSeries.subst u (MvPolynomial.aeval (C.chartInverseSeries hC) p))) := by
      intro p
      have hps_subst :
          MvPowerSeries.subst u (MvPolynomial.aeval (C.chartInverseSeries hC) p) =
            MvPolynomial.aeval yPS p := by
        rw [← MvPowerSeries.substAlgHom_apply hu_subst,
          ← MvPowerSeries.substAlgHom_coe (C.chartInverseSeries_hasSubst hC),
          MvPowerSeries.substAlgHom_comp_substAlgHom_apply (C.chartInverseSeries_hasSubst hC) hu_subst,
          MvPowerSeries.substAlgHom_coe]
        congr 1
        exact congrArg MvPolynomial.aeval (funext fun s => MvPowerSeries.substAlgHom_apply hu_subst _)
      rw [hps_subst, realPolyN_eq_fN, eval_eVF]
      congr 1
      rw [complexifyPoly, MvPolynomial.map_map, MvPolynomial.eval_map, MvPolynomial.aeval_def,
        MvPolynomial.eval₂_comp_left (PowerSeriesHensel.powerSeriesToPuiseux m.pos)
          (algebraMap ℝ (PowerSeries ℂ)) yPS p]
      congr 1
      apply RingHom.ext
      intro r
      simp only [RingHom.comp_apply]
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (PowerSeries ℂ) r]
      exact (PowerSeriesHensel.powerSeriesToPuiseux_C m.pos (algebraMap ℝ ℂ r)).symm
    have hy_tube : y ∈ realTube C₀ C := by
      refine ⟨fun l => (one_lt_value_eVF_iff C₀ (y₀ l)).mpr
        (PowerSeriesHensel.powerSeriesToPuiseux_orderTop_pos m.pos (yPS l) (hyPS0 l)), fun j => ?_⟩
      rw [hcomp_eval (C.F j), C.aeval_chartInverseSeries_F hC j,
        ← MvPowerSeries.substAlgHom_apply hu_subst, map_zero, map_zero, eVF_zero]
    have hy_q : realChartMap C₀ C y = fun i => eVF C₀ (sub m (jetArcPoly xTup i)) := by
      funext i
      rw [realChartMap, hcomp_eval (C.q i), C.aeval_chartInverseSeries_q hC i,
        MvPowerSeries.subst_X hu_subst, hu_eq i]
    have hsymm : (C.tubeEquivMaxBall C₀ hC).symm ⟨_, hball⟩ = ⟨y, hy_tube⟩ := by
      apply (C.tubeEquivMaxBall C₀ hC).injective
      rw [(C.tubeEquivMaxBall C₀ hC).apply_symm_apply]
      exact Subtype.ext hy_q.symm
    rw [chartFunction, hsymm, hcomp_eval C.f]
    rfl
  constructor
  · rintro ⟨hball, hrv⟩
    rw [hchart_eval hball, tN_eq_eVF, rv_eVF_iff] at hrv
    exact ⟨hmax_iff.mp hball, (rvOfField_powerSeriesToPuiseux_iff m _).mp hrv⟩
  · rintro ⟨hx0, hlt, heq⟩
    have hball := hmax_iff.mpr hx0
    refine ⟨hball, ?_⟩
    rw [hchart_eval hball, tN_eq_eVF, rv_eVF_iff]
    exact (rvOfField_powerSeriesToPuiseux_iff m _).mpr ⟨hlt, heq⟩

/-! #### 6. The chart-coordinate polynomial map `jetConstructible C m 1 ≃ kummerCoordDihedralObject` -/

/-- The chart map on jet tuples: `a ↦ (coeff_k (q_i(φ_a)))`. -/
def jetToChartTruncTuple (C : GermChart) (m : ℕ+) (a : JetTuple ℂ C.ambient m) :
    JetTuple ℂ C.dim m :=
  fun i k => (evalJetPoly (C.q i) a).coeff (k : ℕ)

/-- Flattened version of `jetToChartTruncTuple` from `ℂ^{N(m+1)}` to `ℂ^{Kt (bNat C m) 0}`. -/
def jetToChartTruncFun (C : GermChart) (m : ℕ+) (x : Fin (jetCoordDim C m) → ℂ) :
    Fin (Kt (bNat C m) 0) → ℂ :=
  fun j =>
    let p := (truncIndexEquiv C m).symm j
    jetToChartTruncTuple C m ((jetTupleEquivFun ℂ C m).symm x) p.1 p.2

theorem jetToChartTruncFun_eq_eval (C : GermChart) (m : ℕ+) (x : Fin (jetCoordDim C m) → ℂ)
    (j : Fin (Kt (bNat C m) 0)) :
    jetToChartTruncFun C m x j =
      (complexifyPoly (jetCoeffPoly C m (C.q ((truncIndexEquiv C m).symm j).1)
        ((truncIndexEquiv C m).symm j).2)).eval₂ (RingHom.id ℂ) x := by
  let p := (truncIndexEquiv C m).symm j
  have h := Jets.aeval_jetCoeffPoly C m (C.q p.1) p.2 ((jetTupleEquivFun ℂ C m).symm x)
  rw [(jetTupleEquivFun ℂ C m).apply_symm_apply] at h
  change (evalJetPoly (C.q p.1) ((jetTupleEquivFun ℂ C m).symm x)).coeff (p.2 : ℕ) = _
  rw [← h, complexifyPoly, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

/-- `jetToChartTruncTuple` maps complex positive jets of `X` into the chart-coordinate truncation
trace of `𝒳`. -/
theorem jetToChartTruncTuple_maps (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+)
    {a : JetTuple ℂ C.ambient m} (ha : IsComplexJet C m 1 a) :
    (fun i => sub m (jetArcPoly (jetToChartTruncTuple C m a) i), (Fin.elim0 : Fin 0 → RV)) ∈
      mixedSet (RealTruncation.trace (milnorDefSetReal C₀ C)) := by
  rw [RealTruncation.mem_trace]
  have hePoint :
      ePoint C₀ (fun i => sub m (jetArcPoly (jetToChartTruncTuple C m a) i),
          (Fin.elim0 : Fin 0 → RV)) =
        (fun i => eVF C₀ (sub m (jetArcPoly (jetToChartTruncTuple C m a) i)), Fin.elim0) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  rw [hePoint]
  change (fun i => eVF C₀ (sub m (jetArcPoly (jetToChartTruncTuple C m a) i))) ∈
    milnorVFSet C₀ C
  let p_a : Fin C.ambient → Ser := fun l => sub m (jetArcPoly a l)
  have hpos_a : ∀ l, (0 : WithTop ℚ) < ordS (p_a l) := fun l =>
    (ordS_pos_sub_jetArcPoly_iff m a l).mpr (ha.1 l)
  have hball_a : (fun l => eVF C₀ (p_a l)) ∈ realMaxBall C₀ C.ambient := fun l =>
    (one_lt_value_eVF_iff C₀ (p_a l)).mpr (hpos_a l)
  have hF_ord : ∀ j, ((1 : ℚ) : WithTop ℚ) < ordS (cev (complexifyPoly (C.F j)) p_a) := fun j => by
    rw [← sub_evalJetPoly_eq_cev, one_lt_ordS_sub_iff]
    intro l hl
    exact ha.2.1 j ⟨l, Nat.lt_succ_of_le hl⟩
  have hf_rv : rvOfField (cev (complexifyPoly C.f) p_a) = rvOfField tS := by
    rw [← sub_evalJetPoly_eq_cev, ← powerSeriesToPuiseux_poly_eq_sub,
      rvOfField_powerSeriesToPuiseux_iff]
    refine ⟨fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_coe]
      exact ha.2.2.1 k
    · rw [Polynomial.coeff_coe]
      simpa using ha.2.2.2
  let x_q : Fin C.dim → Ser := fun i => cev (complexifyPoly (C.q i)) p_a
  have hpos_xq : ∀ i, (0 : WithTop ℚ) < ordS (x_q i) := fun i =>
    integral_cev C₀ (complexifyPoly (C.q i))
      (by rw [complexifyPoly, MvPolynomial.constantCoeff_map, C.origin_q i, map_zero]) hpos_a
  have hball_xq : (fun i => eVF C₀ (x_q i)) ∈ realMaxBall C₀ C.dim := fun i =>
    (one_lt_value_eVF_iff C₀ (x_q i)).mpr (hpos_xq i)
  obtain ⟨y, hy_tube, hy_q⟩ := C.etale_surj C₀ hC (fun i => eVF C₀ (x_q i)) hball_xq
  have hlip : ∀ l, π₀.val < Values.vfValueHom (y l - eVF C₀ (p_a l)) := by
    apply C.etale_lipschitz C₀ hC hy_tube.1 hball_a π₀
    · intro j
      rw [hy_tube.2 j, zero_sub, vfValue_neg, realPolyN_eq_fN, eval_eVF]
      exact (piV_lt_value_eVF_iff C₀ _).mpr (hF_ord j)
    · intro i
      rw [hy_q, realChartMap, realPolyN_eq_fN, eval_eVF]
      change π₀.val < Values.vfValueHom (eVF C₀ (x_q i) - eVF C₀ (x_q i))
      rw [sub_self]
      exact gamma_lt_value_zero π₀
  have hfl : π₀.val < Values.vfValueHom
      (MvPolynomial.eval y (realPolyN C₀ C.f) -
        MvPolynomial.eval (fun l => eVF C₀ (p_a l)) (realPolyN C₀ C.f)) := by
    simpa only [realPolyN_eq_fN] using
      poly_lipschitz C₀ (complexifyPoly C.f) (fun l => (hy_tube.1 l).le) (fun l => (hball_a l).le) hlip
  have hfe : rv C₀.N (MvPolynomial.eval (fun l => eVF C₀ (p_a l)) (realPolyN C₀ C.f)) =
      rv C₀.N (tN C₀) := by
    rw [realPolyN_eq_fN, eval_eVF, tN_eq_eVF, rv_eVF_iff]
    exact hf_rv
  have hfy : Values.vfValueHom (MvPolynomial.eval (fun l => eVF C₀ (p_a l)) (realPolyN C₀ C.f)) =
      π₀.val := by
    rw [← value_tN]
    exact congrArg Values.vrv hfe
  have hne : MvPolynomial.eval (fun l => eVF C₀ (p_a l)) (realPolyN C₀ C.f) ≠ 0 := by
    intro h0
    rw [h0, map_zero, ← Values.infinity_eq_zero] at hfy
    exact π₀.property hfy.symm
  have hrvy : rv C₀.N (MvPolynomial.eval y (realPolyN C₀ C.f)) = rv C₀.N (tN C₀) := by
    rw [← hfe]
    apply rv_eq_of_value_close hne
    change Values.vfValueHom _ < Values.vfValueHom _
    rw [hfy]
    exact hfl
  have hxq_mem : (fun i => eVF C₀ (x_q i)) ∈ milnorVFSet C₀ C :=
    (mem_milnorVFSet_iff C₀ C _).mpr ⟨y, hy_tube, hrvy, hy_q⟩
  have hclose : Congruent (fun _ => π₀) (fun i => eVF C₀ (x_q i))
      (fun i => eVF C₀ (sub m (jetArcPoly (jetToChartTruncTuple C m a) i))) := by
    intro i
    change (piV C₀).val < Values.vfValueHom
      (eVF C₀ (x_q i) - eVF C₀ (sub m (jetArcPoly (jetToChartTruncTuple C m a) i)))
    rw [← eVF_sub, piV_lt_value_eVF_iff]
    apply one_lt_ordS_of_cf
    intro γ hγ
    have hxq_sub : x_q i = sub m (evalJetPoly (C.q i) a) := (sub_evalJetPoly_eq_cev m (C.q i) a).symm
    rw [hxq_sub]
    by_cases hlev : ∃ k : ℕ, γ = lev m k
    · obtain ⟨k, rfl⟩ := hlev
      have hm : (0 : ℚ) < ((m : ℕ) : ℚ) := by exact_mod_cast m.pos
      have hk_le : k ≤ (m : ℕ) := by
        rw [lev, div_le_one hm] at hγ
        exact_mod_cast hγ
      rw [cf_sub_lev, cf_sub_lev, Jets.jetArcPoly_coeff]
      have hk_lt : k < (m : ℕ) + 1 := Nat.lt_succ_of_le hk_le
      simp [hk_lt, jetToChartTruncTuple]
    · push Not at hlev
      rw [cf_sub_of_not_lev m _ γ hlev, cf_sub_of_not_lev m _ γ hlev]
  have hinv := (isGammaInvariant_iff_alphaInvariant P₀ (fun _ => π₀) (milnorVFSet C₀ C)).mp
    (milnorVFSet_isGammaInvariant_const C₀ C hC π₀ le_rfl)
  exact (hinv _ _ hclose).mp hxq_mem

/-- `jetToChartTruncTuple` is injective on complex positive jets of `X`. -/
theorem jetToChartTruncTuple_inj (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+)
    {a a' : JetTuple ℂ C.ambient m} (ha : IsComplexJet C m 1 a) (ha' : IsComplexJet C m 1 a')
    (heq : jetToChartTruncTuple C m a = jetToChartTruncTuple C m a') :
    a = a' := by
  let p_a : Fin C.ambient → Ser := fun l => sub m (jetArcPoly a l)
  let p_a' : Fin C.ambient → Ser := fun l => sub m (jetArcPoly a' l)
  have hball_a : (fun l => eVF C₀ (p_a l)) ∈ realMaxBall C₀ C.ambient := fun l =>
    (one_lt_value_eVF_iff C₀ (p_a l)).mpr ((ordS_pos_sub_jetArcPoly_iff m a l).mpr (ha.1 l))
  have hball_a' : (fun l => eVF C₀ (p_a' l)) ∈ realMaxBall C₀ C.ambient := fun l =>
    (one_lt_value_eVF_iff C₀ (p_a' l)).mpr ((ordS_pos_sub_jetArcPoly_iff m a' l).mpr (ha'.1 l))
  have hlip : ∀ l, π₀.val < Values.vfValueHom (eVF C₀ (p_a l) - eVF C₀ (p_a' l)) := by
    apply C.etale_lipschitz C₀ hC hball_a hball_a' π₀
    · intro j
      rw [realPolyN_eq_fN, eval_eVF, eval_eVF, ← eVF_sub, piV_lt_value_eVF_iff]
      apply one_lt_ordS_sub
      · change ((1 : ℚ) : WithTop ℚ) < ordS (cev (complexifyPoly (C.F j)) p_a)
        rw [← sub_evalJetPoly_eq_cev, one_lt_ordS_sub_iff]
        intro l hl
        exact ha.2.1 j ⟨l, Nat.lt_succ_of_le hl⟩
      · change ((1 : ℚ) : WithTop ℚ) < ordS (cev (complexifyPoly (C.F j)) p_a')
        rw [← sub_evalJetPoly_eq_cev, one_lt_ordS_sub_iff]
        intro l hl
        exact ha'.2.1 j ⟨l, Nat.lt_succ_of_le hl⟩
    · intro i
      rw [realChartMap, realChartMap, realPolyN_eq_fN, eval_eVF, eval_eVF, ← eVF_sub,
        piV_lt_value_eVF_iff]
      apply one_lt_ordS_of_cf
      intro γ hγ
      change cf (cev (complexifyPoly (C.q i)) p_a) γ = cf (cev (complexifyPoly (C.q i)) p_a') γ
      rw [← sub_evalJetPoly_eq_cev, ← sub_evalJetPoly_eq_cev]
      by_cases hlev : ∃ k : ℕ, γ = lev m k
      · obtain ⟨k, rfl⟩ := hlev
        have hm : (0 : ℚ) < ((m : ℕ) : ℚ) := by exact_mod_cast m.pos
        have hk_le : k ≤ (m : ℕ) := by
          rw [lev, div_le_one hm] at hγ
          exact_mod_cast hγ
        rw [cf_sub_lev, cf_sub_lev]
        exact congrFun (congrFun heq i) ⟨k, Nat.lt_succ_of_le hk_le⟩
      · push Not at hlev
        rw [cf_sub_of_not_lev m _ γ hlev, cf_sub_of_not_lev m _ γ hlev]
  funext l k
  have hl := hlip l
  rw [← eVF_sub, piV_lt_value_eVF_iff, lt_ordS_iff] at hl
  have hkle : lev m k ≤ 1 := by
    have hm : (0 : ℚ) < ((m : ℕ) : ℚ) := by exact_mod_cast m.pos
    rw [lev, div_le_one hm]
    exact_mod_cast Nat.le_of_lt_succ k.isLt
  have h0 := hl (lev m k) hkle
  change cf (p_a l) (lev m k) - cf (p_a' l) (lev m k) = 0 at h0
  rw [cf_sub_lev, cf_sub_lev, Jets.jetArcPoly_coeff_fin, Jets.jetArcPoly_coeff_fin,
    sub_eq_zero] at h0
  exact h0

/-- `jetToChartTruncTuple` is surjective onto the chart-coordinate truncation trace of `𝒳`,
with explicit inverse constructed by truncating `C.chartInverseSeries hC`. -/
theorem jetToChartTruncTuple_surj (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+)
    {xTup : JetTuple ℂ C.dim m}
    (hx : (fun i => sub m (jetArcPoly xTup i), (Fin.elim0 : Fin 0 → RV)) ∈
      mixedSet (RealTruncation.trace (milnorDefSetReal C₀ C))) :
    ∃ a : JetTuple ℂ C.ambient m, IsComplexJet C m 1 a ∧ jetToChartTruncTuple C m a = xTup := by
  obtain ⟨hx0, hlt, heq⟩ := (mem_trace_milnor_sub_jetArcPoly_iff C hC m xTup).mp hx
  let u : Fin C.dim → PowerSeries ℂ := fun i => (jetArcPoly xTup i : PowerSeries ℂ)
  have hu0 : ∀ i, PowerSeries.constantCoeff (u i) = 0 := fun i => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change PowerSeries.coeff 0 (jetArcPoly xTup i : PowerSeries ℂ) = 0
    rw [Polynomial.coeff_coe, Jets.jetArcPoly_coeff]
    simp [hx0 i]
  have hu_subst : MvPowerSeries.HasSubst u := MvPowerSeries.hasSubst_of_constantCoeff_zero hu0
  let v : Fin C.ambient → PowerSeries ℂ :=
    fun l => MvPowerSeries.subst u (C.chartInverseSeries hC l)
  let a : JetTuple ℂ C.ambient m := fun l k => PowerSeries.coeff (k : ℕ) (v l)
  have hv_aeval : ∀ p : MvPolynomial (Fin C.ambient) ℝ,
      MvPolynomial.aeval v p =
        MvPowerSeries.subst u (MvPolynomial.aeval (C.chartInverseSeries hC) p) := fun p => by
    rw [← MvPowerSeries.substAlgHom_apply hu_subst,
      ← MvPowerSeries.substAlgHom_coe (C.chartInverseSeries_hasSubst hC),
      MvPowerSeries.substAlgHom_comp_substAlgHom_apply (C.chartInverseSeries_hasSubst hC) hu_subst,
      MvPowerSeries.substAlgHom_coe]
    congr 1
    exact congrArg MvPolynomial.aeval (funext fun s => (MvPowerSeries.substAlgHom_apply hu_subst _).symm)
  refine ⟨a, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    change PowerSeries.coeff 0 (v l) = 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact MvPowerSeries.constantCoeff_subst_eq_zero hu_subst hu0
      (C.chartInverseSeries_constantCoeff hC l)
  · intro j k
    rw [evalJetPoly_coeff_eq_powerSeries_aeval m v (C.F j) (k : ℕ) (Nat.le_of_lt_succ k.isLt),
      hv_aeval, C.aeval_chartInverseSeries_F hC j, ← MvPowerSeries.substAlgHom_apply hu_subst,
      map_zero, map_zero]
  · intro k
    rw [evalJetPoly_coeff_eq_powerSeries_aeval m v C.f (k : ℕ) (Nat.le_of_lt k.isLt),
      hv_aeval]
    exact hlt k
  · rw [evalJetPoly_coeff_eq_powerSeries_aeval m v C.f (m : ℕ) le_rfl, hv_aeval, map_one]
    exact heq
  · funext i k
    change (evalJetPoly (C.q i) a).coeff (k : ℕ) = xTup i k
    rw [evalJetPoly_coeff_eq_powerSeries_aeval m v (C.q i) (k : ℕ) (Nat.le_of_lt_succ k.isLt),
      hv_aeval, C.aeval_chartInverseSeries_q hC i, MvPowerSeries.subst_X hu_subst]
    change PowerSeries.coeff (k : ℕ) (jetArcPoly xTup i : PowerSeries ℂ) = xTup i k
    rw [Polynomial.coeff_coe, Jets.jetArcPoly_coeff_fin]

/-- Equivariance of `jetToChartTruncFun` under the diagonal `μ̂`-actions of weights `k/m`. -/
theorem jetToChartTruncFun_rationalAction (C : GermChart) (m : ℕ+) (η : CompatibleRoots ℂ)
    (x : Fin (jetCoordDim C m) → ℂ) :
    jetToChartTruncFun C m (rationalAction (jetWeights C m) η x) =
      rationalAction (fun j => (milnorTruncWeights C m j : ℚ) / (m : ℕ)) η
        (jetToChartTruncFun C m x) := by
  let ζ : ℂ := ((η.val m : ℂˣ) : ℂ)
  have hchar : ∀ k : ℕ,
      (compatibleRootCharacter η (Multiplicative.ofAdd ((k : ℚ) / (m : ℕ))) : ℂ) = ζ ^ k := by
    intro k
    have h := compatibleRootCharacter_fraction η m (k : ℤ)
    have hk : ((k : ℤ) : ℚ) / ((m : ℕ) : ℚ) = (k : ℚ) / (m : ℕ) := by simp
    rw [← hk, h]
    change ((η.val m ^ (k : ℤ) : ℂˣ) : ℂ) = _
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  have hscale : (jetTupleEquivFun ℂ C m).symm (rationalAction (jetWeights C m) η x) =
      scaleJet ζ ((jetTupleEquivFun ℂ C m).symm x) := by
    funext l k
    change rationalAction (jetWeights C m) η x (jetCoordEquiv C m (l, k)) = _
    rw [rationalAction, jetWeights_apply, hchar (k : ℕ)]
    rfl
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (truncIndexEquiv C m).surjective j
  simp only [jetToChartTruncFun, Equiv.symm_apply_apply, hscale, jetToChartTruncTuple,
    Jets.evalJetPoly_coeff_scale, rationalAction, milnorTruncWeights_apply, Int.cast_natCast,
    hchar (k : ℕ)]

/-- Equivariance of `jetToChartTruncFun` under coordinatewise complex conjugation. -/
theorem jetToChartTruncFun_conj (C : GermChart) (m : ℕ+) (x : Fin (jetCoordDim C m) → ℂ) :
    jetToChartTruncFun C m (tupleConj x) = tupleConj (jetToChartTruncFun C m x) := by
  have hconj : (jetTupleEquivFun ℂ C m).symm (tupleConj x) =
      fun l k => Complex.conjAe ((jetTupleEquivFun ℂ C m).symm x l k) := by
    funext l k
    rfl
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (truncIndexEquiv C m).surjective j
  simp only [jetToChartTruncFun, Equiv.symm_apply_apply, hconj, jetToChartTruncTuple,
    tupleConj_apply]
  have h := Jets.evalJetPoly_coeff_map_ringHom (Complex.conjAe.toRingHom)
    (RingHom.ext fun r => by simp) (C.q i) ((jetTupleEquivFun ℂ C m).symm x) (k : ℕ)
  exact h.symm

/-- `jetToChartTruncFun` restricts to a bijection between the domains of `jetConstructible C m 1`
and `kummerCoordDihedralObject m (milnorTruncWeights C m) ...`. -/
def jetToMilnorTruncEquiv (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    (jetConstructible C m 1).rot.domain ≃
      (kummerCoordDihedralObject m (milnorTruncWeights C m)
        (GammaGroundDefSet.ofReal
          (realTruncObjectSigned m (bInt C m) (milnorDefSetReal C₀ C)
            (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)))).rot.domain :=
  Equiv.ofBijective
    (fun x => ⟨jetToChartTruncFun C m x.val, by
      change jetToChartTruncFun C m x.val ∈
        kummerCoordComplexImage m (milnorTruncWeights C m)
          (realTruncObjectSigned m (bInt C m) (milnorDefSetReal C₀ C)
            (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)).carrier
      rw [mem_kummerCoordComplexImage_milnorTrunc_iff_trace C hC m]
      have hx : IsComplexJet C m 1 ((jetTupleEquivFun ℂ C m).symm x.val) := by
        let v : Fin (jetCoordDim C m) → ℂ := x.val
        have hv : v ∈ (jetConstructible C m 1).rot.domain := x.property
        rw [jetConstructible_domain] at hv
        exact hv
      have hfun : (fun i' k => jetToChartTruncFun C m x.val (truncIndexEquiv C m (i', k))) =
          jetToChartTruncTuple C m ((jetTupleEquivFun ℂ C m).symm x.val) := by
        funext i' k
        simp [jetToChartTruncFun]
      rw [hfun]
      exact jetToChartTruncTuple_maps C hC m hx⟩)
    ⟨fun x x' h => by
      apply Subtype.ext
      apply (jetTupleEquivFun ℂ C m).symm.injective
      have hx : IsComplexJet C m 1 ((jetTupleEquivFun ℂ C m).symm x.val) := by
        let v : Fin (jetCoordDim C m) → ℂ := x.val
        have hv : v ∈ (jetConstructible C m 1).rot.domain := x.property
        rw [jetConstructible_domain] at hv
        exact hv
      have hx' : IsComplexJet C m 1 ((jetTupleEquivFun ℂ C m).symm x'.val) := by
        let v : Fin (jetCoordDim C m) → ℂ := x'.val
        have hv : v ∈ (jetConstructible C m 1).rot.domain := x'.property
        rw [jetConstructible_domain] at hv
        exact hv
      apply jetToChartTruncTuple_inj C hC m hx hx'
      funext i k
      have hj := congrFun (congrArg Subtype.val h) (truncIndexEquiv C m (i, k))
      simpa [jetToChartTruncFun] using hj,
     fun y => by
      have hy : y.val ∈ kummerCoordComplexImage m (milnorTruncWeights C m)
          (realTruncObjectSigned m (bInt C m) (milnorDefSetReal C₀ C)
            (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)).carrier :=
        y.property
      rw [mem_kummerCoordComplexImage_milnorTrunc_iff_trace C hC m] at hy
      obtain ⟨a, ha, hya⟩ := jetToChartTruncTuple_surj C hC m hy
      refine ⟨⟨jetTupleEquivFun ℂ C m a, ?_⟩, ?_⟩
      · rw [jetConstructible_domain]
        change IsComplexJet C m 1 ((jetTupleEquivFun ℂ C m).symm (jetTupleEquivFun ℂ C m a))
        rwa [(jetTupleEquivFun ℂ C m).symm_apply_apply]
      · apply Subtype.ext
        funext j
        obtain ⟨⟨i, k⟩, rfl⟩ := (truncIndexEquiv C m).surjective j
        simp only [jetToChartTruncFun, Equiv.symm_apply_apply,
          (jetTupleEquivFun ℂ C m).symm_apply_apply]
        exact congrFun (congrFun hya i) k⟩

/-- **Dihedral constructible isomorphism between the jet variety `𝒳_m` and the Kummer image of
`𝒳[m; 1]`**, induced by the polynomial chart coordinates `q`. -/
def jetToMilnorTruncIso (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    DihedralConstructible.Iso (jetConstructible C m 1)
      (kummerCoordDihedralObject m (milnorTruncWeights C m)
        (GammaGroundDefSet.ofReal
          (realTruncObjectSigned m (bInt C m) (milnorDefSetReal C₀ C)
            (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)))) where
  rot :=
    { equiv := jetToMilnorTruncEquiv C hC m
      graph_definable := by
        let n := jetCoordDim C m
        let r := Kt (bNat C m) 0
        have hgraph :
            framedEquivGraph (jetConstructible C m 1).rot.domain
              (kummerCoordDihedralObject m (milnorTruncWeights C m)
                (GammaGroundDefSet.ofReal
                  (realTruncObjectSigned m (bInt C m) (milnorDefSetReal C₀ C)
                    (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)))).rot.domain
              (jetToMilnorTruncEquiv C hC m) =
            {z : Fin (n + r) → ℂ | (z ∘ Fin.castAdd r) ∈ (jetConstructible C m 1).rot.domain} ∩
              ⋂ j : Fin r,
                {z : Fin (n + r) → ℂ |
                  (MvPolynomial.rename (Fin.castAdd r)
                      (complexifyPoly (jetCoeffPoly C m (C.q ((truncIndexEquiv C m).symm j).1)
                        ((truncIndexEquiv C m).symm j).2)) -
                    MvPolynomial.X (Fin.natAdd n j)).eval₂ (RingHom.id ℂ) z = 0} := by
          ext z
          let z' : Fin (n + r) → ℂ := z
          change z' ∈ framedEquivGraph (jetConstructible C m 1).rot.domain _ _ ↔
            z' ∈ _
          simp only [framedEquivGraph, Set.mem_inter_iff, Set.mem_iInter,
            MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, sub_eq_zero]
          constructor
          · rintro ⟨x, hxL, hxR⟩
            have hL : z' ∘ Fin.castAdd r = x.val := funext fun u => congrFun hxL u
            refine ⟨?_, fun j => ?_⟩
            · change (z' ∘ Fin.castAdd r) ∈ (jetConstructible C m 1).rot.domain
              exact hL.symm ▸ x.property
            · change MvPolynomial.eval₂ (RingHom.id ℂ) z'
                  ((MvPolynomial.rename (Fin.castAdd r))
                    (complexifyPoly (jetCoeffPoly C m (C.q ((truncIndexEquiv C m).symm j).1)
                      ((truncIndexEquiv C m).symm j).2))) = z' (Fin.natAdd n j)
              rw [MvPolynomial.eval₂_rename, hL, ← jetToChartTruncFun_eq_eval]
              exact (congrFun hxR j).symm
          · rintro ⟨hzL, hzR⟩
            refine ⟨⟨z' ∘ Fin.castAdd r, hzL⟩, rfl, funext fun j => ?_⟩
            let j' : Fin r := j
            change z' (Fin.natAdd n j') = jetToChartTruncFun C m (z' ∘ Fin.castAdd r) j'
            rw [jetToChartTruncFun_eq_eval]
            have hj : MvPolynomial.eval₂ (RingHom.id ℂ) z'
                ((MvPolynomial.rename (Fin.castAdd r))
                  (complexifyPoly (jetCoeffPoly C m (C.q ((truncIndexEquiv C m).symm j').1)
                    ((truncIndexEquiv C m).symm j').2))) = z' (Fin.natAdd n j') := hzR j'
            rw [MvPolynomial.eval₂_rename] at hj
            exact hj.symm
        rw [hgraph]
        exact ((jetConstructible C m 1).rot.definable.preimage_comp (Fin.castAdd r)).inter
          (Set.definable_iInter_of_finite fun j => complex_polynomial_zero_definable _)
      graph_invariant := by
        intro η z
        let Y := kummerCoordDihedralObject m (milnorTruncWeights C m)
          (GammaGroundDefSet.ofReal
            (realTruncObjectSigned m (bInt C m) (milnorDefSetReal C₀ C)
              (milnor_integral C) (milnor_ambInvariant C hC m) (milnor_rvBounded C)))
        have hstep : ∀ (η' : CompatibleRoots ℂ) (w : Fin (jetCoordDim C m + Kt (bNat C m) 0) → ℂ),
            w ∈ framedEquivGraph (jetConstructible C m 1).rot.domain Y.rot.domain
              (jetToMilnorTruncEquiv C hC m) →
            rationalAction (Fin.append (jetConstructible C m 1).rot.weights Y.rot.weights) η' w ∈
              framedEquivGraph (jetConstructible C m 1).rot.domain Y.rot.domain
                (jetToMilnorTruncEquiv C hC m) := by
          rintro η' w ⟨x, hxL, hxR⟩
          have hxη : rationalAction (jetWeights C m) η' x.val ∈
              (jetConstructible C m 1).rot.domain :=
            ((jetConstructible C m 1).rot.invariant η' x.val).mpr x.property
          refine ⟨⟨rationalAction (jetWeights C m) η' x.val, hxη⟩, ?_, ?_⟩
          · funext u
            change rationalAction (Fin.append (jetConstructible C m 1).rot.weights Y.rot.weights)
                η' w (Fin.castAdd Y.rot.arity u) =
              rationalAction (jetWeights C m) η' x.val u
            simp only [rationalAction, Fin.append_left]
            have hw : (jetConstructible C m 1).rot.weights u = jetWeights C m u := rfl
            rw [hw]
            exact congrArg _ (congrFun hxL u)
          · funext j
            change rationalAction (Fin.append (jetConstructible C m 1).rot.weights Y.rot.weights)
                η' w (Fin.natAdd (jetConstructible C m 1).rot.arity j) =
              jetToChartTruncFun C m (rationalAction (jetWeights C m) η' x.val) j
            rw [jetToChartTruncFun_rationalAction]
            simp only [rationalAction, Fin.append_right]
            have hw : Y.rot.weights j = (milnorTruncWeights C m j : ℚ) / (m : ℕ) := rfl
            rw [hw]
            exact congrArg _ (congrFun hxR j)
        refine ⟨fun h => ?_, hstep η z⟩
        have hback := hstep η⁻¹ _ h
        rwa [← rationalAction_mul, inv_mul_cancel, rationalAction_one] at hback }
  realGraph := by
    rw [DihedralConstructible.graph_conj_iff]
    intro x
    change jetToChartTruncFun C m (tupleConj x.val) = tupleConj (jetToChartTruncFun C m x.val)
    exact jetToChartTruncFun_conj C m x.val

/-- Compatibility of `localizedTheta` with the affine-line unit `RealSignedTruncation.affineUnit`. -/
theorem localizedTheta_affineUnit :
    Units.map localizedTheta.toRingHom.toMonoidHom RealSignedTruncation.affineUnit =
      dihedralAffineUnit := by
  apply Units.ext
  change localizedTheta (algebraMap (ReducedRESRing P₀) (ReducedRESAffineLoc P₀)
      (Retraction.reducedRESAffineClass P₀)) = (dihedralAffineUnit : DihedralAffineLocalization)
  rw [localizedTheta_algebraMap, dihedralAffineUnit_eq]

/-- `dihedralAffineLineUnit` from `NegativeJets` equals `dihedralAffineUnit` from
`ThetaLocalization`. -/
theorem dihedralAffineLineUnit_eq_dihedralAffineUnit :
    dihedralAffineLineUnit = dihedralAffineUnit :=
  Units.ext (dihedralAffineLineUnit_val.trans dihedralAffineUnit_val.symm)

/-- `realAffineLineUnit` from `NegativeJets` equals `realAffineUnit` from `ThetaLocalization`. -/
theorem realAffineLineUnit_eq_realAffineUnit :
    realAffineLineUnit = realAffineUnit :=
  Units.ext (realAffineLineUnit_val.trans realAffineUnit_val.symm)

/-- `XiLoc` from `NegativeJets` equals `localizedXi` from `ThetaLocalization`. -/
theorem XiLoc_eq_localizedXi : XiLoc = localizedXi := by
  apply IsLocalization.ringHom_ext (Submonoid.powers dihedralAffineLineClass)
  ext x
  exact (XiLoc_algebraMap x).trans (localizedXi_algebraMap x).symm

end Proposition316

/-! ### 1. Truncation `𝒳[m; 1]`, Kummer image, and `Θ(𝒳̃[m]) = [𝒳_m] [𝔸]^{-md}` -/

/-- The RES truncation object `𝒳[m; 1]` of the nonarchimedean Milnor fiber `𝒳` in chart
coordinates `q`, taken at cutoff `β = (1, …, 1)` (integral numerators `b_i = m`). -/
def milnorTruncRES (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    GammaGroundRESObject K₀.hc K₀.B_Γ (Kt (Proposition316.bNat C m) 0) :=
  realTruncRESObject m (Proposition316.bInt C m) (milnorDefSetReal C₀ C)
    (Proposition316.milnor_integral C) (Proposition316.milnor_ambInvariant C hC m)
    (Proposition316.milnor_rvBounded C)

/-- The truncation `𝒳[m; 1]` lies inside the product of residue lines `∏_{i, k ≤ m} L_{k/m}`. -/
theorem milnorTruncRES_subset_valueLineProduct (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    (milnorTruncRES C hC m).obj.domain.carrier ⊆
      valueLineProductSet K₀ m (Proposition316.milnorTruncWeights C m) := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  apply Proposition316.subset_valueLineProduct_of_puCPoints m (Proposition316.milnorTruncWeights C m)
    (realTruncObjectSigned m (Proposition316.bInt C m) (milnorDefSetReal C₀ C)
      (Proposition316.milnor_integral C) (Proposition316.milnor_ambInvariant C hC m)
      (Proposition316.milnor_rvBounded C))
  intro w hw j
  have hw' := (realTruncObject_mem_trace m (Proposition316.bNat C m)
    (milnorDefSetReal C₀ C) _ _ w).mp hw
  obtain ⟨p, _, _, rfl⟩ := (mem_fullTruncSet_iff m (Proposition316.bNat C m) _ w).mp hw'
  obtain ⟨⟨i, k⟩, rfl⟩ := (Proposition316.truncIndexEquiv C m).surjective j
  rw [Proposition316.milnorTruncWeights_apply]
  simp only [Function.comp_apply, truncOf, Proposition316.truncIndexEquiv_apply,
    Equiv.symm_apply_apply, Sum.elim_inl]
  have hlev : lev m k = ((k : ℤ) : ℚ) / (m : ℕ) := by simp [lev]
  change elementaryRVMap C₀.e (rvTag (linePoint (lev m k) (cf (p.1 i) (lev m k)))) ∈
    valueLineSet K₀ (((k : ℤ) : ℚ) / (m : ℕ))
  rw [hlev]
  exact Proposition316.elementaryRVMap_linePoint_mem_valueLine m (k : ℤ) _

/-- **Kummer image of `𝒳[m; 1]` as the chart-coordinate truncated arcs**:
a tuple `x ∈ ℂ^{d(m+1)}` lies in `kummerCoordComplexImage` of `𝒳[m; 1]` if and only if its
constant terms vanish and substituting the truncated arc `s ↦ (∑_{k=1}^m x_{i,k} s^k)_i` into the
coordinate power series `f ∘ q⁻¹` gives `s^m mod s^{m+1}`. -/
theorem mem_kummerCoordComplexImage_milnorTrunc_iff (C : GermChart) (hC : C.EtaleAtOrigin)
    (m : ℕ+) (x : Fin (Kt (Proposition316.bNat C m) 0) → ℂ) :
    x ∈ kummerCoordComplexImage m (Proposition316.milnorTruncWeights C m)
        (milnorTruncRES C hC m).obj.domain.carrier ↔
      (∀ i : Fin C.dim, x (Proposition316.truncIndexEquiv C m (i, 0)) = 0) ∧
      (∀ k : Fin (m : ℕ), PowerSeries.coeff (k : ℕ)
        (MvPowerSeries.subst
          (fun i => (jetArcPoly (fun i' r => x (Proposition316.truncIndexEquiv C m (i', r))) i :
            PowerSeries ℂ))
          (C.chartFunctionSeries hC)) = 0) ∧
      PowerSeries.coeff (m : ℕ)
        (MvPowerSeries.subst
          (fun i => (jetArcPoly (fun i' r => x (Proposition316.truncIndexEquiv C m (i', r))) i :
            PowerSeries ℂ))
          (C.chartFunctionSeries hC)) = 1 :=
  (Proposition316.mem_kummerCoordComplexImage_milnorTrunc_iff_trace C hC m x).trans
    (Proposition316.mem_trace_milnor_sub_jetArcPoly_iff C hC m _)

/-- **Proof of Proposition 3.16 (unnormalized realization)**:
the realization homomorphism `Θ : !K RES ≃+* K^{δ̂} Var_ℝ` sends the class of the truncation
`𝒳[m; 1]` to the class `[𝒳_m]` of the dihedral truncated-arc variety `positiveJetVariety C m`. -/
theorem Theta_milnorTruncRES (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    Theta (reducedRESClass P₀ (milnorTruncRES C hC m)) =
      DihedralVariety.clsK (positiveJetVariety C m) := by
  rw [Theta_frame_geometricValue (milnorTruncRES C hC m) m (Proposition316.milnorTruncWeights C m)
      (milnorTruncRES_subset_valueLineProduct C hC m)]
  have hiso : DihedralConstructible.geometricValue
        (kummerCoordDihedralObject m (Proposition316.milnorTruncWeights C m)
          (milnorTruncRES C hC m).obj.domain) =
      DihedralConstructible.geometricValue (jetConstructible C m 1) :=
    DihedralConstructible.geometricValue_iso (Proposition316.jetToMilnorTruncIso C hC m).symm
  rw [hiso, jetConstructible_geometricValue]
  rfl

/-- **Proof of Proposition 3.16 (`Θ(𝒳̃[m]) = [𝒳_m] [𝔸]^{-md}`)**:
the localized realization homomorphism `Θ : !K RES[[𝔸]⁻¹] ≃+* K^{δ̂} Var_ℝ[[𝔸]⁻¹]` sends the
normalized truncation class `𝒳̃[m]` of the nonarchimedean Milnor fiber to `[𝒳_m] [𝔸]^{-md}`. -/
theorem localizedTheta_Atilde_milnor (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    localizedTheta
        (Atilde m (milnorDefSetReal C₀ C) (Proposition316.milnor_integral C)
          (Proposition316.milnor_rvBounded C)
          ⟨Proposition316.bInt C m, Proposition316.milnor_ambInvariant C hC m⟩) =
      algebraMap DihedralVariety.K DihedralAffineLocalization
          (DihedralVariety.clsK (positiveJetVariety C m)) *
        ((dihedralAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
          DihedralAffineLocalization) := by
  rw [Atilde_eq_normalizedTruncClass m (Proposition316.bInt C m) (milnorDefSetReal C₀ C)
      (Proposition316.milnor_integral C) (Proposition316.milnor_rvBounded C) _
      (Proposition316.milnor_ambInvariant C hC m)]
  unfold normalizedTruncClassSigned
  rw [map_mul, localizedTheta_algebraMap, thetaToDihedralLocalization, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have hred :
      RealRESClasses.reducedClass P₀
          (realTruncObjectSigned m (Proposition316.bInt C m) (milnorDefSetReal C₀ C)
            (Proposition316.milnor_integral C) (Proposition316.milnor_ambInvariant C hC m)
            (Proposition316.milnor_rvBounded C))
          (RealLemma85.finiteValues m _ (milnorDefSetReal C₀ C) _ _) =
        reducedRESClass P₀ (milnorTruncRES C hC m) :=
    Proposition316.reducedClass_eq_reducedRESClass _ _
      (realTruncObject_finite m _ (milnorDefSetReal C₀ C) _ _)
  rw [hred, Theta_milnorTruncRES C hC m]
  congr 1
  have hsum : -∑ _i : Fin C.dim, Proposition316.bInt C m _i = -((m : ℕ) * C.dim : ℤ) := by
    simp only [Proposition316.bInt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [hsum]
  have hpow : localizedTheta
      ((RealSignedTruncation.affineUnit ^ (-((m : ℕ) * C.dim : ℤ)) :
        (ReducedRESAffineLoc P₀)ˣ) : ReducedRESAffineLoc P₀) =
      (((Units.map localizedTheta.toRingHom.toMonoidHom RealSignedTruncation.affineUnit) ^
        (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) : DihedralAffineLocalization) := by
    rw [← map_zpow (Units.map localizedTheta.toRingHom.toMonoidHom) RealSignedTruncation.affineUnit]
    rfl
  rw [hpow, Proposition316.localizedTheta_affineUnit]

/-- **Proof of Proposition 3.16 (`(η ∘ h_m ∘ ∫^◇)([𝒳]) = [𝒳_m] [𝔸]^{-md}`)**:
combining Remark 3.14, Lemma 3.15, and the realization of `𝒳̃[m]` yields
`(η ∘ h_m ∘ ∫^◇)([𝒳]) = [𝒳_m] [𝔸]^{-md}` in `K^{δ̂} Var_ℝ[[𝔸]⁻¹]`. -/
theorem integralAtZeroTheta_milnor (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    integralAtZeroTheta m (milnorVFObject C₀ C hC) (milnorVFObject_form_eq_one C₀ C hC) =
      algebraMap DihedralVariety.K DihedralAffineLocalization
          (DihedralVariety.clsK (positiveJetVariety C m)) *
        ((dihedralAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
          DihedralAffineLocalization) :=
  (lemma_3_15_Theta m (Proposition316.bInt C m) (milnorDefSetReal C₀ C)
    (Proposition316.milnor_integral C) (Proposition316.milnor_ambInvariant C hC m)
    (Proposition316.milnor_rvBounded C) (Proposition316.milnor_finiteRV C)).trans
    (localizedTheta_Atilde_milnor C hC m)

/-- Equivalent form of `integralAtZeroTheta_milnor` for `dihedralZetaCoeff` specialized at `Θ`. -/
theorem dihedralZetaCoeff_Theta (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    dihedralZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C hC m =
      algebraMap KDeltaHatVarR KDeltaHatVarRLoc
          (DihedralVariety.clsK (positiveJetVariety C m)) *
        ((dihedralAffineLineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : KDeltaHatVarRLocˣ) :
          KDeltaHatVarRLoc) := by
  have hcoeff :
      dihedralZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C hC m =
        integralAtZeroTheta m (milnorVFObject C₀ C hC) (milnorVFObject_form_eq_one C₀ C hC) := by
    change positiveZetaCoeff thetaToDihedralLocalization dihedralAffineLineUnit _ C hC m =
      positiveZetaCoeff thetaToDihedralLocalization dihedralAffineUnit _ C hC m
    simp only [Proposition316.dihedralAffineLineUnit_eq_dihedralAffineUnit]
  have h1 := hcoeff.trans (integralAtZeroTheta_milnor C hC m)
  rw [Proposition316.dihedralAffineLineUnit_eq_dihedralAffineUnit]
  exact h1

/-! ### 2. Proposition 3.16: coefficients and series form of `Z^1(T)` -/

/-- The dihedral truncated-arc zeta series `∑_{m ≥ 1} [𝒳_m] [𝔸]^{-md} T^m` in
`K^{δ̂} Var_ℝ[[𝔸]⁻¹]⟦T⟧`. -/
def dihedralJetZeta (C : GermChart) : PowerSeries DihedralAffineLocalization :=
  PowerSeries.mk fun n =>
    if h : 0 < n then
      algebraMap DihedralVariety.K DihedralAffineLocalization
          (DihedralVariety.clsK (positiveJetVariety C ⟨n, h⟩)) *
        ((dihedralAffineUnit ^ (-(n * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
          DihedralAffineLocalization)
    else 0

@[simp]
theorem dihedralJetZeta_coeff_zero (C : GermChart) :
    PowerSeries.coeff 0 (dihedralJetZeta C) = 0 := by
  simp [dihedralJetZeta]

@[simp]
theorem dihedralJetZeta_coeff_pos (C : GermChart) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (dihedralJetZeta C) =
      algebraMap DihedralVariety.K DihedralAffineLocalization
          (DihedralVariety.clsK (positiveJetVariety C m)) *
        ((dihedralAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
          DihedralAffineLocalization) := by
  rcases m with ⟨n, hn⟩
  simp [dihedralJetZeta, hn]

/-- The real truncated-arc zeta series `∑_{m ≥ 1} [𝒳_m^1] [𝔸]^{-md} T^m` in
`K RVar[[𝔸]⁻¹]⟦T⟧`, where `[𝒳_m^1] = Ξ_ℝ([positiveJetVarietyReal C m])`. -/
def realJetZeta (C : GermChart) : PowerSeries RealAffineLocalization :=
  PowerSeries.mk fun n =>
    if h : 0 < n then
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (positiveJetVarietyReal C ⟨n, h⟩))) *
        ((realAffineUnit ^ (-(n * C.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization)
    else 0

@[simp]
theorem realJetZeta_coeff_zero (C : GermChart) :
    PowerSeries.coeff 0 (realJetZeta C) = 0 := by
  simp [realJetZeta]

@[simp]
theorem realJetZeta_coeff_pos (C : GermChart) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (realJetZeta C) =
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (positiveJetVarietyReal C m))) *
        ((realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization) := by
  rcases m with ⟨n, hn⟩
  simp [realJetZeta, hn]

/-- The dihedral zeta function `dihedralZeta` specialized at `Θ` equals the dihedral truncated-arc
series `dihedralJetZeta C`. -/
theorem dihedralZeta_Theta_eq_dihedralJetZeta (C : GermChart) (hC : C.EtaleAtOrigin) :
    dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hC = dihedralJetZeta C := by
  ext n
  cases n with
  | zero =>
    have hL : PowerSeries.coeff 0 (dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hC) = 0 :=
      positiveZeta_coeff_zero _ _ _ C hC
    exact hL.trans (dihedralJetZeta_coeff_zero C).symm
  | succ k =>
    let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hL : PowerSeries.coeff (m : ℕ)
        (dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hC) =
        dihedralZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C hC m :=
      positiveZeta_coeff_pos _ _ _ C hC m
    have hM := dihedralZetaCoeff_Theta C hC m
    rw [Proposition316.dihedralAffineLineUnit_eq_dihedralAffineUnit] at hM
    exact hL.trans (hM.trans (dihedralJetZeta_coeff_pos C m).symm)

/-- Applying `localizedXi` to `[𝒳_m] [𝔸]^{-md}` yields `[𝒳_m^1] [𝔸]^{-md}` in `K RVar[[𝔸]⁻¹]`. -/
theorem localizedXi_positiveJet_coeff (C : GermChart) (m : ℕ+) :
    localizedXi
        (algebraMap DihedralVariety.K DihedralAffineLocalization
            (DihedralVariety.clsK (positiveJetVariety C m)) *
          ((dihedralAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
            DihedralAffineLocalization)) =
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (positiveJetVarietyReal C m))) *
        ((realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization) := by
  rw [map_mul, localizedXi_algebraMap, jetDihedralVariety_Xi_clsK]
  congr 1
  have hpow : localizedXi
      ((dihedralAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : DihedralAffineLocalizationˣ) :
        DihedralAffineLocalization) =
      (((Units.map localizedXi.toMonoidHom dihedralAffineUnit) ^ (-((m : ℕ) * C.dim : ℤ)) :
        RealAffineLocalizationˣ) : RealAffineLocalization) := by
    rw [← map_zpow (Units.map localizedXi.toMonoidHom) dihedralAffineUnit]
    rfl
  rw [hpow, localizedXi_dihedralAffineUnit]

/-- **Proposition 3.16 (coefficient identity)**:
for every positive integer `m`, the `m`-th coefficient of the positive motivic zeta function
`Z^1(T)` (`positiveZetaTheta C hC`) in `K RVar[[𝔸]⁻¹]` equals `[𝒳_m^1] [𝔸]^{-md}`, where
`[𝒳_m^1] = Ξ_ℝ([positiveJetVarietyReal C m])` is the class in `K RVar` of the real truncated-arc
variety at level `m`.

Since `K RVar` is formalized as the quotient of `K Var_ℝ` by varieties without real points, the
paper's `[𝒳_m^1]` is `XiR (Variety.cls (positiveJetVarietyReal C m))`, whose real points are
identified with the real truncated arcs by `jetVarietyRealPointEquiv`. -/
theorem proposition_3_16_coeff (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (positiveZetaTheta C hC) =
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (positiveJetVarietyReal C m))) *
        ((realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization) := by
  rw [positiveZetaTheta_coeff_pos, integralAtZeroTheta_milnor C hC m,
    localizedXi_positiveJet_coeff C m]

/-- **Proposition 3.16 (series identity)**:
the positive motivic zeta function `Z^1(T)` (`positiveZetaTheta C hC`) in `K RVar[[𝔸]⁻¹]⟦T⟧`
equals the real truncated-arc series `∑_{m ≥ 1} [𝒳_m^1] [𝔸]^{-md} T^m` (`realJetZeta C`), and is
obtained from the dihedral truncated-arc zeta function `∑_{m ≥ 1} [𝒳_m] [𝔸]^{-md} T^m`
(`dihedralJetZeta C`, with `[𝒳_m]` in `K^{δ̂} Var_ℝ`) by applying the localized map `Ξ` termwise. -/
theorem proposition_3_16 (C : GermChart) (hC : C.EtaleAtOrigin) :
    positiveZetaTheta C hC = realJetZeta C ∧
      positiveZetaTheta C hC = PowerSeries.map localizedXi (dihedralJetZeta C) := by
  have h1 : positiveZetaTheta C hC = realJetZeta C := by
    ext n
    cases n with
    | zero =>
      rw [positiveZetaTheta_coeff_zero, realJetZeta_coeff_zero]
    | succ k =>
      let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      change PowerSeries.coeff (m : ℕ) _ = PowerSeries.coeff (m : ℕ) _
      rw [proposition_3_16_coeff C hC m, realJetZeta_coeff_pos]
  have h2 : positiveZetaTheta C hC = PowerSeries.map localizedXi (dihedralJetZeta C) := by
    ext n
    cases n with
    | zero =>
      rw [positiveZetaTheta_coeff_zero, PowerSeries.coeff_map, dihedralJetZeta_coeff_zero, map_zero]
    | succ k =>
      let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      change PowerSeries.coeff (m : ℕ) _ = PowerSeries.coeff (m : ℕ) _
      rw [proposition_3_16_coeff C hC m, PowerSeries.coeff_map, dihedralJetZeta_coeff_pos,
        localizedXi_positiveJet_coeff C m]
  exact ⟨h1, h2⟩

/-- **Proposition 3.16 for a smooth real germ (coefficient form)**:
for a smooth real germ `g : SmoothGerm` presented by a certified chart `hP : PresentsGerm g C`,
the `m`-th coefficient of `Z^1(T)` in `K RVar[[𝔸]⁻¹]` equals `[𝒳_m^1] [𝔸]^{-m · g.dim}`. -/
theorem PresentsGerm.proposition_3_16_coeff {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (positiveZetaTheta C hP.etaleAtOrigin) =
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (positiveJetVarietyReal C m))) *
        ((realAffineUnit ^ (-((m : ℕ) * g.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization) := by
  rw [← hP.dim_eq]
  exact Section3.proposition_3_16_coeff C hP.etaleAtOrigin m

/-- **Proposition 3.16 for a smooth real germ (series form)**:
for a smooth real germ `g : SmoothGerm` presented by a certified chart `hP : PresentsGerm g C`,
`Z^1(T)` equals `realJetZeta C` and is obtained termwise from `dihedralJetZeta C` via `Ξ`. -/
theorem PresentsGerm.proposition_3_16 {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) :
    positiveZetaTheta C hP.etaleAtOrigin = realJetZeta C ∧
      positiveZetaTheta C hP.etaleAtOrigin = PowerSeries.map localizedXi (dihedralJetZeta C) :=
  Section3.proposition_3_16 C hP.etaleAtOrigin

/-! ### 3. The negative motivic zeta function `Z^{-1}(T)` and its coefficients -/

/-- The negative motivic zeta function `Z^{-1}(T) ∈ K RVar[[𝔸]⁻¹]⟦T⟧` built with the canonical
realization `Θ`, obtained by applying the Remark 3.5 involution before `Ξ` termwise to the
dihedral motivic zeta function. -/
def negativeZetaTheta (C : GermChart) (hC : C.EtaleAtOrigin) :
    PowerSeries RealAffineLocalization :=
  negativeZeta Theta.toRingHom Theta_reducedRESAffineClass C hC

/-- The negative real truncated-arc zeta series `∑_{m ≥ 1} [𝒳_m^{-1}] [𝔸]^{-md} T^m` in
`K RVar[[𝔸]⁻¹]⟦T⟧`, where `[𝒳_m^{-1}] = Ξ_ℝ([negativeJetVarietyReal C m])` is the class of the
real arcs satisfying `f(φ) ≡ -t^m mod t^{m+1}` and `φ(0) = z`. -/
def negativeRealJetZeta (C : GermChart) : PowerSeries RealAffineLocalization :=
  PowerSeries.mk fun n =>
    if h : 0 < n then
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (negativeJetVarietyReal C ⟨n, h⟩))) *
        ((realAffineUnit ^ (-(n * C.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization)
    else 0

@[simp]
theorem negativeZetaTheta_coeff_zero (C : GermChart) (hC : C.EtaleAtOrigin) :
    PowerSeries.coeff 0 (negativeZetaTheta C hC) = 0 :=
  negativeZeta_coeff_zero Theta.toRingHom Theta_reducedRESAffineClass C hC

@[simp]
theorem negativeRealJetZeta_coeff_zero (C : GermChart) :
    PowerSeries.coeff 0 (negativeRealJetZeta C) = 0 := by
  simp [negativeRealJetZeta]

@[simp]
theorem negativeRealJetZeta_coeff_pos (C : GermChart) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (negativeRealJetZeta C) =
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (negativeJetVarietyReal C m))) *
        ((realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization) := by
  rcases m with ⟨n, hn⟩
  simp [negativeRealJetZeta, hn]

/-- **Section 3.4 (coefficients of the negative motivic zeta function `Z^{-1}(T)`)**:
for every positive integer `m`, the `m`-th coefficient of `Z^{-1}(T)` (`negativeZetaTheta C hC`)
in `K RVar[[𝔸]⁻¹]` equals `[𝒳_m^{-1}] [𝔸]^{-md}`, where
`[𝒳_m^{-1}] = Ξ_ℝ([negativeJetVarietyReal C m])` is the class of the real truncated arcs with
`f(φ) ≡ -t^m mod t^{m+1}` and `φ(0) = z`. -/
theorem negativeZetaTheta_coeff_eq_jet (C : GermChart) (hC : C.EtaleAtOrigin) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (negativeZetaTheta C hC) =
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (negativeJetVarietyReal C m))) *
        ((realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization) := by
  have h1 : PowerSeries.coeff (m : ℕ) (negativeZetaTheta C hC) =
      negativeZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C hC m :=
    negativeZeta_coeff_pos Theta.toRingHom Theta_reducedRESAffineClass C hC m
  have h2 := negativeZetaCoeff_eq_negativeJet_of_dihedralCoeff Theta.toRingHom
    Theta_reducedRESAffineClass C hC m (dihedralZetaCoeff_Theta C hC m)
  rw [Proposition316.realAffineLineUnit_eq_realAffineUnit] at h2
  exact h1.trans h2

/-- **Section 3.4 (series identity for `Z^{-1}(T)`)**:
the negative motivic zeta function `Z^{-1}(T)` equals the negative real truncated-arc series
`∑_{m ≥ 1} [𝒳_m^{-1}] [𝔸]^{-md} T^m` (`negativeRealJetZeta C`), and is obtained from
`dihedralJetZeta C` by applying the Remark 3.5 involution followed by `Ξ` termwise. -/
theorem negativeZetaTheta_eq_negativeRealJetZeta (C : GermChart) (hC : C.EtaleAtOrigin) :
    negativeZetaTheta C hC = negativeRealJetZeta C ∧
      negativeZetaTheta C hC =
        PowerSeries.map (localizedXi.comp remark_3_5_involutionLoc.toRingHom)
          (dihedralJetZeta C) := by
  have h1 : negativeZetaTheta C hC = negativeRealJetZeta C := by
    ext n
    cases n with
    | zero =>
      rw [negativeZetaTheta_coeff_zero, negativeRealJetZeta_coeff_zero]
    | succ k =>
      let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      change PowerSeries.coeff (m : ℕ) _ = PowerSeries.coeff (m : ℕ) _
      rw [negativeZetaTheta_coeff_eq_jet C hC m, negativeRealJetZeta_coeff_pos]
  have h2 : negativeZetaTheta C hC =
      PowerSeries.map (localizedXi.comp remark_3_5_involutionLoc.toRingHom)
        (dihedralJetZeta C) := by
    change PowerSeries.map (XiLoc.comp remark_3_5_involutionLoc.toRingHom)
        (dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hC) = _
    rw [dihedralZeta_Theta_eq_dihedralJetZeta C hC, Proposition316.XiLoc_eq_localizedXi]
    rfl
  exact ⟨h1, h2⟩

/-- **Section 3.4 (`Z^{-1}(T)` for a smooth real germ, coefficient form)**:
for a smooth real germ `g : SmoothGerm` presented by a certified chart `hP : PresentsGerm g C`,
the `m`-th coefficient of `Z^{-1}(T)` in `K RVar[[𝔸]⁻¹]` equals `[𝒳_m^{-1}] [𝔸]^{-m · g.dim}`. -/
theorem PresentsGerm.negativeZetaTheta_coeff_eq_jet {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (negativeZetaTheta C hP.etaleAtOrigin) =
      algebraMap KRVar RealAffineLocalization
          (XiR (Variety.cls (negativeJetVarietyReal C m))) *
        ((realAffineUnit ^ (-((m : ℕ) * g.dim : ℤ)) : RealAffineLocalizationˣ) :
          RealAffineLocalization) := by
  rw [← hP.dim_eq]
  exact Section3.negativeZetaTheta_coeff_eq_jet C hP.etaleAtOrigin m

/-- **Section 3.4 (`Z^{-1}(T)` for a smooth real germ, series form)**:
for a smooth real germ `g : SmoothGerm` presented by a certified chart `hP : PresentsGerm g C`,
`Z^{-1}(T)` equals `negativeRealJetZeta C` and is obtained from `dihedralJetZeta C` via the
Remark 3.5 involution followed by `Ξ`. -/
theorem PresentsGerm.negativeZetaTheta_eq_negativeRealJetZeta {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) :
    negativeZetaTheta C hP.etaleAtOrigin = negativeRealJetZeta C ∧
      negativeZetaTheta C hP.etaleAtOrigin =
        PowerSeries.map (localizedXi.comp remark_3_5_involutionLoc.toRingHom)
          (dihedralJetZeta C) :=
  Section3.negativeZetaTheta_eq_negativeRealJetZeta C hP.etaleAtOrigin

end MotivicMilnor.Section3
