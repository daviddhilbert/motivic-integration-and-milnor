import «section 2».AlgebraicEnvelope
import «section 6».SpecialCovariant
import «section 8».ClosedStatements
import FubiniTheorems.Decomposition.VFFieldContext
import FubiniTheorems.Decomposition.VFFieldGammaNames
import Section9.HenselianRingTransport

/-!
# Section 2 · Standing setting and parameter ground

Formalization of the opening paragraph of Section 2 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

This file bundles these standing hypotheses into `PaperGround M`, provides the accessors needed to
invoke the Forey–Yin results in `diamond_integral` and `fubini_theorems`, proves the consequences
stated in the paragraph (nontriviality of `Γ(S)`, surjectivity of `rv` in `S`, and henselianity of
the underlying valued field of `S` via `DiamondIntegral.Section2.lemma_2_11`), and constructs an
inhabitant `PaperGround N` for the concrete Puiseux ambient model `N` over `ℂ((t))` of
`DiamondIntegral.Section8.Closed`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5

namespace MotivicMilnor.Section2

/-! ### Standing setting of Section 2 -/

/-- The standing setting of Section 2 of Fichou–Yin: a sufficiently saturated, strongly
homogeneous model `M` of `ACVF₀₀` in the canonical totalization, together with a small
VF-generated substructure `S` whose value group `Γ(S)` is nontrivial and equals the value group of
the underlying field `VF(S)` (with no extra named value-group parameters), a compatible valued-field
presentation `(G, v)` on `VF M`, and definable closedness `dcl S = S`. -/
structure PaperGround (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF] where
  /-- The underlying `ACVF₀₀` model, saturation and homogeneity cardinal `κ`, small VF-generated
  substructure `S = context.real` with field base `context.fieldBase`, and value subgroup
  `context.gamma`. -/
  context : GammaGroundContext M
  /-- The named value subgroup `context.gamma` is exactly the value group `Γ(S)` of the parameter
  field `VF(S)`, rather than a larger subgroup of extra named values. -/
  gamma_eq : context.gamma = vfFieldGamma context.fieldBase.field
  /-- Witness that the `LRV`-structure on `M` is the canonical totalization. -/
  canonical : CanonicalStructure.IsCanonical (M := M)
  /-- Value group with zero for a compatible valuation on `VF M`. -/
  G : Type
  /-- Linear ordered commutative group with zero structure on `G`. -/
  [gOrder : LinearOrderedCommGroupWithZero G]
  /-- Valued structure on `VF M` with value group `G`. -/
  [valued : Valued (VF M) G]
  /-- Compatibility of the valuation `Valued.v` with the language's divisibility predicate. -/
  hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y
  /-- Definable closedness of the parameter substructure: `dcl S = S`. -/
  dcl_closed : definableClosure (context.real : Set M) = (context.real : Set M)

attribute [instance] PaperGround.gOrder

namespace PaperGround

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Accessors for Forey–Yin declarations -/

/-- The compatible valuation on `VF M` carried by the standing setting `P`. -/
abbrev v (P : PaperGround M) : Valuation (VF M) P.G := @Valued.v (VF M) _ P.G P.gOrder P.valued

/-- The fixed parameter substructure `S` of the ambient model `U = M`. -/
abbrev S (P : PaperGround M) : LRV.Substructure M := P.context.real

/-- The saturation and strong-homogeneity cardinal `κ` of the ambient model `U = M`. -/
abbrev κ (P : PaperGround M) : Cardinal := P.context.κ

/-- Witness that the ambient model `U = M` satisfies `ACVF₀₀`. -/
theorem h00 (P : PaperGround M) : M ⊨ Axioms.ACVF00 := P.context.model00

/-- Witness that the ambient model `U = M` has the canonical `LRV`-structure. -/
theorem hc (P : PaperGround M) : CanonicalStructure.IsCanonical (M := M) := P.canonical

/-- Uncountability of the saturation cardinal `κ` (`ℵ₀ < κ`). -/
theorem hκ (P : PaperGround M) : Cardinal.aleph0 < P.κ := P.context.uncountable

/-- `κ`-saturation of the ambient model `U = M`. -/
theorem hs (P : PaperGround M) : Saturated M P.κ := P.context.saturated

/-- Strong `κ`-homogeneity of the ambient model `U = M`. -/
theorem homogeneous (P : PaperGround M) : StronglyHomogeneous M P.κ := P.context.homogeneous

/-- Smallness of the parameter space `S` relative to the saturation cardinal `κ`. -/
theorem hsmall (P : PaperGround M) : Cardinal.mk (P.S : Set M) < P.κ := P.context.small_real

/-- The VF-generated field base presentation of `S`, as used in Forey–Yin Section 2 and 7. -/
abbrev B₀ (P : PaperGround M) : VFGeneratedFieldBase P.S := P.context.fieldBase

/-- The underlying valued field `VF(S)` of the parameter substructure `S`. -/
abbrev field (P : PaperGround M) : Subfield (VF M) := P.B₀.field

/-- The value group `Γ(S)` of the parameter substructure `S`. -/
abbrev gamma (P : PaperGround M) : Subgroup (Values.Gamma (M := M)) := P.context.gamma

/-- The empty-`Γ` parameter base presentation `B₀ = (S, ∅)` (matching `BT` in
`diamond_integral/section 7`). -/
abbrev BT (P : PaperGround M) : ParameterBase M := ⟨(P.S : Set M), ∅⟩

/-- The `Γ`-ground parameter base presentation `B_Γ = (S, Γ(S))` (`GammaGroundContext.base`). -/
abbrev B_Γ (P : PaperGround M) : ParameterBase M := P.context.base

/-- Characteristic zero of the ambient valued field `VF M`, derived from `M ⊨ ACVF₀₀`. -/
theorem charZero (P : PaperGround M) : CharZero (VF M) :=
  DiamondIntegral.Section6.vf_charZero_of_model00 P.h00

/-- States that the parameter substructure `P.S` satisfies `VFGenerated P.S`. -/
theorem vfGenerated (P : PaperGround M) : VFGenerated P.S :=
  P.context.real_vfGenerated

/-- The substructure `S` coincides with `vfFieldSubstructure` of its underlying VF subfield. -/
theorem real_eq_vfFieldSubstructure (P : PaperGround M) :
    P.S = vfFieldSubstructure P.canonical P.field := by
  apply SetLike.coe_injective
  ext x
  change x ∈ (P.S : Set M) ↔ x ∈ vfFieldCarrier P.field
  rcases TypedModelMap.sort_cover (M := M) x with hVF | hRV
  · exact (P.B₀.mem_iff ⟨x, hVF⟩).symm.trans (vfFieldCarrier_vf P.field ⟨x, hVF⟩).symm
  · constructor
    · intro hx
      obtain ⟨a, ha⟩ := P.B₀.rv_lift x hx hRV
      exact (vfFieldCarrier_rv P.field ⟨x, hRV⟩).mpr ⟨a.val, a.property, Subtype.ext ha⟩
    · intro hx
      obtain ⟨a, ha, hax⟩ := (vfFieldCarrier_rv P.field ⟨x, hRV⟩).mp hx
      have haS : a.val ∈ P.S := (P.B₀.mem_iff a).mp ha
      have hrvS : iRv a.val ∈ P.S :=
        P.S.fun_mem Fn.rvMap ![a.val] (by intro i; fin_cases i; exact haS)
      have hx_eq : iRv a.val = x := congrArg Subtype.val hax
      exact hx_eq ▸ hrvS

/-- Every element of `Γ(S)` is definable over the real parameter base `(S, ∅)`, since `Γ(S)` is
precisely the value group of `VF(S)` with no extra value-group names. -/
theorem gamma_names (P : PaperGround M) :
    ∀ γ ∈ P.B_Γ.gamma, GammaParameters.GammaDefinableClosureAtBase P.BT γ := by
  intro γ hγ
  have hγ' : γ ∈ vfFieldGamma P.field := P.gamma_eq ▸ hγ
  exact vfFieldGamma_names P.BT P.field
    (fun x hx => definableClosureAt_of_mem ((P.B₀.mem_iff x).mp hx) x.property) γ hγ'

/-- Nontriviality of definable `Γ`-values over `B₀ = (S, ∅)`, as required by Forey–Yin
Theorem 7.26 and Corollary 7.27. -/
theorem hΓ (P : PaperGround M) :
    NontrivialDefinableGamma (⟨(P.S : Set M), ∅⟩ : ParameterBase M) := by
  obtain ⟨γ, hγ⟩ := P.context.nontrivial_gamma
  have h1 : (1 : Values.Gamma (M := M)) ∈ P.B_Γ.gamma := P.context.gamma.one_mem
  exact ⟨γ.val, 1, P.gamma_names γ.val γ.property, P.gamma_names 1 h1, hγ⟩

/-- Existence of a nonzero element of `VF(S)` with valuation `≠ 1` in `G`, as required by
Forey–Yin Lemma 2.11, Theorem 7.26, and Corollary 7.27. -/
theorem hntB (P : PaperGround M) : ∃ x : P.B₀.field, x ≠ 0 ∧ P.v x.val ≠ 1 := by
  obtain ⟨γ, hne⟩ := P.context.nontrivial_gamma
  have hγ' : γ.val ∈ vfFieldGamma P.field := P.gamma_eq ▸ γ.property
  obtain ⟨u, hu⟩ := hγ'
  refine ⟨(u : P.B₀.field), u.ne_zero, fun hv1 => hne ?_⟩
  rw [← hu]
  apply Subtype.ext
  rw [vfFieldGammaMap_val]
  have hveq : P.v ((u : P.B₀.field) : VF M) = P.v (1 : VF M) := by
    rw [hv1, map_one]
  exact ((vfValue_eq_iff P.v P.hv ((u : P.B₀.field) : VF M) 1).mpr hveq).trans
    Values.vf_value_one

/-! ### Consequences stated in the opening paragraph of Section 2 -/

/-- Non-identity witness in the value group `vfFieldGamma P.field` (`Γ(S)`), derived from the
standing assumption on `P.context`. -/
theorem gamma_nontrivial (P : PaperGround M) : ∃ γ ∈ vfFieldGamma P.field, γ ≠ 1 := by
  obtain ⟨γ, hγ, hne⟩ := P.context.nontrivial_values
  exact ⟨γ, P.gamma_eq ▸ hγ, hne⟩

/-- Mathlib `Nontrivial` instance for the value subgroup `vfFieldGamma P.field` (`Γ(S)`),
derived from the standing assumption that `P.context` has nontrivial value group. -/
theorem nontrivial_gamma (P : PaperGround M) : Nontrivial (vfFieldGamma P.field) := by
  obtain ⟨γ, hγ, hne⟩ := P.gamma_nontrivial
  exact ⟨⟨⟨γ, hγ⟩, 1, fun h => hne (congrArg Subtype.val h)⟩⟩

/-- Surjectivity of `rv` on `S` ([Forey–Yin, Lemma 2.11]): every `RV`-sort element `t` in `P.S`
(including `rv(0)`) equals `rv M a` for some `a : VF M` with `a.val ∈ P.S`. -/
theorem rv_surjective_in_S (P : PaperGround M) (t : RVInfinity M) (ht : t.val ∈ P.S) :
    ∃ a : VF M, a.val ∈ P.S ∧ rv M a = t := by
  obtain ⟨a, ha⟩ := P.B₀.rv_lift t.val ht t.property
  exact ⟨a.val, (P.B₀.mem_iff a.val).mp a.property, Subtype.ext ha⟩

/-- Field-subtype form of `rv`-surjectivity on `S` ([Forey–Yin, Lemma 2.11]): every element
`t : RVInfinity M` belonging to `P.S` arises as `rv M a.val` for some `a : P.field`. -/
theorem rv_surjective_in_field (P : PaperGround M) (t : RVInfinity M) (ht : t.val ∈ P.S) :
    ∃ a : P.field, rv M a.val = t := by
  obtain ⟨a, ha⟩ := P.B₀.rv_lift t.val ht t.property
  exact ⟨a, Subtype.ext ha⟩

/-- By [Forey–Yin, Lemma 2.11], `dcl S = S` implies that the valuation subring
`(P.v.comap P.field.subtype).valuationSubring` of `P.field` is a `HenselianLocalRing` (proved via
`DiamondIntegral.Section2.lemma_2_11`). -/
theorem henselian (P : PaperGround M) :
    HenselianLocalRing (P.v.comap P.field.subtype).valuationSubring :=
  (DiamondIntegral.Section2.lemma_2_11 P.v P.hv P.canonical P.h00 P.S P.B₀ P.hntB).mp P.dcl_closed

end PaperGround

/-! ### Inhabitedness for the concrete Puiseux ambient over `ℂ((t))` -/

section PuiseuxInhabited

open HahnSeries
open DiamondIntegral.Section5.PuiseuxOriginal

/-- The formal power series ring `K⟦X⟧` over a field `K` is a henselian local ring (as it is
`(X)`-adically complete and its maximal ideal is `(X)`). This provides henselianity of the
valuation ring of the parameter space `ℂ((t))` mentioned in the opening paragraph of Section 2. -/
theorem powerSeries_henselianLocalRing (K : Type*) [Field K] :
    HenselianLocalRing (PowerSeries K) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have hring : HenselianRing (PowerSeries K) (IsLocalRing.maximalIdeal (PowerSeries K)) :=
    inferInstance
  exact
    { toIsLocalRing := inferInstance
      is_henselian := fun f hf a₀ hfa hu =>
        hring.is_henselian f hf a₀ hfa (hu.map (Ideal.Quotient.mk _)) }

/-- An elementary `LRV`-embedding preserves the valuation divisibility predicate `VFValued.predV`
on the valued field sort (used to transport the valuation of `ℂ((t))` into the saturated Puiseux
ambient model). -/
theorem elementaryVFFieldHom_predV {M N : Type} [LRV.Structure M] [LRV.Structure N]
    [M ⊨ Axioms.ACVF] [N ⊨ Axioms.ACVF] (e : M ↪ₑ[LRV] N) (a b : VF M) :
    VFValued.predV (elementaryVFFieldHom e a) (elementaryVFFieldHom e b) ↔
      VFValued.predV a b := by
  have hrel := e.map_rel Rel.rvLe ![(CanonicalRV.encodedRv b).val, (CanonicalRV.encodedRv a).val]
  have hcomp :
      e ∘ (![(CanonicalRV.encodedRv b).val, (CanonicalRV.encodedRv a).val] : Fin 2 → M) =
        ![(CanonicalRV.encodedRv (elementaryVFFieldHom e b)).val,
          (CanonicalRV.encodedRv (elementaryVFFieldHom e a)).val] := by
    funext i
    fin_cases i
    · exact congrArg Subtype.val (elementaryVFFieldHom_rv e b)
    · exact congrArg Subtype.val (elementaryVFFieldHom_rv e a)
  rw [hcomp] at hrel
  exact hrel

/-- The canonical embedding of the Laurent series field `ℂ((t)) = HahnSeries ℤ ℂ` into the valued
field sort of a Puiseux ambient `P`. -/
def ambientLaurentHom (P : PuiseuxAmbient) : HahnSeries ℤ ℂ →+* VF P.N :=
  (ambientPuiseuxFieldHom P.e).comp (laurentToPuiseux (k := ℂ) (n := 1) (by omega))

/-- Every Laurent series in `ℂ((t))` maps into `ambientLaurentSubfield P.e`. -/
theorem ambientLaurentHom_mem (P : PuiseuxAmbient) (f : HahnSeries ℤ ℂ) :
    ambientLaurentHom P f ∈ ambientLaurentSubfield P.e :=
  (Subfield.mem_map (f := ambientPuiseuxFieldHom P.e)).mpr
    ⟨laurentToPuiseux (k := ℂ) (n := 1) (by omega) f, ⟨f, rfl⟩, rfl⟩

/-- Under any valuation on a Puiseux ambient `P` compatible with the language, an element of
`ℂ((t))` lies in the valuation ring iff all its negative-degree coefficients vanish. -/
theorem ambientLaurentHom_val_le_one_iff (P : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF P.N) G)
    (hv : ∀ x y : VF P.N, VFValued.predV x y ↔ v x ≤ v y)
    (f : HahnSeries ℤ ℂ) :
    v (ambientLaurentHom P f) ≤ 1 ↔ ∀ z : ℤ, z < 0 → f.coeff z = 0 := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  let p : DiamondIntegral.Section5.PuiseuxSeries ℂ :=
    laurentToPuiseux (k := ℂ) (n := 1) (by omega) f
  have h1 : v (ambientLaurentHom P f) ≤ 1 ↔ VFValued.predV (ambientLaurentHom P f) 1 := by
    rw [← map_one v, hv]
  have h2 : VFValued.predV (ambientLaurentHom P f) 1 ↔
      VFValued.predV (taggedFieldEquiv.symm p) (1 : VF Carrier) := by
    have h1eq : (1 : VF P.N) = elementaryVFFieldHom P.e (1 : VF Carrier) :=
      (map_one (elementaryVFFieldHom P.e)).symm
    rw [h1eq]
    exact elementaryVFFieldHom_predV P.e (taggedFieldEquiv.symm p) 1
  have h3 : VFValued.predV (taggedFieldEquiv.symm p) (1 : VF Carrier) ↔
      puiseuxValuation ℂ p ≤ 1 := by
    have htag := taggedFieldEquiv_valuation (taggedFieldEquiv.symm p) (1 : VF Carrier)
    simpa only [RingEquiv.apply_symm_apply, map_one] using htag
  have h4 : puiseuxValuation ℂ p ≤ 1 ↔ (0 : WithTop ℚ) ≤ (p : HahnSeries ℚ ℂ).orderTop := Iff.rfl
  have h5 : (0 : WithTop ℚ) ≤ (p : HahnSeries ℚ ℂ).orderTop ↔
      ∀ q : ℚ, q < 0 → (p : HahnSeries ℚ ℂ).coeff q = 0 := by
    constructor
    · intro hle q hq
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hq) hle
    · intro hq
      by_cases hp0 : (p : HahnSeries ℚ ℂ) = 0
      · rw [hp0, HahnSeries.orderTop_zero]
        exact le_top
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hp0, ← WithTop.coe_zero, WithTop.coe_le_coe]
        by_contra hlt
        exact HahnSeries.leadingCoeff_ne_zero.mpr hp0
          (HahnSeries.leadingCoeff_eq.trans (hq _ (not_le.mp hlt)))
  have h6 : (∀ q : ℚ, q < 0 → (p : HahnSeries ℚ ℂ).coeff q = 0) ↔
      ∀ z : ℤ, z < 0 → f.coeff z = 0 := by
    constructor
    · intro hq z hz
      have hqz : rationalExponentMap 1 z < 0 := by
        change (z : ℚ) / (1 : ℕ) < 0
        simpa using (Int.cast_lt (R := ℚ)).mpr hz
      have hcoeff : (p : HahnSeries ℚ ℂ).coeff (rationalExponentMap 1 z) = f.coeff z :=
        HahnSeries.embDomain_coeff
      rw [← hcoeff]
      exact hq _ hqz
    · intro hz q hq
      by_cases hmem : q ∈ Set.range (rationalExponentMap 1)
      · obtain ⟨z, rfl⟩ := hmem
        have hcoeff : (p : HahnSeries ℚ ℂ).coeff (rationalExponentMap 1 z) = f.coeff z :=
          HahnSeries.embDomain_coeff
        rw [hcoeff]
        apply hz
        have hqz : (z : ℚ) / (1 : ℕ) < 0 := hq
        simp only [Nat.cast_one, div_one] at hqz
        exact (Int.cast_lt (R := ℚ)).mp hqz
      · exact HahnSeries.embDomain_of_notMem_range hmem
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- Ring isomorphism between `ℂ⟦t⟧` (`PowerSeries ℂ`) and the valuation ring of the embedded
Laurent field `ℂ((t))` inside a Puiseux ambient `P`. -/
def powerSeriesEquivAmbientValuationRing (P : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF P.N) G)
    (hv : ∀ x y : VF P.N, VFValued.predV x y ↔ v x ≤ v y) :
    PowerSeries ℂ ≃+* (v.comap (ambientLaurentSubfield P.e).subtype).valuationSubring := by
  let ψ : PowerSeries ℂ →+* (v.comap (ambientLaurentSubfield P.e).subtype).valuationSubring :=
    { toFun := fun F =>
        ⟨⟨ambientLaurentHom P (HahnSeries.ofPowerSeries ℤ ℂ F),
            ambientLaurentHom_mem P _⟩, by
          change v (ambientLaurentHom P (HahnSeries.ofPowerSeries ℤ ℂ F)) ≤ 1
          rw [ambientLaurentHom_val_le_one_iff P v hv]
          intro z hz
          apply HahnSeries.embDomain_of_notMem_range
          rintro ⟨n, hn⟩
          have : (0 : ℤ) ≤ z := hn ▸ Int.natCast_nonneg n
          exact not_lt_of_ge this hz⟩
      map_zero' := by
        apply Subtype.ext; apply Subtype.ext
        simp only [map_zero]
        rfl
      map_one' := by
        apply Subtype.ext; apply Subtype.ext
        simp only [map_one]
        rfl
      map_add' := fun F₁ F₂ => by
        apply Subtype.ext; apply Subtype.ext
        simp only [map_add]
        rfl
      map_mul' := fun F₁ F₂ => by
        apply Subtype.ext; apply Subtype.ext
        simp only [map_mul]
        rfl }
  refine RingEquiv.ofBijective ψ ⟨?_, ?_⟩
  · intro F₁ F₂ h
    have hval : ambientLaurentHom P (HahnSeries.ofPowerSeries ℤ ℂ F₁) =
        ambientLaurentHom P (HahnSeries.ofPowerSeries ℤ ℂ F₂) :=
      congrArg (fun x => x.val.val) h
    exact HahnSeries.ofPowerSeries_injective ((ambientLaurentHom P).injective hval)
  · rintro ⟨⟨x, hx⟩, hvx⟩
    obtain ⟨g, ⟨f, rfl⟩, rfl⟩ := (Subfield.mem_map (f := ambientPuiseuxFieldHom P.e)).mp hx
    have hneg : ∀ z : ℤ, z < 0 → f.coeff z = 0 :=
      (ambientLaurentHom_val_le_one_iff P v hv f).mp hvx
    let F : PowerSeries ℂ := PowerSeries.mk fun n : ℕ => f.coeff n
    have hFf : HahnSeries.ofPowerSeries ℤ ℂ F = f := by
      ext z
      cases z with
      | ofNat n =>
        change (HahnSeries.ofPowerSeries ℤ ℂ F).coeff (n : ℤ) = f.coeff (n : ℤ)
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      | negSucc n =>
        rw [hneg (Int.negSucc n) (Int.negSucc_lt_zero n)]
        apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨m, hm⟩
        exact (Int.negSucc_lt_zero n).not_ge (hm ▸ Int.natCast_nonneg m)
    refine ⟨F, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (ambientLaurentHom P) hFf

/-- The valuation ring of the embedded Laurent field `ℂ((t))` in any Puiseux ambient `P` is a
henselian local ring (transported from `PowerSeries ℂ`). -/
theorem ambientLaurent_henselian (P : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF P.N) G)
    (hv : ∀ x y : VF P.N, VFValued.predV x y ↔ v x ≤ v y) :
    HenselianLocalRing (v.comap (ambientLaurentSubfield P.e).subtype).valuationSubring := by
  let _ : HenselianLocalRing (PowerSeries ℂ) := powerSeries_henselianLocalRing ℂ
  exact SpecialTransformations.Section9.henselian_of_ringEquiv
    (powerSeriesEquivAmbientValuationRing P v hv)

/-- The embedded Laurent field `ℂ((t))` inside a Puiseux ambient `P` has an element of valuation
`≠ 1` under any compatible valuation `v`. -/
theorem ambientLaurent_nontrivial_val (P : PuiseuxAmbient)
    {G : Type} [LinearOrderedCommGroupWithZero G]
    (v : Valuation (VF P.N) G)
    (hv : ∀ x y : VF P.N, VFValued.predV x y ↔ v x ≤ v y) :
    ∃ a : ambientLaurentSubfield P.e, a ≠ 0 ∧ v a.val ≠ 1 := by
  obtain ⟨u, hu⟩ := ambientLaurent_nontrivial P.e
  refine ⟨(u : ambientLaurentSubfield P.e), u.ne_zero, fun h1 => hu ?_⟩
  apply Subtype.ext
  rw [vfFieldGammaMap_val]
  have hveq : v ((u : ambientLaurentSubfield P.e) : VF P.N) = v (1 : VF P.N) := by
    rw [h1, map_one]
  exact ((vfValue_eq_iff v hv ((u : ambientLaurentSubfield P.e) : VF P.N) 1).mpr hveq).trans
    Values.vf_value_one

/-- Definable closedness of the parameter substructure `ℂ((t))` inside any Puiseux ambient `P`
(part of verifying the standing assumptions for the Laurent-series parameter space), derived from
henselianity of `ℂ⟦t⟧` via `DiamondIntegral.Section2.lemma_2_11`. -/
theorem ambientLaurent_dcl_closed (P : PuiseuxAmbient) :
    definableClosure (vfFieldSubstructure P.hc (ambientLaurentSubfield P.e) : Set P.N) =
      (vfFieldSubstructure P.hc (ambientLaurentSubfield P.e) : Set P.N) :=
  (DiamondIntegral.Section2.lemma_2_11 Values.presentationValuation Values.presentation_compatible
      P.hc P.G.model00 (vfFieldSubstructure P.hc (ambientLaurentSubfield P.e))
      (vfFieldSubstructureBase P.hc (ambientLaurentSubfield P.e))
      (ambientLaurent_nontrivial_val P Values.presentationValuation
        Values.presentation_compatible)).mpr
    (ambientLaurent_henselian P Values.presentationValuation Values.presentation_compatible)

/-- Smallness of `ambientLaurentSubfield P.e` relative to `P.G.κ` in any Puiseux ambient `P`. -/
theorem ambientLaurent_small_of_ambient (P : PuiseuxAmbient) :
    Cardinal.mk (ambientLaurentSubfield P.e) < P.G.κ := by
  let f : ambientLaurentSubfield P.e → P.G.real := fun x =>
    ⟨x.val.val, by
      have hx : x.val.val ∈ (vfFieldSubstructure P.hc (ambientLaurentSubfield P.e) : Set P.N) :=
        (vfFieldCarrier_vf (ambientLaurentSubfield P.e) x.val).mpr x.property
      rw [ambientLaurent_carrier P.e P.hc] at hx
      change x.val.val ∈ P.G.base.real
      rw [P.hB]
      exact hx⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (Subtype.ext (congrArg (fun z : P.G.real => z.val) hab))
  exact (Cardinal.mk_le_of_injective hf).trans_lt P.G.small_real

/-- Instantiation of the Section 2 standing setting `PaperGround` in any Puiseux ambient `P` over
`ℂ((t))`, using `vfFieldContext` so that the named value group is precisely `Γ(ℂ((t)))` and
deriving `dcl S = S` from henselianity of `ℂ⟦t⟧` via `lemma_2_11`. -/
def puiseuxPaperGround (P : PuiseuxAmbient) : PaperGround P.N where
  context := vfFieldContext P.G P.hc (ambientLaurentSubfield P.e)
    (ambientLaurent_small_of_ambient P) (ambientLaurent_nontrivial P.e)
  gamma_eq := rfl
  canonical := P.hc
  G := Values.presentationType (M := P.N)
  gOrder := Values.presentationOrder
  valued := Valued.mk' Values.presentationValuation
  hv := Values.presentation_compatible
  dcl_closed := ambientLaurent_dcl_closed P

/-- The parameter substructure of `puiseuxPaperGround P` agrees with `P.G.real` (the embedded
Laurent parameter space `ℂ((t))`). -/
theorem puiseuxPaperGround_S_eq (P : PuiseuxAmbient) :
    (puiseuxPaperGround P).S = P.G.real := by
  apply SetLike.coe_injective
  exact (ambientLaurent_carrier P.e P.hc).trans P.hB.symm

/-- The concrete Section 2 standing setting for the fixed Puiseux ambient model
`DiamondIntegral.Section8.Closed.ambient.N` over `ℂ((t))`. -/
def closedPuiseuxPaperGround : PaperGround DiamondIntegral.Section8.Closed.ambient.N :=
  puiseuxPaperGround DiamondIntegral.Section8.Closed.ambient

/-- Non-vacuity of `PaperGround`: the concrete Puiseux ambient model
`DiamondIntegral.Section8.Closed.ambient.N` over `ℂ((t))` satisfies all standing assumptions of
Section 2. -/
theorem closedPuiseuxPaperGround_nonempty :
    Nonempty (PaperGround DiamondIntegral.Section8.Closed.ambient.N) :=
  ⟨closedPuiseuxPaperGround⟩

/-- `Nonempty` instance witnessing that `PaperGround` is inhabited for the concrete Puiseux ambient
model `DiamondIntegral.Section8.Closed.ambient.N` of `ClosedStatements.lean`. -/
instance : Nonempty (PaperGround DiamondIntegral.Section8.Closed.ambient.N) :=
  closedPuiseuxPaperGround_nonempty

end PuiseuxInhabited

end MotivicMilnor.Section2
