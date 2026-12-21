import MilnorSection3.KummerReal
import MilnorSection3.Zeta.RealLattice
import FubiniTheorems.Decomposition.GammaRVSetObjects

/-!
# Section 3 · The finite-level residue categories

An object of `RES_m` over `ℝ((t))` has all its nonzero coordinate values in `m⁻¹ℤ`.
This is equivalent to triviality of the level-`m` Galois kernel on its `puC`-points.
The residue lines of integral and nonintegral value are distinguished by the same action.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "P" => DiamondIntegral.Section8.Closed.ambient
local notation "K" => closedRealLaurentKummerGround
local notation "π" => uniformizerValue P
local notation "RVₐ" => CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N

namespace RealRESm

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-- The coordinate valuation criterion on a raw RV set; RV zero imposes no restriction. -/
def onLattice {n : ℕ} (m : ℕ+) (U : Set (Fin n → RVₐ)) : Prop :=
  ∀ u ∈ U, ∀ i, InLattice π m (codeValue (u i).val)

theorem levelRoots_proj (m : ℕ+) :
    deltaHatInl (Galois.levelRoots m) ∈ (deltaHatProj m).ker := by
  change deltaHatProj m (deltaHatInl (Galois.levelRoots m)) = 1
  rw [deltaHatProj_inl, show muHatProj m (Galois.levelRoots m) = 1 from
    Subtype.ext (Galois.levelRoots_level m), map_one]

theorem kernel_eq_inl {m : ℕ+} {g : deltaHat} (hg : g ∈ (deltaHatProj m).ker) :
    ∃ σ : muHat, g = deltaHatInl σ ∧ muHatProj m σ = 1 := by
  have h : deltaHatProj m g = 1 := hg
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
  · exact ⟨σ, rfl, congrArg (fun d : deltaN m => d.left) h⟩
  · rw [map_mul, deltaHatProj_inl, deltaHatProj_conj] at h
    have hr : Complex.conjAe = 1 := by
      have hr := congrArg (fun d : deltaN m => d.right) h
      change (1 : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = 1 at hr
      rwa [one_mul] at hr
    exact (Dihedral.complexConjAe_ne_one hr).elim

theorem rvAction_eq_self_of_proj (m : ℕ+) (σ : muHat) (hσ : muHatProj m σ = 1)
    (r : RV) (hr : InLattice π m (codeValue ((P).e (Sum.inr r)))) : rvAction σ r = r := by
  cases r with
  | none => rfl
  | some t =>
    obtain ⟨a, ha⟩ := (Galois.levelRoots_fixes_iff m t).mp
      ((Galois.inLattice_iff_fixed P m t).mp hr)
    have hχ : compatibleRootCharacter σ t.1 = 1 := by
      rw [← ofAdd_toAdd t.1, ha, compatibleRootCharacter_fraction]
      rw [show σ.val m = 1 from congrArg Subtype.val hσ, one_zpow]
    simp [Galois.rvAction_some, hχ]

theorem rvEquiv_val (r : RV) :
    (RealGround.ambientComplexPuiseuxRVEquiv P r).val.val = (P).e (Sum.inr r) := by
  obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
  rw [RealGround.ambientComplexPuiseuxRVEquiv_rvOfField, ambientPuiseux_rv_val]

theorem deltaHatRVAction_inl_val (σ : muHat) (r : RV) :
    (deltaHatRVAction (deltaHatInl σ) (RealGround.ambientComplexPuiseuxRVEquiv P r)).val.val =
      (P).e (Sum.inr (rvAction σ r)) := by
  rw [deltaHatRVAction, KummerReal.ambientDeltaHatRVAction, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [KummerReal.ambientDeltaHatRVPerm_val, KummerReal.deltaHatLanguageEquiv_inl]
  rfl

theorem rv_fixed_iff_lattice (m : ℕ+)
    (u : vfFieldRVImage (ambientComplexPuiseuxSubfield P)) :
    (∀ g ∈ (deltaHatProj m).ker, deltaHatRVAction g u = u) ↔
      InLattice π m (codeValue u.val.val) := by
  obtain ⟨r, rfl⟩ := (RealGround.ambientComplexPuiseuxRVEquiv P).surjective u
  rw [rvEquiv_val]
  constructor
  · intro h
    have hf := congrArg (fun v : vfFieldRVImage (ambientComplexPuiseuxSubfield P) => v.val.val)
      (h _ (levelRoots_proj m))
    rw [deltaHatRVAction_inl_val, rvEquiv_val] at hf
    have hr := Sum.inr_injective ((P).e.injective hf)
    change InLattice _ _ _
    rw [← RealLattice.tGamma_eq]
    exact (RealLattice.inLattice_iff_fixed P m r).mpr hr
  · intro h g hg
    obtain ⟨σ, rfl, hσ⟩ := kernel_eq_inl hg
    apply Subtype.ext
    apply Subtype.ext
    rw [deltaHatRVAction_inl_val, rvEquiv_val, rvAction_eq_self_of_proj m σ hσ r h]

theorem tuple_fixed_iff_lattice {n : ℕ} (m : ℕ+)
    (u : closedComplexPuiseuxTraceSubstructure.rvPoints n) :
    (∀ g ∈ (deltaHatProj m).ker, g • u = u) ↔
      ∀ i, InLattice π m (codeValue (u.val i).val) := by
  constructor
  · intro h i
    apply (rv_fixed_iff_lattice m
      ⟨u.val i, (vfFieldCarrier_rv _ _).mp (u.property i)⟩).mp
    intro g hg
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val (h g hg)) i
  · intro h g hg
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val
      ((rv_fixed_iff_lattice m ⟨u.val i, (vfFieldCarrier_rv _ _).mp (u.property i)⟩).mpr (h i) g hg)

theorem codeValue_zero_rv : codeValue (0 : RVₐ).val = 1 := by
  rw [RVOperations.zero_val]
  exact dite_eq_right (fun h => h.2 rfl)

theorem codeValue_eq_of_vrv (u : RVₐ) {γ : Values.Gamma (M := (P).N)}
    (h : Values.vrv u = γ.val) : codeValue u.val = γ := by
  have hz : NonzeroRV u.val := ⟨u.property, fun hz =>
    γ.property (h.symm.trans ((Values.vrv_eq_infinity_iff u).mpr hz))⟩
  rw [codeValue, dite_eq_left hz]
  exact Subtype.ext h

theorem codeValue_of_valueLine {q : ℚ} {u : RVₐ} (hu : u ∈ valueLineSet K q) (hz : u ≠ 0) :
    codeValue u.val = qpow π q := by
  rw [← RealLattice.rationalValue_eq_qpow P]
  exact codeValue_eq_of_vrv u (hu.resolve_left hz)

theorem exists_puCPoint {n : ℕ} {U : Set (Fin n → RVₐ)}
    (hU : (rawRVSpace n).Definable ((K).S : Set (P).N) U) (hne : U.Nonempty) :
    (puCPoints U).Nonempty := by
  let V := (rawRVSpace (M := (P).N) n).preimage U
  have hV : DefinableOverBase ⟨((K).S : Set (P).N), ∅⟩ (fun _ : Fin n => .rv) V := by
    rw [GammaParameters.base_empty_iff, definableOver_iff_normalized_raw,
      SpecialTransformations.Section8.normalize_eq_of_isCanonical (P).hc]
    refine ⟨hU, ?_⟩
    rintro z ⟨hz, _⟩ i
    have he : ((rawRVSpace n).decode ⟨z, hz⟩ i).val = z i :=
      congrFun (rvValues_decode ⟨z, hz⟩) i
    exact he ▸ ((rawRVSpace n).decode ⟨z, hz⟩ i).property
  obtain ⟨u, hu⟩ := hne
  have hz : rvValues u ∈ V := ⟨⟨u, rfl⟩, by rwa [decode_rvValues]⟩
  obtain ⟨z, hz, hzU⟩ := DiamondIntegral.Section8.Hm.exists_concrete_point P
    (RealLattice.toComplex P (hV.mono Set.Subset.rfl (Set.empty_subset _))) ⟨_, hz⟩
  refine ⟨(rawRVSpace n).decode ⟨(P).e ∘ z, hz⟩, hzU, fun i => ?_⟩
  change ((rawRVSpace n).decode ⟨(P).e ∘ z, hz⟩ i).val ∈
    (vfFieldSubstructure (P).hc (ambientComplexPuiseuxSubfield P) : Set (P).N)
  have he : ((rawRVSpace n).decode ⟨(P).e ∘ z, hz⟩ i).val = (P).e (z i) :=
    congrFun (rvValues_decode ⟨(P).e ∘ z, hz⟩) i
  rw [KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range, he]
  exact ⟨z i, rfl⟩

theorem onLattice_iff_puCPoints {n : ℕ} (m : ℕ+)
    (U : GammaGroundDefSet (K).hc (K).B_Γ (rawRVSpace (M := (P).N) n))
    (hfin : ((fun t : Fin n → RVₐ => fun i => Values.vrv (t i)) '' U.carrier).Finite) :
    onLattice m U.carrier ↔ onLattice m (puCPoints U.carrier) := by
  refine ⟨fun h u hu => h u hu.1, ?_⟩
  intro h u hu i
  by_cases h0 : u i = 0
  · rw [h0, codeValue_zero_rv]
    exact inLattice_one _ _
  obtain ⟨I, _, N, a, pieces, hpieces, _, hcov⟩ :=
    finiteValueImage_disjoint_union_valueLineProducts K U hfin
  obtain ⟨j, hj⟩ : ∃ j, u ∈ (pieces j).carrier := Set.mem_iUnion.mp (hcov ▸ hu)
  have hjdef := (Kummer.toRealDefSet (K).toPaperGround (pieces j)).definable
  have hdef := (Space.Definable.sdiff (rawRVSpace n) hjdef
    (Kummer.rawRV_coord_zero_definable ((K).S : Set (P).N) i))
  obtain ⟨v, ⟨hv, hv0⟩, hC⟩ := exists_puCPoint hdef ⟨u, hj, h0⟩
  have hvU : v ∈ U.carrier := hcov ▸ Set.mem_iUnion.mpr ⟨j, hv⟩
  have hl := h v ⟨hvU, hC⟩ i
  rw [codeValue_of_valueLine (hpieces j hj i) h0, ← codeValue_of_valueLine (hpieces j hv i) hv0]
  exact hl

theorem onLattice_iff_kernel_fixes {n : ℕ} (m : ℕ+)
    (U : GammaGroundDefSet (K).hc (K).B_Γ (rawRVSpace (M := (P).N) n))
    (hfin : ((fun t : Fin n → RVₐ => fun i => Values.vrv (t i)) '' U.carrier).Finite) :
    onLattice m U.carrier ↔
      ∀ (g : deltaHat), g ∈ (deltaHatProj m).ker →
        ∀ u : closedComplexPuiseuxTraceSubstructure.rvPoints n, u.val ∈ U.carrier → g • u = u := by
  rw [onLattice_iff_puCPoints m U hfin]
  refine ⟨fun h g hg u hu => (tuple_fixed_iff_lattice m u).mpr (h u.val ⟨hu, u.property⟩) g hg, ?_⟩
  exact fun h u hu => (tuple_fixed_iff_lattice m ⟨u, hu.2⟩).mp fun g hg =>
    h g hg ⟨u, hu.2⟩ hu.1

/-- A real-definable RV set with finite value image as an object of `RES[n]`.
The structural coordinate replaces each RV zero by one, preserving the underlying set. -/
def ofDefSet {n : ℕ}
    (A : DefSet (rawRVSpace (M := (P).N) n) ((K).S : Set (P).N))
    (hA : ((fun t : Fin n → RVₐ => fun i => Values.vrv (t i)) '' A.carrier).Finite) :
    GammaGroundRESObject (K).hc (K).B_Γ n :=
  nativeRESObjectOfGammaSet (K).hc (K).B_Γ (GammaGroundDefSet.ofReal A) hA

/-- The line of value `q` as a definable subset of `RV¹`. -/
def valueLineDefSet (q : ℚ) : GammaGroundDefSet (K).hc (K).B_Γ
    (rawRVSpace (M := (P).N) 1) :=
  ⟨{u | u 0 ∈ valueLineSet K q}, (Kummer.gammaGroundDefinable_B_Γ_iff_real
    (K).toPaperGround _ _).mpr (valueLineSet_definable K q)⟩

theorem valueLine_finite (q : ℚ) :
    ((fun t : Fin 1 → RVₐ => fun i => Values.vrv (t i)) '' (valueLineDefSet q).carrier).Finite := by
  refine ((Set.finite_singleton (fun _ : Fin 1 => (rationalValue K q).val)).insert
    (fun _ : Fin 1 => Values.infinity)).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht' : t 0 ∈ valueLineSet K q := ht
  rcases ht' with ht' | ht'
  · left
    funext i
    change Values.vrv (t i) = Values.infinity
    rw [Subsingleton.elim i 0, ht', RVOperations.vrv_zero, Values.infinity_eq_zero]
  · right
    funext i
    exact (congrArg (fun j => Values.vrv (t j)) (Subsingleton.elim i 0)).trans ht'

/-- The residue line, with the library's structural coordinate replacing RV zero by one. -/
def valueLineObject (q : ℚ) : GammaGroundRESObject (K).hc (K).B_Γ 1 :=
  ofDefSet (Kummer.toRealDefSet (K).toPaperGround (valueLineDefSet q)) (valueLine_finite q)

theorem valueLineZero_onLattice (m : ℕ+) : onLattice m (valueLineDefSet 0).carrier := by
  intro u hu i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change u 0 ∈ valueLineSet K 0 at hu
  by_cases hz : u 0 = 0
  · rw [hz, codeValue_zero_rv]
    exact inLattice_one _ _
  · have hzero : qpow π 0 = 1 := by simpa using qpow_intCast π (0 : ℤ)
    rw [codeValue_of_valueLine hu hz, hzero]
    exact inLattice_one _ _

theorem valueLine_point (q : ℚ) : ∃ u : puCPoints (valueLineDefSet q).carrier,
    codeValue (u.val 0).val = qpow π q := by
  let x := RealGround.ambientComplexPuiseuxRVEquiv P (some (Multiplicative.ofAdd q, 1))
  have hcode : codeValue x.val.val = qpow π q := by
    rw [rvEquiv_val]
    exact Galois.codeValue_rv_some P _
  have hz : x.val.val ≠ iRVZero := by
    intro h
    have hnone : (RealGround.ambientComplexPuiseuxRVEquiv P none).val.val = iRVZero := by
      rw [rvEquiv_val]
      have hzero := ambientPuiseux_rv_val (P).e 0
      rw [rvOfField_zero, map_zero] at hzero
      exact hzero.symm.trans ((CanonicalRV.encodedRv_zero_iff _).mpr rfl)
    rw [← hnone] at h
    exact Option.some_ne_none _ ((RealGround.ambientComplexPuiseuxRVEquiv P).injective
      (Subtype.ext (Subtype.ext h)))
  have hxv : Values.vrv x.val = (rationalValue K q).val := by
    have he : codeValue x.val.val = rationalValue K q :=
      hcode.trans (RealLattice.rationalValue_eq_qpow P q).symm
    rw [codeValue, dite_eq_left ⟨x.val.property, hz⟩] at he
    exact congrArg Subtype.val he
  refine ⟨⟨fun _ => x.val, Or.inr hxv, fun _ => ?_⟩, hcode⟩
  exact (vfFieldCarrier_rv _ _).mpr x.property

end RealRESm

/-- Object predicate for the level-`m` subcategory `RESm m` inside `RES`: `U` lies in `RESm m`
when every RV-valuation tuple of `U` lies in `(m⁻¹ℤ)ⁿ` (via `InLattice`; zero RV coordinates are
allowed and assigned `codeValue = 1`), with morphisms inherited from `RES`. -/
def RESm (m : ℕ+) {k : ℕ} (U : GammaGroundRESObject (K).hc (K).B_Γ k) : Prop :=
  RealRESm.onLattice m U.obj.domain.carrier

namespace RealRESm

theorem ofDefSet_mem_iff (m : ℕ+) {n : ℕ}
    (A : DefSet (rawRVSpace (M := (P).N) n) ((K).S : Set (P).N))
    (hA : ((fun t : Fin n → RVₐ => fun i => Values.vrv (t i)) '' A.carrier).Finite) :
    RESm m (ofDefSet A hA) ↔ onLattice m A.carrier := Iff.rfl

end RealRESm

/-- Equivalence characterizing `RESm m U`: `U` satisfies the level-`m` lattice predicate if and
only if `ker (deltaHatProj m)` fixes every `puC`-point of `U`. Since `U` has finite value image,
the lattice predicate on `puC`-points determines it on the whole ambient object. -/
theorem resm_iff_deltaHat_kernel_fixes (m : ℕ+) {k : ℕ}
    (U : GammaGroundRESObject (K).hc (K).B_Γ k) :
    RESm m U ↔
      ∀ (g : deltaHat), g ∈ (deltaHatProj m).ker →
        ∀ u : closedComplexPuiseuxTraceSubstructure.rvPoints U.obj.arity,
          u.val ∈ U.obj.domain.carrier → g • u = u :=
  RealRESm.onLattice_iff_kernel_fixes m U.obj.domain U.property

namespace RealRESm

/-- When `q : ℚ` is not an integer, there is no real-ground definable bijection between the
value lines `valueLineDefSet q` and `valueLineDefSet 0`; in particular, there is no isomorphism
between them in `RES_m`. -/
theorem valueLine_not_isomorphic_zero (q : ℚ) (hq : ∀ z : ℤ, q ≠ (z : ℚ)) :
    ¬ Nonempty (GammaGroundBijection (RealRESm.valueLineDefSet q) (RealRESm.valueLineDefSet 0)) := by
  rintro ⟨F⟩
  obtain ⟨u, hqu⟩ := RealRESm.valueLine_point q
  let e := closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F
  let r : closedComplexPuiseuxTraceSubstructure.rvPoints 1 := ⟨u.val, u.property.2⟩
  have hfix : ∀ (g : deltaHat), g ∈ (deltaHatProj 1).ker → g • r = r := by
    intro g hg
    let s : closedComplexPuiseuxTraceSubstructure.rvPoints 1 := ⟨(e u).val, (e u).property.2⟩
    have hs : g • s = s := (RealRESm.tuple_fixed_iff_lattice 1 s).mpr
      (RealRESm.valueLineZero_onLattice 1 (e u).val (e u).property.1) g hg
    let gu : puCPoints (RealRESm.valueLineDefSet q).carrier :=
      ⟨(g • r).val, (deltaHatRVTupleAction_mem_puCPoints_iff _ g r).mpr u.property⟩
    have he : (e gu).val = (e u).val :=
      (puCPoints_bijection_equivariant_deltaHat F g u).trans (congrArg Subtype.val hs)
    exact Subtype.ext (congrArg (fun v : puCPoints (RealRESm.valueLineDefSet q).carrier => v.val)
      (e.injective (Subtype.ext he)))
  have hl := (RealRESm.tuple_fixed_iff_lattice 1 r).mp hfix (0 : Fin 1)
  change InLattice π (1 : ℕ) (codeValue (u.val 0).val) at hl
  rw [hqu] at hl
  obtain ⟨z, hz⟩ := eq_qpow_of_inLattice (m := 1) Nat.one_ne_zero hl
  have hqz := qpow_injective (one_lt_uniformizerValue P) hz
  exact hq z (by simpa using hqz)

end RealRESm

/-- When `q` is not an integer, the value lines `valueLineObject q` and `valueLineObject 0` are
not isomorphic in `RES[1]`, and hence not isomorphic in `RES_m` whenever both lie in it (since
`RES_m` is a full subcategory). -/
theorem valueLine_not_isomorphic_zero (q : ℚ) (hq : ∀ z : ℤ, q ≠ (z : ℚ)) :
    ¬ Nonempty (RealRESm.valueLineObject q ≅ RealRESm.valueLineObject 0) := by
  rintro ⟨e⟩
  exact RealRESm.valueLine_not_isomorphic_zero q hq
    ⟨e.hom.hom⟩

end MotivicMilnor.Section3
