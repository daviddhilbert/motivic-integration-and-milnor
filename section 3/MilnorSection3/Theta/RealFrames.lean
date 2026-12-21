import MilnorSection3.Theta.DihedralConstructible
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxConcreteModel
import FubiniTheorems.Decomposition.RationalBijectionDescent
import FubiniTheorems.Decomposition.RationalFramedMaps
import FubiniTheorems.Decomposition.FiniteFramePartitions

/-!
# Section 3 · Real Laurent names, dihedral Kummer frames, and real-ground descent

Formalization of the concrete real-ground framing and descent contract
on the concrete complex Puiseux model `PuiseuxOriginal.Carrier = PuiseuxSeries ℂ ⊕ RV`.

This bridges the existing complex-ground raw comparison on `PuiseuxOriginal.Carrier`
(`FubiniTheorems`: `RationalFrameComparison`, `RationalBijectionDescent`, `FiniteFramePartitions`)
with the real Laurent ground `ℝ((t))` and `KummerReal.lean`:

1. **Concrete real Laurent ground (`realBaseCarrier`, `realCarrierNames`, `realOriginalGround`)**:
   the subset of `PuiseuxOriginal.Carrier` consisting of `ℝ((t))` in the `VF` sort and the
   conjugation-fixed integral-value elements in the `RV` sort. We prove:
   - `realCarrierNames ⊆ {c | baseCarrier c}` (parameter enlargement to `ℂ((t))`);
   - `puiseuxConjLanguageEquiv` and `carrierAction η` fix every element of `realCarrierNames`;
   - for every `P : PuiseuxAmbient`, `P.e '' realCarrierNames = (realLaurentKummerGround P).S`
     (`image_realCarrierNames_eq_realLaurent_S`), certifying that `realCarrierNames` is the exact
     concrete pullback of the `VF`-generated real Laurent substructure of `RealGround.lean`.
2. **Forward framing into `DihedralConstructible` (`framedRealObject`, `rationalFramedRealIso`)**:
   - for any `realCarrierNames`-definable `RV`-set `A`, its complex-ground rational frame
     `rationalFramedSet q (enlargeDefSet A)` is conjugation-invariant, yielding
     `framedRealObject q A : DihedralConstructible.Object` with
     `(framedRealObject q A).rot = framedObject q (enlargeDefSet A)` and domain
     `{x | rationalFrame q x ∈ A.carrier}`;
   - for any `realCarrierNames`-definable bijection `f : A → B` with rational frame supports `q, r`,
     the simultaneous framed graph is conjugation-invariant, yielding
     `rationalFramedRealIso q r A B hA hB f : DihedralConstructible.Iso (framedRealObject q A) (framedRealObject r B)`;
   - **Real points** (`realRVTuple`, `real_frame_points`): the points of `framedRealObject q U`
     whose `RV` frame coordinates are fixed by conjugation (equivalently, lie in `RV(puR)`) are
     precisely the real tuples `(framedRealObject q U).rot.domain ∩ ℝ^n`;
   - **Agreement with `KummerReal`** (`ambient_e_rationalFrame_eq_kummerCoord`): pushing
     `rationalFrame q x` along `Closed.ambient.e` matches the positive real root Kummer coordinates
     `(kummerCoordPuCEquivComplex N a).symm x` of `KummerReal.lean`.
3. **Real-ground Kummer descent (`realDescendedOriginalSet`, `realRationalDescendedSet`,
   `realRationalObjectBijection`, `realPatternSet`, `realPatternPiece`)**:
   - using Galois descent `ℂ → ℝ` (`galois_descent_complex_to_real_definable` from `KummerReal.lean`)
     and `residueFieldImage_raw_definable`, the residue image of any conjugation-invariant
     constructible subset of `ℂ^n` is definable over `realCarrierNames`;
   - consequently, the descended `RV`-set `realRationalDescendedSet q X hX hconj`, the descended
     bijection `realRationalObjectBijection f` for any `DihedralConstructible.Iso`, and every
     intrinsic value-pattern set `realPatternSet p` and piece `realPatternPiece A p` are definable
     over `realCarrierNames`, with the **exact same carriers** as their complex-ground counterparts
     in `FubiniTheorems`.

## Namespace conventions

* Auxiliary technical lemmas live in `MotivicMilnor.Section3.RealFrames`.
* The public contract declarations (`realBaseCarrier`, `realCarrierNames`, `realOriginalGround`,
  `framedRealObject`, `framedRealObject_domain`, `rationalFramedRealIso`, `realRVTuple`,
  `real_frame_points`, `realRationalDescendedSet`, `realRationalObjectBijection`, `realPatternSet`,
  `realPatternPiece`, `image_realCarrierNames_eq_realLaurent_S`,
  `ambient_e_rationalFrame_eq_kummerCoord`) live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section4.ResiduePurity SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local instance realFramesStructure : LRV.Structure Carrier := canonicalInterpret
local instance realFramesModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Part 1: Concrete real Laurent parameter names on `PuiseuxOriginal.Carrier` -/

/-- The real Laurent parameter predicate on the concrete Puiseux model `PuiseuxOriginal.Carrier`:
`VF`-elements lying in `ℝ((t))` (`realLaurentInPuiseux`) and `RV`-elements that are either `0` or
have integer valuation and real leading coefficient (the `RV`-image of `ℝ((t))`). -/
def realBaseCarrier : Carrier → Prop
  | .inl f => f ∈ realLaurentInPuiseux
  | .inr none => True
  | .inr (some u) =>
      (∃ z : ℤ, u.1 = Multiplicative.ofAdd (z : ℚ)) ∧
        starRingEnd ℂ (u.2 : ℂ) = (u.2 : ℂ)

/-- The concrete real Laurent coefficient name set inside `PuiseuxOriginal.Carrier`. -/
def realCarrierNames : Set Carrier :=
  {c | realBaseCarrier c}

/-- The concrete real Laurent ground with empty `Γ`-names. -/
abbrev realOriginalGround : GammaParameters.Base (M := Carrier) :=
  EmptyGammaGround.base realCarrierNames

theorem realBaseCarrier_to_baseCarrier {c : Carrier} (hc : realBaseCarrier c) : baseCarrier c := by
  cases c with
  | inl f => exact realLaurentInPuiseux_le_complexLaurentInPuiseux hc
  | inr r =>
    cases r with
    | none => trivial
    | some u => exact hc.1

theorem realCarrierNames_subset_baseCarrier :
    realCarrierNames ⊆ {c | baseCarrier c} :=
  fun _ hc => realBaseCarrier_to_baseCarrier hc

theorem puiseuxConjLanguageEquiv_fixes_realBase {c : Carrier} (hc : realBaseCarrier c) :
    puiseuxConjLanguageEquiv c = c := by
  cases c with
  | inl f =>
    exact congrArg Sum.inl (puiseuxConj_mem_realLaurent hc)
  | inr r =>
    cases r with
    | none => rfl
    | some u =>
      change Sum.inr (some (u.1, Units.map (starRingEnd ℂ).toMonoidHom u.2)) = Sum.inr (some u)
      congr 2
      exact Prod.ext rfl (Units.ext hc.2)

theorem carrierAction_fixes_realBase (η : CompatibleRoots ℂ) {c : Carrier}
    (hc : realBaseCarrier c) : carrierAction η c = c :=
  carrierAction_fixes_base η c (realBaseCarrier_to_baseCarrier hc)

namespace RealFrames

theorem realLaurentToComplexPuiseux_single (z : ℤ) (r : ℝ) :
    realLaurentToComplexPuiseux (HahnSeries.single z r) =
      puiseuxMonomial (z : ℚ) (r : ℂ) := by
  rw [realLaurentToComplexPuiseux_eq_comp_complexLaurent, RingHom.comp_apply]
  apply Subtype.ext
  have hsingle : RealGround.hahnMapRingHom ℤ Complex.ofRealHom (HahnSeries.single z r) =
      HahnSeries.single z (r : ℂ) := by
    ext k
    rw [RealGround.hahnMapRingHom_coeff]
    by_cases hk : k = z
    · subst hk; simp
    · simp [HahnSeries.coeff_single_of_ne hk]
  change embDomain _ (RealGround.hahnMapRingHom ℤ Complex.ofRealHom (HahnSeries.single z r)) =
    HahnSeries.single (z : ℚ) (r : ℂ)
  rw [hsingle, HahnSeries.embDomain_single]
  congr 2
  change (z : ℚ) / (1 : ℕ) = (z : ℚ)
  simp

theorem rvOfField_puiseuxMonomial_unit (q : ℚ) (u : ℂˣ) :
    rvOfField (puiseuxMonomial q (u : ℂ)) = some (Multiplicative.ofAdd q, u) := by
  have hne : puiseuxMonomial q (u : ℂ) ≠ 0 := (puiseuxMonomialUnit q u).ne_zero
  rw [rvOfField, RVCalc.rv_of_ne hne]
  change some (puiseuxUnitLeadingTerm (puiseuxMonomialUnit q u)) = some (Multiplicative.ofAdd q, u)
  rw [puiseuxUnitLeadingTerm_monomial]

theorem rvOfField_realLaurent_mem_realBase (g : RealLaurent) :
    realBaseCarrier (Sum.inr (rvOfField (realLaurentToComplexPuiseux g))) := by
  by_cases hg : g = 0
  · subst hg
    rw [map_zero, rvOfField_zero]
    trivial
  · have hne : realLaurentToComplexPuiseux g ≠ 0 :=
      (map_ne_zero realLaurentToComplexPuiseux).mpr hg
    rw [rvOfField, RVCalc.rv_of_ne hne]
    change (∃ z : ℤ, (puiseuxUnitLeadingTerm (Units.mk0 (realLaurentToComplexPuiseux g) hne)).1 =
        Multiplicative.ofAdd (z : ℚ)) ∧
      starRingEnd ℂ ((puiseuxUnitLeadingTerm (Units.mk0 (realLaurentToComplexPuiseux g) hne)).2 : ℂ) =
        ((puiseuxUnitLeadingTerm (Units.mk0 (realLaurentToComplexPuiseux g) hne)).2 : ℂ)
    have hcoeff : realLaurentToComplexPuiseux g =
        laurentToPuiseux (n := 1) Nat.zero_lt_one (realLaurentToComplexLaurent g) := rfl
    have hneL : realLaurentToComplexLaurent g ≠ 0 :=
      (map_ne_zero realLaurentToComplexLaurent).mpr hg
    constructor
    · refine ⟨g.order, ?_⟩
      change Multiplicative.ofAdd ((realLaurentToComplexPuiseux g : HahnSeries ℚ ℂ)).order =
        Multiplicative.ofAdd (g.order : ℚ)
      rw [hcoeff]
      change Multiplicative.ofAdd (embDomain _ (realLaurentToComplexLaurent g)).order = _
      rw [hahnEmbDomain_order _ _ hneL]
      have hord : (realLaurentToComplexLaurent g).order = g.order :=
        RealGround.hahnMapRingHom_order Complex.ofRealHom Complex.ofRealHom.injective g
      rw [hord]
      simp [rationalExponentMap]
    · change starRingEnd ℂ ((realLaurentToComplexPuiseux g : HahnSeries ℚ ℂ)).leadingCoeff =
        ((realLaurentToComplexPuiseux g : HahnSeries ℚ ℂ)).leadingCoeff
      rw [hcoeff]
      change starRingEnd ℂ (embDomain _ (realLaurentToComplexLaurent g)).leadingCoeff =
        (embDomain _ (realLaurentToComplexLaurent g)).leadingCoeff
      rw [hahnEmbDomain_leadingCoeff _ _ hneL]
      have hlc : (realLaurentToComplexLaurent g).leadingCoeff = (g.leadingCoeff : ℂ) :=
        RealGround.hahnMapRingHom_leadingCoeff Complex.ofRealHom Complex.ofRealHom.injective g
      rw [hlc, Complex.conj_ofReal]

end RealFrames

/-- For every Puiseux ambient `P : PuiseuxAmbient`, the image of `realCarrierNames` under the
elementary embedding `P.e : Carrier ↪ₑ[LRV] P.N` is precisely the `VF`-generated real Laurent
parameter substructure `(realLaurentKummerGround P).S` of `RealGround.lean`. -/
theorem image_realCarrierNames_eq_realLaurent_S (P : PuiseuxAmbient) :
    P.e '' realCarrierNames = ((realLaurentKummerGround P).S : Set P.N) := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    cases c with
    | inl f =>
      obtain ⟨g, rfl⟩ := hc
      exact Or.inl ⟨ambientRealLaurentHom P g, ⟨g, rfl⟩, rfl⟩
    | inr r =>
      cases r with
      | none =>
        have h0 : P.e (Sum.inr none) = (CanonicalRV.encodedRv (ambientRealLaurentHom P 0)).val := by
          have h := ambientPuiseux_rv_val P.e (0 : ComplexPuiseux)
          rw [map_zero, rvOfField_zero] at h
          simpa only [map_zero] using h.symm
        rw [h0]
        exact Or.inr ⟨CanonicalRV.encodedRv (ambientRealLaurentHom P 0),
          ⟨ambientRealLaurentHom P 0, ⟨0, rfl⟩, rfl⟩, rfl⟩
      | some u =>
        obtain ⟨⟨z, hz⟩, hconj⟩ := hc
        let r : ℝ := (u.2 : ℂ).re
        have hr_eq : (r : ℂ) = (u.2 : ℂ) := Complex.conj_eq_iff_re.mp hconj
        let g : RealLaurent := HahnSeries.single z r
        have hrv : rvOfField (realLaurentToComplexPuiseux g) = some u := by
          rw [RealFrames.realLaurentToComplexPuiseux_single, hr_eq,
            RealFrames.rvOfField_puiseuxMonomial_unit]
          exact congrArg some (Prod.ext hz.symm rfl)
        have hval := ambientPuiseux_rv_val P.e (realLaurentToComplexPuiseux g)
        rw [hrv] at hval
        rw [← hval]
        exact Or.inr ⟨CanonicalRV.encodedRv (ambientRealLaurentHom P g),
          ⟨ambientRealLaurentHom P g, ⟨g, rfl⟩, rfl⟩, rfl⟩
  · intro hx
    rcases hx with ⟨a, ⟨g, rfl⟩, rfl⟩ | ⟨r, ⟨a, ⟨g, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨Sum.inl (realLaurentToComplexPuiseux g), ⟨g, rfl⟩, rfl⟩
    · refine ⟨Sum.inr (rvOfField (realLaurentToComplexPuiseux g)),
        RealFrames.rvOfField_realLaurent_mem_realBase g, ?_⟩
      exact (ambientPuiseux_rv_val P.e (realLaurentToComplexPuiseux g)).symm

/-! ### Part 2: Enlargement from `ℝ((t))` to `ℂ((t))` and conjugation invariance -/

/-- Enlarge a `realCarrierNames`-definable `RV`-set to a `{c | baseCarrier c}`-definable `RV`-set
with the identical carrier. -/
def enlargeDefSet {n : ℕ} (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c} where
  carrier := A.carrier
  definable := Set.Definable.mono A.definable realCarrierNames_subset_baseCarrier

/-- Enlarge a `realCarrierNames`-definable map between `RV`-sets to a `{c | baseCarrier c}`-definable
map with the identical underlying function. -/
def enlargeMap {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : Map A B) : Map (enlargeDefSet A) (enlargeDefSet B) where
  toFun := f.toFun
  graph_definable := Set.Definable.mono f.graph_definable realCarrierNames_subset_baseCarrier

/-- Enlarge a `realCarrierNames`-definable bijection between `RV`-sets to a `{c | baseCarrier c}`-definable
bijection with the identical underlying bijection. -/
def enlargeBijection {n m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames}
    {B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames}
    (f : DefinableBijection A B) : DefinableBijection (enlargeDefSet A) (enlargeDefSet B) where
  map := enlargeMap f.map
  bijective := f.bijective

namespace RealFrames

theorem defSet_ext {S : Set Carrier} {n : ℕ}
    {A B : DefSet (rawRVSpace (M := Carrier) n) S} (h : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  cases h
  rfl

theorem puiseuxConjNormalRV_linePoint (q : ℚ) (c : ℂ) :
    puiseuxConjNormalRV (linePoint q c) = linePoint q (starRingEnd ℂ c) := by
  by_cases hc : c = 0
  · subst hc
    simp [linePoint, puiseuxConjNormalRV, _root_.Equiv.optionCongr]
  · have hc' : starRingEnd ℂ c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
    simp only [linePoint, hc, hc', ↓reduceDIte, puiseuxConjNormalRV, _root_.Equiv.optionCongr,
      Equiv.coe_fn_mk, Option.map_some, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    congr 1
    exact Prod.ext rfl (Units.ext rfl)

theorem puiseuxConjLanguageEquiv_rationalFrame {n : ℕ} (q : Fin n → ℚ)
    (x : Fin n → ℂ) (i : Fin n) :
    puiseuxConjLanguageEquiv (rationalFrame q x i).val =
      (rationalFrame q (tupleConj x) i).val := by
  change Sum.inr (puiseuxConjNormalRV (linePoint (q i) (x i))) =
    Sum.inr (linePoint (q i) (starRingEnd ℂ (x i)))
  exact congrArg Sum.inr (puiseuxConjNormalRV_linePoint (q i) (x i))

/-- Every `realCarrierNames`-definable subset of `Carrier^n` is invariant under coordinatewise
`puiseuxConjLanguageEquiv`. -/
theorem realCarrierNames_definable_conj_invariant {n : ℕ} {A : Set (Fin n → Carrier)}
    (hA : realCarrierNames.Definable LRV A) (z : Fin n → Carrier) :
    (fun i => puiseuxConjLanguageEquiv (z i)) ∈ A ↔ z ∈ A := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  have h1 : (fun i => puiseuxConjLanguageEquiv (z i)) ∈ A ↔
      φ.Realize (Sum.elim (Subtype.val : ↥realCarrierNames → Carrier)
        (fun i => puiseuxConjLanguageEquiv (z i))) :=
    Iff.of_eq (congrArg (fun S => (fun i => puiseuxConjLanguageEquiv (z i)) ∈ S) hφ)
  have h2 : z ∈ A ↔
      φ.Realize (Sum.elim (Subtype.val : ↥realCarrierNames → Carrier) z) :=
    Iff.of_eq (congrArg (fun S => z ∈ S) hφ)
  rw [h1, h2]
  have he : Sum.elim (Subtype.val : ↥realCarrierNames → Carrier)
        (fun i => puiseuxConjLanguageEquiv (z i)) =
      puiseuxConjLanguageEquiv ∘
        Sum.elim (Subtype.val : ↥realCarrierNames → Carrier) z := by
    funext a
    cases a with
    | inl s => exact (puiseuxConjLanguageEquiv_fixes_realBase s.property).symm
    | inr i => rfl
  rw [he]
  exact StrongHomClass.realize_formula puiseuxConjLanguageEquiv φ
    (v := Sum.elim (Subtype.val : ↥realCarrierNames → Carrier) z)

end RealFrames

/-- For every `realCarrierNames`-definable `RV`-set `A` and rational weights `q`, the complex
rational-framed set `rationalFramedSet q (enlargeDefSet A)` is conjugation-invariant. -/
theorem rationalFramedSet_conjInvariant {n : ℕ} (q : Fin n → ℚ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    ConjInvariant (rationalFramedSet q (enlargeDefSet A)) := by
  intro x
  change rationalFrame q (tupleConj x) ∈ A.carrier ↔ rationalFrame q x ∈ A.carrier
  rw [← rawRV_preimage_mem A, ← rawRV_preimage_mem A]
  have hval : rvValues (rationalFrame q (tupleConj x)) =
      fun i => puiseuxConjLanguageEquiv (rvValues (rationalFrame q x) i) := by
    funext i
    exact (RealFrames.puiseuxConjLanguageEquiv_rationalFrame q x i).symm
  rw [hval]
  exact RealFrames.realCarrierNames_definable_conj_invariant A.definable _

/-- The dihedral constructible object obtained by framing a `realCarrierNames`-definable `RV`-set
`U` with rational weights `q`. -/
def framedRealObject {n : ℕ} (q : Fin n → ℚ)
    (U : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    DihedralConstructible.Object where
  rot := framedObject q (enlargeDefSet U)
  real := rationalFramedSet_conjInvariant q U

@[simp]
theorem framedRealObject_rot {n : ℕ} (q : Fin n → ℚ)
    (U : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    (framedRealObject q U).rot = framedObject q (enlargeDefSet U) := rfl

theorem framedRealObject_domain {n : ℕ} (q : Fin n → ℚ)
    (U : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    (framedRealObject q U).rot.domain = {x | rationalFrame q x ∈ U.carrier} := rfl

/-- The complete graph of a `realCarrierNames`-definable `RV`-map, encoded as a
`realCarrierNames`-definable `RV`-set in `rawRVSpace (n + m)`. -/
def realOriginalGraphRVSet {n m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (f : Map A B) :
    DefSet (rawRVSpace (M := Carrier) (n + m)) realCarrierNames where
  carrier := {z | f.graph (fun i => z (Fin.castAdd m i)) (fun j => z (Fin.natAdd n j))}
  definable := by
    let P := rawRVSpace (M := Carrier) n
    let Q := rawRVSpace (M := Carrier) m
    let G := P.relation Q f.graph
    have hrow (z : Fin (n + m) → CanonicalRV.RVSort Carrier) :
        rvValues z ∘ finSumFinEquiv ∈ G ↔
          f.graph (fun i => z (Fin.castAdd m i)) (fun j => z (Fin.natAdd n j)) := by
      have h := Space.relation_decode P Q f.graph
        ⟨rvValues (fun i => z (Fin.castAdd m i)), ⟨_, rfl⟩⟩
        ⟨rvValues (fun j => z (Fin.natAdd n j)), ⟨_, rfl⟩⟩
      rw [decode_rvValues, decode_rvValues] at h
      exact h
    have hg := f.graph_definable.preimage_comp (finSumFinEquiv : Fin n ⊕ Fin m → Fin (n + m))
    have hd := ((rawRVSpace (M := Carrier) (n + m)).definable_domain realCarrierNames).inter hg
    change realCarrierNames.Definable LRV _
    convert hd using 1
    ext z
    constructor
    · rintro ⟨hz, hf⟩
      refine ⟨hz, ?_⟩
      have hh := (hrow ((rawRVSpace (n + m)).decode ⟨z, hz⟩)).mpr hf
      rwa [rvValues_decode] at hh
    · rintro ⟨hz, hf⟩
      refine ⟨hz, (hrow ((rawRVSpace (n + m)).decode ⟨z, hz⟩)).mp ?_⟩
      rwa [rvValues_decode]

theorem enlargeDefSet_realOriginalGraphRVSet {n m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (f : Map A B) :
    enlargeDefSet (realOriginalGraphRVSet A B f) =
      originalGraphRVSet (enlargeDefSet A) (enlargeDefSet B) (enlargeMap f) :=
  RealFrames.defSet_ext rfl

/-- Framing a `realCarrierNames`-definable bijection with rational frame supports produces a
`DihedralConstructible.Iso` whose simultaneous graph is conjugation-invariant. -/
def rationalFramedRealIso {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (B : DefSet (rawRVSpace (M := Carrier) m) realCarrierNames)
    (hA : RationalFrameSupport q (enlargeDefSet A))
    (hB : RationalFrameSupport r (enlargeDefSet B))
    (f : DefinableBijection A B) :
    DihedralConstructible.Iso (framedRealObject q A) (framedRealObject r B) where
  rot := rationalFramedIso q r (enlargeDefSet A) (enlargeDefSet B) hA hB (enlargeBijection f)
  realGraph := by
    change ConjInvariant
      (framedEquivGraph (rationalFramedSet q (enlargeDefSet A))
        (rationalFramedSet r (enlargeDefSet B))
        (rationalFramedBijection q r (enlargeDefSet A) (enlargeDefSet B) hA hB (enlargeBijection f)))
    rw [rationalFramedBijection_graph]
    change ConjInvariant
      (rationalFramedSet (Fin.append q r)
        (originalGraphRVSet (enlargeDefSet A) (enlargeDefSet B) (enlargeMap f.map)))
    rw [← enlargeDefSet_realOriginalGraphRVSet A B f.map]
    exact rationalFramedSet_conjInvariant (Fin.append q r) (realOriginalGraphRVSet A B f.map)

/-! ### Part 3: Real points and compatibility with `KummerReal.lean` -/

/-- A tuple in `RV^n` on the concrete carrier is real if every coordinate is fixed by
`puiseuxConjNormalRV`. -/
def realRVTuple {n : ℕ} (r : Fin n → CanonicalRV.RVSort Carrier) : Prop :=
  ∀ i, puiseuxConjNormalRV (taggedRVEquiv (r i)) = taggedRVEquiv (r i)

/-- Every coordinate of `r` is conjugation-fixed iff it lies in the `rv`-image of real Puiseux
series `ℝ⟨⟨t⟩⟩` (`puR`). -/
theorem realRVTuple_iff_mem_realPuiseux {n : ℕ} (r : Fin n → CanonicalRV.RVSort Carrier) :
    realRVTuple r ↔
      ∀ i, ∃ f : RealPuiseux, rvOfField (realPuiseuxToComplexPuiseux f) = taggedRVEquiv (r i) := by
  refine forall_congr' fun i => ?_
  set v : PuiseuxOriginal.RV := taggedRVEquiv (r i)
  have hnorm : puiseuxConjNormalRV v = v ↔ puiseuxConjRV (rvNormalEquiv.symm v) = rvNormalEquiv.symm v := by
    have h := RealGround.puiseuxConjNormalRV_normal (rvNormalEquiv.symm v)
    rw [rvNormalEquiv.apply_symm_apply] at h
    rw [h]
    exact rvNormalEquiv.eq_symm_apply.symm
  rw [hnorm, puiseuxConjRV_fixed_iff]
  refine exists_congr fun f => ?_
  rw [rvOfField]
  exact rvNormalEquiv.eq_symm_apply

/-- **Real-point identity for positive-root frames (cf. Remark 3.12)**.

On the concrete carrier, the points of `framedRealObject q U` whose `RV`-image lies in `RV(puR)`
(`realRVTuple`) are precisely `(framedRealObject q U).rot.domain ∩ ℝ^n`. -/
theorem real_frame_points {n : ℕ} (q : Fin n → ℚ)
    (U : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) :
    {x : Fin n → ℂ | rationalFrame q x ∈ U.carrier ∧ realRVTuple (rationalFrame q x)} =
      (framedRealObject q U).rot.domain ∩
        Set.range (fun x : Fin n → ℝ => fun i => (x i : ℂ)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, framedRealObject_domain, Set.mem_range]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hreal
    refine ⟨fun i => (x i).re, ?_⟩
    funext i
    have hi := hreal i
    change puiseuxConjNormalRV (linePoint (q i) (x i)) = linePoint (q i) (x i) at hi
    rw [RealFrames.puiseuxConjNormalRV_linePoint] at hi
    have hconj : starRingEnd ℂ (x i) = x i := by
      have hc := congrArg lineCoefficient hi
      simpa only [lineCoefficient_point] using hc
    exact Complex.conj_eq_iff_re.mp hconj
  · rintro ⟨y, rfl⟩ i
    change puiseuxConjNormalRV (linePoint (q i) (y i : ℂ)) = linePoint (q i) (y i : ℂ)
    rw [RealFrames.puiseuxConjNormalRV_linePoint, Complex.conj_ofReal]

namespace RealFrames

theorem rvOfField_mul (f g : ComplexPuiseux) :
    rvOfField (f * g) = rvMul (rvOfField f) (rvOfField g) := by
  by_cases hf : f = 0
  · subst hf
    rw [zero_mul, rvOfField_zero]
    rfl
  by_cases hg : g = 0
  · subst hg
    rw [mul_zero, rvOfField_zero]
    cases rvOfField f <;> rfl
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  rw [rvOfField, rvOfField, rvOfField, RVCalc.rv_of_ne hf, RVCalc.rv_of_ne hg, RVCalc.rv_of_ne hfg]
  change some (puiseuxRVUnitEquiv (QuotientGroup.mk (Units.mk0 (f * g) hfg))) =
    some (puiseuxRVUnitEquiv (QuotientGroup.mk (Units.mk0 f hf)) *
      puiseuxRVUnitEquiv (QuotientGroup.mk (Units.mk0 g hg)))
  rw [← map_mul, ← QuotientGroup.mk_mul]
  rfl

theorem rvOfField_zpow (f : ComplexPuiseux) (hf : f ≠ 0) (k : ℤ) :
    rvOfField (f ^ k) =
      some (puiseuxRVUnitEquiv (QuotientGroup.mk (Units.mk0 f hf)) ^ k) := by
  have hfk : f ^ k ≠ 0 := zpow_ne_zero k hf
  rw [rvOfField, RVCalc.rv_of_ne hfk]
  change some (puiseuxRVUnitEquiv (QuotientGroup.mk (Units.mk0 (f ^ k) hfk))) = _
  rw [← map_zpow, ← QuotientGroup.mk_zpow]
  congr 3
  apply Units.ext
  change f ^ k = (Units.mk0 f hf ^ k : ComplexPuiseuxˣ).val
  rw [Units.val_zpow_eq_zpow_val]
  rfl

theorem rvOfField_puiseuxRoot_zpow_mul_const (N : ℕ+) (a : ℤ) (c : ℂ) :
    rvOfField (puiseuxRoot (k := ℂ) N ^ a * puiseuxConstant c) =
      linePoint ((a : ℚ) / (N : ℕ)) c := by
  rw [rvOfField_mul, rvOfField_zpow _ (puiseuxRoot_ne_zero N) a, normal_constant]
  have hroot : puiseuxRVUnitEquiv (QuotientGroup.mk (Units.mk0 (puiseuxRoot (k := ℂ) N)
      (puiseuxRoot_ne_zero N))) = (Multiplicative.ofAdd ((1 : ℚ) / (N : ℕ)), 1) := by
    change puiseuxUnitLeadingTerm (Units.mk0 (puiseuxRoot (k := ℂ) N) (puiseuxRoot_ne_zero N)) = _
    apply Prod.ext
    · change Multiplicative.ofAdd (puiseuxRoot (k := ℂ) N : HahnSeries ℚ ℂ).order = _
      rw [puiseuxRoot_coe, order_single one_ne_zero]
    · apply Units.ext
      change (puiseuxRoot (k := ℂ) N : HahnSeries ℚ ℂ).leadingCoeff = 1
      rw [puiseuxRoot_coe, leadingCoeff_of_single]
  rw [hroot]
  have hpow : ((Multiplicative.ofAdd ((1 : ℚ) / (N : ℕ)), (1 : ℂˣ)) : RationalRVUnits ℂ) ^ a =
      (Multiplicative.ofAdd ((a : ℚ) / (N : ℕ)), 1) := by
    apply Prod.ext
    · change Multiplicative.ofAdd ((1 : ℚ) / (N : ℕ)) ^ a = _
      change Multiplicative.ofAdd (a • ((1 : ℚ) / (N : ℕ))) = _
      congr 1
      simp [zsmul_eq_mul, div_eq_mul_inv]
    · exact one_zpow a
  rw [hpow]
  by_cases hc : c = 0
  · subst hc; simp [residueLift, linePoint, rvMul]
  · simp only [residueLift, linePoint, hc, ↓reduceDIte, rvMul]
    congr 1
    apply Prod.ext
    · exact mul_one _
    · exact one_mul _

end RealFrames

/-- Pointwise compatibility between the concrete rational frame `rationalFrame q x` and the
ambient positive-root Kummer coordinates `kummerCoordPuCEquivComplex` of `KummerReal.lean`:
pushing `rationalFrame q x` along `Closed.ambient.e` agrees on the nose with
`(kummerCoordPuCEquivComplex N a).symm x`. -/
theorem ambient_e_rationalFrame_eq_kummerCoord {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (q : Fin n → ℚ) (hq : ∀ i, q i = (a i : ℚ) / (N : ℕ)) (x : Fin n → ℂ) (i : Fin n) :
    DiamondIntegral.Section8.Closed.ambient.e (rationalFrame q x i).val =
      (((kummerCoordPuCEquivComplex N a).symm x).val i).val := by
  let P := DiamondIntegral.Section8.Closed.ambient
  have hright : ((kummerCoordPuCEquivComplex N a).symm x).val i =
      CanonicalRV.encodedRv (ambientComplexPuiseuxHom P
        (puiseuxRoot (k := ℂ) N ^ (a i) * puiseuxConstant (x i))) := by
    rw [kummerCoordPuCEquivComplex_symm_apply, realPosKummerRoot_val, realPosNthRoot_eq_complex,
      residueRV_ambientComplexResidueHom]
    change RVOperations.rvHom (ambientComplexPuiseuxHom P (puiseuxRoot (k := ℂ) N)) ^ (a i) *
        RVOperations.rvHom (ambientComplexPuiseuxHom P (puiseuxConstant (x i))) =
      RVOperations.rvHom (ambientComplexPuiseuxHom P
        (puiseuxRoot (k := ℂ) N ^ (a i) * puiseuxConstant (x i)))
    rw [← map_zpow₀ (RVOperations.rvHom (M := P.N)), ← map_mul (RVOperations.rvHom (M := P.N)),
      ← map_zpow₀ (ambientComplexPuiseuxHom P), ← map_mul (ambientComplexPuiseuxHom P)]
  rw [hright, ambientPuiseux_rv_val, RealFrames.rvOfField_puiseuxRoot_zpow_mul_const]
  change P.e (Sum.inr (linePoint (q i) (x i))) = P.e (Sum.inr (linePoint ((a i : ℚ) / (N : ℕ)) (x i)))
  rw [hq i]

/-! ### Part 4: Real-ground Kummer descent for sets, graphs, bijections, and value patterns -/

namespace RealFrames

/-- The real residue subfield `ℝ ⊆ ModelResidue Carrier` obtained by transporting
`Complex.ofRealHom.fieldRange ⊆ ℂ` along `complexResidueEquiv`. -/
def realResidueSubfield : Subfield (ModelResidue Carrier) :=
  Complex.ofRealHom.fieldRange.map complexResidueEquiv.toRingHom

theorem residueName_realBase (x : realResidueSubfield) :
    realBaseCarrier (residueRaw x.val) := by
  obtain ⟨c, ⟨r, rfl⟩, hxc⟩ := x.property
  rw [← hxc]
  change realBaseCarrier (residueRaw (complexResidueEquiv (r : ℂ)))
  rw [residueRaw_complex]
  by_cases hr : (r : ℂ) = 0
  · simp [residueLift, hr, realBaseCarrier]
  · simp only [residueLift, hr, ↓reduceDIte, realBaseCarrier]
    exact ⟨⟨0, rfl⟩, Complex.conj_ofReal r⟩

/-- Transport subfield-parameter definability in `Language.ring` along a ring equivalence. -/
theorem ring_definable_preimage_subfield_equiv {K L : Type} [Field K] [Field L]
    (e : K ≃+* L) (E : Subfield L) {n : ℕ} (D : Set (Fin n → L))
    (hD : (E : Set L).Definable Language.ring D) :
    ((E.map e.symm.toRingHom : Subfield K) : Set K).Definable Language.ring {x | (e ∘ x) ∈ D} := by
  rw [Set.definable_iff_exists_formula_sum] at hD ⊢
  obtain ⟨φ, hφ⟩ := hD
  let f : (E : Set L) ⊕ Fin n → ((E.map e.symm.toRingHom : Subfield K) : Set K) ⊕ Fin n :=
    Sum.map (fun a => ⟨e.symm a.val, ⟨a.val, a.property, rfl⟩⟩) id
  refine ⟨φ.relabel f, ?_⟩
  ext x
  rw [Set.mem_ofPred_eq, hφ]
  change φ.Realize (Sum.elim Subtype.val (e ∘ x)) ↔
    (φ.relabel f).Realize (Sum.elim Subtype.val x)
  rw [Formula.realize_relabel]
  let eL : K ≃[Language.ring] L := FirstOrder.Ring.languageEquivEquivRingEquiv.symm e
  have h := StrongHomClass.realize_formula eL φ (v := (Sum.elim Subtype.val x) ∘ f)
  have he : eL ∘ ((Sum.elim Subtype.val x) ∘ f) = Sum.elim Subtype.val (e ∘ x) := by
    funext i
    cases i with
    | inl a =>
      change e (e.symm a.val) = a.val
      exact e.apply_symm_apply _
    | inr i => rfl
  rw [he] at h
  exact h

/-- For any conjugation-invariant constructible set `X ⊆ ℂ^n`, its residue image
`complexResidueImage X` is definable over `realCarrierNames` (via Galois descent `ℂ → ℝ`,
`galois_descent_complex_to_real_definable` from `KummerReal.lean`). -/
theorem real_complexResidueImage_definable {n : ℕ} (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X) (hconj : ConjInvariant X) :
    realCarrierNames.Definable LRV (complexResidueImage X) := by
  have hX_real : (Complex.ofRealHom.fieldRange : Set ℂ).Definable Language.ring X :=
    galois_descent_complex_to_real_definable X
      ((KummerReal.isComplexConstructible_iff_definable X).mpr hX) hconj
  let D : Set (Fin n → ModelResidue Carrier) := {y | (complexResidueEquiv.symm ∘ y) ∈ X}
  have hD : Relative.Def realResidueSubfield D :=
    ring_definable_preimage_subfield_equiv complexResidueEquiv.symm Complex.ofRealHom.fieldRange
      X hX_real
  have h := residueFieldImage_raw_definable realResidueSubfield realCarrierNames
    residueName_realBase D hD
  have hvals (y : Fin n → ModelResidue Carrier) : residueFieldValues y =
      fun i => Sum.inr (residueLift (complexResidueEquiv.symm (y i))) := by
    funext i
    change residueRaw (y i) = _
    have he := residueRaw_complex (complexResidueEquiv.symm (y i))
    rw [complexResidueEquiv.apply_symm_apply] at he
    exact he
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨complexResidueEquiv ∘ x, ?_, ?_⟩
    · change (complexResidueEquiv.symm ∘ (complexResidueEquiv ∘ x)) ∈ X
      have heq : complexResidueEquiv.symm ∘ (complexResidueEquiv ∘ x) = x :=
        funext (fun i => complexResidueEquiv.symm_apply_apply (x i))
      rwa [heq]
    · rw [hvals]
      simp only [Function.comp_apply, RingEquiv.symm_apply_apply]
  · rintro ⟨y, hy, he⟩
    exact ⟨complexResidueEquiv.symm ∘ y, hy, (hvals y).symm.trans he⟩

/-- The Kummer root set `{r ∈ RV | r^N = rv(t)}` is definable over `realCarrierNames`. -/
def realKummerRoots (N : ℕ+) : DefSet (rawRVSpace (M := Carrier) 1) realCarrierNames where
  carrier := (originalKummerRoots N).carrier
  definable := by
    let term := rvIntegerMonomialTerm (fun _ : Fin 1 => (N : ℤ))
    have ht (r : Fin 1 → CanonicalRV.RVSort Carrier) :
        term.realize (rvValues r) = (r 0 ^ (N : ℕ)).val := by
      simpa only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, zpow_natCast] using
        rvIntegerMonomialTerm_realize (fun _ : Fin 1 => (N : ℤ)) r
    have hbase : realBaseCarrier (rvUnitTagHom (Multiplicative.ofAdd 1, 1)).val :=
      ⟨⟨1, rfl⟩, map_one (starRingEnd ℂ)⟩
    have hfun : realCarrierNames.DefinableFun LRV
        (fun z : Fin 1 → Carrier => term.realize z) :=
      Set.DefinableFun.of_empty term.definableFun_realize
    have hp := hfun.ofPred_eq_const
      (show (rvUnitTagHom (Multiplicative.ofAdd 1, 1)).val ∈ realCarrierNames from hbase)
    have hd := ((rawRVSpace (M := Carrier) 1).definable_domain realCarrierNames).inter hp
    change realCarrierNames.Definable LRV _
    convert hd using 1
    ext z
    constructor
    · rintro ⟨hz, hr⟩
      refine ⟨hz, ?_⟩
      have he := congrArg Subtype.val hr
      rw [← ht, rvValues_decode] at he
      exact he
    · rintro ⟨hz, hr⟩
      refine ⟨hz, ?_⟩
      apply Subtype.ext
      rw [← ht, rvValues_decode]
      exact hr

/-- The existential descent source `T_N × X` is definable over `realCarrierNames` when `X` is
conjugation-invariant. -/
def realDescentSource {n : ℕ} (N : ℕ+) (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X) (hconj : ConjInvariant X) :
    DefSet (rawRVSpace (M := Carrier) (n + 1)) realCarrierNames where
  carrier := (descentSource N X hX).carrier
  definable := by
    have hr := (realKummerRoots N).definable.preimage_comp (fun _ : Fin 1 => (0 : Fin (n + 1)))
    have hx := (real_complexResidueImage_definable X hX hconj).preimage_comp
      (Fin.succ : Fin n → Fin (n + 1))
    have hd := ((rawRVSpace (M := Carrier) (n + 1)).definable_domain realCarrierNames).inter
      (hr.inter hx)
    change realCarrierNames.Definable LRV _
    convert hd using 1
    ext z
    constructor
    · rintro ⟨hz, hu⟩
      have he := rvValues_decode (⟨z, hz⟩ : (rawRVSpace (M := Carrier) (n + 1)).domain)
      change ((fun _ : Fin 1 => rvValues ((rawRVSpace (n + 1)).decode ⟨z, hz⟩) 0) ∈ _ ∧
        (rvValues ((rawRVSpace (n + 1)).decode ⟨z, hz⟩) ∘ Fin.succ) ∈ _) at hu
      rw [he] at hu
      exact ⟨hz, hu⟩
    · rintro ⟨hz, hu⟩
      refine ⟨hz, ?_⟩
      have he := rvValues_decode (⟨z, hz⟩ : (rawRVSpace (M := Carrier) (n + 1)).domain)
      change (fun _ : Fin 1 => rvValues ((rawRVSpace (n + 1)).decode ⟨z, hz⟩) 0) ∈ _ ∧
        (rvValues ((rawRVSpace (n + 1)).decode ⟨z, hz⟩) ∘ Fin.succ) ∈ _
      rwa [he]

/-- The monomial descent map `(r, y_1, ..., y_n) ↦ (r^{a_1} y_1, ..., r^{a_n} y_n)` over
`realCarrierNames`. -/
def realDescentMonomialMap {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X) (hconj : ConjInvariant X) :
    Map (realDescentSource N X hX hconj) (DefSet.univ (rawRVSpace (M := Carrier) n) realCarrierNames) := by
  let f (u : Fin (n + 1) → CanonicalRV.RVSort Carrier) : Fin n → CanonicalRV.RVSort Carrier :=
    fun i => ∏ j, u j ^ descentExponents a i j
  let F (z : Fin (n + 1) → Carrier) : Fin n → Carrier :=
    fun i => (rvIntegerMonomialTerm (descentExponents a i)).realize z
  have hF : realCarrierNames.DefinableMap LRV F :=
    fun i => Set.DefinableFun.of_empty (rvIntegerMonomialTerm (descentExponents a i)).definableFun_realize
  have he (c : (rawRVSpace (M := Carrier) (n + 1)).domain) :
      F c.val = rvValues (f ((rawRVSpace (n + 1)).decode c)) := by
    funext i
    have h := rvIntegerMonomialTerm_realize (descentExponents a i) ((rawRVSpace (n + 1)).decode c)
    rw [rvValues_decode] at h
    exact h
  have hdom (c : (rawRVSpace (M := Carrier) (n + 1)).domain) :
      F c.val ∈ (rawRVSpace (M := Carrier) n).domain := ⟨_, (he c).symm⟩
  refine Map.ofCodes (realDescentSource N X hX hconj) f F hF hdom ?_
  intro c
  apply rvValues_injective
  exact (rvValues_decode _).trans (he c)

theorem realDescentMonomialMap_range {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X) (hconj : ConjInvariant X) :
    Set.range (fun u : realDescentSource N X hX hconj => (realDescentMonomialMap N a X hX hconj u).val) =
      (descendedOriginalSet N a X hX).carrier := rfl

end RealFrames

/-- Finite-level descended `RV`-set over `realCarrierNames`, with the exact same carrier as
`descendedOriginalSet N a X hX`. -/
def realDescendedOriginalSet {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X) (hconj : ConjInvariant X) :
    DefSet (rawRVSpace (M := Carrier) n) realCarrierNames where
  carrier := (descendedOriginalSet N a X hX).carrier
  definable := (RealFrames.realDescentMonomialMap N a X hX hconj).definable_image

theorem enlargeDefSet_realDescendedOriginalSet {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (X : Set (Fin n → ℂ)) (hX : (Set.univ : Set ℂ).Definable Language.ring X)
    (hconj : ConjInvariant X) :
    enlargeDefSet (realDescendedOriginalSet N a X hX hconj) = descendedOriginalSet N a X hX :=
  RealFrames.defSet_ext rfl

/-- Rational-weight descended `RV`-set over `realCarrierNames`, with the exact same carrier as
`rationalDescendedSet q X hX`. -/
def realRationalDescendedSet {n : ℕ} (q : Fin n → ℚ) (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X) (hconj : ConjInvariant X) :
    DefSet (rawRVSpace (M := Carrier) n) realCarrierNames :=
  realDescendedOriginalSet (rationalFraming q).level (rationalFraming q).weights X hX hconj

theorem enlargeDefSet_realRationalDescendedSet {n : ℕ} (q : Fin n → ℚ) (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X) (hconj : ConjInvariant X) :
    enlargeDefSet (realRationalDescendedSet q X hX hconj) = rationalDescendedSet q X hX :=
  RealFrames.defSet_ext rfl

theorem realRationalDescent_mem_image {n : ℕ} (q : Fin n → ℚ) (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X)
    (hiX : RationalInvariant q X) (hconj : ConjInvariant X)
    (r : Fin n → CanonicalRV.RVSort Carrier) :
    r ∈ (realRationalDescendedSet q X hX hconj).carrier ↔ ∃ x ∈ X, rationalFrame q x = r :=
  rationalDescent_mem_image q X hX hiX r

theorem realRationalDescendedSet_finite_values {n : ℕ} (q : Fin n → ℚ) (X : Set (Fin n → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X) (hconj : ConjInvariant X) :
    (Set.range (fun u : realRationalDescendedSet q X hX hconj => fun i => Values.vrv (u.val i))).Finite :=
  rationalDescendedSet_finite_values q X hX

/-- Finite-level descended bijection over `realCarrierNames`. -/
def realOriginalDescendedBijection {n m : ℕ} (N : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    (X : Set (Fin n → ℂ)) (Y : Set (Fin m → ℂ))
    (hX : (Set.univ : Set ℂ).Definable Language.ring X)
    (hY : (Set.univ : Set ℂ).Definable Language.ring Y)
    (hconjX : ConjInvariant X) (hconjY : ConjInvariant Y)
    (hiX : FiniteInvariant N a X) (hiY : FiniteInvariant N b Y) (e : X ≃ Y)
    (hG : (Set.univ : Set ℂ).Definable Language.ring (framedEquivGraph X Y e))
    (hconjG : ConjInvariant (framedEquivGraph X Y e))
    (hiG : FiniteInvariant N (Fin.append a b) (framedEquivGraph X Y e)) :
    DefinableBijection (realDescendedOriginalSet N a X hX hconjX)
      (realDescendedOriginalSet N b Y hY hconjY) := by
  let A := realDescendedOriginalSet N a X hX hconjX
  let B := realDescendedOriginalSet N b Y hY hconjY
  let E : A ≃ B := actualDescendedBijection N a b X Y hX hY hiX hiY e
  let G := realDescendedOriginalSet N (Fin.append a b) (framedEquivGraph X Y e) hG hconjG
  let P := rawRVSpace (M := Carrier) n
  let Q := rawRVSpace (M := Carrier) m
  have hrel := (A.definable.left_relation P Q).inter P Q
    ((B.definable.right_relation P Q).inter P Q (append_relation_definable G))
  refine ⟨⟨E, hrel.congr P Q ?_⟩, E.bijective⟩
  intro x y
  constructor
  · rintro ⟨hx, hy, hxy⟩
    let u : descendedOriginalSet N a X hX := ⟨x, hx⟩
    let v : descendedOriginalSet N b Y hY := ⟨y, hy⟩
    have he : E u = v := (actual_descended_graph N a b X Y hX hY hiX hiY e hG hiG u v).mp hxy
    exact ⟨u, rfl, congrArg Subtype.val he⟩
  · rintro ⟨u, rfl, hy⟩
    have hv : y ∈ B.carrier := hy ▸ (E u).property
    refine ⟨u.property, hv, ?_⟩
    exact (actual_descended_graph N a b X Y hX hY hiX hiY e hG hiG u ⟨y, hv⟩).mpr
      (Subtype.ext hy)

/-- Denominator-independent descended bijection over `realCarrierNames` attached to any
`DihedralConstructible.Iso`. -/
def realRationalObjectBijection {X Y : DihedralConstructible.Object}
    (f : DihedralConstructible.Iso X Y) :
    DefinableBijection
      (realRationalDescendedSet X.rot.weights X.rot.domain X.rot.definable X.real)
      (realRationalDescendedSet Y.rot.weights Y.rot.domain Y.rot.definable Y.real) := by
  let F := rationalFraming (Fin.append X.rot.weights Y.rot.weights)
  let a : Fin X.rot.arity → ℤ := fun i => F.weights (Fin.castAdd Y.rot.arity i)
  let b : Fin Y.rot.arity → ℤ := fun i => F.weights (Fin.natAdd X.rot.arity i)
  have hq : ∀ i, X.rot.weights i = (a i : ℚ) / (F.level : ℕ) := fun i => by
    simpa only [Fin.append_left] using F.equation (Fin.castAdd Y.rot.arity i)
  have hr : ∀ i, Y.rot.weights i = (b i : ℚ) / (F.level : ℕ) := fun i => by
    simpa only [Fin.append_right] using F.equation (Fin.natAdd X.rot.arity i)
  have hiX : FiniteInvariant F.level a X.rot.domain := (rationalInvariant_iff_finite _ _ _).mp
    (by simpa only [← funext hq] using X.rot.invariant)
  have hiY : FiniteInvariant F.level b Y.rot.domain := (rationalInvariant_iff_finite _ _ _).mp
    (by simpa only [← funext hr] using Y.rot.invariant)
  have hab : Fin.append X.rot.weights Y.rot.weights =
      fun i => ((Fin.append a b i : ℤ) : ℚ) / (F.level : ℕ) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hq j
    · simpa only [Fin.append_right] using hr j
  have hiG : FiniteInvariant F.level (Fin.append a b)
      (framedEquivGraph X.rot.domain Y.rot.domain f.rot.equiv) :=
    (rationalInvariant_iff_finite _ _ _).mp (by simpa only [← hab] using f.rot.graph_invariant)
  have hx : realRationalDescendedSet X.rot.weights X.rot.domain X.rot.definable X.real =
      realDescendedOriginalSet F.level a X.rot.domain X.rot.definable X.real :=
    RealFrames.defSet_ext (rationalDescendedSet_eq_finite _ _ _ hq _ _ X.rot.invariant)
  have hy : realRationalDescendedSet Y.rot.weights Y.rot.domain Y.rot.definable Y.real =
      realDescendedOriginalSet F.level b Y.rot.domain Y.rot.definable Y.real :=
    RealFrames.defSet_ext (rationalDescendedSet_eq_finite _ _ _ hr _ _ Y.rot.invariant)
  rw [hx, hy]
  exact realOriginalDescendedBijection F.level a b X.rot.domain Y.rot.domain
    X.rot.definable Y.rot.definable X.real Y.real hiX hiY f.rot.equiv
    f.rot.graph_definable f.realGraph hiG

/-! ### Part 5: Real-ground intrinsic value-pattern sets and pieces -/

theorem complexZeroPattern_conjInvariant {n : ℕ} (Z : Set (Fin n)) :
    ConjInvariant (complexZeroPattern Z) := by
  intro x
  change (∀ i, starRingEnd ℂ (x i) = 0 ↔ i ∈ Z) ↔ ∀ i, x i = 0 ↔ i ∈ Z
  simp only [map_eq_zero]

/-- An individual finite-level rational value pattern (including zero coordinates) is definable
over `realCarrierNames`, with the exact same carrier as `originalValuePattern N a Z`. -/
def realOriginalValuePattern {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (Z : Set (Fin n)) :
    DefSet (rawRVSpace (M := Carrier) n) realCarrierNames :=
  realDescendedOriginalSet N a (complexZeroPattern Z) (complexZeroPattern_definable Z)
    (complexZeroPattern_conjInvariant Z)

/-- An individual rational value pattern `p : Fin n → WithTop ℚ` is definable over
`realCarrierNames`, with the exact same carrier as `patternSet p`. -/
def realPatternSet {n : ℕ} (p : Fin n → WithTop ℚ) :
    DefSet (rawRVSpace (M := Carrier) n) realCarrierNames :=
  realOriginalValuePattern (patternFraming p).level (patternFraming p).weights (patternFraming p).zeros

theorem enlargeDefSet_realPatternSet {n : ℕ} (p : Fin n → WithTop ℚ) :
    enlargeDefSet (realPatternSet p) = patternSet p :=
  RealFrames.defSet_ext rfl

theorem realPatternSet_mem_iff {n : ℕ} (p : Fin n → WithTop ℚ)
    (r : Fin n → CanonicalRV.RVSort Carrier) :
    r ∈ (realPatternSet p).carrier ↔ (fun i => value (taggedRVEquiv (r i))) = p :=
  patternSet_mem_iff p r

/-- The piece of a `realCarrierNames`-definable `RV`-set `A` having value pattern `p`. -/
def realPatternPiece {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) (p : Fin n → WithTop ℚ) :
    DefSet (rawRVSpace (M := Carrier) n) realCarrierNames where
  carrier := A.carrier ∩ (realPatternSet p).carrier
  definable := Space.Definable.inter _ A.definable (realPatternSet p).definable

theorem enlargeDefSet_realPatternPiece {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) (p : Fin n → WithTop ℚ) :
    enlargeDefSet (realPatternPiece A p) = patternPiece (enlargeDefSet A) p :=
  RealFrames.defSet_ext rfl

theorem realPatternPiece_mem_iff {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames)
    (p : Fin n → WithTop ℚ) (r : Fin n → CanonicalRV.RVSort Carrier) :
    r ∈ (realPatternPiece A p).carrier ↔
      r ∈ A.carrier ∧ (fun i => value (taggedRVEquiv (r i))) = p :=
  patternPiece_mem_iff (enlargeDefSet A) p r

theorem realPatternPiece_rationalSupport {n : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) realCarrierNames) (p : Fin n → WithTop ℚ) :
    RationalFrameSupport (valuePatternWeights p) (enlargeDefSet (realPatternPiece A p)) :=
  patternPiece_rationalSupport (enlargeDefSet A) p

end MotivicMilnor.Section3
