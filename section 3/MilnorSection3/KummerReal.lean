import MilnorSection3.RealGround
import MilnorSection3.Dihedral
import MilnorSection3.Trace
import FubiniTheorems.Decomposition.ConstructibleFieldDefinability
import FubiniTheorems.Prerequisites.Grothendieck.RVMonomialSyntax
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVProducts
import Section4.ResidueFieldInterpretation
import Section7.FieldConstructibility
import ProvedACFExtension

/-!
# Section 3 · Kummer coordinates over `ℝ((t))`: conjugation, `δ̂`-action, real points, and descent

Formalization of Kummer coordinates over the real parameter ground `S = ℝ((t))` in the saturated
Puiseux ambient `U` (`closedRealLaurentKummerGround`), covering the start of §3.3 (the construction
of `Θ`), Remark 3.12, and Galois/Kummer descent for sets and bijections:

1. **Positive real roots (`Part 1`)**: for every `N ≥ 1`, `r_N = rv(t^{1/N})` (with `t^{1/N} ∈ puR`
   the unique positive `N`-th root of `t`) lies in `T_N` and in `RV(puR)`, and satisfies
   `r_M^{M/N} = r_N` whenever `N ∣ M`.
2. **Kummer coordinates of rational points (`Part 2`, Remark 3.12)**: `g_{r_N}` restricts to
   bijections `(∏_j L_{a_j/N})(puC) ≃ ℂ^n` and `(∏_j L_{a_j/N})(puR) ≃ ℝ^n`; hence for any
   `U ⊆ ∏_j L_{a_j/N}` definable over `ℝ((t))`, `g_{r_N}(U(puC)) = g_{r_N}(U) ∩ ℂ^n` and
   `g_{r_N}(U(puR)) = g_{r_N}(U(puC)) ∩ ℝ^n`.
3. **Conjugation (`Part 3`)**: complex conjugation `c` fixes `r_N`, maps `U(puC)` onto itself,
   intertwines `g_{r_N}` with coordinatewise complex conjugation on `ℂ^n` (so `g_{r_N}(U(puC))` is
   conjugation-invariant), and commutes with the `puC`-restriction of every `ℝ((t))`-definable
   bijection `F : U → V` in Kummer coordinates.
4. **The `δ̂`-action (`Part 4`)**: for `σ ∈ μ̂`, `σ` maps `U(puC)` onto itself and satisfies
   `g_{r_N}(σ u) = (σ_N^{a_j} x_j)_j`; combined with `c`, the Galois action of `δ̂` on `U(puC)`
   (through `deltaHatEquivGalois`) transports via `g_{r_N}` to a finite `δ_N`-action on
   `g_{r_N}(U(puC)) ⊆ ℂ^n`, sending `σ` to `x_j ↦ σ_N^{a_j} x_j` and `c` to coordinatewise complex
   conjugation.
5. **Independence of choices (`Part 5`)**: for `N` even, `rv(-t^{1/N}) = (-1) • r_N ∈ T_N` changes
   Kummer coordinates by `(x_j)_j ↦ ((-1)^{a_j} x_j)_j`, which commutes with the `δ_N`-action;
   replacing `N` by a multiple `M`, `a_j` by `a_j (M/N)`, and `r_N` by `r_M` leaves `g(U)`
   unchanged (equality of sets).
6. **Galois descent `ℂ → ℝ` and Kummer descent over `ℝ((t))` (`Part 6`)**: every
   conjugation-invariant constructible subset of `ℂ^n` is defined over `ℝ` (proved via ACF
   quantifier elimination); conversely, every conjugation- and `μ_N`-invariant constructible subset
   `W ⊆ ℂ^n` (resp. equivariant constructible bijection `φ : W ≃ W'`) descends to an
   `ℝ((t))`-definable `U ⊆ ∏_j L_{a_j/N}` (resp. an `ℝ((t))`-definable bijection `F : U → V`) whose
   `puC`-points recover `W` (resp. `φ`) in Kummer coordinates.

## Conventions and namespaces

* Paper-level definitions and theorems live in `MotivicMilnor.Section3`.
* Auxiliary lemmas and technical constructions live in `MotivicMilnor.Section3.KummerReal`.
* Throughout, `K_amb := ModelResidue DiamondIntegral.Section8.Closed.ambient.N` is the ambient
  residue field, containing `ℂ` and `ℝ` as subfields `closedComplexResidueSubfield` and
  `closedRealResidueSubfield` (the residue fields of `puC` and `puR`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Topology HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.Section7
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2
open scoped BigOperators

namespace MotivicMilnor.Section3

/-! ### Part 0: Auxiliary infrastructure (`puC` as a substructure, residue embeddings `ℝ ⊂ ℂ ⊂ K`) -/

namespace KummerReal

/-! #### Elementary `LRV`-embeddings induce field homomorphisms on `ModelResidue` -/

section ElementaryResidue

variable {M N : Type} [LRV.Structure M] [LRV.Structure N]
variable [M ⊨ Axioms.ACVF] [N ⊨ Axioms.ACVF]

theorem elementaryRVMap_mul (e : M ↪ₑ[LRV] N) (a b : CanonicalRV.RVSort M) :
    elementaryRVMap e (a * b) = elementaryRVMap e a * elementaryRVMap e b := by
  apply Subtype.ext
  have ht : e ∘ (![a.val, b.val] : Fin 2 → M) = ![e a.val, e b.val] := by
    funext i; fin_cases i <;> rfl
  change e (a * b).val = (elementaryRVMap e a * elementaryRVMap e b).val
  rw [RVOperations.mul_val, RVOperations.mul_val]
  simpa only [iRVMul, ht, elementaryRVMap] using e.map_fun Fn.rvMul ![a.val, b.val]

theorem elementaryRVMap_inv (e : M ↪ₑ[LRV] N) (a : CanonicalRV.RVSort M) :
    elementaryRVMap e a⁻¹ = (elementaryRVMap e a)⁻¹ := by
  apply Subtype.ext
  have ht : e ∘ (![a.val] : Fin 1 → M) = ![e a.val] := by
    funext i; fin_cases i; rfl
  change e (a⁻¹).val = ((elementaryRVMap e a)⁻¹).val
  rw [RVOperations.inv_val, RVOperations.inv_val]
  simpa only [iRVInvFn, ht, elementaryRVMap] using e.map_fun Fn.rvInv ![a.val]

theorem elementaryRVMap_addK (e : M ↪ₑ[LRV] N) (a b : CanonicalRV.RVSort M) :
    elementaryRVMap e (ValuedModelMap.addK a b) =
      ValuedModelMap.addK (elementaryRVMap e a) (elementaryRVMap e b) := by
  apply Subtype.ext
  have ht : e ∘ (![a.val, b.val] : Fin 2 → M) = ![e a.val, e b.val] := by
    funext i; fin_cases i <;> rfl
  change e (iKAdd a.val b.val) = iKAdd (e a.val) (e b.val)
  simpa only [iKAdd, ht] using e.map_fun Fn.kAdd ![a.val, b.val]

theorem elementaryRVMap_inK_iff (e : M ↪ₑ[LRV] N) (a : CanonicalRV.RVSort M) :
    ValuedModelMap.inK (elementaryRVMap e a) ↔ ValuedModelMap.inK a := by
  have hu := e.map_rel Rel.memUnits ![a.val]
  have ht : e ∘ (![a.val] : Fin 1 → M) = ![e a.val] := by
    funext i; fin_cases i; rfl
  rw [ht] at hu
  have hz : elementaryRVMap e a = ValuedModelMap.zeroRV ↔ a = ValuedModelMap.zeroRV := by
    rw [RVOperations.zeroRV_eq, RVOperations.zeroRV_eq, ← elementaryRVMap_zero e,
      (elementaryRVMap_injective e).eq_iff]
  exact or_congr hu hz

/-- An elementary `LRV`-embedding `e : M ↪ₑ[LRV] N` induces a ring homomorphism
`ModelResidue M →+* ModelResidue N` compatible with `residueRV`. -/
def elementaryResidueHom (e : M ↪ₑ[LRV] N) : ModelResidue M →+* ModelResidue N where
  toFun c := residuePart (elementaryRVMap e (residueRV c))
  map_zero' := by
    rw [residueRV_zero, elementaryRVMap_zero, residuePart_zero]
  map_one' := by
    apply residueRV_injective
    have h1 := residueRV_part ((elementaryRVMap_inK_iff e (residueRV 1)).mpr (residueRV_inK 1))
    rw [h1, residueRV_one, elementaryRVMap_one, residueRV_one]
  map_mul' a b := by
    apply residueRV_injective
    have hab := residueRV_part ((elementaryRVMap_inK_iff e (residueRV (a * b))).mpr (residueRV_inK (a * b)))
    have ha := residueRV_part ((elementaryRVMap_inK_iff e (residueRV a)).mpr (residueRV_inK a))
    have hb := residueRV_part ((elementaryRVMap_inK_iff e (residueRV b)).mpr (residueRV_inK b))
    change residueRV (residuePart (elementaryRVMap e (residueRV (a * b)))) =
      residueRV (residuePart (elementaryRVMap e (residueRV a)) *
        residuePart (elementaryRVMap e (residueRV b)))
    rw [hab, residueRV_mul (M := N), ha, hb, ← elementaryRVMap_mul, ← residueRV_mul]
  map_add' a b := by
    apply residueRV_injective
    have hab := residueRV_part ((elementaryRVMap_inK_iff e (residueRV (a + b))).mpr (residueRV_inK (a + b)))
    have ha := residueRV_part ((elementaryRVMap_inK_iff e (residueRV a)).mpr (residueRV_inK a))
    have hb := residueRV_part ((elementaryRVMap_inK_iff e (residueRV b)).mpr (residueRV_inK b))
    change residueRV (residuePart (elementaryRVMap e (residueRV (a + b)))) =
      residueRV (residuePart (elementaryRVMap e (residueRV a)) +
        residuePart (elementaryRVMap e (residueRV b)))
    rw [hab, residueRV_add (M := N), ha, hb, ← elementaryRVMap_addK, ← residueRV_add]

theorem residueRV_elementaryResidueHom (e : M ↪ₑ[LRV] N) (c : ModelResidue M) :
    residueRV (elementaryResidueHom e c) = elementaryRVMap e (residueRV c) :=
  residueRV_part ((elementaryRVMap_inK_iff e _).mpr (residueRV_inK c))

end ElementaryResidue

/-! #### Carrier of `puC` inside `P.N` equals `Set.range P.e`, hence is `dcl`-closed -/

theorem vfFieldSubstructure_complexPuiseux_carrier_eq_range (P : PuiseuxAmbient) :
    (vfFieldSubstructure P.hc (ambientComplexPuiseuxSubfield P) : Set P.N) = Set.range P.e := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  ext x
  constructor
  · rintro (⟨a, ⟨f, rfl⟩, rfl⟩ | ⟨r, ⟨a, ⟨f, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl f, rfl⟩
    · refine ⟨Sum.inr (rvOfField f), ?_⟩
      exact (ambientPuiseux_rv_val P.e f).symm
  · rintro ⟨c, rfl⟩
    cases c with
    | inl f =>
      exact Or.inl ⟨ambientComplexPuiseuxHom P f, ⟨f, rfl⟩, rfl⟩
    | inr r =>
      obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
      refine Or.inr ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f),
        ⟨ambientComplexPuiseuxHom P f, ⟨f, rfl⟩, rfl⟩, ?_⟩
      exact ambientPuiseux_rv_val P.e f

/-- The image `Set.range e` of any elementary `LRV`-embedding `e : M ↪ₑ[LRV] N` is definably closed
(`dcl (range e) = range e`) in `N`. -/
theorem definableClosure_range_elementary {M N : Type} [LRV.Structure M] [LRV.Structure N]
    [N ⊨ Axioms.ACVF] (hcN : CanonicalStructure.IsCanonical (M := N))
    (e : M ↪ₑ[LRV] N) :
    definableClosure (Set.range e) = Set.range e := by
  apply Set.Subset.antisymm
  · intro y hy
    have hy1 : (Set.range e).Definable₁ LRV {y} :=
      (mem_definableClosure_iff_raw hcN (Set.range e) y).mp hy
    have hy_fin : (Set.range e).Definable LRV ({![y]} : Set (Fin 1 → N)) := by
      convert hy1.preimage_comp (fun _ : Fin 1 => (0 : Fin 1)) using 1
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h; rw [h]; rfl
      · intro h; funext i; fin_cases i; exact h
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hy_fin
    -- Build the sentence `∃ x, φ(params, x)` over `M`, using preimages in `M` for each parameter.
    let pre : ↥(Set.range e) → M := fun s => Classical.choose s.property
    have hpre : ∀ s : ↥(Set.range e), e (pre s) = s.val := fun s => Classical.choose_spec s.property
    let ψ : LRV.BoundedFormula ↥(Set.range e) 1 :=
      BoundedFormula.relabel
        (Sum.elim Sum.inl (fun _ : Fin 1 => Sum.inr (0 : Fin 1))) φ
    have hψ_N : ∀ z : N, ψ.Realize Subtype.val ![z] ↔ z = y := fun z => by
      dsimp only [ψ]
      rw [BoundedFormula.realize_relabel]
      have h0 : ((![z] : Fin 1 → N) ∘ Fin.natAdd 1 : Fin 0 → N) = default := Subsingleton.elim _ _
      have hv : (Sum.elim (Subtype.val : ↥(Set.range e) → N) ((![z] : Fin 1 → N) ∘ Fin.castAdd 0) ∘
          Sum.elim Sum.inl (fun _ : Fin 1 => Sum.inr (0 : Fin 1))) =
          Sum.elim (Subtype.val : ↥(Set.range e) → N) ![z] := by
        funext a
        cases a with
        | inl s => rfl
        | inr i => fin_cases i; rfl
      rw [h0, hv]
      have hmem := congrArg (fun S : Set (Fin 1 → N) => (![z] : Fin 1 → N) ∈ S) hφ
      have hsing : (![z] : Fin 1 → N) ∈ ({![y]} : Set (Fin 1 → N)) ↔ z = y := by
        simp only [Set.mem_singleton_iff]
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext i; fin_cases i; exact h
      exact (Iff.of_eq hmem).symm.trans hsing
    have hexN : ψ.ex.Realize (e ∘ pre) default := by
      rw [BoundedFormula.realize_ex]
      refine ⟨y, ?_⟩
      have hpre_eq : (e ∘ pre : ↥(Set.range e) → N) = Subtype.val := funext hpre
      rw [hpre_eq]
      have hsnoc : Fin.snoc (default : Fin 0 → N) y = ![y] := by
        funext i; fin_cases i; rfl
      rw [hsnoc]
      exact (hψ_N y).mpr rfl
    have hexM : ψ.ex.Realize pre default :=
      (e.map_formula ψ.ex pre).mp hexN
    rw [BoundedFormula.realize_ex] at hexM
    obtain ⟨m, hm⟩ := hexM
    have hsnocM : Fin.snoc (default : Fin 0 → M) m = ![m] := by
      funext i; fin_cases i; rfl
    rw [hsnocM] at hm
    -- Transfer `ψ` back to `N` along `e`: `e m = y`.
    let χ : LRV.Formula (↥(Set.range e) ⊕ Fin 1) := φ
    have hm_phi : χ.Realize (Sum.elim pre ![m]) := by
      dsimp only [ψ] at hm
      rw [BoundedFormula.realize_relabel] at hm
      have h0 : ((![m] : Fin 1 → M) ∘ Fin.natAdd 1 : Fin 0 → M) = default := Subsingleton.elim _ _
      have hv : (Sum.elim pre ((![m] : Fin 1 → M) ∘ Fin.castAdd 0) ∘
          Sum.elim Sum.inl (fun _ : Fin 1 => Sum.inr (0 : Fin 1))) =
          Sum.elim pre ![m] := by
        funext a
        cases a with
        | inl s => rfl
        | inr i => fin_cases i; rfl
      rw [h0, hv] at hm
      exact hm
    have hN_phi : χ.Realize (e ∘ Sum.elim pre ![m]) :=
      (e.map_formula χ (Sum.elim pre ![m])).mpr hm_phi
    have hecomp : e ∘ Sum.elim pre ![m] = Sum.elim (Subtype.val : ↥(Set.range e) → N) ![e m] := by
      funext a
      cases a with
      | inl s => exact hpre s
      | inr i => fin_cases i; rfl
    rw [hecomp] at hN_phi
    have hmem := congrArg (fun S : Set (Fin 1 → N) => (![e m] : Fin 1 → N) ∈ S) hφ
    have hsing : (![e m] : Fin 1 → N) ∈ ({![y]} : Set (Fin 1 → N)) := hmem.mpr hN_phi
    exact ⟨m, congrFun (Set.mem_singleton_iff.mp hsing) 0⟩
  · exact subset_definableClosure (Set.range e)

end KummerReal

/-- `M = puC = ℂ⟨⟨t⟩⟩` as a `TraceSubstructure` over `S = ℝ((t))` in any Puiseux ambient `P`. -/
def complexPuiseuxTraceSubstructure (P : PuiseuxAmbient) :
    TraceSubstructure (realLaurentPaperGround P) :=
  TraceSubstructure.ofSubfield (realLaurentPaperGround P)
    (ambientComplexPuiseuxSubfield P) (ambientRealLaurentSubfield_le_complexPuiseux P)

/-- `M = puC = ℂ⟨⟨t⟩⟩` as a `HenselianSubstructure` over `S = ℝ((t))` in any Puiseux ambient `P`
(proved via `henselian_iff_dcl_closed_and_nontrivial_gamma` from elementarity of `P.e`). -/
def complexPuiseuxHenselianSubstructure (P : PuiseuxAmbient) :
    HenselianSubstructure (realLaurentPaperGround P) where
  __ := complexPuiseuxTraceSubstructure P
  henselian := by
    let _ : LRV.Structure Carrier := canonicalInterpret
    have hdcl : definableClosure ((complexPuiseuxTraceSubstructure P).sub : Set P.N) =
        ((complexPuiseuxTraceSubstructure P).sub : Set P.N) := by
      change definableClosure
        (vfFieldSubstructure P.hc (ambientComplexPuiseuxSubfield P) : Set P.N) =
        (vfFieldSubstructure P.hc (ambientComplexPuiseuxSubfield P) : Set P.N)
      rw [KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range P]
      exact KummerReal.definableClosure_range_elementary P.hc P.e
    exact (henselian_iff_dcl_closed_and_nontrivial_gamma (complexPuiseuxTraceSubstructure P)).mpr
      ⟨hdcl, (complexPuiseuxTraceSubstructure P).nontrivial_gamma⟩

/-- `M = puC = ℂ⟨⟨t⟩⟩` as a `TraceSubstructure` over `closedRealLaurentKummerGround`. -/
def closedComplexPuiseuxTraceSubstructure :
    TraceSubstructure closedRealLaurentKummerGround.toPaperGround :=
  complexPuiseuxTraceSubstructure DiamondIntegral.Section8.Closed.ambient

/-- `M = puC = ℂ⟨⟨t⟩⟩` as a `HenselianSubstructure` over `closedRealLaurentKummerGround`. -/
def closedComplexPuiseuxHenselianSubstructure :
    HenselianSubstructure closedRealLaurentKummerGround.toPaperGround :=
  complexPuiseuxHenselianSubstructure DiamondIntegral.Section8.Closed.ambient

theorem closedRealPuiseux_sub_le_complexPuiseux :
    closedRealPuiseuxHenselianSubstructure.sub ≤ closedComplexPuiseuxTraceSubstructure.sub :=
  RealGround.vfFieldSubstructure_mono DiamondIntegral.Section8.Closed.ambient.hc
    (ambientRealPuiseuxSubfield_le_complexPuiseux DiamondIntegral.Section8.Closed.ambient)

/-- The `puC`-rational points `U(puC) = U ∩ RV(puC)^n` of a subset `U ⊆ RV^n` in
`closedRealLaurentKummerGround`. -/
abbrev puCPoints {n : ℕ}
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) :=
  closedComplexPuiseuxTraceSubstructure.rvTrace U

/-- The `puR`-rational points `U(puR) = U ∩ RV(puR)^n` of a subset `U ⊆ RV^n` in
`closedRealLaurentKummerGround`. -/
abbrev puRPoints {n : ℕ}
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) :=
  closedRealPuiseuxHenselianSubstructure.rvTrace U

theorem puRPoints_subset_puCPoints {n : ℕ}
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    puRPoints U ⊆ puCPoints U := fun _ hu =>
  ⟨hu.1, fun j => closedRealPuiseux_sub_le_complexPuiseux (hu.2 j)⟩

/-! #### Residue field embeddings `ℝ ⊂ ℂ ⊂ K = ModelResidue P.N` -/

/-- Canonical embedding of the complex residue field `ℂ` into `ModelResidue P.N` for any Puiseux
ambient `P`. -/
def ambientComplexResidueHom (P : PuiseuxAmbient) : ℂ →+* ModelResidue P.N :=
  letI : LRV.Structure Carrier := canonicalInterpret
  letI : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  (KummerReal.elementaryResidueHom P.e).comp complexResidueEquiv.toRingHom

/-- Canonical embedding of the real residue field `ℝ` into `ModelResidue P.N` for any Puiseux
ambient `P`. -/
def ambientRealResidueHom (P : PuiseuxAmbient) : ℝ →+* ModelResidue P.N :=
  (ambientComplexResidueHom P).comp Complex.ofRealHom

/-- The complex residue field `ℂ` viewed as a subfield of `ModelResidue P.N`. -/
def ambientComplexResidueSubfield (P : PuiseuxAmbient) : Subfield (ModelResidue P.N) :=
  (ambientComplexResidueHom P).fieldRange

/-- The real residue field `ℝ` viewed as a subfield of `ModelResidue P.N`. -/
def ambientRealResidueSubfield (P : PuiseuxAmbient) : Subfield (ModelResidue P.N) :=
  (ambientRealResidueHom P).fieldRange

/-- Ring isomorphism `ℂ ≃+* ambientComplexResidueSubfield P`. -/
def ambientComplexResidueEquiv (P : PuiseuxAmbient) : ℂ ≃+* ambientComplexResidueSubfield P :=
  RealGround.ringEquivFieldRange (ambientComplexResidueHom P)

/-- Ring isomorphism `ℝ ≃+* ambientRealResidueSubfield P`. -/
def ambientRealResidueEquiv (P : PuiseuxAmbient) : ℝ ≃+* ambientRealResidueSubfield P :=
  RealGround.ringEquivFieldRange (ambientRealResidueHom P)

theorem ambientRealResidueSubfield_le_complex (P : PuiseuxAmbient) :
    ambientRealResidueSubfield P ≤ ambientComplexResidueSubfield P := by
  rintro _ ⟨r, rfl⟩
  exact ⟨(r : ℂ), rfl⟩

theorem residueRV_ambientComplexResidueHom_val (P : PuiseuxAmbient) (c : ℂ) :
    (residueRV (ambientComplexResidueHom P c)).val = P.e (Sum.inr (residueLift c)) := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  change (residueRV (KummerReal.elementaryResidueHom P.e (complexResidueEquiv c))).val = _
  rw [KummerReal.residueRV_elementaryResidueHom]
  change P.e (residueRV (complexResidue c)).val = _
  rw [residueRV_complexResidue]
  rfl

theorem residueRV_ambientComplexResidueHom (P : PuiseuxAmbient) (c : ℂ) :
    residueRV (ambientComplexResidueHom P c) =
      CanonicalRV.encodedRv (ambientComplexFieldHom P.e c) := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  apply Subtype.ext
  rw [residueRV_ambientComplexResidueHom_val]
  change _ = (CanonicalRV.encodedRv (ambientPuiseuxFieldHom P.e (puiseuxConstant c))).val
  rw [ambientPuiseux_rv_val, normal_constant]

theorem residueRV_ambientRealResidueHom (P : PuiseuxAmbient) (r : ℝ) :
    residueRV (ambientRealResidueHom P r) =
      CanonicalRV.encodedRv (ambientRealLaurentHom P (HahnSeries.C r)) := by
  rw [ambientRealResidueHom, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
    residueRV_ambientComplexResidueHom]
  congr 1
  change ambientPuiseuxFieldHom P.e (puiseuxConstant (r : ℂ)) =
    ambientPuiseuxFieldHom P.e (realLaurentToComplexPuiseux (HahnSeries.C r))
  congr 1
  apply Subtype.ext
  ext q
  rw [puiseuxConstant_coe, HahnSeries.C_apply]
  by_cases hq : q = 0
  · subst hq
    have h0 : (0 : ℚ) = rationalExponentMap 1 0 := by simp [rationalExponentMap]
    change (single (0 : ℚ) (r : ℂ)).coeff 0 =
      (realLaurentToComplexPuiseux (HahnSeries.C r) : HahnSeries ℚ ℂ).coeff 0
    rw [coeff_single_same, h0]
    have hc : (realLaurentToComplexPuiseux (HahnSeries.C r) : HahnSeries ℚ ℂ).coeff
        (rationalExponentMap 1 0) = (realLaurentToComplexLaurent (HahnSeries.C r)).coeff 0 :=
      HahnSeries.embDomain_coeff
    rw [hc, realLaurentToComplexLaurent, RealGround.hahnMapRingHom_coeff,
      Complex.ofRealHom_eq_coe, HahnSeries.C_apply, coeff_single_same]
  · change (single (0 : ℚ) (r : ℂ)).coeff q =
      (realLaurentToComplexPuiseux (HahnSeries.C r) : HahnSeries ℚ ℂ).coeff q
    rw [coeff_single_of_ne hq]
    by_cases hmem : q ∈ Set.range (rationalExponentMap 1)
    · obtain ⟨z, rfl⟩ := hmem
      have hc : (realLaurentToComplexPuiseux (HahnSeries.C r) : HahnSeries ℚ ℂ).coeff
          (rationalExponentMap 1 z) = (realLaurentToComplexLaurent (HahnSeries.C r)).coeff z :=
        HahnSeries.embDomain_coeff
      rw [hc, realLaurentToComplexLaurent, RealGround.hahnMapRingHom_coeff,
        Complex.ofRealHom_eq_coe, HahnSeries.C_apply]
      have hz0 : z ≠ 0 := by
        intro h0
        apply hq
        rw [h0]
        simp [rationalExponentMap]
      rw [coeff_single_of_ne hz0, Complex.ofReal_zero]
    · exact (HahnSeries.embDomain_of_notMem_range hmem).symm

/-- The residue field of `puC` inside `ModelResidue P.N` is precisely `ℂ`
(`ambientComplexResidueSubfield P`). -/
theorem residueParameterField_complexPuiseux_eq (P : PuiseuxAmbient) :
    residueParameterField (complexPuiseuxTraceSubstructure P).sub =
      ambientComplexResidueSubfield P := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  ext c
  constructor
  · intro hc
    have hmem : (residueRV c).val ∈ Set.range P.e := by
      rw [← KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range P]
      exact hc
    obtain ⟨y, hy⟩ := hmem
    cases y with
    | inl f =>
      exfalso
      have hrv : iRV (P.e (Sum.inl f)) := hy ▸ (residueRV c).property
      have hrel := P.e.map_rel Rel.memRV ![Sum.inl f]
      have ht : P.e ∘ (![Sum.inl f] : Fin 1 → Carrier) = ![P.e (Sum.inl f)] := by
        funext i; fin_cases i; rfl
      rw [ht] at hrel
      exact hrel.mp hrv trivial
    | inr r =>
      have heqRV : residueRV c = elementaryRVMap P.e (rvTag r) := Subtype.ext hy.symm
      have hinK : ValuedModelMap.inK (rvTag r) :=
        (KummerReal.elementaryRVMap_inK_iff P.e (rvTag r)).mp (heqRV ▸ residueRV_inK c)
      have hinRes : inResidue r := (rvTag_inK r).mp hinK
      refine ⟨residue r, ?_⟩
      apply residueRV_injective
      apply Subtype.ext
      rw [residueRV_ambientComplexResidueHom_val, residueLift_residue r hinRes]
      exact hy
  · rintro ⟨z, rfl⟩
    change (residueRV (ambientComplexResidueHom P z)).val ∈
      (vfFieldSubstructure P.hc (ambientComplexPuiseuxSubfield P) : Set P.N)
    rw [KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range P,
      residueRV_ambientComplexResidueHom_val]
    exact ⟨Sum.inr (residueLift z), rfl⟩

/-- The residue field of `puR` inside `ModelResidue P.N` is precisely `ℝ`
(`ambientRealResidueSubfield P`). -/
theorem residueParameterField_realPuiseux_eq (P : PuiseuxAmbient) :
    residueParameterField (realPuiseuxHenselianSubstructure P).sub =
      ambientRealResidueSubfield P := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  ext c
  constructor
  · intro hc
    obtain ⟨x, ⟨f, rfl⟩, hfx⟩ := (vfFieldCarrier_rv (ambientRealPuiseuxSubfield P) (residueRV c)).mp hc
    by_cases hf : f = 0
    · refine ⟨0, ?_⟩
      apply residueRV_injective
      rw [map_zero, residueRV_zero, ← hfx, hf, map_zero,
        ValuedModelMap.encodedRv_zero, RVOperations.zeroRV_eq]
    · have hfc_ne : realPuiseuxToComplexPuiseux f ≠ 0 :=
        (map_ne_zero realPuiseuxToComplexPuiseux).mpr hf
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, residueRV_zero] at hfx
        have hval0 : ambientRealPuiseuxHom P f = 0 :=
          (CanonicalRV.encodedRv_zero_iff _).mp ((congrArg Subtype.val hfx).trans RVOperations.zero_val)
        exact hf ((map_eq_zero (ambientRealPuiseuxHom P)).mp hval0)
      have hrv_val : (residueRV c).val = P.e (Sum.inr (rvOfField (realPuiseuxToComplexPuiseux f))) := by
        rw [← hfx]
        exact ambientPuiseux_rv_val P.e (realPuiseuxToComplexPuiseux f)
      have hinK : ValuedModelMap.inK (rvTag (rvOfField (realPuiseuxToComplexPuiseux f))) :=
        (KummerReal.elementaryRVMap_inK_iff P.e _).mp
          ((show elementaryRVMap P.e (rvTag (rvOfField (realPuiseuxToComplexPuiseux f))) = residueRV c
            from Subtype.ext hrv_val.symm) ▸ residueRV_inK c)
      have hinRes : inResidue (rvOfField (realPuiseuxToComplexPuiseux f)) := (rvTag_inK _).mp hinK
      have hrv_ne : rvOfField (realPuiseuxToComplexPuiseux f) =
          some (puiseuxUnitLeadingTerm (Units.mk0 (realPuiseuxToComplexPuiseux f) hfc_ne)) := by
        rw [rvOfField, RVCalc.rv_of_ne hfc_ne]
        rfl
      have hord0 : (puiseuxUnitLeadingTerm (Units.mk0 (realPuiseuxToComplexPuiseux f) hfc_ne)).1 = 1 := by
        rw [hrv_ne] at hinRes
        exact hinRes
      have hlead : (realPuiseuxToComplexPuiseux f : HahnSeries ℚ ℂ).leadingCoeff =
          ((f : HahnSeries ℚ ℝ).leadingCoeff : ℂ) :=
        RealGround.hahnMapRingHom_leadingCoeff Complex.ofRealHom Complex.ofRealHom.injective f.val
      refine ⟨(f : HahnSeries ℚ ℝ).leadingCoeff, ?_⟩
      apply residueRV_injective
      apply Subtype.ext
      rw [ambientRealResidueHom, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
        residueRV_ambientComplexResidueHom_val, hrv_val]
      congr 1
      congr 1
      rw [hrv_ne]
      have hlc_ne : ((f : HahnSeries ℚ ℝ).leadingCoeff : ℂ) ≠ 0 := by
        rw [← hlead]
        exact HahnSeries.leadingCoeff_ne_zero.mpr (fun h => hfc_ne (Subtype.ext h))
      simp only [residueLift, hlc_ne, ↓reduceDIte]
      congr 1
      apply Prod.ext
      · exact hord0.symm
      · apply Units.ext
        exact hlead.symm
  · rintro ⟨r, rfl⟩
    change (residueRV (ambientRealResidueHom P r)).val ∈
      (vfFieldSubstructure P.hc (ambientRealPuiseuxSubfield P) : Set P.N)
    rw [residueRV_ambientRealResidueHom]
    exact Or.inr ⟨CanonicalRV.encodedRv (ambientRealLaurentHom P (HahnSeries.C r)),
      ⟨ambientRealLaurentHom P (HahnSeries.C r),
        ambientRealLaurentSubfield_le_realPuiseux P ⟨HahnSeries.C r, rfl⟩, rfl⟩, rfl⟩

/-- The residue field of the real Laurent ground `S = ℝ((t))` inside `ModelResidue P.N` is
precisely `ℝ` (`ambientRealResidueSubfield P`). -/
theorem residueParameterField_realLaurent_eq (P : PuiseuxAmbient) :
    residueParameterField (realLaurentKummerGround P).S = ambientRealResidueSubfield P := by
  apply le_antisymm
  · rw [← residueParameterField_realPuiseux_eq P]
    intro c hc
    exact RealGround.vfFieldSubstructure_mono P.hc (ambientRealLaurentSubfield_le_realPuiseux P) hc
  · rintro _ ⟨r, rfl⟩
    change (residueRV (ambientRealResidueHom P r)).val ∈ (realLaurentKummerGround P).S
    rw [residueRV_ambientRealResidueHom]
    exact Or.inr ⟨CanonicalRV.encodedRv (ambientRealLaurentHom P (HahnSeries.C r)),
      ⟨ambientRealLaurentHom P (HahnSeries.C r), ⟨HahnSeries.C r, rfl⟩, rfl⟩, rfl⟩

/-- The complex residue field `ℂ` as a subfield of `ModelResidue` in `closedRealLaurentKummerGround`. -/
abbrev closedComplexResidueSubfield :
    Subfield (ModelResidue DiamondIntegral.Section8.Closed.ambient.N) :=
  ambientComplexResidueSubfield DiamondIntegral.Section8.Closed.ambient

/-- The real residue field `ℝ` as a subfield of `ModelResidue` in `closedRealLaurentKummerGround`. -/
abbrev closedRealResidueSubfield :
    Subfield (ModelResidue DiamondIntegral.Section8.Closed.ambient.N) :=
  ambientRealResidueSubfield DiamondIntegral.Section8.Closed.ambient

/-- `ℂ^n` regarded as a subset of `K^n = (Fin n → ModelResidue U)` in `closedRealLaurentKummerGround`. -/
def closedComplexResiduePoints (n : ℕ) :
    Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N) :=
  {x | ∀ j, x j ∈ closedComplexResidueSubfield}

/-- `ℝ^n` regarded as a subset of `K^n = (Fin n → ModelResidue U)` in `closedRealLaurentKummerGround`. -/
def closedRealResiduePoints (n : ℕ) :
    Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N) :=
  {x | ∀ j, x j ∈ closedRealResidueSubfield}

theorem closedRealResiduePoints_subset_complex (n : ℕ) :
    closedRealResiduePoints n ⊆ closedComplexResiduePoints n := fun _ hx j =>
  ambientRealResidueSubfield_le_complex DiamondIntegral.Section8.Closed.ambient (hx j)

/-! ### Part 1: Positive real roots `r_N = rv(t^{1/N})` -/

section PositiveRealRoots

/-- The unique positive `N`-th root `t^{1/N} ∈ puR` embedded in the valued field `VF(U)` of
`closedRealLaurentKummerGround`. -/
def realPosNthRoot (N : ℕ+) : VF DiamondIntegral.Section8.Closed.ambient.N :=
  ambientRealPuiseuxHom DiamondIntegral.Section8.Closed.ambient (puiseuxRoot (k := ℝ) N)

theorem realPosNthRoot_pow (N : ℕ+) :
    realPosNthRoot N ^ (N : ℕ) = closedRealLaurentKummerGround.uniformizer.val := by
  rw [realPosNthRoot, ← map_pow, puiseuxRoot_pow N]
  change ambientRealPuiseuxHom DiamondIntegral.Section8.Closed.ambient
      (realLaurentToRealPuiseux (single 1 1)) = _
  rw [← RingHom.comp_apply, ← ambientRealLaurentHom_eq_comp_realPuiseux]
  rfl

theorem realPosNthRoot_eq_complex (N : ℕ+) :
    realPosNthRoot N =
      ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient (puiseuxRoot (k := ℂ) N) := by
  rw [realPosNthRoot, ambientRealPuiseuxHom_eq_comp_complexPuiseux, RingHom.comp_apply]
  congr 1
  exact RealGround.puiseuxMapRingHom_root Complex.ofRealHom N

/-- **Positive real Kummer roots (`r_N = rv(t^{1/N})`)**.

For every `N ≥ 1`, `realPosKummerRoot N` is `r_N = rv(t^{1/N})`, where `t^{1/N} = puiseuxRoot (k := ℝ) N`
is the unique positive `N`-th root of `t` in `puR` (`remark_3_6_realPuiseux_unique_pos_root`). It
belongs to the Kummer root torsor `T_N = KummerRootTorsor closedRealLaurentKummerGround N`. -/
def realPosKummerRoot (N : ℕ+) : KummerRootTorsor closedRealLaurentKummerGround N :=
  ⟨CanonicalRV.encodedRv (realPosNthRoot N), by
    change RVOperations.rvHom (realPosNthRoot N) ^ (N : ℕ) =
      RVOperations.rvHom closedRealLaurentKummerGround.uniformizer.val
    rw [← map_pow, realPosNthRoot_pow N]⟩

theorem realPosKummerRoot_val (N : ℕ+) :
    (realPosKummerRoot N).val = CanonicalRV.encodedRv (realPosNthRoot N) := rfl

/-- `r_N = rv(t^{1/N})` comes from the unique positive `N`-th root `τ ∈ puR` of `t`. -/
theorem realPosKummerRoot_unique_pos (N : ℕ+) :
    ∃! τ : RealPuiseux,
      0 < τ ∧ τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val ∧
      (realPosKummerRoot N).val =
        CanonicalRV.encodedRv (ambientRealPuiseuxHom DiamondIntegral.Section8.Closed.ambient τ) := by
  refine ⟨puiseuxRoot (k := ℝ) N, ⟨puiseuxRoot_real_pos N, puiseuxRoot_pow N, rfl⟩, ?_⟩
  rintro τ ⟨hpos, hpow, -⟩
  exact (remark_3_6_realPuiseux_unique_pos_root N).unique ⟨hpos, hpow⟩
    ⟨puiseuxRoot_real_pos N, puiseuxRoot_pow N⟩

/-- `r_N = rv(t^{1/N})` lies in `RV(puR)` (`vfFieldRVImage (ambientRealPuiseuxSubfield _)`). -/
theorem realPosKummerRoot_mem_puR (N : ℕ+) :
    (realPosKummerRoot N).val ∈
      vfFieldRVImage (ambientRealPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient) :=
  ⟨realPosNthRoot N, ⟨puiseuxRoot (k := ℝ) N, rfl⟩, rfl⟩

/-- `r_N = rv(t^{1/N})` lies in the substructure `puR` (`closedRealPuiseuxHenselianSubstructure.sub`). -/
theorem realPosKummerRoot_mem_puR_sub (N : ℕ+) :
    (realPosKummerRoot N).val.val ∈ closedRealPuiseuxHenselianSubstructure.sub :=
  Or.inr ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puR N, rfl⟩

/-- `r_N = rv(t^{1/N})` lies in `RV(puC)`. -/
theorem realPosKummerRoot_mem_puC (N : ℕ+) :
    (realPosKummerRoot N).val ∈
      vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient) :=
  ⟨realPosNthRoot N,
    ambientRealPuiseuxSubfield_le_complexPuiseux DiamondIntegral.Section8.Closed.ambient
      ⟨puiseuxRoot (k := ℝ) N, rfl⟩, rfl⟩

/-- `r_N = rv(t^{1/N})` lies in the substructure `puC` (`closedComplexPuiseuxTraceSubstructure.sub`). -/
theorem realPosKummerRoot_mem_puC_sub (N : ℕ+) :
    (realPosKummerRoot N).val.val ∈ closedComplexPuiseuxTraceSubstructure.sub :=
  closedRealPuiseux_sub_le_complexPuiseux (realPosKummerRoot_mem_puR_sub N)

/-- Compatibility of the positive real Kummer roots across levels:
whenever `N ∣ M`, `r_M^{M/N} = r_N`. -/
theorem realPosKummerRoot_compatible {N M : ℕ+} (hdiv : (N : ℕ) ∣ (M : ℕ)) :
    (realPosKummerRoot M).val ^ ((M : ℕ) / (N : ℕ)) = (realPosKummerRoot N).val := by
  have hd_pos : 0 < (M : ℕ) / (N : ℕ) := Nat.div_pos (Nat.le_of_dvd M.pos hdiv) N.pos
  let d : ℕ+ := ⟨(M : ℕ) / (N : ℕ), hd_pos⟩
  have hM : N * d = M := by
    apply Subtype.ext
    change (N : ℕ) * ((M : ℕ) / (N : ℕ)) = (M : ℕ)
    exact Nat.mul_div_cancel' hdiv
  have htrans : (puiseuxRoot (k := ℝ) M) ^ (d : ℕ) = puiseuxRoot (k := ℝ) N := by
    rw [← hM]
    exact puiseuxRoot_transition (k := ℝ) N d
  change RVOperations.rvHom (realPosNthRoot M) ^ (d : ℕ) = RVOperations.rvHom (realPosNthRoot N)
  rw [← map_pow, realPosNthRoot, ← map_pow, htrans]
  rfl

theorem realPosKummerRoot_concrete_val (N : ℕ+) :
    (realPosKummerRoot N).val.val =
      DiamondIntegral.Section8.Closed.ambient.e
        (Sum.inr (some (Multiplicative.ofAdd ((1 : ℚ) / (N : ℕ)), 1))) := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  rw [realPosKummerRoot_val, realPosNthRoot_eq_complex,
    ambientPuiseux_rv_val DiamondIntegral.Section8.Closed.ambient.e (puiseuxRoot (k := ℂ) N)]
  congr 1
  congr 1
  have hne : puiseuxRoot (k := ℂ) N ≠ 0 := puiseuxRoot_ne_zero N
  rw [rvOfField, RVCalc.rv_of_ne hne]
  change some (puiseuxUnitLeadingTerm (Units.mk0 (puiseuxRoot (k := ℂ) N) hne)) = _
  congr 1
  apply Prod.ext
  · change Multiplicative.ofAdd (puiseuxRoot (k := ℂ) N : HahnSeries ℚ ℂ).order = _
    rw [puiseuxRoot_coe, order_single one_ne_zero]
  · apply Units.ext
    change (puiseuxRoot (k := ℂ) N : HahnSeries ℚ ℂ).leadingCoeff = 1
    rw [puiseuxRoot_coe, leadingCoeff_of_single]

end PositiveRealRoots

/-! ### Part 2: Kummer coordinates of `puC`- and `puR`-rational points (Remark 3.12) -/

namespace KummerReal

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Generic substructure restriction lemma for Kummer coordinates: if an `LRV`-substructure `B`
contains the chosen Kummer root `r ∈ T_N`, then `u ∈ ∏_j L_{a_j/N}` has all coordinates in `B` iff
its Kummer coordinates `g_r(u)` all lie in `residueParameterField B`. -/
theorem kummerCoord_mem_substructure_iff (K : KummerGround M) {n : ℕ}
    (N : ℕ+) (a : Fin n → ℤ) (r : KummerRootTorsor K N)
    (B : LRV.Substructure M) (hrB : r.val.val ∈ B)
    (u : ValueLineProduct K N a) :
    (∀ j : Fin n, (u j).val.val ∈ B) ↔
      (∀ j : Fin n, kummerCoord K N a r u j ∈ residueParameterField B) := by
  constructor
  · intro hu j
    change (residueRV (kummerCoord K N a r u j)).val ∈ B
    rw [residueRV_kummerCoord_apply, div_eq_mul_inv]
    exact rv_mul_mem_base B (hu j) (rv_inv_mem_base B (Kummer.rv_zpow_mem_base B hrB (a j)))
  · intro hx j
    have heq : (u j).val = r.val ^ (a j) * residueRV (kummerCoord K N a r u j) := by
      rw [residueRV_kummerCoord_apply, mul_comm,
        div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero K N r (a j))]
    rw [heq]
    exact rv_mul_mem_base B (Kummer.rv_zpow_mem_base B hrB (a j)) (hx j)

/-- Set-image form of `kummerCoord_mem_substructure_iff`: intersecting `U` with `B^n` corresponds
under `g_r` to intersecting `g_r(U)` with `(residueParameterField B)^n`. -/
theorem kummerCoordImage_inter_substructure (K : KummerGround M) {n : ℕ}
    (N : ℕ+) (a : Fin n → ℤ) (r : KummerRootTorsor K N)
    (B : LRV.Substructure M) (hrB : r.val.val ∈ B)
    (U : Set (Fin n → CanonicalRV.RVSort M)) :
    kummerCoordImage K N a r (U ∩ {u | ∀ j, (u j).val ∈ B}) =
      kummerCoordImage K N a r U ∩ {x | ∀ j, x j ∈ residueParameterField B} := by
  ext x
  simp only [kummerCoordImage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  constructor
  · intro hB j
    change (residueRV (x j)).val ∈ B
    have heq : residueRV (x j) = (r.val ^ (a j))⁻¹ * (r.val ^ (a j) * residueRV (x j)) := by
      rw [inv_mul_cancel_left₀ (kummerRootTorsor_zpow_ne_zero K N r (a j))]
    rw [heq]
    exact rv_mul_mem_base B (rv_inv_mem_base B (Kummer.rv_zpow_mem_base B hrB (a j))) (hB j)
  · intro hx j
    exact rv_mul_mem_base B (Kummer.rv_zpow_mem_base B hrB (a j)) (hx j)

end KummerReal

section RationalPoints

private abbrev K_real := closedRealLaurentKummerGround
private abbrev U_amb := DiamondIntegral.Section8.Closed.ambient.N

/-- A point `u ∈ ∏_j L_{a_j/N}` lies in `(∏_j L_{a_j/N})(puC)` iff its Kummer coordinates
`g_{r_N}(u)` lie in `ℂ^n ⊆ K^n`. -/
theorem kummerCoord_puC_iff {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (u : ValueLineProduct closedRealLaurentKummerGround N a) :
    (fun j => (u j).val) ∈ closedComplexPuiseuxTraceSubstructure.rvPoints n ↔
      kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) u ∈
        closedComplexResiduePoints n := by
  have h := KummerReal.kummerCoord_mem_substructure_iff closedRealLaurentKummerGround N a
    (realPosKummerRoot N) closedComplexPuiseuxTraceSubstructure.sub
    (realPosKummerRoot_mem_puC_sub N) u
  have hres : residueParameterField closedComplexPuiseuxTraceSubstructure.sub =
      closedComplexResidueSubfield :=
    residueParameterField_complexPuiseux_eq DiamondIntegral.Section8.Closed.ambient
  rw [hres] at h
  exact h

/-- A point `u ∈ ∏_j L_{a_j/N}` lies in `(∏_j L_{a_j/N})(puR)` iff its Kummer coordinates
`g_{r_N}(u)` lie in `ℝ^n ⊆ K^n`. -/
theorem kummerCoord_puR_iff {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (u : ValueLineProduct closedRealLaurentKummerGround N a) :
    (fun j => (u j).val) ∈ closedRealPuiseuxHenselianSubstructure.rvPoints n ↔
      kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) u ∈
        closedRealResiduePoints n := by
  have h := KummerReal.kummerCoord_mem_substructure_iff closedRealLaurentKummerGround N a
    (realPosKummerRoot N) closedRealPuiseuxHenselianSubstructure.sub
    (realPosKummerRoot_mem_puR_sub N) u
  have hres : residueParameterField closedRealPuiseuxHenselianSubstructure.sub =
      closedRealResidueSubfield :=
    residueParameterField_realPuiseux_eq DiamondIntegral.Section8.Closed.ambient
  rw [hres] at h
  exact h

/-- **Part 2 (bijection on `puC`-points)**.

In Lean, `g_{r_N}` restricts to a bijection from `(∏_j L_{a_j/N})(puC)` (`puCPoints`) onto
`ℂ^n` viewed as `closedComplexResiduePoints n ⊆ (Fin n → ModelResidue)`. -/
def kummerCoordPuCEquiv {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) ≃
      closedComplexResiduePoints n where
  toFun u :=
    let v : ValueLineProduct closedRealLaurentKummerGround N a :=
      (valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u.val, u.property.1⟩
    ⟨kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v,
      (kummerCoord_puC_iff N a v).mp u.property.2⟩
  invFun x :=
    let v := (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)).symm x.val
    ⟨fun j => (v j).val, ⟨fun j => (v j).property, (kummerCoord_puC_iff N a v).mpr (by
      have hv : kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v = x.val :=
        (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)).apply_symm_apply x.val
      rw [hv]
      exact x.property)⟩⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    have h := (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)).symm_apply_apply
      ((valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u.val, u.property.1⟩)
    exact congrArg (fun v : ValueLineProduct closedRealLaurentKummerGround N a => (v j).val) h
  right_inv x := by
    apply Subtype.ext
    exact (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)).apply_symm_apply x.val

/-- Bijection between `ℂ^n` (`Fin n → ℂ`) and the embedded `closedComplexResiduePoints n ⊆ K^n`. -/
def complexTupleEquivResiduePoints (n : ℕ) : (Fin n → ℂ) ≃ closedComplexResiduePoints n where
  toFun x := ⟨ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x,
    fun j => ⟨x j, rfl⟩⟩
  invFun y j := (ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient).symm
    ⟨y.val j, y.property j⟩
  left_inv x := by
    funext j
    exact (ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient).symm_apply_apply (x j)
  right_inv y := by
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val
      ((ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient).apply_symm_apply
        ⟨y.val j, y.property j⟩)

/-- Bijection between `ℝ^n` (`Fin n → ℝ`) and the embedded `closedRealResiduePoints n ⊆ K^n`. -/
def realTupleEquivResiduePoints (n : ℕ) : (Fin n → ℝ) ≃ closedRealResiduePoints n where
  toFun x := ⟨ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x,
    fun j => ⟨x j, rfl⟩⟩
  invFun y j := (ambientRealResidueEquiv DiamondIntegral.Section8.Closed.ambient).symm
    ⟨y.val j, y.property j⟩
  left_inv x := by
    funext j
    exact (ambientRealResidueEquiv DiamondIntegral.Section8.Closed.ambient).symm_apply_apply (x j)
  right_inv y := by
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val
      ((ambientRealResidueEquiv DiamondIntegral.Section8.Closed.ambient).apply_symm_apply
        ⟨y.val j, y.property j⟩)

/-- Restriction of Kummer coordinates `g_{r_N}` to a bijection `(∏_j L_{a_j/N})(puC) ≃ (Fin n → ℂ)`. -/
def kummerCoordPuCEquivComplex {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) ≃ (Fin n → ℂ) :=
  (kummerCoordPuCEquiv N a).trans (complexTupleEquivResiduePoints n).symm

/-- Explicit inverse formula for `kummerCoordPuCEquivComplex`:
`x ↦ (r_N^{a_j} * residueRV (ι(x_j)))_j`. -/
@[simp]
theorem kummerCoordPuCEquivComplex_symm_apply {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (x : Fin n → ℂ) (j : Fin n) :
    ((kummerCoordPuCEquivComplex N a).symm x).val j =
      (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x j)) := rfl

/-- Explicit forward compatibility of `kummerCoordPuCEquivComplex` with `kummerCoord`. -/
theorem kummerCoordPuCEquivComplex_spec {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (u : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a)) (j : Fin n) :
    ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient
        (kummerCoordPuCEquivComplex N a u j) =
      kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)
        ((valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u.val, u.property.1⟩) j := by
  have h := congrArg (fun y : closedComplexResiduePoints n => y.val j)
    ((complexTupleEquivResiduePoints n).apply_symm_apply (kummerCoordPuCEquiv N a u))
  exact h

/-- **Part 2 (bijection on `puR`-points)**.

In Lean, `g_{r_N}` restricts to a bijection from `(∏_j L_{a_j/N})(puR)` (`puRPoints`) onto
`ℝ^n` viewed as `closedRealResiduePoints n ⊆ (Fin n → ModelResidue)`. -/
def kummerCoordPuREquiv {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    puRPoints (valueLineProductSet closedRealLaurentKummerGround N a) ≃
      closedRealResiduePoints n where
  toFun u :=
    let v : ValueLineProduct closedRealLaurentKummerGround N a :=
      (valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u.val, u.property.1⟩
    ⟨kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v,
      (kummerCoord_puR_iff N a v).mp u.property.2⟩
  invFun x :=
    let v := (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)).symm x.val
    ⟨fun j => (v j).val, ⟨fun j => (v j).property, (kummerCoord_puR_iff N a v).mpr (by
      have hv : kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v = x.val :=
        (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)).apply_symm_apply x.val
      rw [hv]
      exact x.property)⟩⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    have h := (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)).symm_apply_apply
      ((valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u.val, u.property.1⟩)
    exact congrArg (fun v : ValueLineProduct closedRealLaurentKummerGround N a => (v j).val) h
  right_inv x := by
    apply Subtype.ext
    exact (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)).apply_symm_apply x.val

/-- Restriction of Kummer coordinates `g_{r_N}` to a bijection `(∏_j L_{a_j/N})(puR) ≃ (Fin n → ℝ)`. -/
def kummerCoordPuREquivReal {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    puRPoints (valueLineProductSet closedRealLaurentKummerGround N a) ≃ (Fin n → ℝ) :=
  (kummerCoordPuREquiv N a).trans (realTupleEquivResiduePoints n).symm

@[simp]
theorem kummerCoordPuREquivReal_symm_apply {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (x : Fin n → ℝ) (j : Fin n) :
    ((kummerCoordPuREquivReal N a).symm x).val j =
      (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient (x j)) := rfl

/-- For any subset `U ⊆ RV^n`, `g_{r_N}(U(puC)) = g_{r_N}(U) ∩ ℂ^n` inside `K^n`. -/
theorem kummerCoordImage_puCPoints {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U) =
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U ∩
        closedComplexResiduePoints n := by
  have h := KummerReal.kummerCoordImage_inter_substructure closedRealLaurentKummerGround N a
    (realPosKummerRoot N) closedComplexPuiseuxTraceSubstructure.sub
    (realPosKummerRoot_mem_puC_sub N) U
  have hres : residueParameterField closedComplexPuiseuxTraceSubstructure.sub =
      closedComplexResidueSubfield :=
    residueParameterField_complexPuiseux_eq DiamondIntegral.Section8.Closed.ambient
  simpa only [puCPoints, TraceSubstructure.rvTrace, TraceSubstructure.rvPoints,
    closedComplexResiduePoints, hres] using h

/-- For any subset `U ⊆ RV^n`, `g_{r_N}(U(puR)) = g_{r_N}(U) ∩ ℝ^n` inside `K^n`. -/
theorem kummerCoordImage_puRPoints_eq_inter_real {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puRPoints U) =
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U ∩
        closedRealResiduePoints n := by
  have h := KummerReal.kummerCoordImage_inter_substructure closedRealLaurentKummerGround N a
    (realPosKummerRoot N) closedRealPuiseuxHenselianSubstructure.sub
    (realPosKummerRoot_mem_puR_sub N) U
  have hres : residueParameterField closedRealPuiseuxHenselianSubstructure.sub =
      closedRealResidueSubfield :=
    residueParameterField_realPuiseux_eq DiamondIntegral.Section8.Closed.ambient
  simpa only [puRPoints, TraceSubstructure.rvTrace, TraceSubstructure.rvPoints,
    closedRealResiduePoints, hres] using h

/-- For any subset `U ⊆ RV^n`, `g_{r_N}(U(puR)) = g_{r_N}(U(puC)) ∩ ℝ^n` inside `K^n`. -/
theorem kummerCoordImage_puRPoints {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puRPoints U) =
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U) ∩
        closedRealResiduePoints n := by
  rw [kummerCoordImage_puRPoints_eq_inter_real, kummerCoordImage_puCPoints, Set.inter_assoc,
    Set.inter_eq_right.mpr (closedRealResiduePoints_subset_complex n)]

/-- The `ℂ^n`-valued Kummer coordinate image `g_{r_N}(U(puC)) ⊆ ℂ^n` of a subset `U ⊆ RV^n`
(pullback of `kummerCoordImage` along `ambientComplexResidueHom`). -/
def kummerCoordComplexImage {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    Set (Fin n → ℂ) :=
  {x | (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈
    kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U}

theorem mem_kummerCoordComplexImage_iff {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N))
    (x : Fin n → ℂ) :
    x ∈ kummerCoordComplexImage N a U ↔
      (fun j => (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x j))) ∈ U :=
  Iff.rfl

theorem kummerCoordComplexImage_eq_image_puC {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordComplexImage N a U =
      kummerCoordPuCEquivComplex N a ''
        {u : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) | u.val ∈ U} := by
  ext x
  constructor
  · intro hx
    refine ⟨(kummerCoordPuCEquivComplex N a).symm x, hx,
      (kummerCoordPuCEquivComplex N a).apply_symm_apply x⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_kummerCoordComplexImage_iff]
    have heq : (fun j => (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient
          (kummerCoordPuCEquivComplex N a u j))) = u.val := by
      funext j
      rw [kummerCoordPuCEquivComplex_spec N a u j, residueRV_kummerCoord_apply, mul_comm,
        div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
          (realPosKummerRoot N) (a j))]
      rfl
    rw [heq]
    exact hu

theorem kummerCoordComplexImage_puCPoints {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordComplexImage N a (puCPoints U) = kummerCoordComplexImage N a U := by
  ext x
  simp only [kummerCoordComplexImage, Set.mem_ofPred_eq, kummerCoordImage_puCPoints,
    Set.mem_inter_iff]
  exact and_iff_left (fun j => ⟨x j, rfl⟩)

/-- The image of `kummerCoordComplexImage N a U` under `ℂ^n ↪ K^n` is literally
`g_{r_N}(U(puC)) = kummerCoordImage _ N a r_N (puCPoints U)`. -/
theorem image_kummerCoordComplexImage_eq {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    (fun x : Fin n → ℂ => ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ''
        kummerCoordComplexImage N a U =
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U) := by
  rw [kummerCoordImage_puCPoints]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, fun j => ⟨x j, rfl⟩⟩
  · rintro ⟨hyU, hyC⟩
    refine ⟨(complexTupleEquivResiduePoints n).symm ⟨y, hyC⟩, ?_, ?_⟩
    · change ((complexTupleEquivResiduePoints n) ((complexTupleEquivResiduePoints n).symm ⟨y, hyC⟩)).val ∈
        kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U
      rw [Equiv.apply_symm_apply]
      exact hyU
    · exact congrArg Subtype.val ((complexTupleEquivResiduePoints n).apply_symm_apply ⟨y, hyC⟩)

/-- **Remark 3.12 (real points in Kummer coordinates)**.

For any `ℝ((t))`-definable `U ⊆ ∏_j L_{a_j/N}` (`GammaGroundDefSet` of
`closedRealLaurentKummerGround`), `g_{r_N}` carries `U(puC)` onto `g_{r_N}(U) ∩ ℂ^n` and carries
`U(puR)` onto `g_{r_N}(U(puC)) ∩ ℝ^n` (stated both in `K^n` and as real-valued tuples in `ℂ^n`). -/
theorem remark_3_12_kummerCoord_realPoints {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (_hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a) :
    kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U.carrier) =
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U.carrier ∩
        closedComplexResiduePoints n ∧
    kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puRPoints U.carrier) =
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U.carrier) ∩
        closedRealResiduePoints n ∧
    kummerCoordComplexImage N a (puRPoints U.carrier) =
      kummerCoordComplexImage N a U.carrier ∩ {x : Fin n → ℂ | ∀ j, x j ∈ Complex.ofRealHom.fieldRange} := by
  refine ⟨kummerCoordImage_puCPoints N a U.carrier, kummerCoordImage_puRPoints N a U.carrier, ?_⟩
  ext x
  simp only [kummerCoordComplexImage, Set.mem_ofPred_eq, kummerCoordImage_puRPoints_eq_inter_real,
    Set.mem_inter_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hx j
    obtain ⟨r, hr⟩ := hx j
    refine ⟨r, ?_⟩
    exact (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient).injective hr
  · intro hx j
    obtain ⟨r, hr⟩ := hx j
    exact ⟨r, congrArg (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient) hr⟩

end RationalPoints

/-! ### Part 3 & Part 4: Conjugation and the `δ̂`-action on `puC`-points and Kummer coordinates -/

namespace KummerReal

/-! #### Full `δ̂`-action as `LRV`-automorphisms of `Carrier` fixing `ℝ((t))` -/

/-- `LRV`-automorphism `Carrier ≃[LRV] Carrier` attached to any `g ∈ δ̂` (`deltaHat`), sending
`deltaHatInl σ ↦ canonicalLanguageAction σ` and `deltaHatConj ↦ puiseuxConjLanguageEquiv`. -/
def deltaHatCarrierEquiv (g : deltaHat) : Carrier ≃ Carrier :=
  let p := deltaHatEquivSemidirect g
  if p.right = 1 then
    carrierAction p.left
  else
    RealGround.puiseuxConjCarrier.trans (carrierAction p.left)

theorem deltaHatCarrierEquiv_inl_vf (g : deltaHat) (f : ComplexPuiseux) :
    deltaHatCarrierEquiv g (Sum.inl f) = Sum.inl (deltaHatEquivGalois g f) := by
  dsimp only [deltaHatCarrierEquiv]
  set p := deltaHatEquivSemidirect g
  have hgal : deltaHatEquivGalois g f = Dihedral.semidirectToRealLaurentGaloisHom p f := rfl
  rw [hgal]
  rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj p.right with hr | hr
  · rw [ite_eq_left hr]
    change Sum.inl (puiseuxRootSystemAction p.left f) =
      Sum.inl (Dihedral.muHatToRealLaurentGalois p.left (Dihedral.realPuiseuxToRealLaurentAut p.right f))
    rw [hr, map_one, AlgEquiv.one_apply]
    rfl
  · rw [ite_eq_right (hr ▸ Dihedral.puiseuxConjOverRealPuiseux_ne_one)]
    change Sum.inl (puiseuxRootSystemAction p.left (puiseuxConj f)) =
      Sum.inl (Dihedral.muHatToRealLaurentGalois p.left (Dihedral.realPuiseuxToRealLaurentAut p.right f))
    rw [hr]
    rfl

theorem deltaHatCarrierEquiv_inr_rv (g : deltaHat) (f : ComplexPuiseux) :
    deltaHatCarrierEquiv g (Sum.inr (rvOfField f)) = Sum.inr (rvOfField (deltaHatEquivGalois g f)) := by
  dsimp only [deltaHatCarrierEquiv]
  set p := deltaHatEquivSemidirect g
  have hgal : deltaHatEquivGalois g f = Dihedral.semidirectToRealLaurentGaloisHom p f := rfl
  rw [hgal]
  rcases Dihedral.galPuiseuxOverReal_eq_one_or_conj p.right with hr | hr
  · rw [ite_eq_left hr]
    change Sum.inr (rvAction p.left (rvOfField f)) = _
    rw [rvAction_rv]
    congr 1; congr 1
    change puiseuxRootSystemAction p.left f =
      Dihedral.muHatToRealLaurentGalois p.left (Dihedral.realPuiseuxToRealLaurentAut p.right f)
    rw [hr, map_one, AlgEquiv.one_apply]; rfl
  · rw [ite_eq_right (hr ▸ Dihedral.puiseuxConjOverRealPuiseux_ne_one)]
    change Sum.inr (rvAction p.left (puiseuxConjNormalRV (rvOfField f))) = _
    rw [puiseuxConjNormalRV_rvOfField, rvAction_rv]
    congr 1; congr 1
    change puiseuxRootSystemAction p.left (puiseuxConj f) =
      Dihedral.muHatToRealLaurentGalois p.left (Dihedral.realPuiseuxToRealLaurentAut p.right f)
    rw [hr]; rfl

/-- Each `g ∈ δ̂` acts as a full `LRV`-automorphism of `(Carrier, canonicalInterpret)`. -/
def deltaHatLanguageEquiv (g : deltaHat) :
    @FirstOrder.Language.Equiv LRV Carrier Carrier canonicalInterpret canonicalInterpret :=
  letI : LRV.Structure Carrier := canonicalInterpret
  let p := deltaHatEquivSemidirect g
  if p.right = 1 then
    canonicalLanguageAction p.left
  else
    (canonicalLanguageAction p.left).comp puiseuxConjLanguageEquiv

theorem deltaHatLanguageEquiv_apply (g : deltaHat) (x : Carrier) :
    deltaHatLanguageEquiv g x = deltaHatCarrierEquiv g x := by
  dsimp only [deltaHatLanguageEquiv, deltaHatCarrierEquiv]
  split_ifs <;> rfl

theorem deltaHatLanguageEquiv_one (x : Carrier) :
    deltaHatLanguageEquiv 1 x = x := by
  rw [deltaHatLanguageEquiv_apply]
  cases x with
  | inl f => rw [deltaHatCarrierEquiv_inl_vf, map_one]; rfl
  | inr r =>
    obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
    rw [deltaHatCarrierEquiv_inr_rv, map_one]; rfl

theorem deltaHatLanguageEquiv_mul (g₁ g₂ : deltaHat) (x : Carrier) :
    deltaHatLanguageEquiv (g₁ * g₂) x =
      deltaHatLanguageEquiv g₁ (deltaHatLanguageEquiv g₂ x) := by
  rw [deltaHatLanguageEquiv_apply, deltaHatLanguageEquiv_apply, deltaHatLanguageEquiv_apply]
  cases x with
  | inl f =>
    rw [deltaHatCarrierEquiv_inl_vf, deltaHatCarrierEquiv_inl_vf, deltaHatCarrierEquiv_inl_vf, map_mul]
    rfl
  | inr r =>
    obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
    rw [deltaHatCarrierEquiv_inr_rv, deltaHatCarrierEquiv_inr_rv, deltaHatCarrierEquiv_inr_rv, map_mul]
    rfl

theorem deltaHatLanguageEquiv_inl (σ : muHat) (x : Carrier) :
    deltaHatLanguageEquiv (deltaHatInl σ) x = canonicalLanguageAction σ x := by
  rw [deltaHatLanguageEquiv_apply]
  cases x with
  | inl f =>
    rw [deltaHatCarrierEquiv_inl_vf, deltaHatEquivGalois_inl_apply]
    rfl
  | inr r =>
    obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
    rw [deltaHatCarrierEquiv_inr_rv, deltaHatEquivGalois_inl_apply]
    change Sum.inr (rvOfField (puiseuxRootSystemAction σ f)) = Sum.inr (rvAction σ (rvOfField f))
    rw [rvAction_rv]

theorem deltaHatLanguageEquiv_conj (x : Carrier) :
    deltaHatLanguageEquiv deltaHatConj x = puiseuxConjLanguageEquiv x := by
  rw [deltaHatLanguageEquiv_apply]
  cases x with
  | inl f =>
    rw [deltaHatCarrierEquiv_inl_vf, deltaHatEquivGalois_conj]
    rfl
  | inr r =>
    obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
    rw [deltaHatCarrierEquiv_inr_rv, deltaHatEquivGalois_conj]
    change Sum.inr (rvOfField (puiseuxConj f)) = Sum.inr (puiseuxConjNormalRV (rvOfField f))
    rw [puiseuxConjNormalRV_rvOfField]

/-- Every element of `Carrier` whose image under `P.e` lies in the real Laurent parameter
substructure `ℝ((t))` is fixed by `deltaHatLanguageEquiv g` for every `g ∈ δ̂`. -/
theorem deltaHatLanguageEquiv_fixes_realLaurent (P : PuiseuxAmbient) (g : deltaHat)
    (x : Carrier) (hx : P.e x ∈ (realLaurentKummerGround P).S) :
    deltaHatLanguageEquiv g x = x := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  rw [deltaHatLanguageEquiv_apply]
  rcases hx with ⟨a, ⟨f, rfl⟩, hxa⟩ | ⟨r, ⟨a, ⟨f, rfl⟩, rfl⟩, hxr⟩
  · have hx_eq : x = Sum.inl (realLaurentToComplexPuiseux f) := P.e.injective hxa.symm
    rw [hx_eq, deltaHatCarrierEquiv_inl_vf]
    congr 1
    exact (deltaHatEquivGalois g).commutes ⟨realLaurentToComplexPuiseux f, ⟨f, rfl⟩⟩
  · have hx_eq : x = Sum.inr (rvOfField (realLaurentToComplexPuiseux f)) := by
      apply P.e.injective
      rw [← hxr]
      exact ambientPuiseux_rv_val P.e (realLaurentToComplexPuiseux f)
    rw [hx_eq, deltaHatCarrierEquiv_inr_rv]
    congr 1; congr 1
    exact (deltaHatEquivGalois g).commutes ⟨realLaurentToComplexPuiseux f, ⟨f, rfl⟩⟩

/-- **Master invariance lemma**: any `ℝ((t))`-definable set `A ⊆ (P.N)^n` in `LRV` is invariant
under every `g ∈ δ̂` on `P.e`-images (i.e. on `puC`-points). -/
theorem realDefinable_invariant_deltaHat (P : PuiseuxAmbient) {n : ℕ}
    {A : Set (Fin n → P.N)}
    (hA : ((realLaurentKummerGround P).S : Set P.N).Definable LRV A)
    (g : deltaHat) (z : Fin n → Carrier) :
    (fun i => P.e (deltaHatLanguageEquiv g (z i))) ∈ A ↔ (fun i => P.e (z i)) ∈ A := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let S_set : Set P.N := (realLaurentKummerGround P).S
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp (show S_set.Definable LRV A from hA)
  have hmem_range : ∀ s : ↥S_set, s.val ∈ Set.range P.e := fun s => by
    rw [← vfFieldSubstructure_complexPuiseux_carrier_eq_range P]
    exact RealGround.vfFieldSubstructure_mono P.hc
      (ambientRealLaurentSubfield_le_complexPuiseux P) s.property
  let pre : ↥S_set → Carrier := fun s => Classical.choose (hmem_range s)
  have hpre : ∀ s, P.e (pre s) = s.val := fun s => Classical.choose_spec (hmem_range s)
  have hfix : ∀ s, deltaHatLanguageEquiv g (pre s) = pre s := fun s =>
    deltaHatLanguageEquiv_fixes_realLaurent P g (pre s) (by rw [hpre s]; exact s.property)
  have h1 : (fun i => P.e (deltaHatLanguageEquiv g (z i))) ∈ A ↔
      φ.Realize (Sum.elim (Subtype.val : ↥S_set → P.N) (fun i => P.e (deltaHatLanguageEquiv g (z i)))) :=
    Iff.of_eq (congrArg (fun S => (fun i => P.e (deltaHatLanguageEquiv g (z i))) ∈ S) hφ)
  have h2 : (fun i => P.e (z i)) ∈ A ↔
      φ.Realize (Sum.elim (Subtype.val : ↥S_set → P.N) (fun i => P.e (z i))) :=
    Iff.of_eq (congrArg (fun S => (fun i => P.e (z i)) ∈ S) hφ)
  rw [h1, h2]
  have he1 : Sum.elim (Subtype.val : ↥S_set → P.N)
        (fun i => P.e (deltaHatLanguageEquiv g (z i))) =
      P.e ∘ (deltaHatLanguageEquiv g ∘ Sum.elim pre z) := by
    funext a
    cases a with
    | inl s => simp [hfix s, hpre s]
    | inr i => rfl
  have he2 : Sum.elim (Subtype.val : ↥S_set → P.N) (fun i => P.e (z i)) =
      P.e ∘ Sum.elim pre z := by
    funext a
    cases a with
    | inl s => exact (hpre s).symm
    | inr i => rfl
  rw [he1, he2, P.e.map_formula, P.e.map_formula]
  exact StrongHomClass.realize_formula (deltaHatLanguageEquiv g) φ (v := Sum.elim pre z)

/-- Transported `δ̂`-action on `RV(puC)` (`vfFieldRVImage (ambientComplexPuiseuxSubfield P)`) inside
any Puiseux ambient `P`. -/
def ambientDeltaHatRVPerm (P : PuiseuxAmbient) (g : deltaHat) :
    Equiv.Perm (vfFieldRVImage (ambientComplexPuiseuxSubfield P)) :=
  let eqvRV : PuiseuxOriginal.RV ≃ PuiseuxOriginal.RV :=
    { toFun := fun r => rvPart (deltaHatCarrierEquiv g (Sum.inr r))
      invFun := fun r => rvPart (deltaHatCarrierEquiv g⁻¹ (Sum.inr r))
      left_inv := fun r => by
        obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
        dsimp only
        rw [deltaHatCarrierEquiv_inr_rv, rvPart, deltaHatCarrierEquiv_inr_rv, rvPart,
          ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun r => by
        obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
        dsimp only
        rw [deltaHatCarrierEquiv_inr_rv, rvPart, deltaHatCarrierEquiv_inr_rv, rvPart,
          ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl }
  ((RealGround.ambientComplexPuiseuxRVEquiv P).symm.trans eqvRV).trans
    (RealGround.ambientComplexPuiseuxRVEquiv P)

theorem ambientDeltaHatRVPerm_encodedRv (P : PuiseuxAmbient) (g : deltaHat) (f : ComplexPuiseux) :
    (ambientDeltaHatRVPerm P g ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f),
        ⟨ambientComplexPuiseuxHom P f, ⟨f, rfl⟩, rfl⟩⟩).val =
      CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (deltaHatEquivGalois g f)) := by
  have heq : (⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f),
      ⟨ambientComplexPuiseuxHom P f, ⟨f, rfl⟩, rfl⟩⟩ :
        vfFieldRVImage (ambientComplexPuiseuxSubfield P)) =
      RealGround.ambientComplexPuiseuxRVEquiv P (rvOfField f) :=
    Subtype.ext (RealGround.ambientComplexPuiseuxRVEquiv_rvOfField P f).symm
  rw [heq]
  change (RealGround.ambientComplexPuiseuxRVEquiv P
    (rvPart (deltaHatCarrierEquiv g (Sum.inr
      ((RealGround.ambientComplexPuiseuxRVEquiv P).symm
        (RealGround.ambientComplexPuiseuxRVEquiv P (rvOfField f))))))).val = _
  rw [Equiv.symm_apply_apply, deltaHatCarrierEquiv_inr_rv, rvPart,
    RealGround.ambientComplexPuiseuxRVEquiv_rvOfField]

theorem ambientDeltaHatRVPerm_val (P : PuiseuxAmbient) (g : deltaHat) (r : PuiseuxOriginal.RV) :
    (ambientDeltaHatRVPerm P g (RealGround.ambientComplexPuiseuxRVEquiv P r)).val.val =
      P.e (deltaHatLanguageEquiv g (Sum.inr r)) := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  obtain ⟨f, rfl⟩ := RealGround.rvOfField_surjective r
  rw [deltaHatLanguageEquiv_apply, deltaHatCarrierEquiv_inr_rv]
  have h1 : RealGround.ambientComplexPuiseuxRVEquiv P (rvOfField f) =
      ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f),
        ⟨ambientComplexPuiseuxHom P f, ⟨f, rfl⟩, rfl⟩⟩ :=
    Subtype.ext (RealGround.ambientComplexPuiseuxRVEquiv_rvOfField P f)
  rw [h1, ambientDeltaHatRVPerm_encodedRv, ambientPuiseux_rv_val]

theorem ambientDeltaHatRVPerm_mul (P : PuiseuxAmbient) (g : deltaHat)
    (r₁ r₂ : vfFieldRVImage (ambientComplexPuiseuxSubfield P)) :
    (ambientDeltaHatRVPerm P g ⟨r₁.val * r₂.val, by
        rw [← RVOperations.mulRV_eq]
        exact vfFieldRVImage_mul (ambientComplexPuiseuxSubfield P) r₁.property r₂.property⟩).val =
      (ambientDeltaHatRVPerm P g r₁).val * (ambientDeltaHatRVPerm P g r₂).val := by
  rcases r₁ with ⟨_, _, ⟨f₁, rfl⟩, rfl⟩
  rcases r₂ with ⟨_, _, ⟨f₂, rfl⟩, rfl⟩
  have hmul : CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f₁) *
      CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f₂) =
      CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (f₁ * f₂)) := by
    rw [map_mul]
    exact (map_mul (RVOperations.rvHom (M := P.N)) _ _).symm
  have hsub : (⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f₁) *
      CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f₂), by
        rw [← RVOperations.mulRV_eq]
        exact vfFieldRVImage_mul (ambientComplexPuiseuxSubfield P)
          ⟨ambientComplexPuiseuxHom P f₁, ⟨f₁, rfl⟩, rfl⟩
          ⟨ambientComplexPuiseuxHom P f₂, ⟨f₂, rfl⟩, rfl⟩⟩ :
        vfFieldRVImage (ambientComplexPuiseuxSubfield P)) =
      ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (f₁ * f₂)),
        ⟨ambientComplexPuiseuxHom P (f₁ * f₂), ⟨f₁ * f₂, rfl⟩, rfl⟩⟩ :=
    Subtype.ext hmul
  rw [hsub, ambientDeltaHatRVPerm_encodedRv, ambientDeltaHatRVPerm_encodedRv,
    ambientDeltaHatRVPerm_encodedRv, map_mul, map_mul]
  exact map_mul (RVOperations.rvHom (M := P.N)) _ _

theorem ambientDeltaHatRVPerm_zpow (P : PuiseuxAmbient) (g : deltaHat)
    (r : vfFieldRVImage (ambientComplexPuiseuxSubfield P)) (k : ℤ) :
    (ambientDeltaHatRVPerm P g ⟨r.val ^ k, by
        rcases r with ⟨_, x, hx, rfl⟩
        exact ⟨x ^ k, (ambientComplexPuiseuxSubfield P).zpow_mem hx k,
          map_zpow₀ (RVOperations.rvHom (M := P.N)) x k⟩⟩).val =
      (ambientDeltaHatRVPerm P g r).val ^ k := by
  rcases r with ⟨_, _, ⟨f, rfl⟩, rfl⟩
  have hpow : CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f) ^ k =
      CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (f ^ k)) := by
    rw [map_zpow₀]
    exact (map_zpow₀ (RVOperations.rvHom (M := P.N)) _ k).symm
  have hsub : (⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f) ^ k, by
        exact ⟨(ambientComplexPuiseuxHom P f) ^ k,
          (ambientComplexPuiseuxSubfield P).zpow_mem ⟨f, rfl⟩ k,
          map_zpow₀ (RVOperations.rvHom (M := P.N)) _ k⟩⟩ :
        vfFieldRVImage (ambientComplexPuiseuxSubfield P)) =
      ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (f ^ k)),
        ⟨ambientComplexPuiseuxHom P (f ^ k), ⟨f ^ k, rfl⟩, rfl⟩⟩ :=
    Subtype.ext hpow
  rw [hsub, ambientDeltaHatRVPerm_encodedRv, ambientDeltaHatRVPerm_encodedRv, map_zpow₀, map_zpow₀]
  exact map_zpow₀ (RVOperations.rvHom (M := P.N)) _ k

/-- Group homomorphism `δ̂ →* Perm (RV(puC))` transporting `deltaHatEquivGalois` onto `RV(puC)` in
any Puiseux ambient `P`. -/
def ambientDeltaHatRVAction (P : PuiseuxAmbient) :
    deltaHat →* Equiv.Perm (vfFieldRVImage (ambientComplexPuiseuxSubfield P)) where
  toFun := ambientDeltaHatRVPerm P
  map_one' := by
    apply Equiv.ext
    rintro ⟨_, _, ⟨f, rfl⟩, rfl⟩
    apply Subtype.ext
    rw [ambientDeltaHatRVPerm_encodedRv, map_one]
    rfl
  map_mul' g₁ g₂ := by
    apply Equiv.ext
    rintro ⟨_, _, ⟨f, rfl⟩, rfl⟩
    apply Subtype.ext
    change (ambientDeltaHatRVPerm P (g₁ * g₂) _).val =
      (ambientDeltaHatRVPerm P g₁ (ambientDeltaHatRVPerm P g₂ _)).val
    rw [ambientDeltaHatRVPerm_encodedRv, map_mul]
    have h2 : ambientDeltaHatRVPerm P g₂ ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P f),
          ⟨ambientComplexPuiseuxHom P f, ⟨f, rfl⟩, rfl⟩⟩ =
        ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (deltaHatEquivGalois g₂ f)),
          ⟨ambientComplexPuiseuxHom P (deltaHatEquivGalois g₂ f), ⟨deltaHatEquivGalois g₂ f, rfl⟩, rfl⟩⟩ :=
      Subtype.ext (ambientDeltaHatRVPerm_encodedRv P g₂ f)
    rw [h2, ambientDeltaHatRVPerm_encodedRv]
    rfl

theorem ambientDeltaHatRVAction_conj (P : PuiseuxAmbient) :
    ambientDeltaHatRVAction P deltaHatConj = ambientPuiseuxRVConj P := by
  apply Equiv.ext
  rintro ⟨_, _, ⟨f, rfl⟩, rfl⟩
  apply Subtype.ext
  change (ambientDeltaHatRVPerm P deltaHatConj _).val = _
  rw [ambientDeltaHatRVPerm_encodedRv, ambientPuiseuxRVConj_encodedRv, deltaHatEquivGalois_conj]
  rfl

theorem ambientDeltaHatRVAction_residue (P : PuiseuxAmbient) (g : deltaHat) (z : ℂ) :
    (ambientDeltaHatRVAction P g ⟨residueRV (ambientComplexResidueHom P z), by
        rw [residueRV_ambientComplexResidueHom]
        exact ⟨ambientComplexFieldHom P.e z, ⟨puiseuxConstant z, rfl⟩, rfl⟩⟩).val =
      residueRV (ambientComplexResidueHom P ((deltaHatProj 1 g).right z)) := by
  have hsub : (⟨residueRV (ambientComplexResidueHom P z), by
        rw [residueRV_ambientComplexResidueHom]
        exact ⟨ambientComplexFieldHom P.e z, ⟨puiseuxConstant z, rfl⟩, rfl⟩⟩ :
      vfFieldRVImage (ambientComplexPuiseuxSubfield P)) =
      ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (puiseuxConstant z)),
        ⟨ambientComplexPuiseuxHom P (puiseuxConstant z), ⟨puiseuxConstant z, rfl⟩, rfl⟩⟩ :=
    Subtype.ext (residueRV_ambientComplexResidueHom P z)
  rw [hsub]
  change (ambientDeltaHatRVPerm P g _).val = _
  rw [ambientDeltaHatRVPerm_encodedRv, residueRV_ambientComplexResidueHom]
  change CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (deltaHatEquivGalois g (puiseuxConstant z))) =
    CanonicalRV.encodedRv (ambientComplexPuiseuxHom P (puiseuxConstant ((deltaHatProj 1 g).right z)))
  congr 1; congr 1
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
  · rw [deltaHatEquivGalois_inl_apply, deltaHatProj_inl]
    change puiseuxRootSystemAction σ (puiseuxConstant z) = puiseuxConstant ((1 : ℂ ≃ₐ[ℝ] ℂ) z)
    exact puiseuxAutomorphism_constant (puiseuxRootSystemAction σ) z
  · rw [map_mul, map_mul, deltaHatProj_inl, deltaHatProj_conj]
    change deltaHatEquivGalois (deltaHatInl σ) (deltaHatEquivGalois deltaHatConj (puiseuxConstant z)) =
      puiseuxConstant (((1 : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe) z)
    rw [deltaHatEquivGalois_conj, one_mul]
    change puiseuxRootSystemAction σ (puiseuxConj (puiseuxConstant z)) =
      puiseuxConstant (starRingEnd ℂ z)
    rw [puiseuxConj_puiseuxConstant, puiseuxAutomorphism_constant]

end KummerReal

section ConjugationAndDeltaHat

/-- Complex conjugation on `RV(puC)` in `closedRealLaurentKummerGround`. -/
abbrev closedPuiseuxRVConj :
    vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient) ≃
      vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient) :=
  ambientPuiseuxRVConj DiamondIntegral.Section8.Closed.ambient

/-- Coordinatewise complex conjugation on `ℂ^n` (`Fin n → ℂ`). -/
def complexTupleConj {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ :=
  fun j => starRingEnd ℂ (x j)

@[simp]
theorem complexTupleConj_apply {n : ℕ} (x : Fin n → ℂ) (j : Fin n) :
    complexTupleConj x j = starRingEnd ℂ (x j) := rfl

@[simp]
theorem complexTupleConj_conj {n : ℕ} (x : Fin n → ℂ) :
    complexTupleConj (complexTupleConj x) = x := by
  funext j; exact Complex.conj_conj (x j)

/-- Complex conjugation on the embedded complex residue subfield `closedComplexResidueSubfield ⊆ K`. -/
def closedComplexResidueConj : closedComplexResidueSubfield ≃+* closedComplexResidueSubfield :=
  ((ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient).symm.trans
    RealGround.complexConjEquiv).trans
    (ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient)

theorem closedComplexResidueConj_apply (z : ℂ) :
    (closedComplexResidueConj (ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient z) :
      ModelResidue DiamondIntegral.Section8.Closed.ambient.N) =
      ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (starRingEnd ℂ z) := by
  change (ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient
    (starRingEnd ℂ ((ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient).symm
      (ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient z))) :
      ModelResidue DiamondIntegral.Section8.Closed.ambient.N) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem closedComplexResidueConj_involutive (y : closedComplexResidueSubfield) :
    closedComplexResidueConj (closedComplexResidueConj y) = y := by
  obtain ⟨z, rfl⟩ := (ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient).surjective y
  apply Subtype.ext
  have h1 : closedComplexResidueConj (ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient z) =
      ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient (starRingEnd ℂ z) :=
    Subtype.ext (closedComplexResidueConj_apply z)
  rw [h1, closedComplexResidueConj_apply, Complex.conj_conj]
  rfl

/-- Coordinatewise complex conjugation on `closedComplexResiduePoints n ⊆ K^n`. -/
def closedComplexResidueTupleConj {n : ℕ} :
    closedComplexResiduePoints n ≃ closedComplexResiduePoints n where
  toFun x := ⟨fun j => (closedComplexResidueConj ⟨x.val j, x.property j⟩).val,
    fun j => (closedComplexResidueConj ⟨x.val j, x.property j⟩).property⟩
  invFun x := ⟨fun j => (closedComplexResidueConj ⟨x.val j, x.property j⟩).val,
    fun j => (closedComplexResidueConj ⟨x.val j, x.property j⟩).property⟩
  left_inv x := by
    apply Subtype.ext; funext j
    exact congrArg Subtype.val (closedComplexResidueConj_involutive ⟨x.val j, x.property j⟩)
  right_inv x := by
    apply Subtype.ext; funext j
    exact congrArg Subtype.val (closedComplexResidueConj_involutive ⟨x.val j, x.property j⟩)

/-- **Part 3 (conjugation fixes `r_N`)**: complex conjugation `c` on `RV(puC)` fixes the positive
real Kummer root `r_N = rv(t^{1/N})`. -/
theorem closedPuiseuxRVConj_fixes_realPosKummerRoot (N : ℕ+) :
    closedPuiseuxRVConj ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩ =
      ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩ := by
  rw [closedPuiseuxRVConj, ambientPuiseuxRVConj_fixed_iff]
  exact realPosKummerRoot_mem_puR N

/-- The Galois action of `δ̂` on `RV(puC)` (through `deltaHatEquivGalois`) in
`closedRealLaurentKummerGround`. -/
def deltaHatRVAction :
    deltaHat →* Equiv.Perm
      (vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient)) :=
  KummerReal.ambientDeltaHatRVAction DiamondIntegral.Section8.Closed.ambient

theorem deltaHatRVAction_encodedRv (g : deltaHat) (f : ComplexPuiseux) :
    (deltaHatRVAction g ⟨CanonicalRV.encodedRv
        (ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient f),
        ⟨ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient f, ⟨f, rfl⟩, rfl⟩⟩).val =
      CanonicalRV.encodedRv
        (ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient (deltaHatEquivGalois g f)) :=
  KummerReal.ambientDeltaHatRVPerm_encodedRv DiamondIntegral.Section8.Closed.ambient g f

theorem deltaHatRVAction_conj :
    deltaHatRVAction deltaHatConj = closedPuiseuxRVConj :=
  KummerReal.ambientDeltaHatRVAction_conj DiamondIntegral.Section8.Closed.ambient

/-- On `r_N = rv(t^{1/N})`, `g ∈ δ̂` acts by `r_N ↦ (g_N.left) • r_N` (in particular, `σ ∈ μ̂`
acts by `σ_N • r_N` and `c` fixes `r_N`). -/
theorem deltaHatRVAction_realPosKummerRoot (g : deltaHat) (N : ℕ+) :
    (deltaHatRVAction g ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩).val =
      residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient
        ((deltaHatProj N g).left.val : ℂ)) * (realPosKummerRoot N).val := by
  have hr : (⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩ :
      vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient)) =
      ⟨CanonicalRV.encodedRv (ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient
        (puiseuxRoot (k := ℂ) N)),
        ⟨ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient (puiseuxRoot (k := ℂ) N),
          ⟨puiseuxRoot (k := ℂ) N, rfl⟩, rfl⟩⟩ :=
    Subtype.ext (by rw [realPosKummerRoot_val, realPosNthRoot_eq_complex])
  rw [hr, deltaHatRVAction_encodedRv, residueRV_ambientComplexResidueHom, realPosKummerRoot_val,
    realPosNthRoot_eq_complex]
  change RVOperations.rvHom (ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient
      (deltaHatEquivGalois g (puiseuxRoot (k := ℂ) N))) =
    RVOperations.rvHom (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e
      ((deltaHatProj N g).left.val : ℂ)) *
      RVOperations.rvHom (ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient
        (puiseuxRoot (k := ℂ) N))
  rw [← map_mul]
  congr 1
  change ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient
      (deltaHatEquivGalois g (puiseuxRoot (k := ℂ) N)) =
    ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient
      (puiseuxConstant ((deltaHatProj N g).left.val : ℂ)) *
      ambientComplexPuiseuxHom DiamondIntegral.Section8.Closed.ambient (puiseuxRoot (k := ℂ) N)
  rw [← map_mul]
  congr 1
  have hroot_eq : deltaHatEquivGalois g (puiseuxRoot (k := ℂ) N) =
      puiseuxConstant ((deltaHatProj N g).left.val : ℂ) * puiseuxRoot (k := ℂ) N := by
    rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨σ, rfl⟩ | ⟨σ, rfl⟩
    · rw [deltaHatEquivGalois_inl_apply, deltaHatProj_inl]
      have h := remark_3_6_muHat_smul_eq_proj N σ (complexCanonicalNthRoot N)
      exact congrArg Subtype.val h
    · rw [map_mul, map_mul, deltaHatProj_inl, deltaHatProj_conj]
      change deltaHatEquivGalois (deltaHatInl σ)
          (deltaHatEquivGalois deltaHatConj (puiseuxRoot (k := ℂ) N)) = _
      rw [deltaHatEquivGalois_conj]
      change example_2_12_muHatEquivGalois σ (puiseuxConj (puiseuxRoot (k := ℂ) N)) = _
      rw [puiseuxConj_puiseuxRoot]
      have h := remark_3_6_muHat_smul_eq_proj N σ (complexCanonicalNthRoot N)
      have hleft : ((deltaNInl N (muHatProj N σ) * deltaNConj N).left.val : ℂ) =
          ((muHatProj N σ).val : ℂ) := by
        change ((muHatProj N σ * galComplexInvAction _ 1 1).val : ℂ) = _
        simp
      rw [hleft]
      exact congrArg Subtype.val h
  exact hroot_eq

/-- Coordinatewise `δ̂`-action on `RV(puC)^n = closedComplexPuiseuxTraceSubstructure.rvPoints n`. -/
def deltaHatRVTupleAction {n : ℕ} :
    deltaHat →* Equiv.Perm (closedComplexPuiseuxTraceSubstructure.rvPoints n) where
  toFun g :=
    { toFun := fun u =>
        ⟨fun j => (deltaHatRVAction g ⟨u.val j,
            (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩).val,
          fun j => (vfFieldCarrier_rv _ _).mpr (deltaHatRVAction g _).property⟩
      invFun := fun u =>
        ⟨fun j => (deltaHatRVAction g⁻¹ ⟨u.val j,
            (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩).val,
          fun j => (vfFieldCarrier_rv _ _).mpr (deltaHatRVAction g⁻¹ _).property⟩
      left_inv := fun u => by
        apply Subtype.ext; funext j
        have h := congrArg Subtype.val ((deltaHatRVAction g).symm_apply_apply
          ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩)
        change (deltaHatRVAction g⁻¹ (deltaHatRVAction g
          ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩)).val = u.val j
        rw [map_inv]
        exact h
      right_inv := fun u => by
        apply Subtype.ext; funext j
        have h := congrArg Subtype.val ((deltaHatRVAction g).apply_symm_apply
          ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩)
        change (deltaHatRVAction g (deltaHatRVAction g⁻¹
          ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩)).val = u.val j
        rw [map_inv]
        exact h }
  map_one' := by
    apply Equiv.ext; intro u; apply Subtype.ext; funext j
    simp [map_one]
  map_mul' g₁ g₂ := by
    apply Equiv.ext; intro u; apply Subtype.ext; funext j
    simp [map_mul]

/-- `MulAction` instance for `δ̂` acting on `RV(puC)^n`. -/
instance deltaHatRVTupleMulAction {n : ℕ} :
    MulAction deltaHat (closedComplexPuiseuxTraceSubstructure.rvPoints n) where
  smul g u := deltaHatRVTupleAction g u
  one_smul u := by change deltaHatRVTupleAction 1 u = u; rw [map_one]; rfl
  mul_smul g₁ g₂ u := by
    change deltaHatRVTupleAction (g₁ * g₂) u = deltaHatRVTupleAction g₁ (deltaHatRVTupleAction g₂ u)
    rw [map_mul]; rfl

/-- Coordinatewise complex conjugation on `RV(puC)^n` (`deltaHatRVTupleAction deltaHatConj`). -/
def puCRVTupleConj {n : ℕ} :
    Equiv.Perm (closedComplexPuiseuxTraceSubstructure.rvPoints n) :=
  deltaHatRVTupleAction deltaHatConj

theorem puCRVTupleConj_apply {n : ℕ}
    (u : closedComplexPuiseuxTraceSubstructure.rvPoints n) (j : Fin n) :
    (puCRVTupleConj u).val j =
      (closedPuiseuxRVConj ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩).val := by
  change (deltaHatRVAction deltaHatConj _).val = _
  rw [deltaHatRVAction_conj]

/-- **Part 3 & 4 (`δ̂`-invariance of `U(puC)`)**: for every `ℝ((t))`-definable set `U ⊆ RV^n`
(`GammaGroundDefSet` of `closedRealLaurentKummerGround`) and every `g ∈ δ̂`, `g` maps `U(puC)` into
and onto itself (`g • u ∈ U(puC) ↔ u ∈ U(puC)`). -/
theorem deltaHatRVTupleAction_mem_puCPoints_iff {n : ℕ}
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (g : deltaHat) (u : closedComplexPuiseuxTraceSubstructure.rvPoints n) :
    (g • u).val ∈ puCPoints U.carrier ↔ u.val ∈ puCPoints U.carrier := by
  have hreal : (closedRealLaurentKummerGround.S : Set DiamondIntegral.Section8.Closed.ambient.N).Definable
      LRV ((rawRVSpace n).preimage U.carrier) :=
    (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
      (rawRVSpace n) U.carrier).mp U.definable
  -- Express each `u j` as the `P.e`-image of a concrete `PuiseuxOriginal.RV`.
  let r : Fin n → PuiseuxOriginal.RV := fun j =>
    (RealGround.ambientComplexPuiseuxRVEquiv DiamondIntegral.Section8.Closed.ambient).symm
      ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩
  have hu_eq : ∀ j, (u.val j).val = DiamondIntegral.Section8.Closed.ambient.e (Sum.inr (r j)) := fun j => by
    have h1 : (RealGround.ambientComplexPuiseuxRVEquiv DiamondIntegral.Section8.Closed.ambient (r j)).val.val =
        (u.val j).val :=
      congrArg (fun x => x.val.val)
        ((RealGround.ambientComplexPuiseuxRVEquiv DiamondIntegral.Section8.Closed.ambient).apply_symm_apply
          ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩)
    rw [← h1]
    obtain ⟨f, hf⟩ := RealGround.rvOfField_surjective (r j)
    rw [← hf, RealGround.ambientComplexPuiseuxRVEquiv_rvOfField]
    let _ : LRV.Structure Carrier := canonicalInterpret
    exact ambientPuiseux_rv_val DiamondIntegral.Section8.Closed.ambient.e f
  have hgu_eq : ∀ j, ((g • u).val j).val =
      DiamondIntegral.Section8.Closed.ambient.e (KummerReal.deltaHatLanguageEquiv g (Sum.inr (r j))) := fun j => by
    change (deltaHatRVAction g ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩).val.val = _
    have h1 : (⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property j)⟩ :
        vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient)) =
        RealGround.ambientComplexPuiseuxRVEquiv DiamondIntegral.Section8.Closed.ambient (r j) :=
      ((RealGround.ambientComplexPuiseuxRVEquiv DiamondIntegral.Section8.Closed.ambient).apply_symm_apply _).symm
    rw [h1]
    exact KummerReal.ambientDeltaHatRVPerm_val DiamondIntegral.Section8.Closed.ambient g (r j)
  have hinv := KummerReal.realDefinable_invariant_deltaHat DiamondIntegral.Section8.Closed.ambient
    hreal g (fun j => Sum.inr (r j))
  have hmem_pre : ∀ v : Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N,
      rvValues v ∈ (rawRVSpace n).preimage U.carrier ↔ v ∈ U.carrier := fun v =>
    ⟨fun ⟨_, hv⟩ => by simpa only [decode_rvValues] using hv,
     fun hv => ⟨⟨v, rfl⟩, by simpa only [decode_rvValues] using hv⟩⟩
  have hfun1 : (fun j => DiamondIntegral.Section8.Closed.ambient.e
      (KummerReal.deltaHatLanguageEquiv g (Sum.inr (r j)))) = rvValues (g • u).val :=
    funext fun j => (hgu_eq j).symm
  have hfun2 : (fun j => DiamondIntegral.Section8.Closed.ambient.e (Sum.inr (r j))) =
      rvValues u.val :=
    funext fun j => (hu_eq j).symm
  rw [hfun1, hfun2, hmem_pre, hmem_pre] at hinv
  exact ⟨fun h => ⟨hinv.mp h.1, u.property⟩, fun h => ⟨hinv.mpr h.1, (g • u).property⟩⟩

/-- **Part 3 (conjugation maps `U(puC)` onto itself)**: for every `ℝ((t))`-definable set `U ⊆ RV^n`,
complex conjugation `c` maps `U(puC)` onto itself (`c u ∈ U(puC) ↔ u ∈ U(puC)`). -/
theorem puCRVTupleConj_mem_puCPoints_iff {n : ℕ}
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (u : closedComplexPuiseuxTraceSubstructure.rvPoints n) :
    (puCRVTupleConj u).val ∈ puCPoints U.carrier ↔ u.val ∈ puCPoints U.carrier :=
  deltaHatRVTupleAction_mem_puCPoints_iff U deltaHatConj u

/-- **Part 4 (`μ̂` maps `U(puC)` onto itself)**: for every `ℝ((t))`-definable set `U ⊆ RV^n` and
every `σ ∈ μ̂`, `σ` maps `U(puC)` onto itself. -/
theorem muHat_mem_puCPoints_iff {n : ℕ}
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (σ : muHat) (u : closedComplexPuiseuxTraceSubstructure.rvPoints n) :
    (deltaHatInl σ • u).val ∈ puCPoints U.carrier ↔ u.val ∈ puCPoints U.carrier :=
  deltaHatRVTupleAction_mem_puCPoints_iff U (deltaHatInl σ) u

/-- Surjectivity (image equality) form of `puCRVTupleConj_mem_puCPoints_iff`: `c` maps `U(puC)` onto
`U(puC)`. -/
theorem puCRVTupleConj_image_puCPoints {n : ℕ}
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    (fun u => (puCRVTupleConj u).val) '' {u | u.val ∈ U.carrier} = puCPoints U.carrier := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (puCRVTupleConj_mem_puCPoints_iff U u).mpr ⟨hu, u.property⟩
  · intro hv
    let u : closedComplexPuiseuxTraceSubstructure.rvPoints n := ⟨v, hv.2⟩
    refine ⟨puCRVTupleConj u, ((puCRVTupleConj_mem_puCPoints_iff U u).mpr hv).1, ?_⟩
    have hinv : puCRVTupleConj (puCRVTupleConj u) = u := by
      change (deltaHatConj • (deltaHatConj • u)) = u
      rw [← mul_smul, deltaHatConj_mul_self, one_smul]
    exact congrArg Subtype.val hinv

/-- Surjectivity (image equality) form of `deltaHatRVTupleAction_mem_puCPoints_iff`: every `g ∈ δ̂`
maps `U(puC)` onto `U(puC)`. -/
theorem deltaHat_image_puCPoints {n : ℕ}
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (g : deltaHat) :
    (fun u : closedComplexPuiseuxTraceSubstructure.rvPoints n => (g • u).val) ''
        {u | u.val ∈ U.carrier} = puCPoints U.carrier := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (deltaHatRVTupleAction_mem_puCPoints_iff U g u).mpr ⟨hu, u.property⟩
  · intro hv
    let u : closedComplexPuiseuxTraceSubstructure.rvPoints n := ⟨v, hv.2⟩
    refine ⟨g⁻¹ • u, ((deltaHatRVTupleAction_mem_puCPoints_iff U g⁻¹ u).mpr hv).1, ?_⟩
    change (g • (g⁻¹ • u)).val = v
    rw [← mul_smul, mul_inv_cancel, one_smul]

/-- The finite dihedral group `δ_N` acting on `ℂ^n` with integer weights `a : Fin n → ℤ`:
`σ_N ∈ μ_N` acts by `x_j ↦ σ_N^{a_j} x_j` and `c ∈ Gal(ℂ / ℝ)` acts by coordinatewise complex
conjugation.

Formalizes the `δ_N`-action at the start of §3.3. -/
def deltaNWeightedAction {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    deltaN N →* Equiv.Perm (Fin n → ℂ) where
  toFun g :=
    { toFun := fun x j => ((g.left.val : ℂ) ^ (a j)) * g.right (x j)
      invFun := fun x j => ((g⁻¹.left.val : ℂ) ^ (a j)) * g⁻¹.right (x j)
      left_inv := fun x => by
        funext j
        dsimp only
        have hright : g⁻¹.right (g.right (x j)) = x j := by
          change (g⁻¹.right * g.right) (x j) = x j
          have h1 : g⁻¹.right * g.right = (g⁻¹ * g).right := rfl
          rw [h1, inv_mul_cancel]; rfl
        have hmul_left : g⁻¹.left * galComplexInvAction _ g⁻¹.right g.left = 1 := by
          have h1 : (g⁻¹ * g).left = 1 := by rw [inv_mul_cancel]; rfl
          exact h1
        rw [map_mul, map_zpow₀, hright, ← mul_assoc, ← mul_zpow]
        have hgal := galComplexInvAction_rootsOfUnity_eq_apply N g⁻¹.right g.left
        rw [← hgal]
        have hprod : (g⁻¹.left.val : ℂ) * ((galComplexInvAction _ g⁻¹.right g.left).val : ℂ) = 1 := by
          have := congrArg (fun ζ : rootsOfUnity (N : ℕ) ℂ => (ζ.val : ℂ)) hmul_left
          exact this
        rw [hprod, one_zpow, one_mul]
      right_inv := fun x => by
        funext j
        dsimp only
        have hright : g.right (g⁻¹.right (x j)) = x j := by
          change (g.right * g⁻¹.right) (x j) = x j
          have h1 : g.right * g⁻¹.right = (g * g⁻¹).right := rfl
          rw [h1, mul_inv_cancel]; rfl
        have hmul_left : g.left * galComplexInvAction _ g.right g⁻¹.left = 1 := by
          have h1 : (g * g⁻¹).left = 1 := by rw [mul_inv_cancel]; rfl
          exact h1
        rw [map_mul, map_zpow₀, hright, ← mul_assoc, ← mul_zpow]
        have hgal := galComplexInvAction_rootsOfUnity_eq_apply N g.right g⁻¹.left
        rw [← hgal]
        have hprod : (g.left.val : ℂ) * ((galComplexInvAction _ g.right g⁻¹.left).val : ℂ) = 1 := by
          have := congrArg (fun ζ : rootsOfUnity (N : ℕ) ℂ => (ζ.val : ℂ)) hmul_left
          exact this
        rw [hprod, one_zpow, one_mul] }
  map_one' := by
    apply Equiv.ext; intro x; funext j
    change ((1 : ℂ) ^ (a j)) * (1 : ℂ ≃ₐ[ℝ] ℂ) (x j) = x j
    rw [one_zpow, one_mul]; rfl
  map_mul' g₁ g₂ := by
    apply Equiv.ext; intro x; funext j
    change (((g₁ * g₂).left.val : ℂ) ^ (a j)) * (g₁ * g₂).right (x j) =
      ((g₁.left.val : ℂ) ^ (a j)) * g₁.right (((g₂.left.val : ℂ) ^ (a j)) * g₂.right (x j))
    have hleft : ((g₁ * g₂).left.val : ℂ) =
        (g₁.left.val : ℂ) * g₁.right (g₂.left.val : ℂ) := by
      rw [← galComplexInvAction_rootsOfUnity_eq_apply N g₁.right g₂.left]
      rfl
    rw [hleft, mul_zpow, map_mul, map_zpow₀, mul_assoc]
    rfl

@[simp]
theorem deltaNWeightedAction_apply {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (g : deltaN N) (x : Fin n → ℂ) (j : Fin n) :
    deltaNWeightedAction N a g x j = ((g.left.val : ℂ) ^ (a j)) * g.right (x j) := rfl

@[simp]
theorem deltaNWeightedAction_inl {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (ζ : rootsOfUnity (N : ℕ) ℂ) (x : Fin n → ℂ) (j : Fin n) :
    deltaNWeightedAction N a (deltaNInl N ζ) x j = ((ζ.val : ℂ) ^ (a j)) * x j := rfl

@[simp]
theorem deltaNWeightedAction_conj {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (x : Fin n → ℂ) :
    deltaNWeightedAction N a (deltaNConj N) x = complexTupleConj x := by
  funext j
  change ((1 : ℂ) ^ (a j)) * starRingEnd ℂ (x j) = starRingEnd ℂ (x j)
  rw [one_zpow, one_mul]

/-- The pullback of the finite `δ_N`-action `deltaNWeightedAction N a` to `δ̂` along
`deltaHatProj N : δ̂ →* δ_N`. -/
def deltaHatWeightedAction {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    deltaHat →* Equiv.Perm (Fin n → ℂ) :=
  (deltaNWeightedAction N a).comp (deltaHatProj N)

@[simp]
theorem deltaHatWeightedAction_inl {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (σ : muHat) (x : Fin n → ℂ) (j : Fin n) :
    deltaHatWeightedAction N a (deltaHatInl σ) x j =
      ((muHatProj N σ).val : ℂ) ^ (a j) * x j := by
  rw [deltaHatWeightedAction, MonoidHom.comp_apply, deltaHatProj_inl, deltaNWeightedAction_inl]

@[simp]
theorem deltaHatWeightedAction_conj {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (x : Fin n → ℂ) :
    deltaHatWeightedAction N a deltaHatConj x = complexTupleConj x := by
  rw [deltaHatWeightedAction, MonoidHom.comp_apply, deltaHatProj_conj, deltaNWeightedAction_conj]

/-- **Parts 3 & 4 (Kummer coordinate equivariance for the full `δ̂`-action)**.

In Lean, `δ̂` acts on `(∏_j L_{a_j/N})(puC)` via `deltaHatRVTupleAction` (induced by
`deltaHatEquivGalois : δ̂ ≃* Gal(puC / ℝ((t)))`), and transporting by `g_{r_N}`
(`kummerCoordPuCEquivComplex N a`) yields `deltaNWeightedAction N a (deltaHatProj N g)`, the
pullback along `deltaHatProj N : δ̂ →* δ_N` of the finite `δ_N`-action where `σ` acts by
`x_j ↦ σ_N^{a_j} x_j` and `c` acts by coordinatewise complex conjugation. -/
theorem kummerCoord_deltaHat_action {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (g : deltaHat)
    (u : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a)) :
    let gu : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
      ⟨(g • (⟨u.val, u.property.2⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints n)).val,
        (deltaHatRVTupleAction_mem_puCPoints_iff
          ⟨valueLineProductSet closedRealLaurentKummerGround N a,
            (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
              (rawRVSpace n) _).mpr (valueLineProductSet_definable closedRealLaurentKummerGround N a)⟩
          g ⟨u.val, u.property.2⟩).mpr u.property⟩
    kummerCoordPuCEquivComplex N a gu =
      deltaNWeightedAction N a (deltaHatProj N g) (kummerCoordPuCEquivComplex N a u) := by
  intro gu
  set x : Fin n → ℂ := kummerCoordPuCEquivComplex N a u
  have hu_symm : (kummerCoordPuCEquivComplex N a).symm x = u :=
    (kummerCoordPuCEquivComplex N a).symm_apply_apply u
  have hu_coord : ∀ j : Fin n, u.val j =
      (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x j)) := fun j =>
    (congrArg (fun v => v.val j) hu_symm).symm
  -- Compute `g • (u.val j)` using multiplicativity of `deltaHatRVAction`.
  have hgu_coord : ∀ j : Fin n, gu.val j =
      (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient
          (deltaNWeightedAction N a (deltaHatProj N g) x j)) := fun j => by
    have hmul : (⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property.2 j)⟩ :
        vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient)) =
        ⟨(realPosKummerRoot N).val ^ (a j) *
          residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x j)), by
          rw [← hu_coord j]; exact (vfFieldCarrier_rv _ _).mp (u.property.2 j)⟩ :=
      Subtype.ext (hu_coord j)
    have hrpow_mem : (realPosKummerRoot N).val ^ (a j) ∈
        vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient) := by
      rcases realPosKummerRoot_mem_puC N with ⟨y, hy, hry⟩
      exact ⟨y ^ (a j), (ambientComplexPuiseuxSubfield _).zpow_mem hy (a j),
        (map_zpow₀ (RVOperations.rvHom (M := DiamondIntegral.Section8.Closed.ambient.N)) y (a j)).trans
          (congrArg (· ^ (a j)) hry)⟩
    have hres_mem : residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x j)) ∈
        vfFieldRVImage (ambientComplexPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient) := by
      rw [residueRV_ambientComplexResidueHom]
      exact ⟨ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e (x j),
        ⟨puiseuxConstant (x j), rfl⟩, rfl⟩
    change (deltaHatRVAction g ⟨u.val j, (vfFieldCarrier_rv _ (u.val j)).mp (u.property.2 j)⟩).val = _
    rw [hmul]
    have h1 := KummerReal.ambientDeltaHatRVPerm_mul DiamondIntegral.Section8.Closed.ambient g
      ⟨(realPosKummerRoot N).val ^ (a j), hrpow_mem⟩
      ⟨residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x j)), hres_mem⟩
    change (KummerReal.ambientDeltaHatRVPerm DiamondIntegral.Section8.Closed.ambient g _).val = _
    rw [h1]
    have h2 := KummerReal.ambientDeltaHatRVPerm_zpow DiamondIntegral.Section8.Closed.ambient g
      ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩ (a j)
    have h3 : (deltaHatRVAction g ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩).val =
        residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient
          ((deltaHatProj N g).left.val : ℂ)) * (realPosKummerRoot N).val :=
      deltaHatRVAction_realPosKummerRoot g N
    have h4 : (KummerReal.ambientDeltaHatRVPerm DiamondIntegral.Section8.Closed.ambient g
          ⟨residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (x j)), hres_mem⟩).val =
        residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ((deltaHatProj 1 g).right (x j))) :=
      KummerReal.ambientDeltaHatRVAction_residue DiamondIntegral.Section8.Closed.ambient g (x j)
    rw [h2, h4]
    change (deltaHatRVAction g ⟨(realPosKummerRoot N).val, realPosKummerRoot_mem_puC N⟩).val ^ (a j) *
      residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient
        ((deltaHatProj 1 g).right (x j))) = _
    rw [h3, mul_zpow, ← Kummer.residueRV_zpow, ← map_zpow₀]
    have hright : (deltaHatProj 1 g).right = (deltaHatProj N g).right := by
      have hcomp := congrArg (fun d : deltaN 1 => d.right) (deltaHat_compatible g (one_dvd (N : ℕ)))
      exact hcomp.symm
    rw [hright, deltaNWeightedAction_apply, map_mul, residueRV_mul]
    ac_rfl
  apply (kummerCoordPuCEquivComplex N a).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  funext j
  exact (hgu_coord j).symm.symm

/-- **Part 3 (conjugation on Kummer coordinates)**:
`g_{r_N}(c • u)` is the coordinatewise complex conjugate of `g_{r_N}(u)` (both in `ℂ^n` and in
`closedComplexResiduePoints n ⊆ K^n`). -/
theorem kummerCoord_conj_action {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (u : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a)) :
    let cu : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
      ⟨(puCRVTupleConj ⟨u.val, u.property.2⟩).val,
        (puCRVTupleConj_mem_puCPoints_iff
          ⟨valueLineProductSet closedRealLaurentKummerGround N a,
            (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
              (rawRVSpace n) _).mpr (valueLineProductSet_definable closedRealLaurentKummerGround N a)⟩
          ⟨u.val, u.property.2⟩).mpr u.property⟩
    kummerCoordPuCEquivComplex N a cu = complexTupleConj (kummerCoordPuCEquivComplex N a u) := by
  have h := kummerCoord_deltaHat_action N a deltaHatConj u
  rw [deltaHatProj_conj, deltaNWeightedAction_conj] at h
  exact h

/-- **Part 4 (`μ̂` on Kummer coordinates)**:
for `σ ∈ μ̂` acting on `puC`, `g_{r_N}(σ • u) = (σ_N^{a_j} x_j)_j` where `x = g_{r_N}(u)`. -/
theorem kummerCoord_muHat_action {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (σ : muHat)
    (u : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a)) :
    let σu : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
      ⟨(deltaHatInl σ • (⟨u.val, u.property.2⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints n)).val,
        (muHat_mem_puCPoints_iff
          ⟨valueLineProductSet closedRealLaurentKummerGround N a,
            (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
              (rawRVSpace n) _).mpr (valueLineProductSet_definable closedRealLaurentKummerGround N a)⟩
          σ ⟨u.val, u.property.2⟩).mpr u.property⟩
    ∀ j : Fin n,
      kummerCoordPuCEquivComplex N a σu j =
        ((muHatProj N σ).val : ℂ) ^ (a j) * kummerCoordPuCEquivComplex N a u j := by
  intro σu j
  have h := congrFun (kummerCoord_deltaHat_action N a (deltaHatInl σ) u) j
  simpa only [deltaHatProj_inl, deltaNWeightedAction_inl] using h

/-- **Part 4 (invariance of `g_{r_N}(U(puC))` under `δ_N` and `δ̂`)**.

For every `ℝ((t))`-definable `U ⊆ ∏_j L_{a_j/N}`, its Kummer coordinate image
`g_{r_N}(U(puC)) ⊆ ℂ^n` is invariant under the finite dihedral action `deltaNWeightedAction N a`
of `δ_N` (and hence under its pullback `deltaHatWeightedAction N a` to `δ̂`). -/
theorem kummerCoordComplexImage_deltaN_invariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (g : deltaN N) (x : Fin n → ℂ) :
    deltaNWeightedAction N a g x ∈ kummerCoordComplexImage N a U.carrier ↔
      x ∈ kummerCoordComplexImage N a U.carrier := by
  -- Lift `g ∈ δ_N` to `ĝ ∈ δ̂` using `finiteRootProjection_surjective N`.
  obtain ⟨σ, hσ⟩ := finiteRootProjection_surjective N g.left
  have hσ' : muHatProj N σ = g.left := hσ
  let gHat : deltaHat :=
    if g.right = 1 then deltaHatInl σ else deltaHatInl σ * deltaHatConj
  have hproj : deltaHatProj N gHat = g := by
    dsimp only [gHat]
    rcases Dihedral.galComplex_eq_one_or_conj g.right with hr | hr
    · rw [ite_eq_left hr, deltaHatProj_inl]
      exact SemidirectProduct.ext hσ' hr.symm
    · rw [ite_eq_right (hr ▸ Dihedral.complexConjAe_ne_one), map_mul, deltaHatProj_inl,
        deltaHatProj_conj]
      apply SemidirectProduct.ext
      · change muHatProj N σ * galComplexInvAction _ 1 1 = g.left
        simpa only [map_one, MulAut.one_apply, mul_one] using hσ'
      · change (1 : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = g.right
        rw [one_mul, hr]
  let u : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
    (kummerCoordPuCEquivComplex N a).symm x
  have hact := kummerCoord_deltaHat_action N a gHat u
  rw [hproj, Equiv.apply_symm_apply] at hact
  set gu : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
    ⟨(gHat • (⟨u.val, u.property.2⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints n)).val,
      (deltaHatRVTupleAction_mem_puCPoints_iff
        ⟨valueLineProductSet closedRealLaurentKummerGround N a,
          (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
            (rawRVSpace n) _).mpr (valueLineProductSet_definable closedRealLaurentKummerGround N a)⟩
        gHat ⟨u.val, u.property.2⟩).mpr u.property⟩
  have hgu_symm : (kummerCoordPuCEquivComplex N a).symm (deltaNWeightedAction N a g x) = gu := by
    rw [← hact, Equiv.symm_apply_apply]
  have h1 : deltaNWeightedAction N a g x ∈ kummerCoordComplexImage N a U.carrier ↔
      gu.val ∈ puCPoints U.carrier := by
    rw [mem_kummerCoordComplexImage_iff]
    have hval : (fun j => (realPosKummerRoot N).val ^ (a j) *
        residueRV (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient
          (deltaNWeightedAction N a g x j))) = gu.val :=
      congrArg Subtype.val hgu_symm
    rw [hval]
    exact ⟨fun h => ⟨h, gu.property.2⟩, And.left⟩
  have h2 : x ∈ kummerCoordComplexImage N a U.carrier ↔ u.val ∈ puCPoints U.carrier := by
    rw [mem_kummerCoordComplexImage_iff]
    exact ⟨fun h => ⟨h, u.property.2⟩, And.left⟩
  rw [h1, h2]
  exact deltaHatRVTupleAction_mem_puCPoints_iff U gHat ⟨u.val, u.property.2⟩

/-- **Part 3 (conjugation invariance of `g_{r_N}(U(puC))`)**: for every `ℝ((t))`-definable
`U ⊆ ∏_j L_{a_j/N}`, `g_{r_N}(U(puC)) ⊆ ℂ^n` is invariant under coordinatewise complex conjugation. -/
theorem kummerCoordComplexImage_conj_invariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (x : Fin n → ℂ) :
    complexTupleConj x ∈ kummerCoordComplexImage N a U.carrier ↔
      x ∈ kummerCoordComplexImage N a U.carrier := by
  simpa only [deltaNWeightedAction_conj] using
    kummerCoordComplexImage_deltaN_invariant N a U (deltaNConj N) x

/-- **Part 3 (conjugation invariance in `K^n`)**: `g_{r_N}(U(puC))` inside
`closedComplexResiduePoints n ⊆ K^n` is invariant under coordinatewise complex conjugation. -/
theorem kummerCoordImage_puCPoints_conj_invariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (y : closedComplexResiduePoints n) :
    (closedComplexResidueTupleConj y).val ∈
        kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U.carrier) ↔
      y.val ∈
        kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U.carrier) := by
  obtain ⟨x, rfl⟩ := (complexTupleEquivResiduePoints n).surjective y
  have hconj : (closedComplexResidueTupleConj (complexTupleEquivResiduePoints n x)).val =
      (complexTupleEquivResiduePoints n (complexTupleConj x)).val := by
    funext j
    exact closedComplexResidueConj_apply (x j)
  rw [hconj, kummerCoordImage_puCPoints N a U.carrier]
  simp only [Set.mem_inter_iff]
  have hx1 : (complexTupleEquivResiduePoints n (complexTupleConj x)).val ∈ closedComplexResiduePoints n :=
    (complexTupleEquivResiduePoints n (complexTupleConj x)).property
  have hx2 : (complexTupleEquivResiduePoints n x).val ∈ closedComplexResiduePoints n :=
    (complexTupleEquivResiduePoints n x).property
  rw [and_iff_left hx1, and_iff_left hx2]
  exact kummerCoordComplexImage_conj_invariant N a U x

/-- **Part 4 (`μ_N`-invariance of `g_{r_N}(U(puC))`)**: for every `ℝ((t))`-definable
`U ⊆ ∏_j L_{a_j/N}` and every `ζ ∈ μ_N(ℂ)`, `g_{r_N}(U(puC))` is invariant under
`(x_j)_j ↦ (ζ^{a_j} x_j)_j`. -/
theorem kummerCoordComplexImage_muN_invariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (ζ : rootsOfUnity (N : ℕ) ℂ) (x : Fin n → ℂ) :
    (fun j => ((ζ.val : ℂ) ^ (a j)) * x j) ∈ kummerCoordComplexImage N a U.carrier ↔
      x ∈ kummerCoordComplexImage N a U.carrier := by
  exact kummerCoordComplexImage_deltaN_invariant N a U (deltaNInl N ζ) x

/-! #### Equivariance of `ℝ((t))`-definable bijections `F : U → V` on `puC`-points and in Kummer coordinates -/

/-- For any `ℝ((t))`-definable bijection `F : U → V`, its restriction `F|_{puC} : U(puC) ≃ V(puC)`
commutes with the entire Galois action of `δ̂` (and in particular with conjugation `c` and with `μ̂`). -/
theorem puCPoints_bijection_equivariant_deltaHat {n m : ℕ}
    {U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    {V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m)}
    (F : GammaGroundBijection U V) (g : deltaHat)
    (u : puCPoints U.carrier) :
    let u_rv : closedComplexPuiseuxTraceSubstructure.rvPoints n := ⟨u.val, u.property.2⟩
    let gu : puCPoints U.carrier :=
      ⟨(g • u_rv).val, (deltaHatRVTupleAction_mem_puCPoints_iff U g u_rv).mpr u.property⟩
    let Fu := closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F u
    let Fgu := closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F gu
    Fgu.val = (g • (⟨Fu.val, Fu.property.2⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints m)).val := by
  intro u_rv gu Fu Fgu
  -- The graph of `F` in `rawRVSpace (n + m)` is `ℝ((t))`-definable, hence `δ̂`-invariant on `puC`-points.
  let G : Set (Fin (n + m) → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) :=
    {w | ∃ a : U, Fin.append a.val (F.map a).val = w}
  have hG_def : GammaGroundDefinable closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ (rawRVSpace (n + m)) G := by
    have hpack : GammaGroundMap (U.prod V)
        (GammaGroundDefSet.univ closedRealLaurentKummerGround.hc
          closedRealLaurentKummerGround.B_Γ (rawRVSpace (n + m))) :=
      gammaGroundRVPack U V
    -- Preimage of the graph under unpacking, or directly: `G` is the image of `F.map`'s graph under `rvAppendMap`.
    have hgraph_real : (closedRealLaurentKummerGround.S : Set _).Definable LRV
        (((rawRVSpace n).prod (rawRVSpace m)).preimage
          {z | ∃ a : U, a.val = z.1 ∧ (F.map a).val = z.2}) :=
      (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround _ _).mp
        F.map.graph_definable
    let graphDef : DefSet ((rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n).prod
        (rawRVSpace m)) (closedRealLaurentKummerGround.S : Set _) :=
      ⟨{z | ∃ a : U, a.val = z.1 ∧ (F.map a).val = z.2}, hgraph_real⟩
    let appMap := (rvAppendMap (M := DiamondIntegral.Section8.Closed.ambient.N)
      (closedRealLaurentKummerGround.S : Set _) n m).restrict
        (show graphDef.carrier ⊆
          (DefSet.univ ((rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n).prod
            (rawRVSpace m)) (closedRealLaurentKummerGround.S : Set _)).carrier from
          fun _ _ => Set.mem_univ _)
    have himg : (rawRVSpace (n + m)).Definable (closedRealLaurentKummerGround.S : Set _)
        (Set.range (fun z : graphDef => (appMap z).val)) := appMap.definable_image
    have hrange : Set.range (fun z : graphDef => (appMap z).val) = G := by
      ext w
      constructor
      · rintro ⟨⟨⟨u0, v0⟩, ⟨a, ha1, ha2⟩⟩, rfl⟩
        exact ⟨a, by change Fin.append a.val (F.map a).val = Fin.append u0 v0; rw [ha1, ha2]⟩
      · rintro ⟨a, rfl⟩
        exact ⟨⟨(a.val, (F.map a).val), ⟨a, rfl, rfl⟩⟩, rfl⟩
    rw [hrange] at himg
    exact (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
      (rawRVSpace (n + m)) G).mpr himg
  let Gset : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (n + m)) := ⟨G, hG_def⟩
  have hFu_mem : Fu.val ∈ closedComplexPuiseuxTraceSubstructure.rvPoints m := Fu.property.2
  let w_rv : closedComplexPuiseuxTraceSubstructure.rvPoints (n + m) :=
    ⟨Fin.append u.val Fu.val, fun i => by
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simpa only [Fin.append_left] using u.property.2 j
      · simpa only [Fin.append_right] using hFu_mem k⟩
  have hw_mem : w_rv.val ∈ puCPoints Gset.carrier := by
    refine ⟨⟨⟨u.val, u.property.1⟩, ?_⟩, w_rv.property⟩
    rfl
  have hgw_mem : (g • w_rv).val ∈ puCPoints Gset.carrier :=
    (deltaHatRVTupleAction_mem_puCPoints_iff Gset g w_rv).mpr hw_mem
  obtain ⟨a, ha⟩ := hgw_mem.1
  have hgw_eq : (g • w_rv).val =
      Fin.append (g • u_rv).val
        (g • (⟨Fu.val, hFu_mem⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints m)).val := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      change (deltaHatRVAction g ⟨Fin.append u.val Fu.val (Fin.castAdd m j), _⟩).val =
        (deltaHatRVAction g ⟨u.val j, _⟩).val
      exact congrArg (fun y => (deltaHatRVAction g y).val) (Subtype.ext (Fin.append_left u.val Fu.val j))
    · rw [Fin.append_right]
      change (deltaHatRVAction g ⟨Fin.append u.val Fu.val (Fin.natAdd n k), _⟩).val =
        (deltaHatRVAction g ⟨Fu.val k, _⟩).val
      exact congrArg (fun y => (deltaHatRVAction g y).val) (Subtype.ext (Fin.append_right u.val Fu.val k))
  rw [hgw_eq] at ha
  have ha1 : a.val = gu.val := by
    funext j
    simpa only [Fin.append_left] using congrFun ha (Fin.castAdd m j)
  have ha2 : (F.map a).val =
      (g • (⟨Fu.val, Fu.property.2⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints m)).val := by
    funext k
    simpa only [Fin.append_right] using congrFun ha (Fin.natAdd n k)
  have ha_sub : a = ⟨gu.val, gu.property.1⟩ := Subtype.ext ha1
  change (F.map ⟨gu.val, gu.property.1⟩).val = _
  rw [← ha_sub, ha2]

/-- The bijection `kummerCoordComplexImage N a U.carrier ≃ kummerCoordComplexImage M b V.carrier`
induced in Kummer coordinates on `puC`-points by an `ℝ((t))`-definable bijection `F : U → V`
between `U ⊆ ∏_j L_{a_j/N}` and `V ⊆ ∏_k L_{b_k/M}`. -/
def kummerCoordComplexBijection {n m : ℕ} (N M : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    {U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    {V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m)}
    (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround M b)
    (F : GammaGroundBijection U V) :
    kummerCoordComplexImage N a U.carrier ≃ kummerCoordComplexImage M b V.carrier :=
  let eU : kummerCoordComplexImage N a U.carrier ≃ puCPoints U.carrier :=
    { toFun := fun x =>
        ⟨((kummerCoordPuCEquivComplex N a).symm x.val).val,
          ⟨x.property, ((kummerCoordPuCEquivComplex N a).symm x.val).property.2⟩⟩
      invFun := fun u =>
        ⟨kummerCoordPuCEquivComplex N a ⟨u.val, ⟨hU u.property.1, u.property.2⟩⟩, by
          rw [kummerCoordComplexImage_eq_image_puC]
          exact ⟨⟨u.val, ⟨hU u.property.1, u.property.2⟩⟩, u.property.1, rfl⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact (kummerCoordPuCEquivComplex N a).apply_symm_apply x.val
      right_inv := fun u => by
        dsimp only
        have h := (kummerCoordPuCEquivComplex N a).symm_apply_apply
          ⟨u.val, ⟨hU u.property.1, u.property.2⟩⟩
        have hval : ((kummerCoordPuCEquivComplex N a).symm
            (kummerCoordPuCEquivComplex N a ⟨u.val, ⟨hU u.property.1, u.property.2⟩⟩)).val = u.val :=
          congrArg Subtype.val h
        exact Subtype.ext hval }
  let eV : kummerCoordComplexImage M b V.carrier ≃ puCPoints V.carrier :=
    { toFun := fun y =>
        ⟨((kummerCoordPuCEquivComplex M b).symm y.val).val,
          ⟨y.property, ((kummerCoordPuCEquivComplex M b).symm y.val).property.2⟩⟩
      invFun := fun v =>
        ⟨kummerCoordPuCEquivComplex M b ⟨v.val, ⟨hV v.property.1, v.property.2⟩⟩, by
          rw [kummerCoordComplexImage_eq_image_puC]
          exact ⟨⟨v.val, ⟨hV v.property.1, v.property.2⟩⟩, v.property.1, rfl⟩⟩
      left_inv := fun y => by
        apply Subtype.ext
        exact (kummerCoordPuCEquivComplex M b).apply_symm_apply y.val
      right_inv := fun v => by
        dsimp only
        have h := (kummerCoordPuCEquivComplex M b).symm_apply_apply
          ⟨v.val, ⟨hV v.property.1, v.property.2⟩⟩
        have hval : ((kummerCoordPuCEquivComplex M b).symm
            (kummerCoordPuCEquivComplex M b ⟨v.val, ⟨hV v.property.1, v.property.2⟩⟩)).val = v.val :=
          congrArg Subtype.val h
        exact Subtype.ext hval }
  (eU.trans (closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F)).trans eV.symm

/-- **Part 3 & 4 (Kummer coordinate equivariance of `ℝ((t))`-definable bijections)**:
in Kummer coordinates, the restriction to `puC`-points of an `ℝ((t))`-definable bijection `F : U → V`
between `U ⊆ ∏_j L_{a_j/N}` and `V ⊆ ∏_k L_{b_k/M}` commutes with the `δ̂`-actions (in particular
with complex conjugation `c` and, at common level `N = M`, with the entire `δ_N`-action). -/
theorem kummerCoordComplexBijection_deltaHat_equivariant {n m : ℕ}
    (N M : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    {U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    {V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m)}
    (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround M b)
    (F : GammaGroundBijection U V) (g : deltaHat)
    (x : kummerCoordComplexImage N a U.carrier) :
    (kummerCoordComplexBijection N M a b hU hV F
        ⟨deltaHatWeightedAction N a g x.val,
          (kummerCoordComplexImage_deltaN_invariant N a U (deltaHatProj N g) x.val).mpr x.property⟩).val =
      deltaHatWeightedAction M b g (kummerCoordComplexBijection N M a b hU hV F x).val := by
  let u_prod : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
    (kummerCoordPuCEquivComplex N a).symm x.val
  let u : puCPoints U.carrier := ⟨u_prod.val, ⟨x.property, u_prod.property.2⟩⟩
  let u_rv : closedComplexPuiseuxTraceSubstructure.rvPoints n := ⟨u.val, u.property.2⟩
  let gu_prod : puCPoints (valueLineProductSet closedRealLaurentKummerGround N a) :=
    ⟨(g • u_rv).val,
      (deltaHatRVTupleAction_mem_puCPoints_iff
        ⟨valueLineProductSet closedRealLaurentKummerGround N a,
          (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
            (rawRVSpace n) _).mpr (valueLineProductSet_definable closedRealLaurentKummerGround N a)⟩
        g u_rv).mpr u_prod.property⟩
  have hgu_coord : kummerCoordPuCEquivComplex N a gu_prod = deltaHatWeightedAction N a g x.val := by
    have h := kummerCoord_deltaHat_action N a g u_prod
    simpa only [u_prod, Equiv.apply_symm_apply, deltaHatWeightedAction, MonoidHom.comp_apply] using h
  have hgu_symm : (kummerCoordPuCEquivComplex N a).symm (deltaHatWeightedAction N a g x.val) = gu_prod := by
    rw [← hgu_coord, Equiv.symm_apply_apply]
  let Fu := closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F u
  let Fu_prod : puCPoints (valueLineProductSet closedRealLaurentKummerGround M b) :=
    ⟨Fu.val, ⟨hV Fu.property.1, Fu.property.2⟩⟩
  let gu : puCPoints U.carrier :=
    ⟨(g • u_rv).val, (deltaHatRVTupleAction_mem_puCPoints_iff U g u_rv).mpr u.property⟩
  let Fgu := closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F gu
  have hF_eq : Fgu.val =
      (g • (⟨Fu.val, Fu.property.2⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints m)).val :=
    puCPoints_bijection_equivariant_deltaHat F g u
  have hFgu_prod : (⟨Fgu.val, ⟨hV Fgu.property.1, Fgu.property.2⟩⟩ :
      puCPoints (valueLineProductSet closedRealLaurentKummerGround M b)) =
      ⟨(g • (⟨Fu_prod.val, Fu_prod.property.2⟩ : closedComplexPuiseuxTraceSubstructure.rvPoints m)).val,
        (deltaHatRVTupleAction_mem_puCPoints_iff
          ⟨valueLineProductSet closedRealLaurentKummerGround M b,
            (Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround
              (rawRVSpace m) _).mpr (valueLineProductSet_definable closedRealLaurentKummerGround M b)⟩
          g ⟨Fu_prod.val, Fu_prod.property.2⟩).mpr Fu_prod.property⟩ :=
    Subtype.ext hF_eq
  have hlhs : (kummerCoordComplexBijection N M a b hU hV F
      ⟨deltaHatWeightedAction N a g x.val,
        (kummerCoordComplexImage_deltaN_invariant N a U (deltaHatProj N g) x.val).mpr x.property⟩).val =
      kummerCoordPuCEquivComplex M b ⟨Fgu.val, ⟨hV Fgu.property.1, Fgu.property.2⟩⟩ := by
    change kummerCoordPuCEquivComplex M b
      ⟨(closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F
        ⟨((kummerCoordPuCEquivComplex N a).symm (deltaHatWeightedAction N a g x.val)).val, _⟩).val, _⟩ = _
    congr 1
    apply Subtype.ext
    have hgu_eq : (⟨((kummerCoordPuCEquivComplex N a).symm (deltaHatWeightedAction N a g x.val)).val,
        ⟨(kummerCoordComplexImage_deltaN_invariant N a U (deltaHatProj N g) x.val).mpr x.property,
          ((kummerCoordPuCEquivComplex N a).symm (deltaHatWeightedAction N a g x.val)).property.2⟩⟩ :
        puCPoints U.carrier) = gu := by
      have hval : ((kummerCoordPuCEquivComplex N a).symm (deltaHatWeightedAction N a g x.val)).val =
          gu.val := congrArg Subtype.val hgu_symm
      exact Subtype.ext hval
    exact congrArg (fun w => (closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F w).val)
      hgu_eq
  rw [hlhs, hFgu_prod]
  exact kummerCoord_deltaHat_action M b g Fu_prod

/-- **Part 3 (bijections commute with conjugation in Kummer coordinates)**:
for an `ℝ((t))`-definable bijection `F : U → V` between `U ⊆ ∏_j L_{a_j/N}` and `V ⊆ ∏_k L_{b_k/M}`,
the transported bijection `φ` in Kummer coordinates commutes with coordinatewise complex conjugation. -/
theorem kummerCoordComplexBijection_commutes_conj {n m : ℕ}
    (N M : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    {U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    {V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m)}
    (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround M b)
    (F : GammaGroundBijection U V)
    (x : kummerCoordComplexImage N a U.carrier) :
    (kummerCoordComplexBijection N M a b hU hV F
        ⟨complexTupleConj x.val,
          (kummerCoordComplexImage_conj_invariant N a U x.val).mpr x.property⟩).val =
      complexTupleConj (kummerCoordComplexBijection N M a b hU hV F x).val := by
  simpa only [deltaHatWeightedAction_conj] using
    kummerCoordComplexBijection_deltaHat_equivariant N M a b hU hV F deltaHatConj x

/-- **Part 4 (bijections at common level `N` commute with `δ_N`)**:
for an `ℝ((t))`-definable bijection `F : U → V` between `U ⊆ ∏_j L_{a_j/N}` and `V ⊆ ∏_k L_{b_k/N}`,
the transported bijection `φ` in Kummer coordinates commutes with `deltaNWeightedAction N`. -/
theorem kummerCoordComplexBijection_deltaN_equivariant {n m : ℕ}
    (N : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    {U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    {V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m)}
    (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N b)
    (F : GammaGroundBijection U V) (g : deltaN N)
    (x : kummerCoordComplexImage N a U.carrier) :
    (kummerCoordComplexBijection N N a b hU hV F
        ⟨deltaNWeightedAction N a g x.val,
          (kummerCoordComplexImage_deltaN_invariant N a U g x.val).mpr x.property⟩).val =
      deltaNWeightedAction N b g (kummerCoordComplexBijection N N a b hU hV F x).val := by
  obtain ⟨σ, hσ⟩ := finiteRootProjection_surjective N g.left
  have hσ' : muHatProj N σ = g.left := hσ
  let gHat : deltaHat :=
    if g.right = 1 then deltaHatInl σ else deltaHatInl σ * deltaHatConj
  have hproj : deltaHatProj N gHat = g := by
    dsimp only [gHat]
    rcases Dihedral.galComplex_eq_one_or_conj g.right with hr | hr
    · rw [ite_eq_left hr, deltaHatProj_inl]
      exact SemidirectProduct.ext hσ' hr.symm
    · rw [ite_eq_right (hr ▸ Dihedral.complexConjAe_ne_one), map_mul, deltaHatProj_inl,
        deltaHatProj_conj]
      apply SemidirectProduct.ext
      · change muHatProj N σ * galComplexInvAction _ 1 1 = g.left
        simpa only [map_one, MulAut.one_apply, mul_one] using hσ'
      · change (1 : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = g.right
        rw [one_mul, hr]
  have h := kummerCoordComplexBijection_deltaHat_equivariant N N a b hU hV F gHat x
  simpa only [deltaHatWeightedAction, MonoidHom.comp_apply, hproj] using h

end ConjugationAndDeltaHat

/-! ### Part 5: Independence of choices (`-t^{1/N}` for even `N`, and change of level `N ∣ M`) -/

section IndependenceOfChoices

/-- For `N` even, the other real `N`-th root `-t^{1/N} ∈ puR` embedded in `VF(U)`. -/
def realNegNthRoot (N : ℕ+) : VF DiamondIntegral.Section8.Closed.ambient.N :=
  ambientRealPuiseuxHom DiamondIntegral.Section8.Closed.ambient (-puiseuxRoot (k := ℝ) N)

/-- **Part 5 (even `N`, other real root `rv(-t^{1/N}) ∈ T_N`)**.

For even `N`, `realNegKummerRoot N hN = rv(-t^{1/N})` lies in `T_N` (and in `RV(puR)`). -/
def realNegKummerRoot (N : ℕ+) (hN : Even (N : ℕ)) :
    KummerRootTorsor closedRealLaurentKummerGround N :=
  ⟨CanonicalRV.encodedRv (realNegNthRoot N), by
    change RVOperations.rvHom (realNegNthRoot N) ^ (N : ℕ) =
      RVOperations.rvHom closedRealLaurentKummerGround.uniformizer.val
    rw [← map_pow, realNegNthRoot, map_neg, hN.neg_pow]
    exact congrArg RVOperations.rvHom (realPosNthRoot_pow N)⟩

theorem realNegKummerRoot_mem_puR (N : ℕ+) (hN : Even (N : ℕ)) :
    (realNegKummerRoot N hN).val ∈
      vfFieldRVImage (ambientRealPuiseuxSubfield DiamondIntegral.Section8.Closed.ambient) :=
  ⟨realNegNthRoot N, ⟨-puiseuxRoot (k := ℝ) N, rfl⟩, rfl⟩

/-- The element `-1 ∈ μ_N(K)` for even `N`. -/
def negOneRootOfUnity (N : ℕ+) (hN : Even (N : ℕ)) :
    rootsOfUnity (N : ℕ) (ModelResidue DiamondIntegral.Section8.Closed.ambient.N) :=
  ⟨-1, by
    rw [mem_rootsOfUnity']
    change (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (N : ℕ) = 1
    exact hN.neg_one_pow⟩

/-- For even `N`, `rv(-t^{1/N}) = (-1) • r_N` in `T_N`. -/
theorem realNegKummerRoot_eq_negOne_smul (N : ℕ+) (hN : Even (N : ℕ)) :
    realNegKummerRoot N hN = negOneRootOfUnity N hN • realPosKummerRoot N := by
  apply Subtype.ext
  change CanonicalRV.encodedRv (realNegNthRoot N) =
    residueRV (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) *
      CanonicalRV.encodedRv (realPosNthRoot N)
  have hneg1 : residueRV (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) =
      CanonicalRV.encodedRv (-1 : VF DiamondIntegral.Section8.Closed.ambient.N) := by
    have h := residueRV_ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient (-1 : ℂ)
    simpa only [map_neg, map_one] using h
  rw [hneg1, realNegNthRoot, map_neg, neg_eq_neg_one_mul]
  exact map_mul (RVOperations.rvHom (M := DiamondIntegral.Section8.Closed.ambient.N))
    (-1 : VF DiamondIntegral.Section8.Closed.ambient.N) (realPosNthRoot N)

/-- The sign-flip diagonal linear automorphism `(x_j)_j ↦ ((-1)^{a_j} x_j)_j` on `ℂ^n`. -/
def signFlipLinearEquiv {n : ℕ} (a : Fin n → ℤ) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun x j := (-1 : ℂ) ^ (a j) * x j
  invFun x j := (-1 : ℂ) ^ (a j) * x j
  left_inv x := by
    funext j; dsimp only
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show a j + a j = 2 * a j by ring, zpow_mul]
    norm_num
  right_inv x := by
    funext j; dsimp only
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show a j + a j = 2 * a j by ring, zpow_mul]
    norm_num
  map_add' x y := by funext j; simp only [Pi.add_apply, mul_add]
  map_smul' c x := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem signFlipLinearEquiv_apply {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℂ) (j : Fin n) :
    signFlipLinearEquiv a x j = (-1 : ℂ) ^ (a j) * x j := rfl

/-- **Part 5 (coordinate change for `-t^{1/N}`)**: for even `N`, replacing `r_N = rv(t^{1/N})` by
`rv(-t^{1/N})` changes Kummer coordinates by `(x_j)_j ↦ ((-1)^{a_j} x_j)_j` (both pointwise on
`∏_j L_{a_j/N}` and on set images `g_r(U)`). -/
theorem kummerCoord_realNegKummerRoot {n : ℕ} (N : ℕ+) (hN : Even (N : ℕ)) (a : Fin n → ℤ) :
    (∀ (u : ValueLineProduct closedRealLaurentKummerGround N a) (j : Fin n),
      kummerCoord closedRealLaurentKummerGround N a (realNegKummerRoot N hN) u j =
        (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j) *
          kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) u j) ∧
    (∀ U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N),
      kummerCoordImage closedRealLaurentKummerGround N a (realNegKummerRoot N hN) U =
        (fun x j => (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j) * x j) ''
          kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U) := by
  have hneg_pow : ∀ (j : Fin n),
      ((-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (-a j)) =
        (-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j) := fun j => by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  constructor
  · intro u j
    rw [realNegKummerRoot_eq_negOne_smul N hN, kummerCoord_smul, kummerWeightAuto_apply]
    change ((-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (-a j)) * _ = _
    rw [hneg_pow j]
  · intro U
    rw [realNegKummerRoot_eq_negOne_smul N hN, kummerCoordImage_smul]
    congr 1
    funext x j
    rw [kummerWeightAuto_apply]
    change ((-1 : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (-a j)) * x j = _
    rw [hneg_pow j]

/-- **Part 5 (sign-flip commutes with the `δ_N`-action)**.

The diagonal linear automorphism `signFlipLinearEquiv a` given by `(x_j)_j ↦ ((-1)^{a_j} x_j)_j`
commutes with `deltaNWeightedAction N a g` on `ℂ^n` for every `g ∈ δ_N`. -/
theorem signFlipLinearEquiv_commutes_deltaN {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (g : deltaN N) (x : Fin n → ℂ) :
    signFlipLinearEquiv a (deltaNWeightedAction N a g x) =
      deltaNWeightedAction N a g (signFlipLinearEquiv a x) := by
  funext j
  simp only [signFlipLinearEquiv_apply, deltaNWeightedAction_apply, map_mul, map_zpow₀,
    map_neg, map_one]
  ring

/-- **Part 5 (change of level `N ∣ M` leaves `g_{r_N}` unchanged — coordinate form)**.

When `N ∣ M`, replacing `(N, a_j, r_N)` by `(M, a_j · M/N, r_M)` leaves Kummer coordinates
literally unchanged. -/
theorem kummerCoord_realPos_change_level {n : ℕ} (N M : ℕ+) (hdiv : (N : ℕ) ∣ (M : ℕ))
    (a : Fin n → ℤ) (u : ValueLineProduct closedRealLaurentKummerGround N a) :
    kummerCoord closedRealLaurentKummerGround M
        (fun j => a j * Int.ofNat ((M : ℕ) / (N : ℕ))) (realPosKummerRoot M)
        (valueLineProductCast closedRealLaurentKummerGround N M hdiv a u) =
      kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) u := by
  funext j
  change residuePart ((u j).val / (realPosKummerRoot M).val ^ (a j * Int.ofNat ((M : ℕ) / (N : ℕ)))) =
    residuePart ((u j).val / (realPosKummerRoot N).val ^ (a j))
  have hpow : (realPosKummerRoot M).val ^ (a j * Int.ofNat ((M : ℕ) / (N : ℕ))) =
      (realPosKummerRoot N).val ^ (a j) := by
    rw [mul_comm, Int.ofNat_eq_natCast, zpow_mul, zpow_natCast, realPosKummerRoot_compatible hdiv]
  rw [hpow]

/-- **Part 5 (change of level `N ∣ M` leaves `g(U)` unchanged — equality of sets in `K^n`)**. -/
theorem kummerCoordImage_realPos_change_level {n : ℕ} (N M : ℕ+) (hdiv : (N : ℕ) ∣ (M : ℕ))
    (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordImage closedRealLaurentKummerGround M
        (fun j => a j * Int.ofNat ((M : ℕ) / (N : ℕ))) (realPosKummerRoot M) U =
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U := by
  ext x
  have hpow : ∀ j : Fin n,
      (realPosKummerRoot M).val ^ (a j * Int.ofNat ((M : ℕ) / (N : ℕ))) =
        (realPosKummerRoot N).val ^ (a j) := fun j => by
    rw [mul_comm, Int.ofNat_eq_natCast, zpow_mul, zpow_natCast, realPosKummerRoot_compatible hdiv]
  change (fun j => (realPosKummerRoot M).val ^ (a j * Int.ofNat ((M : ℕ) / (N : ℕ))) * residueRV (x j)) ∈ U ↔
    (fun j => (realPosKummerRoot N).val ^ (a j) * residueRV (x j)) ∈ U
  simp only [hpow]

/-- **Part 5 (change of level `N ∣ M` leaves `g(U(puC)) ⊆ ℂ^n` unchanged — equality of sets in `ℂ^n`)**. -/
theorem kummerCoordComplexImage_change_level {n : ℕ} (N M : ℕ+) (hdiv : (N : ℕ) ∣ (M : ℕ))
    (a : Fin n → ℤ)
    (U : Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N)) :
    kummerCoordComplexImage M (fun j => a j * Int.ofNat ((M : ℕ) / (N : ℕ))) U =
      kummerCoordComplexImage N a U := by
  ext x
  simp only [kummerCoordComplexImage, Set.mem_ofPred_eq,
    kummerCoordImage_realPos_change_level N M hdiv a U]

/-- **Part 5 (compatibility of the `δ̂`-actions across levels `N ∣ M`)**: replacing `(N, a)` by
`(M, a · M/N)` leaves the pulled-back `δ̂`-action on `ℂ^n` unchanged. -/
theorem deltaHatWeightedAction_change_level {n : ℕ} (N M : ℕ+) (hdiv : (N : ℕ) ∣ (M : ℕ))
    (a : Fin n → ℤ) (g : deltaHat) (x : Fin n → ℂ) :
    deltaHatWeightedAction M (fun j => a j * Int.ofNat ((M : ℕ) / (N : ℕ))) g x =
      deltaHatWeightedAction N a g x := by
  funext j
  simp only [deltaHatWeightedAction, MonoidHom.comp_apply, deltaNWeightedAction_apply]
  have hcomp := deltaHat_compatible g hdiv
  have hright : (deltaHatProj M g).right = (deltaHatProj N g).right :=
    congrArg (fun d : deltaN N => d.right) hcomp
  have hleft : ((deltaHatProj M g).left.val : ℂ) ^ ((M : ℕ) / (N : ℕ)) =
      ((deltaHatProj N g).left.val : ℂ) := by
    have hl := congrArg (fun d : deltaN N => (d.left.val : ℂ)) hcomp
    change (((deltaHatProj M g).left.val ^ ((M : ℕ) / (N : ℕ)) : ℂˣ) : ℂ) = _ at hl
    simpa only [Units.val_pow_eq_pow_val] using hl
  rw [hright, mul_comm (a j), Int.ofNat_eq_natCast, zpow_mul, zpow_natCast, hleft]

end IndependenceOfChoices

/-! ### Part 6: Galois descent `ℂ → ℝ` and Kummer descent over `ℝ((t))` (sets and bijections) -/

section ConstructibilityAndGaloisDescent

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- A subset `W ⊆ ℂ^n` is **constructible** (over `ℂ`): a finite boolean combination of zero sets
of complex polynomials `p ∈ ℂ[X_1, ..., X_n]`. -/
inductive IsComplexConstructible {n : ℕ} : Set (Fin n → ℂ) → Prop
  | zeroSet (p : MvPolynomial (Fin n) ℂ) :
      IsComplexConstructible {x | MvPolynomial.eval x p = 0}
  | compl {S : Set (Fin n → ℂ)} :
      IsComplexConstructible S → IsComplexConstructible Sᶜ
  | union {S T : Set (Fin n → ℂ)} :
      IsComplexConstructible S → IsComplexConstructible T → IsComplexConstructible (S ∪ T)

/-- A subset `W ⊆ ℂ^n` is **real-constructible** (defined over `ℝ`): a finite boolean combination
of zero sets of real polynomials `p ∈ ℝ[X_1, ..., X_n]`. -/
inductive IsRealConstructible {n : ℕ} : Set (Fin n → ℂ) → Prop
  | zeroSet (p : MvPolynomial (Fin n) ℝ) :
      IsRealConstructible {x | MvPolynomial.eval₂ Complex.ofRealHom x p = 0}
  | compl {S : Set (Fin n → ℂ)} :
      IsRealConstructible S → IsRealConstructible Sᶜ
  | union {S T : Set (Fin n → ℂ)} :
      IsRealConstructible S → IsRealConstructible T → IsRealConstructible (S ∪ T)

namespace KummerReal

theorem isComplexConstructible_empty {n : ℕ} : IsComplexConstructible (∅ : Set (Fin n → ℂ)) := by
  have h : (∅ : Set (Fin n → ℂ)) = {x | MvPolynomial.eval x (1 : MvPolynomial (Fin n) ℂ) = 0} := by
    ext x; simp
  rw [h]
  exact IsComplexConstructible.zeroSet 1

theorem isComplexConstructible_univ {n : ℕ} : IsComplexConstructible (Set.univ : Set (Fin n → ℂ)) := by
  rw [← Set.compl_empty]
  exact isComplexConstructible_empty.compl

theorem isComplexConstructible_inter {n : ℕ} {S T : Set (Fin n → ℂ)}
    (hS : IsComplexConstructible S) (hT : IsComplexConstructible T) :
    IsComplexConstructible (S ∩ T) := by
  rw [← compl_compl (S ∩ T), Set.compl_inter]
  exact (hS.compl.union hT.compl).compl

theorem isRealConstructible_empty {n : ℕ} : IsRealConstructible (∅ : Set (Fin n → ℂ)) := by
  have h : (∅ : Set (Fin n → ℂ)) =
      {x | MvPolynomial.eval₂ Complex.ofRealHom x (1 : MvPolynomial (Fin n) ℝ) = 0} := by
    ext x; simp
  rw [h]
  exact IsRealConstructible.zeroSet 1

theorem isRealConstructible_univ {n : ℕ} : IsRealConstructible (Set.univ : Set (Fin n → ℂ)) := by
  rw [← Set.compl_empty]
  exact isRealConstructible_empty.compl

theorem isRealConstructible_inter {n : ℕ} {S T : Set (Fin n → ℂ)}
    (hS : IsRealConstructible S) (hT : IsRealConstructible T) :
    IsRealConstructible (S ∩ T) := by
  rw [← compl_compl (S ∩ T), Set.compl_inter]
  exact (hS.compl.union hT.compl).compl

theorem isRealConstructible_iInter_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → ℂ)) (hA : ∀ i ∈ s, IsRealConstructible (A i)) :
    IsRealConstructible (⋂ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    exact isRealConstructible_univ
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact isRealConstructible_inter (hA a (Finset.mem_insert_self a s))
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem isRealConstructible_iUnion_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → ℂ)) (hA : ∀ i ∈ s, IsRealConstructible (A i)) :
    IsRealConstructible (⋃ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact isRealConstructible_empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact IsRealConstructible.union (hA a (Finset.mem_insert_self a s))
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem isComplexConstructible_iInter_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → ℂ)) (hA : ∀ i ∈ s, IsComplexConstructible (A i)) :
    IsComplexConstructible (⋂ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    exact isComplexConstructible_univ
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact isComplexConstructible_inter (hA a (Finset.mem_insert_self a s))
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem isComplexConstructible_iUnion_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → ℂ)) (hA : ∀ i ∈ s, IsComplexConstructible (A i)) :
    IsComplexConstructible (⋃ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact isComplexConstructible_empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact IsComplexConstructible.union (hA a (Finset.mem_insert_self a s))
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

/-- Equivalence between `IsRealConstructible` (finite boolean combination of real polynomial zero
sets) and `ℝ`-definability in `(ℂ, Language.ring)`. -/
theorem isRealConstructible_iff_definable {n : ℕ} (W : Set (Fin n → ℂ)) :
    IsRealConstructible W ↔
      (Complex.ofRealHom.fieldRange : Set ℂ).Definable Language.ring W := by
  let E : Subfield ℂ := Complex.ofRealHom.fieldRange
  let eRE : ℝ ≃+* E := RealGround.ringEquivFieldRange Complex.ofRealHom
  constructor
  · intro hW
    induction hW with
    | zeroSet p =>
      let pE : MvPolynomial (Fin n) E := MvPolynomial.map eRE.toRingHom p
      have heq : {x : Fin n → ℂ | MvPolynomial.eval₂ Complex.ofRealHom x p = 0} =
          {x : Fin n → ℂ | MvPolynomial.eval₂ E.subtype x pE = 0} := by
        ext x
        simp only [Set.mem_ofPred_eq, pE, MvPolynomial.eval₂_map]
        have hcomp : E.subtype.comp eRE.toRingHom = Complex.ofRealHom := by
          apply RingHom.ext; intro r; rfl
        rw [hcomp]
      rw [heq]
      exact mvPolynomial_zeroSet_definable E pE
    | compl _ ih => exact ih.compl
    | union _ _ ih1 ih2 => exact ih1.union ih2
  · intro hW
    obtain ⟨C, hC, hmem⟩ := field_definable_constructible E W hW
    obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hC
    have hW_eq : W = ⋃ d ∈ S,
        ((⋂ i ∈ (Finset.univ : Finset (Fin d.n)),
            {x : Fin n → ℂ | MvPolynomial.eval₂ Complex.ofRealHom x
              (MvPolynomial.map eRE.symm.toRingHom (d.g i)) = 0}) ∩
          {x : Fin n → ℂ | MvPolynomial.eval₂ Complex.ofRealHom x
            (MvPolynomial.map eRE.symm.toRingHom d.f) = 0}ᶜ) := by
      have hcomp : Complex.ofRealHom.comp eRE.symm.toRingHom = E.subtype := by
        apply RingHom.ext
        rintro ⟨_, r, rfl⟩
        change Complex.ofRealHom (eRE.symm (eRE r)) = Complex.ofRealHom r
        rw [RingEquiv.symm_apply_apply]
      ext x
      rw [hmem x]
      simp only [PrimeSpectrum.ConstructibleSetData.toSet,
        PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_iUnion, Set.mem_sdiff,
        Set.mem_inter_iff, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, fieldTuplePrime,
        Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
        Set.mem_ofPred_eq, MvPolynomial.eval₂_map, hcomp, Finset.mem_univ, Set.iInter_true,
        Set.mem_iInter, Set.singleton_subset_iff]
    rw [hW_eq]
    apply isRealConstructible_iUnion_finset
    intro d _
    apply isRealConstructible_inter
    · apply isRealConstructible_iInter_finset
      intro i _
      exact IsRealConstructible.zeroSet _
    · exact (IsRealConstructible.zeroSet _).compl

/-- Equivalence between `IsComplexConstructible` (finite boolean combination of complex polynomial
zero sets) and `ℂ`-definability in `(ℂ, Language.ring)`. -/
theorem isComplexConstructible_iff_definable {n : ℕ} (W : Set (Fin n → ℂ)) :
    IsComplexConstructible W ↔
      (Set.univ : Set ℂ).Definable Language.ring W := by
  let E : Subfield ℂ := ⊤
  let eCE : ℂ ≃+* E :=
    { toFun := fun z => ⟨z, trivial⟩
      invFun := fun z => z.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  constructor
  · intro hW
    induction hW with
    | zeroSet p =>
      let pE : MvPolynomial (Fin n) E := MvPolynomial.map eCE.toRingHom p
      have heq : {x : Fin n → ℂ | MvPolynomial.eval x p = 0} =
          {x : Fin n → ℂ | MvPolynomial.eval₂ E.subtype x pE = 0} := by
        have hcomp : E.subtype.comp eCE.toRingHom = RingHom.id ℂ := RingHom.ext fun _ => rfl
        ext x
        simp only [Set.mem_ofPred_eq, pE, MvPolynomial.eval₂_map, hcomp]
        rfl
      rw [heq]
      exact mvPolynomial_zeroSet_definable E pE
    | compl _ ih => exact ih.compl
    | union _ _ ih1 ih2 => exact ih1.union ih2
  · intro hW
    obtain ⟨C, hC, hmem⟩ := field_definable_constructible E W hW
    obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hC
    have hW_eq : W = ⋃ d ∈ S,
        ((⋂ i ∈ (Finset.univ : Finset (Fin d.n)),
            {x : Fin n → ℂ | MvPolynomial.eval x
              (MvPolynomial.map eCE.symm.toRingHom (d.g i)) = 0}) ∩
          {x : Fin n → ℂ | MvPolynomial.eval x
            (MvPolynomial.map eCE.symm.toRingHom d.f) = 0}ᶜ) := by
      have hcomp : eCE.symm.toRingHom = E.subtype := RingHom.ext fun _ => rfl
      ext x
      rw [hmem x]
      simp only [PrimeSpectrum.ConstructibleSetData.toSet,
        PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_iUnion, Set.mem_sdiff,
        Set.mem_inter_iff, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, fieldTuplePrime,
        Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
        Set.mem_ofPred_eq, MvPolynomial.eval_map, hcomp, Finset.mem_univ, Set.iInter_true,
        Set.mem_iInter, Set.singleton_subset_iff]
    rw [hW_eq]
    apply isComplexConstructible_iUnion_finset
    intro d _
    apply isComplexConstructible_inter
    · apply isComplexConstructible_iInter_finset
      intro i _
      exact IsComplexConstructible.zeroSet _
    · exact (IsComplexConstructible.zeroSet _).compl

/-! #### Real/imaginary splitting of complex polynomials and Galois descent `ℂ → ℝ` -/

/-- Real part of a multivariate complex polynomial. -/
def mvPolyRe {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).re

/-- Imaginary part of a multivariate complex polynomial. -/
def mvPolyIm {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).im

theorem mvPolyEval_eq_re_add_I_im {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    MvPolynomial.eval x p =
      MvPolynomial.eval₂ Complex.ofRealHom x (mvPolyRe p) +
        Complex.I * MvPolynomial.eval₂ Complex.ofRealHom x (mvPolyIm p) := by
  rw [MvPolynomial.eval_eq', mvPolyRe, mvPolyIm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [MvPolynomial.eval₂_monomial, Complex.ofRealHom_eq_coe]
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem mvPolyEval₂_conj {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℂ) :
    starRingEnd ℂ (MvPolynomial.eval₂ Complex.ofRealHom (complexTupleConj x) q) =
      MvPolynomial.eval₂ Complex.ofRealHom x q := by
  rw [MvPolynomial.hom_eval₂]
  have hf : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    apply RingHom.ext; intro r; exact Complex.conj_ofReal r
  have hx : (fun i => (starRingEnd ℂ) (complexTupleConj x i)) = x := by
    funext j; exact Complex.conj_conj (x j)
  rw [hf, hx]

/-- Real polynomial `P_p(y, x) = p_re(x) + y * p_im(x)` in `n + 1` variables whose evaluation at
`y = i` is `p(x)` and at `y = -i` is `conj(p(conj(x)))`. -/
def mvPolySplit {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.rename Fin.succ (mvPolyRe p) +
    MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (mvPolyIm p)

theorem mvPolySplit_eval_I {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (Fin.cons Complex.I x) (mvPolySplit p) =
      MvPolynomial.eval x p := by
  simp only [mvPolySplit, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
    Fin.cons_zero, MvPolynomial.eval₂_rename]
  have hcomp : Fin.cons Complex.I x ∘ Fin.succ = x := by funext j; rfl
  rw [hcomp, mvPolyEval_eq_re_add_I_im]

theorem mvPolySplit_eval_neg_I {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (Fin.cons (-Complex.I) x) (mvPolySplit p) =
      starRingEnd ℂ (MvPolynomial.eval (complexTupleConj x) p) := by
  simp only [mvPolySplit, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
    Fin.cons_zero, MvPolynomial.eval₂_rename]
  have hcomp : Fin.cons (-Complex.I) x ∘ Fin.succ = x := by funext j; rfl
  rw [hcomp, mvPolyEval_eq_re_add_I_im p (complexTupleConj x), map_add, map_mul,
    Complex.conj_I, mvPolyEval₂_conj, mvPolyEval₂_conj]

/-- Every complex-constructible set `W ⊆ ℂ^n` lifts to a real-constructible set `W_ext ⊆ ℂ^{n+1}`
whose slice at `y = i` is `W` and whose slice at `y = -i` is `conj(W)`. -/
theorem exists_realConstructible_lift {n : ℕ} {W : Set (Fin n → ℂ)}
    (hW : IsComplexConstructible W) :
    ∃ W_ext : Set (Fin (n + 1) → ℂ),
      IsRealConstructible W_ext ∧
      (∀ x : Fin n → ℂ, Fin.cons Complex.I x ∈ W_ext ↔ x ∈ W) ∧
      (∀ x : Fin n → ℂ, Fin.cons (-Complex.I) x ∈ W_ext ↔ complexTupleConj x ∈ W) := by
  induction hW with
  | zeroSet p =>
    refine ⟨{z | MvPolynomial.eval₂ Complex.ofRealHom z (mvPolySplit p) = 0},
      IsRealConstructible.zeroSet (mvPolySplit p), fun x => ?_, fun x => ?_⟩
    · simp only [Set.mem_ofPred_eq, mvPolySplit_eval_I]
    · simp only [Set.mem_ofPred_eq, mvPolySplit_eval_neg_I, map_eq_zero]
  | compl _ ih =>
    obtain ⟨W_ext, hR, hI, hnegI⟩ := ih
    exact ⟨W_extᶜ, hR.compl, fun x => not_congr (hI x), fun x => not_congr (hnegI x)⟩
  | union _ _ ih1 ih2 =>
    obtain ⟨W1, hR1, hI1, hnegI1⟩ := ih1
    obtain ⟨W2, hR2, hI2, hnegI2⟩ := ih2
    exact ⟨W1 ∪ W2, hR1.union hR2, fun x => or_congr (hI1 x) (hI2 x),
      fun x => or_congr (hnegI1 x) (hnegI2 x)⟩

/-- Existential projection along `Fin.cons` preserves `Set.Definable`. -/
theorem definable_exists_cons {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {S : Set M} {n : ℕ} {A : Set (Fin (n + 1) → M)} (hA : S.Definable L A) :
    S.Definable L {x : Fin n → M | ∃ y : M, Fin.cons y x ∈ A} := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  let rel : ↥S ⊕ Fin (n + 1) → (↥S ⊕ Fin n) ⊕ Fin 1 :=
    Sum.elim (fun s => Sum.inl (Sum.inl s))
      (Fin.cases (Sum.inr (0 : Fin 1)) (fun j => Sum.inl (Sum.inr j)))
  let ψ : L.Formula ((↥S ⊕ Fin n) ⊕ Fin 1) := φ.relabel rel
  let χ : L.Formula (↥S ⊕ Fin n) := ψ.iExs (Fin 1)
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨χ, ?_⟩
  ext x
  change (∃ y : M, Fin.cons y x ∈ A) ↔ χ.Realize (Sum.elim Subtype.val x)
  rw [show χ.Realize (Sum.elim Subtype.val x) ↔
      ∃ y : Fin 1 → M, ψ.Realize (Sum.elim (Sum.elim Subtype.val x) y) from
    Formula.realize_iExs]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun _ => y, ?_⟩
    dsimp only [ψ]
    rw [Formula.realize_relabel]
    have hcomp : Sum.elim (Sum.elim (Subtype.val : ↥S → M) x) (fun _ : Fin 1 => y) ∘ rel =
        Sum.elim Subtype.val (Fin.cons y x) := by
      funext a
      cases a with
      | inl s => rfl
      | inr i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl
    rw [hcomp]
    exact (Iff.of_eq (congrArg (fun T => Fin.cons y x ∈ T) hφ)).mp hy
  · rintro ⟨y, hy⟩
    refine ⟨y 0, ?_⟩
    dsimp only [ψ] at hy
    rw [Formula.realize_relabel] at hy
    have hcomp : Sum.elim (Sum.elim (Subtype.val : ↥S → M) x) y ∘ rel =
        Sum.elim Subtype.val (Fin.cons (y 0) x) := by
      funext a
      cases a with
      | inl s => rfl
      | inr i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl
    rw [hcomp] at hy
    exact (Iff.of_eq (congrArg (fun T => Fin.cons (y 0) x ∈ T) hφ)).mpr hy

end KummerReal

/-- **Part 6 (Galois descent from `ℂ` to `ℝ` for constructible sets — real polynomial form)**:
every constructible subset `W ⊆ ℂ^n` (a finite boolean combination of zero sets of complex
polynomials) that is invariant under coordinatewise complex conjugation is defined over `ℝ`
(a finite boolean combination of zero sets of real polynomials). -/
theorem galois_descent_complex_to_real {n : ℕ} (W : Set (Fin n → ℂ))
    (hW : IsComplexConstructible W)
    (hconj : ∀ x : Fin n → ℂ, complexTupleConj x ∈ W ↔ x ∈ W) :
    IsRealConstructible W := by
  obtain ⟨W_ext, hW_ext_real, hI, hnegI⟩ := KummerReal.exists_realConstructible_lift hW
  let p_sq : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.X 0 * MvPolynomial.X 0 + 1
  have hsq_real : IsRealConstructible {z : Fin (n + 1) → ℂ | z 0 * z 0 + 1 = 0} := by
    convert IsRealConstructible.zeroSet p_sq using 1
    ext z
    simp [p_sq]
  have hinter_def : (Complex.ofRealHom.fieldRange : Set ℂ).Definable Language.ring
      (W_ext ∩ {z : Fin (n + 1) → ℂ | z 0 * z 0 + 1 = 0}) :=
    (KummerReal.isRealConstructible_iff_definable _).mp
      (KummerReal.isRealConstructible_inter hW_ext_real hsq_real)
  have hproj := KummerReal.definable_exists_cons hinter_def
  have hW_eq : {x : Fin n → ℂ | ∃ y : ℂ,
      Fin.cons y x ∈ W_ext ∩ {z : Fin (n + 1) → ℂ | z 0 * z 0 + 1 = 0}} = W := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.cons_zero]
    constructor
    · rintro ⟨y, hyW, hysq⟩
      have hy2 : y ^ 2 = Complex.I ^ 2 := by
        rw [sq, Complex.I_sq]
        exact eq_neg_of_add_eq_zero_left hysq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl
      · exact (hI x).mp hyW
      · exact (hconj x).mp ((hnegI x).mp hyW)
    · intro hx
      refine ⟨Complex.I, (hI x).mpr hx, ?_⟩
      rw [Complex.I_mul_I, neg_add_cancel]
  rw [hW_eq] at hproj
  exact (KummerReal.isRealConstructible_iff_definable W).mpr hproj

/-- **Part 6 (Galois descent `ℂ → ℝ` — ring-definability form)**:
a conjugation-invariant constructible subset `W ⊆ ℂ^n` is `ℝ`-definable in `(ℂ, Language.ring)`. -/
theorem galois_descent_complex_to_real_definable {n : ℕ} (W : Set (Fin n → ℂ))
    (hW : IsComplexConstructible W)
    (hconj : ∀ x : Fin n → ℂ, complexTupleConj x ∈ W ↔ x ∈ W) :
    (Complex.ofRealHom.fieldRange : Set ℂ).Definable Language.ring W :=
  (KummerReal.isRealConstructible_iff_definable W).mp (galois_descent_complex_to_real W hW hconj)

/-- **Part 6 (Galois descent `ℂ → ℝ` — `PrimeSpectrum (MvPolynomial (Fin n) ℝ)` form)**:
a conjugation-invariant constructible subset `W ⊆ ℂ^n` is the complex-point pullback of an
`IsConstructible` subset of `PrimeSpectrum (MvPolynomial (Fin n) ℝ)`. -/
theorem galois_descent_complex_to_real_spectrum {n : ℕ} (W : Set (Fin n → ℂ))
    (hW : IsComplexConstructible W)
    (hconj : ∀ x : Fin n → ℂ, complexTupleConj x ∈ W ↔ x ∈ W) :
    ∃ C : Set (PrimeSpectrum (MvPolynomial (Fin n) ℝ)),
      IsConstructible C ∧
      ∀ x : Fin n → ℂ,
        x ∈ W ↔
          (⟨RingHom.ker (MvPolynomial.eval₂Hom Complex.ofRealHom x), RingHom.ker_isPrime _⟩ :
            PrimeSpectrum (MvPolynomial (Fin n) ℝ)) ∈ C := by
  let E : Subfield ℂ := Complex.ofRealHom.fieldRange
  let eRE : ℝ ≃+* E := RealGround.ringEquivFieldRange Complex.ofRealHom
  obtain ⟨CE, hCE, hmem⟩ := field_definable_constructible E W
    (galois_descent_complex_to_real_definable W hW hconj)
  let f : MvPolynomial (Fin n) E →+* MvPolynomial (Fin n) ℝ := MvPolynomial.map eRE.symm.toRingHom
  have hC : IsConstructible (PrimeSpectrum.comap f ⁻¹' CE) :=
    hCE.preimage (PrimeSpectrum.continuous_comap f)
      (fun _ _ _ => fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
  refine ⟨PrimeSpectrum.comap f ⁻¹' CE, hC, fun x => ?_⟩
  rw [hmem x]
  have hpt : PrimeSpectrum.comap f
      ⟨RingHom.ker (MvPolynomial.eval₂Hom Complex.ofRealHom x), RingHom.ker_isPrime _⟩ =
      fieldTuplePrime E x := by
    ext p
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, fieldTuplePrime, RingHom.mem_ker,
      MvPolynomial.coe_eval₂Hom, f, MvPolynomial.eval₂_map]
    have hcomp : Complex.ofRealHom.comp eRE.symm.toRingHom = E.subtype := by
      apply RingHom.ext
      rintro ⟨_, r, rfl⟩
      change Complex.ofRealHom (eRE.symm (eRE r)) = Complex.ofRealHom r
      rw [RingEquiv.symm_apply_apply]
    rw [hcomp]
  exact (Iff.of_eq (congrArg (fun pt => pt ∈ CE) hpt)).symm

end ConstructibilityAndGaloisDescent

/-! #### Elementary transfer `ℂ ↪ₑ[Language.ring] K` and Kummer descent over `ℝ((t))` -/

namespace KummerReal

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Any ring homomorphism between algebraically closed fields is an elementary embedding in the
language of rings (by ACF quantifier elimination `ProvedACFExtension.fullQE`). -/
def acfElementaryEmbeddingOfRingHom {K L : Type} [Field K] [Field L]
    [IsAlgClosed K] [IsAlgClosed L] (f : K →+* L) :
    K ↪ₑ[Language.ring] L where
  toFun := f
  map_formula' n φ v := by
    obtain ⟨ψ, hqf, heq⟩ := ProvedACFExtension.fullQE (Fin n) 0 φ
    have hK := heq K inferInstance v Fin.elim0
    have hL := heq L inferInstance (f ∘ v) Fin.elim0
    have hemb : ψ.Realize (f ∘ v) Fin.elim0 ↔ ψ.Realize v Fin.elim0 := by
      have h := hqf.realize_embedding (ACFValidation.embeddingOfInjectiveRingHom f f.injective)
        (v := v) (xs := Fin.elim0)
      have h0 : (ACFValidation.embeddingOfInjectiveRingHom f f.injective ∘ (Fin.elim0 : Fin 0 → K)) =
          Fin.elim0 := funext fun i => i.elim0
      rw [h0] at h
      exact h
    exact hL.trans (hemb.trans hK.symm)

theorem acfElementaryEmbeddingOfRingHom_apply {K L : Type} [Field K] [Field L]
    [IsAlgClosed K] [IsAlgClosed L] (f : K →+* L) (x : K) :
    acfElementaryEmbeddingOfRingHom f x = f x := rfl

/-- The residue field `ModelResidue` of `closedRealLaurentKummerGround` is algebraically closed. -/
instance closedAmbientModelResidue_isAlgClosed :
    IsAlgClosed (ModelResidue DiamondIntegral.Section8.Closed.ambient.N) :=
  letI : IsAlgClosed (VFType (M := DiamondIntegral.Section8.Closed.ambient.N)) :=
    VFAlgClosed.isAlgClosed_vfType
  ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation

/-- Elementary embedding `ℂ ↪ₑ[Language.ring] ModelResidue U` extending `ambientComplexResidueHom`. -/
def closedComplexResidueElemEmb :
    ℂ ↪ₑ[Language.ring] ModelResidue DiamondIntegral.Section8.Closed.ambient.N :=
  acfElementaryEmbeddingOfRingHom (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient)

/-- Natural-number power term `t^k` in `Language.ring`. -/
def ringPowTerm {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => FirstOrder.Language.Term.func FirstOrder.ringFunc.one Fin.elim0
  | k + 1 => FirstOrder.Language.Term.func FirstOrder.ringFunc.mul ![t, ringPowTerm t k]

theorem ringPowTerm_realize {K : Type*} [CommRing K] {α : Type*}
    (t : Language.ring.Term α) (v : α → K) (k : ℕ) :
    (ringPowTerm t k).realize v = (t.realize v) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact FirstOrder.Ring.CompatibleRing.funMap_one _
  | succ k ih =>
    change Structure.funMap (L := Language.ring) FirstOrder.ringFunc.mul
      (fun i => (![t, ringPowTerm t k] i).realize v) = _
    rw [FirstOrder.Ring.CompatibleRing.funMap_mul]
    simp [ih, pow_succ']

/-- For any root of unity `z ^ N = 1` in a field and any integer `a : ℤ`, `z ^ a = z ^ (a % N).toNat`. -/
theorem zpow_eq_pow_emod_of_pow_eq_one {K : Type*} [Field K] {N : ℕ+} {z : K}
    (hz : z ^ (N : ℕ) = 1) (a : ℤ) :
    z ^ a = z ^ (a % (N : ℤ)).toNat := by
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, zero_pow N.ne_zero] at hz; exact zero_ne_one hz
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr N.pos
  have hrem_nn : 0 ≤ a % (N : ℤ) := Int.emod_nonneg a hNpos.ne'
  have hdiv : (N : ℤ) * (a / (N : ℤ)) + a % (N : ℤ) = a := Int.mul_ediv_add_emod a (N : ℤ)
  conv_lhs =>
    rw [← hdiv, zpow_add₀ hz0, zpow_mul, zpow_natCast, hz, one_zpow, one_mul,
      ← Int.toNat_of_nonneg hrem_nn, zpow_natCast]

/-- Unpack an `ℝ`-definable set `W ⊆ ℂ^n` into an explicit `Language.ring.Formula (ℝ ⊕ Fin n)`. -/
theorem exists_realFormula_of_definable {n : ℕ} {W : Set (Fin n → ℂ)}
    (hW : (Complex.ofRealHom.fieldRange : Set ℂ).Definable Language.ring W) :
    ∃ φ : Language.ring.Formula (ℝ ⊕ Fin n),
      ∀ x : Fin n → ℂ, x ∈ W ↔ φ.Realize (Sum.elim Complex.ofRealHom x) := by
  let eRE : ℝ ≃+* Complex.ofRealHom.fieldRange := RealGround.ringEquivFieldRange Complex.ofRealHom
  obtain ⟨φ₀, hφ₀⟩ := Set.definable_iff_exists_formula_sum.mp hW
  let φ : Language.ring.Formula (ℝ ⊕ Fin n) := φ₀.relabel (Sum.map eRE.symm id)
  refine ⟨φ, fun x => ?_⟩
  have h1 := Iff.of_eq (congrArg (fun T => x ∈ T) hφ₀)
  change x ∈ W ↔ φ₀.Realize (Sum.elim Subtype.val x) at h1
  rw [h1]
  dsimp only [φ]
  rw [Formula.realize_relabel]
  have hcomp : Sum.elim Complex.ofRealHom x ∘ Sum.map eRE.symm id = Sum.elim Subtype.val x := by
    funext a
    cases a with
    | inl r =>
      rcases r with ⟨_, s, rfl⟩
      change Complex.ofRealHom (eRE.symm (eRE s)) = Complex.ofRealHom s
      rw [RingEquiv.symm_apply_apply]
    | inr i => rfl
  rw [hcomp]
  rfl

/-- Lift a `Language.ring.Formula (ℝ ⊕ Fin n)` to its realization set in `K^n`. -/
def liftRealFormulaSet {n : ℕ} (φ : Language.ring.Formula (ℝ ⊕ Fin n)) :
    Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N) :=
  {x | φ.Realize (Sum.elim (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient) x)}

theorem liftRealFormulaSet_definable {n : ℕ} (φ : Language.ring.Formula (ℝ ⊕ Fin n)) :
    Relative.Def closedRealResidueSubfield (liftRealFormulaSet φ) := by
  let eRE : ℝ ≃+* closedRealResidueSubfield :=
    ambientRealResidueEquiv DiamondIntegral.Section8.Closed.ambient
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨φ.relabel (Sum.map eRE id), ?_⟩
  ext x
  change φ.Realize (Sum.elim (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient) x) ↔
    (φ.relabel (Sum.map eRE id)).Realize (Sum.elim Subtype.val x)
  rw [Formula.realize_relabel]
  have hcomp : Sum.elim (Subtype.val : ↥closedRealResidueSubfield → _) x ∘ Sum.map eRE id =
      Sum.elim (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient) x := by
    funext a; cases a <;> rfl
  rw [hcomp]

theorem liftRealFormulaSet_complex_iff {n : ℕ} (φ : Language.ring.Formula (ℝ ⊕ Fin n))
    (x : Fin n → ℂ) :
    (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈ liftRealFormulaSet φ ↔
      φ.Realize (Sum.elim Complex.ofRealHom x) := by
  change φ.Realize (Sum.elim (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient)
      (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x)) ↔ _
  have hcomp : Sum.elim (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient)
        (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) =
      closedComplexResidueElemEmb ∘ Sum.elim Complex.ofRealHom x := by
    funext a; cases a <;> rfl
  rw [hcomp]
  exact closedComplexResidueElemEmb.map_formula φ (Sum.elim Complex.ofRealHom x)

/-- Elementary transfer of `μ_N`-invariance from `ℂ` to `K = ModelResidue U`. -/
theorem liftRealFormulaSet_muN_invariant {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (φ : Language.ring.Formula (ℝ ⊕ Fin n))
    (hmu : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (x : Fin n → ℂ),
      φ.Realize (Sum.elim Complex.ofRealHom (fun j => ((ζ.val : ℂ) ^ (a j)) * x j)) ↔
        φ.Realize (Sum.elim Complex.ofRealHom x)) :
    ∀ (ξ : rootsOfUnity (N : ℕ) (ModelResidue DiamondIntegral.Section8.Closed.ambient.N))
      (x : Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N),
      (fun j => ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j)) * x j) ∈
          liftRealFormulaSet φ ↔
        x ∈ liftRealFormulaSet φ := by
  -- Build the `Language.ring`-sentence over `ℝ`:
  -- `∀ z, ∀ x, z^N = 1 → (φ(z^{a_j mod N} x_j) ↔ φ(x))`.
  let varZ : Language.ring.Term (ℝ ⊕ (Unit ⊕ Fin n)) := Term.var (Sum.inr (Sum.inl ()))
  let varX (j : Fin n) : Language.ring.Term (ℝ ⊕ (Unit ⊕ Fin n)) := Term.var (Sum.inr (Sum.inr j))
  let oneTerm : Language.ring.Term (ℝ ⊕ (Unit ⊕ Fin n)) :=
    Term.func FirstOrder.ringFunc.one Fin.elim0
  let condZ : Language.ring.Formula (ℝ ⊕ (Unit ⊕ Fin n)) :=
    (ringPowTerm varZ (N : ℕ)).equal oneTerm
  let φ_base : Language.ring.Formula (ℝ ⊕ (Unit ⊕ Fin n)) :=
    φ.relabel (Sum.map id Sum.inr)
  let substFn : ℝ ⊕ Fin n → Language.ring.Term (ℝ ⊕ (Unit ⊕ Fin n)) :=
    Sum.elim (fun r => Term.var (Sum.inl r))
      (fun j => Term.func FirstOrder.ringFunc.mul
        ![ringPowTerm varZ (a j % (N : ℤ)).toNat, varX j])
  let φ_scaled : Language.ring.Formula (ℝ ⊕ (Unit ⊕ Fin n)) :=
    BoundedFormula.subst φ substFn
  let sent : Language.ring.Formula ℝ :=
    (condZ.imp (φ_scaled.iff φ_base)).iAlls (Unit ⊕ Fin n)
  have hreal_in : ∀ (K : Type) [Field K] (ρ : ℝ →+* K),
      sent.Realize ρ ↔
        ∀ (z : K) (x : Fin n → K), z ^ (N : ℕ) = 1 →
          (φ.Realize (Sum.elim ρ (fun j => z ^ (a j % (N : ℤ)).toNat * x j)) ↔
            φ.Realize (Sum.elim ρ x)) := fun K _ ρ => by
    dsimp only [sent]
    rw [Formula.realize_iAlls]
    constructor
    · intro h z x hz
      have h1 := h (Sum.elim (fun _ => z) x)
      simp only [Formula.realize_imp, Formula.realize_iff, condZ, Formula.realize_equal,
        ringPowTerm_realize, varZ, Term.realize_var, Sum.elim_inr, Sum.elim_inl, oneTerm,
        Term.realize_func, FirstOrder.Ring.CompatibleRing.funMap_one] at h1
      have h2 := h1 hz
      dsimp only [φ_scaled, φ_base] at h2
      rw [Formula.Realize, BoundedFormula.realize_subst, Formula.realize_relabel] at h2
      have hs1 : (fun s => (substFn s).realize (Sum.elim ρ (Sum.elim (fun _ => z) x))) =
          Sum.elim ρ (fun j => z ^ (a j % (N : ℤ)).toNat * x j) := by
        funext s
        cases s with
        | inl r => rfl
        | inr j =>
          change Structure.funMap (L := Language.ring) FirstOrder.ringFunc.mul
            (fun i => (![ringPowTerm varZ (a j % (N : ℤ)).toNat, varX j] i).realize _) = _
          rw [FirstOrder.Ring.CompatibleRing.funMap_mul]
          simp [ringPowTerm_realize, varZ, varX]
      have hs2 : Sum.elim ρ (Sum.elim (fun _ : Unit => z) x) ∘ Sum.map id Sum.inr = Sum.elim ρ x := by
        funext s; cases s <;> rfl
      change φ.Realize (fun s => (substFn s).realize (Sum.elim ρ (Sum.elim (fun _ => z) x))) ↔ _ at h2
      rw [hs1, hs2] at h2
      exact h2
    · intro h zx
      have hz_impl : (condZ.Realize (Sum.elim ρ zx)) →
          (φ_scaled.Realize (Sum.elim ρ zx) ↔ φ_base.Realize (Sum.elim ρ zx)) := by
        intro hcond
        have hz : (zx (Sum.inl ())) ^ (N : ℕ) = 1 := by
          simpa only [condZ, Formula.realize_equal, ringPowTerm_realize, varZ, Term.realize_var,
            Sum.elim_inr, oneTerm, Term.realize_func,
            FirstOrder.Ring.CompatibleRing.funMap_one] using hcond
        dsimp only [φ_scaled, φ_base]
        rw [Formula.Realize, BoundedFormula.realize_subst, Formula.realize_relabel]
        have hs1 : (fun s => (substFn s).realize (Sum.elim ρ zx)) =
            Sum.elim ρ (fun j => (zx (Sum.inl ())) ^ (a j % (N : ℤ)).toNat * zx (Sum.inr j)) := by
          funext s
          cases s with
          | inl r => rfl
          | inr j =>
            change Structure.funMap (L := Language.ring) FirstOrder.ringFunc.mul
              (fun i => (![ringPowTerm varZ (a j % (N : ℤ)).toNat, varX j] i).realize _) = _
            rw [FirstOrder.Ring.CompatibleRing.funMap_mul]
            simp [ringPowTerm_realize, varZ, varX]
        have hs2 : Sum.elim ρ zx ∘ Sum.map id Sum.inr = Sum.elim ρ (fun j => zx (Sum.inr j)) := by
          funext s; cases s <;> rfl
        change φ.Realize (fun s => (substFn s).realize (Sum.elim ρ zx)) ↔ _
        rw [hs1, hs2]
        exact h (zx (Sum.inl ())) (fun j => zx (Sum.inr j)) hz
      simpa only [Formula.realize_imp, Formula.realize_iff] using hz_impl
  have hC : sent.Realize Complex.ofRealHom := by
    rw [hreal_in ℂ Complex.ofRealHom]
    intro z x hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0, zero_pow N.ne_zero] at hz; exact zero_ne_one hz
    let ζ : rootsOfUnity (N : ℕ) ℂ := ⟨Units.mk0 z hz0, (mem_rootsOfUnity' (N : ℕ) _).mpr hz⟩
    have hpow : (fun j => z ^ (a j % (N : ℤ)).toNat * x j) =
        fun j => ((ζ.val : ℂ) ^ (a j)) * x j := by
      funext j
      rw [← zpow_eq_pow_emod_of_pow_eq_one hz (a j)]
      rfl
    rw [hpow]
    exact hmu ζ x
  have hK : sent.Realize (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient) := by
    have hcomp : ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient =
        closedComplexResidueElemEmb ∘ Complex.ofRealHom := rfl
    rw [hcomp]
    exact (closedComplexResidueElemEmb.map_formula sent Complex.ofRealHom).mpr hC
  rw [hreal_in (ModelResidue DiamondIntegral.Section8.Closed.ambient.N)
    (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient)] at hK
  intro ξ x
  have hξ : ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N)) ^ (N : ℕ) = 1 :=
    (mem_rootsOfUnity' (N : ℕ) ξ.val).mp ξ.property
  have hpow : (fun j => ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j)) * x j) =
      fun j => ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^
        (a j % (N : ℤ)).toNat) * x j := by
    funext j
    rw [zpow_eq_pow_emod_of_pow_eq_one hξ (a j)]
  rw [hpow]
  exact hK (ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) x hξ

/-- Uniqueness of `ℂ`-definable subsets of `K^n` determined by their `ℂ^n`-points. -/
theorem definable_residueSet_eq_of_complex_points {n : ℕ}
    {D₁ D₂ : Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N)}
    (hD₁ : Relative.Def closedComplexResidueSubfield D₁)
    (hD₂ : Relative.Def closedComplexResidueSubfield D₂)
    (heq : ∀ x : Fin n → ℂ,
      (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈ D₁ ↔
        (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈ D₂) :
    D₁ = D₂ := by
  let eCE : ℂ ≃+* closedComplexResidueSubfield :=
    ambientComplexResidueEquiv DiamondIntegral.Section8.Closed.ambient
  obtain ⟨φ₁', hφ₁'⟩ := Set.definable_iff_exists_formula_sum.mp hD₁
  obtain ⟨φ₂', hφ₂'⟩ := Set.definable_iff_exists_formula_sum.mp hD₂
  let φ₁ : Language.ring.Formula (ℂ ⊕ Fin n) := φ₁'.relabel (Sum.map eCE.symm id)
  let φ₂ : Language.ring.Formula (ℂ ⊕ Fin n) := φ₂'.relabel (Sum.map eCE.symm id)
  have h1 : ∀ y, y ∈ D₁ ↔ φ₁.Realize (Sum.elim (ambientComplexResidueHom _) y) := fun y => by
    have h := Iff.of_eq (congrArg (fun T => y ∈ T) hφ₁')
    change y ∈ D₁ ↔ φ₁'.Realize (Sum.elim Subtype.val y) at h
    rw [h]
    dsimp only [φ₁]
    rw [Formula.realize_relabel]
    have hc : Sum.elim (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient) y ∘
        Sum.map eCE.symm id = Sum.elim Subtype.val y := by
      funext a; cases a with
      | inl c =>
        rcases c with ⟨_, z, rfl⟩
        change ambientComplexResidueHom _ (eCE.symm (eCE z)) = ambientComplexResidueHom _ z
        rw [RingEquiv.symm_apply_apply]
      | inr i => rfl
    rw [hc]
    rfl
  have h2 : ∀ y, y ∈ D₂ ↔ φ₂.Realize (Sum.elim (ambientComplexResidueHom _) y) := fun y => by
    have h := Iff.of_eq (congrArg (fun T => y ∈ T) hφ₂')
    change y ∈ D₂ ↔ φ₂'.Realize (Sum.elim Subtype.val y) at h
    rw [h]
    dsimp only [φ₂]
    rw [Formula.realize_relabel]
    have hc : Sum.elim (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient) y ∘
        Sum.map eCE.symm id = Sum.elim Subtype.val y := by
      funext a; cases a with
      | inl c =>
        rcases c with ⟨_, z, rfl⟩
        change ambientComplexResidueHom _ (eCE.symm (eCE z)) = ambientComplexResidueHom _ z
        rw [RingEquiv.symm_apply_apply]
      | inr i => rfl
    rw [hc]
    rfl
  let sent : Language.ring.Formula ℂ := (φ₁.iff φ₂).iAlls (Fin n)
  have hC : sent.Realize id := by
    dsimp only [sent]
    rw [Formula.realize_iAlls]
    intro x
    rw [Formula.realize_iff]
    have hcomp : closedComplexResidueElemEmb ∘ Sum.elim id x =
        Sum.elim (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient)
          (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) := by
      funext a; cases a <;> rfl
    rw [← closedComplexResidueElemEmb.map_formula φ₁ (Sum.elim id x),
      ← closedComplexResidueElemEmb.map_formula φ₂ (Sum.elim id x), hcomp, ← h1, ← h2]
    exact heq x
  have hK : sent.Realize (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient) := by
    have hcomp : ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient =
        closedComplexResidueElemEmb ∘ id := rfl
    rw [hcomp]
    exact (closedComplexResidueElemEmb.map_formula sent id).mpr hC
  dsimp only [sent] at hK
  rw [Formula.realize_iAlls] at hK
  ext y
  rw [h1 y, h2 y]
  exact Formula.realize_iff.mp (hK y)

/-- Elementary transfer from `ℂ` to `K = ModelResidue U` showing that a real formula `φG` defines
the graph of a bijection between `liftRealFormulaSet φW` and `liftRealFormulaSet φW'`. -/
theorem liftRealFormulaSet_bijection_graph {n m : ℕ}
    (φW : Language.ring.Formula (ℝ ⊕ Fin n))
    (φW' : Language.ring.Formula (ℝ ⊕ Fin m))
    (φG : Language.ring.Formula (ℝ ⊕ Fin (n + m)))
    (hdom : ∀ (x : Fin n → ℂ) (y : Fin m → ℂ),
      φG.Realize (Sum.elim Complex.ofRealHom (Fin.append x y)) →
        φW.Realize (Sum.elim Complex.ofRealHom x) ∧ φW'.Realize (Sum.elim Complex.ofRealHom y))
    (hfun : ∀ (x : Fin n → ℂ),
      φW.Realize (Sum.elim Complex.ofRealHom x) →
        ∃! y : Fin m → ℂ, φG.Realize (Sum.elim Complex.ofRealHom (Fin.append x y)))
    (hinv : ∀ (y : Fin m → ℂ),
      φW'.Realize (Sum.elim Complex.ofRealHom y) →
        ∃! x : Fin n → ℂ, φG.Realize (Sum.elim Complex.ofRealHom (Fin.append x y))) :
    (∀ (x : Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N)
       (y : Fin m → ModelResidue DiamondIntegral.Section8.Closed.ambient.N),
      Fin.append x y ∈ liftRealFormulaSet φG →
        x ∈ liftRealFormulaSet φW ∧ y ∈ liftRealFormulaSet φW') ∧
    (∀ x : Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N,
      x ∈ liftRealFormulaSet φW →
        ∃! y : Fin m → ModelResidue DiamondIntegral.Section8.Closed.ambient.N,
          Fin.append x y ∈ liftRealFormulaSet φG) ∧
    (∀ y : Fin m → ModelResidue DiamondIntegral.Section8.Closed.ambient.N,
      y ∈ liftRealFormulaSet φW' →
        ∃! x : Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N,
          Fin.append x y ∈ liftRealFormulaSet φG) := by
  let splitIdx : Fin (n + m) → Fin n ⊕ Fin m := finSumFinEquiv.symm
  have hsplit : ∀ {K : Type} (x : Fin n → K) (y : Fin m → K),
      Sum.elim x y ∘ splitIdx = Fin.append x y := fun x y => by
    funext i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simp [splitIdx, Fin.append_left]
    · simp [splitIdx, Fin.append_right]
  -- Sentence 1: `∀ (x, y), G(x, y) → W(x) ∧ W'(y)`
  let φG_xy : Language.ring.Formula (ℝ ⊕ (Fin n ⊕ Fin m)) :=
    φG.relabel (Sum.map id splitIdx)
  let φW_xy : Language.ring.Formula (ℝ ⊕ (Fin n ⊕ Fin m)) :=
    φW.relabel (Sum.map id Sum.inl)
  let φW'_xy : Language.ring.Formula (ℝ ⊕ (Fin n ⊕ Fin m)) :=
    φW'.relabel (Sum.map id Sum.inr)
  let sent1 : Language.ring.Formula ℝ :=
    (φG_xy.imp (φW_xy ⊓ φW'_xy)).iAlls (Fin n ⊕ Fin m)
  have hsent1_iff : ∀ (K : Type) [Field K] (ρ : ℝ →+* K),
      sent1.Realize ρ ↔
        ∀ (x : Fin n → K) (y : Fin m → K),
          φG.Realize (Sum.elim ρ (Fin.append x y)) →
            φW.Realize (Sum.elim ρ x) ∧ φW'.Realize (Sum.elim ρ y) := fun K _ ρ => by
    dsimp only [sent1]
    rw [Formula.realize_iAlls]
    constructor
    · intro h x y hG
      have h1 := h (Sum.elim x y)
      simp only [Formula.realize_imp, Formula.realize_inf, φG_xy, φW_xy, φW'_xy,
        Formula.realize_relabel] at h1
      have hcG : Sum.elim ρ (Sum.elim x y) ∘ Sum.map id splitIdx = Sum.elim ρ (Fin.append x y) := by
        funext a; cases a with
        | inl r => rfl
        | inr i => exact congrFun (hsplit x y) i
      have hcW : Sum.elim ρ (Sum.elim x y) ∘ Sum.map id Sum.inl = Sum.elim ρ x := by
        funext a; cases a <;> rfl
      have hcW' : Sum.elim ρ (Sum.elim x y) ∘ Sum.map id Sum.inr = Sum.elim ρ y := by
        funext a; cases a <;> rfl
      rw [hcG, hcW, hcW'] at h1
      exact h1 hG
    · intro h xy
      simp only [Formula.realize_imp, Formula.realize_inf, φG_xy, φW_xy, φW'_xy,
        Formula.realize_relabel]
      have hcG : Sum.elim ρ xy ∘ Sum.map id splitIdx =
          Sum.elim ρ (Fin.append (xy ∘ Sum.inl) (xy ∘ Sum.inr)) := by
        funext a; cases a with
        | inl r => rfl
        | inr i =>
          have h := congrFun (hsplit (xy ∘ Sum.inl) (xy ∘ Sum.inr)) i
          simpa only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Sum.elim_comp_inl_inr] using h
      have hcW : Sum.elim ρ xy ∘ Sum.map id Sum.inl = Sum.elim ρ (xy ∘ Sum.inl) := by
        funext a; cases a <;> rfl
      have hcW' : Sum.elim ρ xy ∘ Sum.map id Sum.inr = Sum.elim ρ (xy ∘ Sum.inr) := by
        funext a; cases a <;> rfl
      rw [hcG, hcW, hcW']
      exact h (xy ∘ Sum.inl) (xy ∘ Sum.inr)
  -- Sentence 2: `∀ x, W(x) → ∃! y, G(x, y)`
  let rel2 : ℝ ⊕ Fin (n + m) → (ℝ ⊕ Fin n) ⊕ Fin m :=
    Sum.elim (fun r => Sum.inl (Sum.inl r))
      (fun i => (splitIdx i).elim (fun j => Sum.inl (Sum.inr j)) Sum.inr)
  let φG2 : Language.ring.Formula ((ℝ ⊕ Fin n) ⊕ Fin m) := φG.relabel rel2
  let sent2 : Language.ring.Formula ℝ := (φW.imp (φG2.iExsUnique (Fin m))).iAlls (Fin n)
  have hsent2_iff : ∀ (K : Type) [Field K] (ρ : ℝ →+* K),
      sent2.Realize ρ ↔
        ∀ x : Fin n → K, φW.Realize (Sum.elim ρ x) →
          ∃! y : Fin m → K, φG.Realize (Sum.elim ρ (Fin.append x y)) := fun K _ ρ => by
    dsimp only [sent2]
    rw [Formula.realize_iAlls]
    refine forall_congr' fun x => ?_
    rw [Formula.realize_imp, Formula.realize_iExsUnique]
    refine imp_congr_right fun _ => existsUnique_congr fun y => ?_
    dsimp only [φG2]
    rw [Formula.realize_relabel]
    have hc : Sum.elim (Sum.elim ρ x) y ∘ rel2 = Sum.elim ρ (Fin.append x y) := by
      funext a; cases a with
      | inl r => rfl
      | inr i =>
        refine Fin.addCases (fun j => ?_) (fun k => ?_) i
        · simp [rel2, splitIdx, Fin.append_left]
        · simp [rel2, splitIdx, Fin.append_right]
    rw [hc]
  -- Sentence 3: `∀ y, W'(y) → ∃! x, G(x, y)`
  let rel3 : ℝ ⊕ Fin (n + m) → (ℝ ⊕ Fin m) ⊕ Fin n :=
    Sum.elim (fun r => Sum.inl (Sum.inl r))
      (fun i => (splitIdx i).elim Sum.inr (fun k => Sum.inl (Sum.inr k)))
  let φG3 : Language.ring.Formula ((ℝ ⊕ Fin m) ⊕ Fin n) := φG.relabel rel3
  let sent3 : Language.ring.Formula ℝ := (φW'.imp (φG3.iExsUnique (Fin n))).iAlls (Fin m)
  have hsent3_iff : ∀ (K : Type) [Field K] (ρ : ℝ →+* K),
      sent3.Realize ρ ↔
        ∀ y : Fin m → K, φW'.Realize (Sum.elim ρ y) →
          ∃! x : Fin n → K, φG.Realize (Sum.elim ρ (Fin.append x y)) := fun K _ ρ => by
    dsimp only [sent3]
    rw [Formula.realize_iAlls]
    refine forall_congr' fun y => ?_
    rw [Formula.realize_imp, Formula.realize_iExsUnique]
    refine imp_congr_right fun _ => existsUnique_congr fun x => ?_
    dsimp only [φG3]
    rw [Formula.realize_relabel]
    have hc : Sum.elim (Sum.elim ρ y) x ∘ rel3 = Sum.elim ρ (Fin.append x y) := by
      funext a; cases a with
      | inl r => rfl
      | inr i =>
        refine Fin.addCases (fun j => ?_) (fun k => ?_) i
        · simp [rel3, splitIdx, Fin.append_left]
        · simp [rel3, splitIdx, Fin.append_right]
    rw [hc]
  have htrans : ∀ s : Language.ring.Formula ℝ,
      s.Realize Complex.ofRealHom →
        s.Realize (ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient) := fun s hs => by
    have hcomp : ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient =
        closedComplexResidueElemEmb ∘ Complex.ofRealHom := rfl
    rw [hcomp]
    exact (closedComplexResidueElemEmb.map_formula s Complex.ofRealHom).mpr hs
  refine ⟨?_, ?_, ?_⟩
  · exact (hsent1_iff _ _).mp (htrans sent1 ((hsent1_iff ℂ Complex.ofRealHom).mpr hdom))
  · exact (hsent2_iff _ _).mp (htrans sent2 ((hsent2_iff ℂ Complex.ofRealHom).mpr hfun))
  · exact (hsent3_iff _ _).mp (htrans sent3 ((hsent3_iff ℂ Complex.ofRealHom).mpr hinv))

/-! #### Kummer descent in `closedRealLaurentKummerGround` from `ℝ`-definable `μ_N`-invariant `D ⊆ K^n` -/

/-- The descended carrier `{u ∈ RV^n | ∃ r ∈ T_N, ∃ x ∈ D, ∀ j, u_j = r^{a_j} * residueRV (x_j)}`
in `closedRealLaurentKummerGround`. -/
def realDescendCarrier {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N)) :
    Set (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) :=
  {u | ∃ r : KummerRootTorsor closedRealLaurentKummerGround N,
    ∃ x ∈ D, ∀ j, u j = r.val ^ (a j) * residueRV (x j)}

theorem realDescendCarrier_subset_valueLineProduct {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N)) :
    realDescendCarrier N a D ⊆ valueLineProductSet closedRealLaurentKummerGround N a := by
  rintro u ⟨r, x, _, hu⟩ j
  rw [hu j]
  by_cases hx : x j = 0
  · left; simp [hx]
  · right
    rw [RVOperations.vrv_mul, kummerRootTorsor_zpow_vrv closedRealLaurentKummerGround N r (a j),
      Kummer.vrv_residueRV_of_ne_zero hx, mul_one]

theorem kummerCoordImage_realDescendCarrier {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N))
    (hD_inv : ∀ (ξ : rootsOfUnity (N : ℕ) (ModelResidue DiamondIntegral.Section8.Closed.ambient.N))
      (x : Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N),
      (fun j => ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j)) * x j) ∈ D ↔
        x ∈ D)
    (r₀ : KummerRootTorsor closedRealLaurentKummerGround N) :
    kummerCoordImage closedRealLaurentKummerGround N a r₀ (realDescendCarrier N a D) = D := by
  ext x
  constructor
  · rintro ⟨r, y, hyD, hxy⟩
    obtain ⟨ξ, hξ, _⟩ := (kummerRootTorsor_simply_transitive closedRealLaurentKummerGround N).2 r₀ r
    have hxeq : x = fun j =>
        ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j)) * y j := by
      funext j
      apply residueRV_injective
      have hj : r₀.val ^ (a j) * residueRV (x j) = r.val ^ (a j) * residueRV (y j) := hxy j
      rw [← hξ, kummerRootTorsor_smul_val, mul_zpow, ← Kummer.residueRV_zpow] at hj
      have hj' : r₀.val ^ (a j) * residueRV (x j) =
          r₀.val ^ (a j) * residueRV
            (((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j)) * y j) := by
        rw [residueRV_mul]
        calc
          r₀.val ^ (a j) * residueRV (x j) =
              residueRV ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j)) *
                r₀.val ^ (a j) * residueRV (y j) := hj
          _ = r₀.val ^ (a j) *
                (residueRV ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j)) *
                  residueRV (y j)) := by ac_rfl
      exact mul_left_cancel₀ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N r₀ (a j)) hj'
    rw [hxeq]
    exact (hD_inv ξ y).mpr hyD
  · intro hx
    exact ⟨r₀, x, hx, fun _ => rfl⟩

/-- The Kummer root torsor `T_N = {r ∈ RV | r^N = rv(t)}` is `ℝ((t))`-definable in `rawRVSpace 1`. -/
def realKummerRootsDefSet (N : ℕ+) :
    DefSet (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) 1)
      (closedRealLaurentKummerGround.S : Set DiamondIntegral.Section8.Closed.ambient.N) where
  carrier := {u | u 0 ^ (N : ℕ) = closedRealLaurentKummerGround.rvUniformizer}
  definable := by
    let S_set : Set DiamondIntegral.Section8.Closed.ambient.N := closedRealLaurentKummerGround.S
    let term := rvIntegerMonomialTerm (fun _ : Fin 1 => (N : ℤ))
    have ht : ∀ u : Fin 1 → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N,
        term.realize (rvValues u) = (u 0 ^ (N : ℕ)).val := fun u => by
      simpa only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, zpow_natCast] using
        rvIntegerMonomialTerm_realize (M := DiamondIntegral.Section8.Closed.ambient.N)
          (fun _ : Fin 1 => (N : ℤ)) u
    have hfun : S_set.DefinableFun LRV
        (fun z : Fin 1 → DiamondIntegral.Section8.Closed.ambient.N => term.realize z) :=
      Set.DefinableFun.of_empty term.definableFun_realize
    have hp := hfun.ofPred_eq_const closedRealLaurentKummerGround.rvUniformizer_mem_S
    have hd := ((rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) 1).definable_domain
      S_set).inter hp
    change S_set.Definable LRV _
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

/-- Exponent vector for the monomial map `(r, y_1, ..., y_n) ↦ (r^{a_1} y_1, ..., r^{a_n} y_n)`. -/
def realDescentExponents {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : Fin (n + 1) → ℤ :=
  Fin.cons (a i) (fun j => if j = i then 1 else 0)

theorem realDescentMonomial_value {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}
    (a : Fin n → ℤ) (u : Fin (n + 1) → CanonicalRV.RVSort M) (i : Fin n) :
    (∏ j, u j ^ realDescentExponents a i j) = u 0 ^ (a i) * u i.succ := by
  simp only [Fin.prod_univ_succ, realDescentExponents, Fin.cons_zero, Fin.cons_succ]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `ℝ((t))`-definability of `realDescendCarrier N a D` whenever `D ⊆ K^n` is `ℝ`-definable. -/
theorem realDescendCarrier_definable {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (D : Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N))
    (hD : Relative.Def closedRealResidueSubfield D) :
    GammaGroundDefinable closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n) (realDescendCarrier N a D) := by
  rw [Kummer.gammaGroundDefinable_B_Γ_iff_real closedRealLaurentKummerGround.toPaperGround]
  let S_set : Set DiamondIntegral.Section8.Closed.ambient.N := closedRealLaurentKummerGround.S
  have hparam : ∀ c : closedRealResidueSubfield,
      residueRaw c.val ∈ S_set := fun c => by
    have hmem : c.val ∈ residueParameterField
        (realLaurentKummerGround DiamondIntegral.Section8.Closed.ambient).S := by
      rw [residueParameterField_realLaurent_eq DiamondIntegral.Section8.Closed.ambient]
      exact c.property
    exact hmem
  have hres_def : S_set.Definable LRV (residueFieldImage D) :=
    residueFieldImage_raw_definable closedRealResidueSubfield S_set hparam D hD
  let src : DefSet (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + 1)) S_set :=
    { carrier := {u | u 0 ^ (N : ℕ) = closedRealLaurentKummerGround.rvUniformizer ∧
        rvValues (u ∘ Fin.succ) ∈ residueFieldImage D}
      definable := by
        have hr := (realKummerRootsDefSet N).definable.preimage_comp
          (fun _ : Fin 1 => (0 : Fin (n + 1)))
        have hx := hres_def.preimage_comp (Fin.succ : Fin n → Fin (n + 1))
        have hd := ((rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N)
          (n + 1)).definable_domain S_set).inter (hr.inter hx)
        change S_set.Definable LRV _
        convert hd using 1
        ext (z : Fin (n + 1) → DiamondIntegral.Section8.Closed.ambient.N)
        constructor
        · rintro ⟨hz, hu0, hux⟩
          have he := rvValues_decode (⟨z, hz⟩ :
            (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + 1)).domain)
          refine ⟨hz, ⟨?_, ?_⟩⟩
          · refine ⟨⟨fun _ => (rawRVSpace (n + 1)).decode ⟨z, hz⟩ 0, ?_⟩, ?_⟩
            · funext (i : Fin 1); fin_cases i
              exact congrFun he 0
            · have hdec : ∀ hz0, (rawRVSpace 1).decode ⟨fun _ : Fin 1 => z 0, hz0⟩ 0 =
                  (rawRVSpace (n + 1)).decode ⟨z, hz⟩ 0 := fun hz0 => by
                apply Subtype.ext
                exact (congrFun (rvValues_decode ⟨fun _ : Fin 1 => z 0, hz0⟩) 0).trans
                  (congrFun he 0).symm
              exact (congrArg (· ^ (N : ℕ)) (hdec _)).trans hu0
          · change z ∘ Fin.succ ∈ residueFieldImage D
            have hcomp : z ∘ Fin.succ = rvValues ((rawRVSpace (n + 1)).decode ⟨z, hz⟩ ∘ Fin.succ) := by
              funext i; exact (congrFun he i.succ).symm
            rw [hcomp]
            exact hux
        · rintro ⟨hz, ⟨hrz, hxz⟩⟩
          have he := rvValues_decode (⟨z, hz⟩ :
            (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + 1)).domain)
          refine ⟨hz, ?_, ?_⟩
          · obtain ⟨hz0, hpow⟩ := hrz
            have hdec : (rawRVSpace 1).decode ⟨fun _ : Fin 1 => z 0, hz0⟩ 0 =
                (rawRVSpace (n + 1)).decode ⟨z, hz⟩ 0 := by
              apply Subtype.ext
              have h1 := congrFun (rvValues_decode ⟨fun _ : Fin 1 => z 0, hz0⟩) 0
              have h2 := congrFun he 0
              exact h1.trans h2.symm
            rw [← hdec]
            exact hpow
          · have hcomp : rvValues ((rawRVSpace (n + 1)).decode ⟨z, hz⟩ ∘ Fin.succ) = z ∘ Fin.succ := by
              funext i; exact congrFun he i.succ
            rw [hcomp]
            exact hxz }
  let f (u : Fin (n + 1) → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) :
      Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N :=
    fun i => ∏ j, u j ^ realDescentExponents a i j
  let F (z : Fin (n + 1) → DiamondIntegral.Section8.Closed.ambient.N) :
      Fin n → DiamondIntegral.Section8.Closed.ambient.N :=
    fun i => (rvIntegerMonomialTerm (realDescentExponents a i)).realize z
  have hF : S_set.DefinableMap LRV F :=
    fun i => Set.DefinableFun.of_empty
      (rvIntegerMonomialTerm (realDescentExponents a i)).definableFun_realize
  have he (c : (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + 1)).domain) :
      F c.val = rvValues (f ((rawRVSpace (n + 1)).decode c)) := by
    funext i
    have h := rvIntegerMonomialTerm_realize (realDescentExponents a i)
      ((rawRVSpace (n + 1)).decode c)
    rw [rvValues_decode] at h
    exact h
  have hdom (c : (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + 1)).domain) :
      F c.val ∈ (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n).domain :=
    ⟨_, (he c).symm⟩
  let mMap : Map src (DefSet.univ (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n) S_set) := by
    refine Map.ofCodes src f F hF hdom ?_
    intro c
    apply rvValues_injective
    exact (rvValues_decode _).trans (he c)
  have hrange : Set.range (fun u : src => (mMap u).val) = realDescendCarrier N a D := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      let r : KummerRootTorsor closedRealLaurentKummerGround N := ⟨u.val 0, u.property.1⟩
      obtain ⟨x, hxD, hxval⟩ := u.property.2
      refine ⟨r, x, hxD, fun j => ?_⟩
      change (∏ k, u.val k ^ realDescentExponents a j k) = r.val ^ (a j) * residueRV (x j)
      rw [realDescentMonomial_value]
      congr 1
      apply Subtype.ext
      exact (congrFun hxval j).symm
    · rintro ⟨r, x, hxD, hv⟩
      let u : Fin (n + 1) → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N :=
        Fin.cons r.val (fun j => residueRV (x j))
      have hu : u ∈ src.carrier := ⟨r.property, ⟨x, hxD, rfl⟩⟩
      refine ⟨⟨u, hu⟩, ?_⟩
      funext j
      change (∏ k, u k ^ realDescentExponents a j k) = v j
      rw [realDescentMonomial_value, hv j]
      rfl
  rw [← hrange]
  exact mMap.definable_image

/-- Pulling back a `closedRealResidueSubfield`-definable subset of `K^n` along
`ambientComplexResidueHom : ℂ →+* K` yields an `ℝ`-definable subset of `ℂ^n`. -/
theorem pullbackRealDefinable {n : ℕ}
    (D : Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N))
    (hD : Relative.Def closedRealResidueSubfield D) :
    (Complex.ofRealHom.fieldRange : Set ℂ).Definable Language.ring
      {x : Fin n → ℂ | ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x ∈ D} := by
  let eRK : ℝ ≃+* closedRealResidueSubfield :=
    ambientRealResidueEquiv DiamondIntegral.Section8.Closed.ambient
  let eRC : ℝ ≃+* Complex.ofRealHom.fieldRange :=
    RealGround.ringEquivFieldRange Complex.ofRealHom
  obtain ⟨φ₀, hφ₀⟩ := Set.definable_iff_exists_formula_sum.mp hD
  let φ : Language.ring.Formula (↥Complex.ofRealHom.fieldRange ⊕ Fin n) :=
    φ₀.relabel (Sum.map (fun r => eRC (eRK.symm r)) id)
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨φ, ?_⟩
  ext x
  have h1 := Iff.of_eq (congrArg (fun T =>
    (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈ T) hφ₀)
  change (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈ D ↔
    φ₀.Realize (Sum.elim Subtype.val
      (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x)) at h1
  change (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈ D ↔
    φ.Realize (Sum.elim Subtype.val x)
  rw [h1]
  dsimp only [φ]
  rw [Formula.realize_relabel, ← closedComplexResidueElemEmb.map_formula]
  have hcomp : closedComplexResidueElemEmb ∘ (Sum.elim Subtype.val x ∘
        Sum.map (fun r => eRC (eRK.symm r)) id) =
      Sum.elim Subtype.val
        (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) := by
    funext a
    cases a with
    | inl r =>
      rcases r with ⟨_, s, rfl⟩
      change ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient (eRK.symm (eRK s)) =
        ambientRealResidueHom DiamondIntegral.Section8.Closed.ambient s
      rw [RingEquiv.symm_apply_apply]
    | inr i => rfl
  rw [hcomp]
  rfl

/-- The definable split map `rawRVSpace (n + m) → (rawRVSpace n).prod (rawRVSpace m)` inverse to
`rvAppendMap`. -/
def rvSplitMap (S : Set DiamondIntegral.Section8.Closed.ambient.N) (n m : ℕ) :
    Map (DefSet.univ (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + m)) S)
      (DefSet.univ ((rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n).prod
        (rawRVSpace m)) S) := by
  let P := (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n).prod (rawRVSpace m)
  let f (w : Fin (n + m) → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) :
      P.Carrier :=
    (w ∘ Fin.castAdd m, w ∘ Fin.natAdd n)
  let F (z : Fin (n + m) → DiamondIntegral.Section8.Closed.ambient.N) :
      P.Index → DiamondIntegral.Section8.Closed.ambient.N :=
    Sum.elim (z ∘ Fin.castAdd m) (z ∘ Fin.natAdd n)
  have hF : S.DefinableMap LRV F := fun i => by
    cases i with
    | inl j => exact Set.DefinableFun.proj LRV
    | inr k => exact Set.DefinableFun.proj LRV
  have hdom (c : (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + m)).domain) :
      F c.val ∈ P.domain := by
    have hc := rvValues_decode c
    refine ⟨⟨(rawRVSpace (n + m)).decode c ∘ Fin.castAdd m, ?_⟩,
            ⟨(rawRVSpace (n + m)).decode c ∘ Fin.natAdd n, ?_⟩⟩
    · funext j; exact congrFun hc (Fin.castAdd m j)
    · funext k; exact congrFun hc (Fin.natAdd n k)
  refine Map.ofCodes _ f F hF hdom ?_
  intro c
  have hc := rvValues_decode c
  apply Prod.ext
  · apply rvValues_injective
    have hl := rvValues_decode (M := DiamondIntegral.Section8.Closed.ambient.N) (n := n)
      ⟨F c.val ∘ Sum.inl, (hdom c).1⟩
    funext j
    exact (congrFun hl j).trans (congrFun hc (Fin.castAdd m j)).symm
  · apply rvValues_injective
    have hr := rvValues_decode (M := DiamondIntegral.Section8.Closed.ambient.N) (n := m)
      ⟨F c.val ∘ Sum.inr, (hdom c).2⟩
    funext k
    exact (congrFun hr k).trans (congrFun hc (Fin.natAdd n k)).symm

end KummerReal

section KummerDescentReal

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Part 6 (Kummer descent over `ℝ((t))` for sets, converse of Parts 3–4)**.

In Lean, stated concretely in affine coordinates: if `W ⊆ ℂ^n` is constructible
(`IsComplexConstructible`, a finite boolean combination of zero sets of complex polynomials),
invariant under coordinatewise complex conjugation, and invariant under
`(x_j)_j ↦ (ζ^{a_j} x_j)_j` for every `ζ ∈ μ_N(ℂ)`, then `W = g_{r_N}(U(puC))` for some
`U ⊆ ∏_j L_{a_j/N}` definable over `ℝ((t))` (a `GammaGroundDefSet` of
`closedRealLaurentKummerGround`). Both the `ℂ^n` equality (`kummerCoordComplexImage`) and the
`K^n` equality (`kummerCoordImage` on `puCPoints`) are provided. -/
theorem kummer_descent_real_set {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (W : Set (Fin n → ℂ))
    (hW : IsComplexConstructible W)
    (hconj : ∀ x : Fin n → ℂ, complexTupleConj x ∈ W ↔ x ∈ W)
    (hmu : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (x : Fin n → ℂ),
      (fun j => ((ζ.val : ℂ) ^ (a j)) * x j) ∈ W ↔ x ∈ W) :
    ∃ U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n),
      U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a ∧
      kummerCoordComplexImage N a U.carrier = W ∧
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U.carrier) =
        (fun x : Fin n → ℂ =>
          ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) '' W := by
  have hW_real_def := galois_descent_complex_to_real_definable W hW hconj
  obtain ⟨φ, hφ⟩ := KummerReal.exists_realFormula_of_definable hW_real_def
  let D : Set (Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N) :=
    KummerReal.liftRealFormulaSet φ
  have hD_def : Relative.Def closedRealResidueSubfield D := KummerReal.liftRealFormulaSet_definable φ
  have hD_inv : ∀ (ξ : rootsOfUnity (N : ℕ) (ModelResidue DiamondIntegral.Section8.Closed.ambient.N))
      (x : Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N),
      (fun j => ((ξ.val : ModelResidue DiamondIntegral.Section8.Closed.ambient.N) ^ (a j)) * x j) ∈ D ↔
        x ∈ D :=
    KummerReal.liftRealFormulaSet_muN_invariant N a φ (fun ζ x => by
      rw [← hφ, ← hφ]; exact hmu ζ x)
  let U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n) :=
    ⟨KummerReal.realDescendCarrier N a D, KummerReal.realDescendCarrier_definable N a D hD_def⟩
  have hU_sub : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a :=
    KummerReal.realDescendCarrier_subset_valueLineProduct N a D
  have hU_img : kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U.carrier = D :=
    KummerReal.kummerCoordImage_realDescendCarrier N a D hD_inv (realPosKummerRoot N)
  have hU_complex : kummerCoordComplexImage N a U.carrier = W := by
    ext x
    change (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U.carrier ↔ x ∈ W
    rw [hU_img, KummerReal.liftRealFormulaSet_complex_iff, ← hφ x]
  refine ⟨U, hU_sub, hU_complex, ?_⟩
  rw [← image_kummerCoordComplexImage_eq, hU_complex]

/-- `δ_N`-invariant form of `kummer_descent_real_set`: any constructible `δ_N`-invariant subset
`W ⊆ ℂ^n` descends to an `ℝ((t))`-definable `U ⊆ ∏_j L_{a_j/N}` with `g_{r_N}(U(puC)) = W`. -/
theorem kummer_descent_real_set_of_deltaN {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (W : Set (Fin n → ℂ))
    (hW : IsComplexConstructible W)
    (hdelta : ∀ (g : deltaN N) (x : Fin n → ℂ), deltaNWeightedAction N a g x ∈ W ↔ x ∈ W) :
    ∃ U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n),
      U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a ∧
      kummerCoordComplexImage N a U.carrier = W ∧
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) (puCPoints U.carrier) =
        (fun x : Fin n → ℂ =>
          ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) '' W :=
  kummer_descent_real_set N a W hW
    (fun x => by simpa only [deltaNWeightedAction_conj] using hdelta (deltaNConj N) x)
    (fun ζ x => by
      have h : deltaNWeightedAction N a (deltaNInl N ζ) x =
          fun j => ((ζ.val : ℂ) ^ (a j)) * x j :=
        funext (deltaNWeightedAction_inl N a ζ x)
      simpa only [h] using hdelta (deltaNInl N ζ) x)

/-- **Uniqueness of real Kummer descent**: two `ℝ((t))`-definable subsets `U₁, U₂ ⊆ ∏_j L_{a_j/N}`
with the same Kummer coordinates on `puC`-points (`g_{r_N}(U₁(puC)) = g_{r_N}(U₂(puC))`) have the
exact same ambient carrier (`U₁.carrier = U₂.carrier`). -/
theorem kummer_descent_real_set_unique {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U₁ U₂ : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (hU₁ : U₁.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (hU₂ : U₂.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (heq : kummerCoordComplexImage N a U₁.carrier = kummerCoordComplexImage N a U₂.carrier) :
    U₁.carrier = U₂.carrier := by
  have hD₁_real : Relative.Def closedRealResidueSubfield
      (kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U₁.carrier) := by
    have h1 := Kummer.kummerCoordImage_pure_definable_base closedRealLaurentKummerGround N a
      (realPosKummerRoot N) (Kummer.toRealDefSet closedRealLaurentKummerGround.toPaperGround U₁)
    change Relative.Def (residueParameterField
        (realLaurentKummerGround DiamondIntegral.Section8.Closed.ambient).S)
      (kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U₁.carrier) at h1
    rw [residueParameterField_realLaurent_eq DiamondIntegral.Section8.Closed.ambient] at h1
    exact h1
  have hD₂_real : Relative.Def closedRealResidueSubfield
      (kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U₂.carrier) := by
    have h2 := Kummer.kummerCoordImage_pure_definable_base closedRealLaurentKummerGround N a
      (realPosKummerRoot N) (Kummer.toRealDefSet closedRealLaurentKummerGround.toPaperGround U₂)
    change Relative.Def (residueParameterField
        (realLaurentKummerGround DiamondIntegral.Section8.Closed.ambient).S)
      (kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U₂.carrier) at h2
    rw [residueParameterField_realLaurent_eq DiamondIntegral.Section8.Closed.ambient] at h2
    exact h2
  have hD_eq :
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U₁.carrier =
        kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U₂.carrier :=
    KummerReal.definable_residueSet_eq_of_complex_points
      (hD₁_real.mono (ambientRealResidueSubfield_le_complex DiamondIntegral.Section8.Closed.ambient))
      (hD₂_real.mono (ambientRealResidueSubfield_le_complex DiamondIntegral.Section8.Closed.ambient))
      (fun x => by
        change x ∈ kummerCoordComplexImage N a U₁.carrier ↔ x ∈ kummerCoordComplexImage N a U₂.carrier
        rw [heq])
  ext u
  constructor
  · intro hu
    let v : ValueLineProduct closedRealLaurentKummerGround N a :=
      (valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u, hU₁ hu⟩
    have hx : kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v ∈
        kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U₁.carrier := by
      rw [kummerCoordImage_eq_image]
      exact ⟨v, hu, rfl⟩
    rw [hD_eq] at hx
    have hrec : (fun j => (realPosKummerRoot N).val ^ (a j) *
        residueRV (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v j)) = u := by
      funext j
      rw [residueRV_kummerCoord_apply, mul_comm,
        div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
          (realPosKummerRoot N) (a j))]
      rfl
    rwa [← hrec]
  · intro hu
    let v : ValueLineProduct closedRealLaurentKummerGround N a :=
      (valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u, hU₂ hu⟩
    have hx : kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v ∈
        kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U₂.carrier := by
      rw [kummerCoordImage_eq_image]
      exact ⟨v, hu, rfl⟩
    rw [← hD_eq] at hx
    have hrec : (fun j => (realPosKummerRoot N).val ^ (a j) *
        residueRV (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v j)) = u := by
      funext j
      rw [residueRV_kummerCoord_apply, mul_comm,
        div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
          (realPosKummerRoot N) (a j))]
      rfl
    rwa [← hrec]

/-- **Part 6 (Kummer descent over `ℝ((t))` for bijections, converse of Parts 3–4)**.

In Lean: if `W ⊆ ℂ^n` and `W' ⊆ ℂ^m` are constructible, conjugation-invariant, and `μ_N`-invariant
(with weights `a`, `b` at level `N`), and `φ : W ≃ W'` is a bijection with constructible graph
that commutes with coordinatewise conjugation and with the `μ_N`-actions, then there exist
`ℝ((t))`-definable descended sets `U ⊆ ∏_j L_{a_j/N}`, `V ⊆ ∏_k L_{b_k/N}` and an
`ℝ((t))`-definable bijection `F : U → V` (`GammaGroundBijection U V`) such that
`g_{r_N}(U(puC)) = W`, `g_{r_N}(V(puC)) = W'`, and in Kummer coordinates `F` restricted to
`puC`-points coincides with `φ`. (See `kummer_descent_real_bijection_between` for any pre-chosen
descended `U`, `V`.) -/
theorem kummer_descent_real_bijection {n m : ℕ} (N : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    (W : Set (Fin n → ℂ)) (W' : Set (Fin m → ℂ))
    (hW : IsComplexConstructible W) (hW' : IsComplexConstructible W')
    (hconjW : ∀ x : Fin n → ℂ, complexTupleConj x ∈ W ↔ x ∈ W)
    (hconjW' : ∀ y : Fin m → ℂ, complexTupleConj y ∈ W' ↔ y ∈ W')
    (hmuW : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (x : Fin n → ℂ),
      (fun j => ((ζ.val : ℂ) ^ (a j)) * x j) ∈ W ↔ x ∈ W)
    (hmuW' : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (y : Fin m → ℂ),
      (fun k => ((ζ.val : ℂ) ^ (b k)) * y k) ∈ W' ↔ y ∈ W')
    (φ : W ≃ W')
    (hG : IsComplexConstructible {z : Fin (n + m) → ℂ | ∃ x : W, Fin.append x.val (φ x).val = z})
    (hφ_conj : ∀ x : W,
      (φ ⟨complexTupleConj x.val, (hconjW x.val).mpr x.property⟩).val = complexTupleConj (φ x).val)
    (hφ_mu : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (x : W),
      (φ ⟨fun j => ((ζ.val : ℂ) ^ (a j)) * x.val j, (hmuW ζ x.val).mpr x.property⟩).val =
        fun k => ((ζ.val : ℂ) ^ (b k)) * (φ x).val k) :
    ∃ (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
      (V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m))
      (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
      (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N b)
      (F : GammaGroundBijection U V)
      (hU_eq : kummerCoordComplexImage N a U.carrier = W),
      kummerCoordComplexImage N b V.carrier = W' ∧
      ∀ x : W,
        (kummerCoordComplexBijection N N a b hU hV F
          ⟨x.val, hU_eq.symm ▸ x.property⟩).val = (φ x).val := by
  let G : Set (Fin (n + m) → ℂ) := {z | ∃ x : W, Fin.append x.val (φ x).val = z}
  have hconjG : ∀ z : Fin (n + m) → ℂ, complexTupleConj z ∈ G ↔ z ∈ G := by
    have hfwd : ∀ z : Fin (n + m) → ℂ, z ∈ G → complexTupleConj z ∈ G := by
      rintro _ ⟨x, rfl⟩
      refine ⟨⟨complexTupleConj x.val, (hconjW x.val).mpr x.property⟩, ?_⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp [Fin.append_left, complexTupleConj]
      · simp [Fin.append_right, hφ_conj x, complexTupleConj]
    intro z
    exact ⟨fun hz => by simpa only [complexTupleConj_conj] using hfwd _ hz, hfwd z⟩
  have hmuG : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (z : Fin (n + m) → ℂ),
      (fun i => ((ζ.val : ℂ) ^ (Fin.append a b i)) * z i) ∈ G ↔ z ∈ G := by
    have hfwd : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (z : Fin (n + m) → ℂ),
        z ∈ G → (fun i => ((ζ.val : ℂ) ^ (Fin.append a b i)) * z i) ∈ G := by
      rintro ζ _ ⟨x, rfl⟩
      refine ⟨⟨fun j => ((ζ.val : ℂ) ^ (a j)) * x.val j, (hmuW ζ x.val).mpr x.property⟩, ?_⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right, hφ_mu ζ x]
    intro ζ z
    refine ⟨fun hz => ?_, hfwd ζ z⟩
    have hback := hfwd ζ⁻¹ _ hz
    convert hback using 1
    funext i
    rw [← mul_assoc, ← mul_zpow]
    have h1 : ((ζ⁻¹).val : ℂ) * (ζ.val : ℂ) = 1 := by
      simp only [InvMemClass.coe_inv, Units.val_inv_eq_inv_val]
      exact inv_mul_cancel₀ ζ.val.ne_zero
    rw [h1, one_zpow, one_mul]
  -- Galois descent `ℂ → ℝ` for `W`, `W'`, and `G`.
  obtain ⟨φW, hφW⟩ := KummerReal.exists_realFormula_of_definable
    (galois_descent_complex_to_real_definable W hW hconjW)
  obtain ⟨φW', hφW'⟩ := KummerReal.exists_realFormula_of_definable
    (galois_descent_complex_to_real_definable W' hW' hconjW')
  obtain ⟨φG, hφG⟩ := KummerReal.exists_realFormula_of_definable
    (galois_descent_complex_to_real_definable G hG hconjG)
  -- Lift to `K = ModelResidue U`.
  let D := KummerReal.liftRealFormulaSet φW
  let D' := KummerReal.liftRealFormulaSet φW'
  let DG := KummerReal.liftRealFormulaSet φG
  have hD_def : Relative.Def closedRealResidueSubfield D := KummerReal.liftRealFormulaSet_definable φW
  have hD'_def : Relative.Def closedRealResidueSubfield D' := KummerReal.liftRealFormulaSet_definable φW'
  have hDG_def : Relative.Def closedRealResidueSubfield DG := KummerReal.liftRealFormulaSet_definable φG
  have hD_inv := KummerReal.liftRealFormulaSet_muN_invariant N a φW
    (fun ζ x => by rw [← hφW, ← hφW]; exact hmuW ζ x)
  have hD'_inv := KummerReal.liftRealFormulaSet_muN_invariant N b φW'
    (fun ζ y => by rw [← hφW', ← hφW']; exact hmuW' ζ y)
  have hDG_inv := KummerReal.liftRealFormulaSet_muN_invariant N (Fin.append a b) φG
    (fun ζ z => by rw [← hφG, ← hφG]; exact hmuG ζ z)
  -- Transfer bijection-graph properties from `ℂ` to `K`.
  have hG_append : ∀ (x : Fin n → ℂ) (y : Fin m → ℂ),
      Fin.append x y ∈ G ↔ ∃ hx : x ∈ W, (φ ⟨x, hx⟩).val = y := fun x y => by
    constructor
    · rintro ⟨x0, hx0⟩
      have hx_eq : x0.val = x := by
        funext j; simpa only [Fin.append_left] using congrFun hx0 (Fin.castAdd m j)
      have hy_eq : (φ x0).val = y := by
        funext k; simpa only [Fin.append_right] using congrFun hx0 (Fin.natAdd n k)
      refine ⟨hx_eq ▸ x0.property, ?_⟩
      have hxsub : (⟨x, hx_eq ▸ x0.property⟩ : W) = x0 := Subtype.ext hx_eq.symm
      rw [hxsub, hy_eq]
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, by rw [hy]⟩
  obtain ⟨hDG_dom, hDG_fun, hDG_inv_uniq⟩ :=
    KummerReal.liftRealFormulaSet_bijection_graph φW φW' φG
      (fun x y hxy => by
        rw [← hφW, ← hφW']
        rw [← hφG, hG_append] at hxy
        obtain ⟨hx, rfl⟩ := hxy
        exact ⟨hx, (φ ⟨x, hx⟩).property⟩)
      (fun x hx => by
        rw [← hφW] at hx
        refine ⟨(φ ⟨x, hx⟩).val, (hφG _).mp ((hG_append x _).mpr ⟨hx, rfl⟩), ?_⟩
        intro y hy
        rw [← hφG, hG_append] at hy
        obtain ⟨_, rfl⟩ := hy
        rfl)
      (fun y hy => by
        rw [← hφW'] at hy
        refine ⟨(φ.symm ⟨y, hy⟩).val, ?_, ?_⟩
        · dsimp only
          rw [← hφG, hG_append]
          refine ⟨(φ.symm ⟨y, hy⟩).property, ?_⟩
          exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
        · intro x hx
          rw [← hφG, hG_append] at hx
          obtain ⟨hxW, hφx⟩ := hx
          have hsub : φ ⟨x, hxW⟩ = ⟨y, hy⟩ := Subtype.ext hφx
          have hinv := congrArg (fun z : W => z.val) (φ.symm_apply_apply ⟨x, hxW⟩)
          rw [hsub] at hinv
          exact hinv.symm)
  -- Descend `D`, `D'`, and `DG` to `U`, `V`, and `UG` over `ℝ((t))`.
  let U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n) :=
    ⟨KummerReal.realDescendCarrier N a D, KummerReal.realDescendCarrier_definable N a D hD_def⟩
  let V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m) :=
    ⟨KummerReal.realDescendCarrier N b D', KummerReal.realDescendCarrier_definable N b D' hD'_def⟩
  let UG : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + m)) :=
    ⟨KummerReal.realDescendCarrier N (Fin.append a b) DG,
      KummerReal.realDescendCarrier_definable N (Fin.append a b) DG hDG_def⟩
  have hU_sub : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a :=
    KummerReal.realDescendCarrier_subset_valueLineProduct N a D
  have hV_sub : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N b :=
    KummerReal.realDescendCarrier_subset_valueLineProduct N b D'
  have hU_img : kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U.carrier = D :=
    KummerReal.kummerCoordImage_realDescendCarrier N a D hD_inv (realPosKummerRoot N)
  have hV_img : kummerCoordImage closedRealLaurentKummerGround N b (realPosKummerRoot N) V.carrier = D' :=
    KummerReal.kummerCoordImage_realDescendCarrier N b D' hD'_inv (realPosKummerRoot N)
  have hUG_img :
      kummerCoordImage closedRealLaurentKummerGround N (Fin.append a b) (realPosKummerRoot N)
        UG.carrier = DG :=
    KummerReal.kummerCoordImage_realDescendCarrier N (Fin.append a b) DG hDG_inv (realPosKummerRoot N)
  -- Construct the bijection `eD : D ≃ D'` from `DG`, then transport to `F_fun : U ≃ V`.
  let toD' : D → D' := fun x =>
    let y := Classical.choose (hDG_fun x.val x.property)
    ⟨y, (hDG_dom x.val y (Classical.choose_spec (hDG_fun x.val x.property)).1).2⟩
  have htoD'_mem : ∀ x : D, Fin.append x.val (toD' x).val ∈ DG := fun x =>
    (Classical.choose_spec (hDG_fun x.val x.property)).1
  have htoD'_iff : ∀ (x : D) (y : D'), Fin.append x.val y.val ∈ DG ↔ toD' x = y := fun x y => by
    constructor
    · intro hxy
      apply Subtype.ext
      exact ((Classical.choose_spec (hDG_fun x.val x.property)).2 y.val hxy).symm
    · rintro rfl
      exact htoD'_mem x
  have htoD'_bij : Function.Bijective toD' := by
    constructor
    · intro x₁ x₂ h
      have h1 : Fin.append x₁.val (toD' x₂).val ∈ DG := by
        rw [← h]; exact htoD'_mem x₁
      have h2 : Fin.append x₂.val (toD' x₂).val ∈ DG := htoD'_mem x₂
      obtain ⟨x₀, _, huniq⟩ := hDG_inv_uniq (toD' x₂).val (toD' x₂).property
      exact Subtype.ext ((huniq x₁.val h1).trans (huniq x₂.val h2).symm)
    · intro y
      obtain ⟨x, hxG, _⟩ := hDG_inv_uniq y.val y.property
      have hxD : x ∈ D := (hDG_dom x y.val hxG).1
      exact ⟨⟨x, hxD⟩, (htoD'_iff ⟨x, hxD⟩ y).mp hxG⟩
  -- Equivalences `U ≃ D` and `V ≃ D'` via `kummerCoord`.
  let eUD : U ≃ D :=
    { toFun := fun u =>
        let v := (valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u.val, hU_sub u.property⟩
        ⟨kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N) v, by
          rw [← hU_img, kummerCoordImage_eq_image]
          exact ⟨v, u.property, rfl⟩⟩
      invFun := fun x =>
        ⟨fun j => (realPosKummerRoot N).val ^ (a j) * residueRV (x.val j), by
          change x.val ∈ kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U.carrier
          rw [hU_img]; exact x.property⟩
      left_inv := fun u => by
        apply Subtype.ext; funext j
        change (realPosKummerRoot N).val ^ (a j) *
          residueRV (kummerCoord closedRealLaurentKummerGround N a (realPosKummerRoot N)
            ((valueLineProductEquiv closedRealLaurentKummerGround N a).symm ⟨u.val, hU_sub u.property⟩) j) = u.val j
        rw [residueRV_kummerCoord_apply, mul_comm,
          div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
            (realPosKummerRoot N) (a j))]
        rfl
      right_inv := fun x => by
        apply Subtype.ext; funext j
        change residuePart (((realPosKummerRoot N).val ^ (a j) * residueRV (x.val j)) /
          (realPosKummerRoot N).val ^ (a j)) = x.val j
        rw [mul_div_cancel_left₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
          (realPosKummerRoot N) (a j)), residuePart_residueRV] }
  let eVD' : V ≃ D' :=
    { toFun := fun v =>
        let w := (valueLineProductEquiv closedRealLaurentKummerGround N b).symm ⟨v.val, hV_sub v.property⟩
        ⟨kummerCoord closedRealLaurentKummerGround N b (realPosKummerRoot N) w, by
          rw [← hV_img, kummerCoordImage_eq_image]
          exact ⟨w, v.property, rfl⟩⟩
      invFun := fun y =>
        ⟨fun k => (realPosKummerRoot N).val ^ (b k) * residueRV (y.val k), by
          change y.val ∈ kummerCoordImage closedRealLaurentKummerGround N b (realPosKummerRoot N) V.carrier
          rw [hV_img]; exact y.property⟩
      left_inv := fun v => by
        apply Subtype.ext; funext k
        change (realPosKummerRoot N).val ^ (b k) *
          residueRV (kummerCoord closedRealLaurentKummerGround N b (realPosKummerRoot N)
            ((valueLineProductEquiv closedRealLaurentKummerGround N b).symm ⟨v.val, hV_sub v.property⟩) k) = v.val k
        rw [residueRV_kummerCoord_apply, mul_comm,
          div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
            (realPosKummerRoot N) (b k))]
        rfl
      right_inv := fun y => by
        apply Subtype.ext; funext k
        change residuePart (((realPosKummerRoot N).val ^ (b k) * residueRV (y.val k)) /
          (realPosKummerRoot N).val ^ (b k)) = y.val k
        rw [mul_div_cancel_left₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
          (realPosKummerRoot N) (b k)), residuePart_residueRV] }
  let F_equiv : U ≃ V := (eUD.trans (Equiv.ofBijective toD' htoD'_bij)).trans eVD'.symm
  -- Graph of `F_equiv` is the preimage of `UG` under `rvAppendMap`, hence `GammaGroundDefinable`.
  have hF_graph_eq :
      {z : (Fin n → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) ×
           (Fin m → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) |
        ∃ u : U, u.val = z.1 ∧ (F_equiv u).val = z.2} =
      (fun z => Fin.append z.1 z.2) ⁻¹' UG.carrier := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨u0, rfl, rfl⟩
      change Fin.append u0.val (eVD'.symm (toD' (eUD u0))).val ∈ UG.carrier
      have hu_eq : u0.val = (eUD.symm (eUD u0)).val :=
        congrArg Subtype.val (eUD.symm_apply_apply u0).symm
      rw [hu_eq]
      have hmem : Fin.append (eUD u0).val (toD' (eUD u0)).val ∈
          kummerCoordImage closedRealLaurentKummerGround N (Fin.append a b) (realPosKummerRoot N)
            UG.carrier := by
        rw [hUG_img]; exact htoD'_mem (eUD u0)
      change (fun i => (realPosKummerRoot N).val ^ (Fin.append a b i) *
        residueRV (Fin.append (eUD u0).val (toD' (eUD u0)).val i)) ∈ UG.carrier at hmem
      convert hmem using 1
      funext i
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp [Fin.append_left, eUD]
      · simp [Fin.append_right, eVD']
    · intro huv
      have huv_prod : Fin.append u v ∈
          valueLineProductSet closedRealLaurentKummerGround N (Fin.append a b) :=
        KummerReal.realDescendCarrier_subset_valueLineProduct N (Fin.append a b) DG huv
      let w : ValueLineProduct closedRealLaurentKummerGround N (Fin.append a b) :=
        (valueLineProductEquiv closedRealLaurentKummerGround N (Fin.append a b)).symm ⟨Fin.append u v, huv_prod⟩
      set xy := kummerCoord closedRealLaurentKummerGround N (Fin.append a b) (realPosKummerRoot N) w
      have hxy_DG : xy ∈ DG := by
        rw [← hUG_img, kummerCoordImage_eq_image]
        exact ⟨w, huv, rfl⟩
      let x : Fin n → ModelResidue DiamondIntegral.Section8.Closed.ambient.N :=
        xy ∘ Fin.castAdd m
      let y : Fin m → ModelResidue DiamondIntegral.Section8.Closed.ambient.N :=
        xy ∘ Fin.natAdd n
      have hxy_app : Fin.append x y = xy := Fin.append_castAdd_natAdd
      rw [← hxy_app] at hxy_DG
      obtain ⟨hxD, hyD'⟩ := hDG_dom x y hxy_DG
      have hto : toD' ⟨x, hxD⟩ = ⟨y, hyD'⟩ := (htoD'_iff ⟨x, hxD⟩ ⟨y, hyD'⟩).mp hxy_DG
      have hu_eq : u = (eUD.symm ⟨x, hxD⟩).val := by
        funext j
        have hwj : (w (Fin.castAdd m j)).val = u j := Fin.append_left u v j
        have hres := residueRV_kummerCoord_apply closedRealLaurentKummerGround N (Fin.append a b)
          (realPosKummerRoot N) w (Fin.castAdd m j)
        change u j = (realPosKummerRoot N).val ^ (a j) * residueRV (xy (Fin.castAdd m j))
        rw [hres, hwj, Fin.append_left, mul_comm,
          div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
            (realPosKummerRoot N) (a j))]
      have hv_eq : v = (eVD'.symm ⟨y, hyD'⟩).val := by
        funext k
        have hwk : (w (Fin.natAdd n k)).val = v k := Fin.append_right u v k
        have hres := residueRV_kummerCoord_apply closedRealLaurentKummerGround N (Fin.append a b)
          (realPosKummerRoot N) w (Fin.natAdd n k)
        change v k = (realPosKummerRoot N).val ^ (b k) * residueRV (xy (Fin.natAdd n k))
        rw [hres, hwk, Fin.append_right, mul_comm,
          div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero closedRealLaurentKummerGround N
            (realPosKummerRoot N) (b k))]
      refine ⟨eUD.symm ⟨x, hxD⟩, hu_eq.symm, ?_⟩
      change (eVD'.symm (toD' (eUD (eUD.symm ⟨x, hxD⟩)))).val = v
      rw [Equiv.apply_symm_apply, hto, hv_eq]
  have hF_graph_def : GammaGroundDefinable closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ
      ((rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n).prod (rawRVSpace m))
      {z | ∃ u : U, u.val = z.1 ∧ (F_equiv u).val = z.2} := by
    have hpre := UG.definable.preimage
      (rvAppendMap (M := DiamondIntegral.Section8.Closed.ambient.N)
        (closedRealLaurentKummerGround.S : Set _) n m)
    exact hpre.congr (fun z => Iff.of_eq (congrArg (fun T => z ∈ T) hF_graph_eq.symm))
  let F : GammaGroundBijection U V :=
    ⟨⟨F_equiv, hF_graph_def⟩, F_equiv.bijective⟩
  have hU_complex : kummerCoordComplexImage N a U.carrier = W := by
    ext x
    change (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ x) ∈
      kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U.carrier ↔ x ∈ W
    rw [hU_img, KummerReal.liftRealFormulaSet_complex_iff, ← hφW x]
  have hV_complex : kummerCoordComplexImage N b V.carrier = W' := by
    ext y
    change (ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient ∘ y) ∈
      kummerCoordImage closedRealLaurentKummerGround N b (realPosKummerRoot N) V.carrier ↔ y ∈ W'
    rw [hV_img, KummerReal.liftRealFormulaSet_complex_iff, ← hφW' y]
  refine ⟨U, V, hU_sub, hV_sub, F, hU_complex, hV_complex, fun x => ?_⟩
  -- Verify `F` on `puC`-points in Kummer coordinates agrees with `φ`.
  let ι := ambientComplexResidueHom DiamondIntegral.Section8.Closed.ambient
  have hxD : ι ∘ x.val ∈ D := (KummerReal.liftRealFormulaSet_complex_iff φW x.val).mpr
    ((hφW x.val).mp x.property)
  have hφxD' : ι ∘ (φ x).val ∈ D' := (KummerReal.liftRealFormulaSet_complex_iff φW' (φ x).val).mpr
    ((hφW' (φ x).val).mp (φ x).property)
  have hG_mem : Fin.append (ι ∘ x.val) (ι ∘ (φ x).val) ∈ DG := by
    have happ : Fin.append (ι ∘ x.val) (ι ∘ (φ x).val) = ι ∘ Fin.append x.val (φ x).val := by
      funext i; refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;>
        simp [Fin.append_left, Fin.append_right]
    rw [happ]
    exact (KummerReal.liftRealFormulaSet_complex_iff φG _).mpr
      ((hφG _).mp ⟨x, rfl⟩)
  have hto : toD' ⟨ι ∘ x.val, hxD⟩ = ⟨ι ∘ (φ x).val, hφxD'⟩ :=
    (htoD'_iff ⟨ι ∘ x.val, hxD⟩ ⟨ι ∘ (φ x).val, hφxD'⟩).mp hG_mem
  have hxU : x.val ∈ kummerCoordComplexImage N a U.carrier := hU_complex.symm ▸ x.property
  have hu_mem : ((kummerCoordPuCEquivComplex N a).symm x.val).val ∈ U.carrier := hxU
  have hu_eq : (⟨((kummerCoordPuCEquivComplex N a).symm x.val).val, hu_mem⟩ : U) =
      eUD.symm ⟨ι ∘ x.val, hxD⟩ := by
    apply Subtype.ext; funext j; rfl
  have hFv_val : (F.map ⟨((kummerCoordPuCEquivComplex N a).symm x.val).val, hu_mem⟩).val =
      ((kummerCoordPuCEquivComplex N b).symm (φ x).val).val := by
    rw [hu_eq]
    change (eVD'.symm (toD' (eUD (eUD.symm ⟨ι ∘ x.val, hxD⟩)))).val = _
    rw [Equiv.apply_symm_apply, hto]
    rfl
  have hv_puC : (F.map ⟨((kummerCoordPuCEquivComplex N a).symm x.val).val, hu_mem⟩).val ∈
      puCPoints (valueLineProductSet closedRealLaurentKummerGround N b) := by
    rw [hFv_val]
    exact ((kummerCoordPuCEquivComplex N b).symm (φ x).val).property
  have hsub : (⟨(F.map ⟨((kummerCoordPuCEquivComplex N a).symm x.val).val, hu_mem⟩).val, hv_puC⟩ :
      puCPoints (valueLineProductSet closedRealLaurentKummerGround N b)) =
      (kummerCoordPuCEquivComplex N b).symm (φ x).val :=
    Subtype.ext hFv_val
  change kummerCoordPuCEquivComplex N b
    ⟨(F.map ⟨((kummerCoordPuCEquivComplex N a).symm x.val).val, hu_mem⟩).val, _⟩ = (φ x).val
  exact (congrArg (kummerCoordPuCEquivComplex N b) hsub).trans
    ((kummerCoordPuCEquivComplex N b).apply_symm_apply (φ x).val)

/-- Every real-constructible subset of `ℂ^n` is complex-constructible. -/
theorem isRealConstructible_to_complex {n : ℕ} {W : Set (Fin n → ℂ)}
    (hW : IsRealConstructible W) : IsComplexConstructible W := by
  induction hW with
  | zeroSet p =>
    have heq : {x : Fin n → ℂ | MvPolynomial.eval₂ Complex.ofRealHom x p = 0} =
        {x : Fin n → ℂ | MvPolynomial.eval x (MvPolynomial.map Complex.ofRealHom p) = 0} := by
      ext x; simp only [Set.mem_ofPred_eq, MvPolynomial.eval_map]
    rw [heq]
    exact IsComplexConstructible.zeroSet _
  | compl _ ih => exact ih.compl
  | union _ _ ih1 ih2 => exact ih1.union ih2

/-- **Forward constructibility (Definition 2.13 / §3.3 over `ℝ((t))`)**.

For every `ℝ((t))`-definable `U ⊆ ∏_j L_{a_j/N}`, its Kummer coordinate image `g_{r_N}(U(puC)) ⊆ ℂ^n`
is defined over `ℝ` (`IsRealConstructible`), and in particular `IsComplexConstructible`. -/
theorem kummerCoordComplexImage_isRealConstructible {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    IsRealConstructible (kummerCoordComplexImage N a U.carrier) := by
  have hD_real : Relative.Def closedRealResidueSubfield
      (kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U.carrier) := by
    have h1 := Kummer.kummerCoordImage_pure_definable_base closedRealLaurentKummerGround N a
      (realPosKummerRoot N) (Kummer.toRealDefSet closedRealLaurentKummerGround.toPaperGround U)
    change Relative.Def (residueParameterField
        (realLaurentKummerGround DiamondIntegral.Section8.Closed.ambient).S)
      (kummerCoordImage closedRealLaurentKummerGround N a (realPosKummerRoot N) U.carrier) at h1
    rw [residueParameterField_realLaurent_eq DiamondIntegral.Section8.Closed.ambient] at h1
    exact h1
  exact (KummerReal.isRealConstructible_iff_definable _).mpr
    (KummerReal.pullbackRealDefinable _ hD_real)

theorem kummerCoordComplexImage_isComplexConstructible {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)) :
    IsComplexConstructible (kummerCoordComplexImage N a U.carrier) :=
  isRealConstructible_to_complex (kummerCoordComplexImage_isRealConstructible N a U)

/-- **Forward constructibility for bijections**: for any `ℝ((t))`-definable bijection `F : U → V`
between `U ⊆ ∏_j L_{a_j/N}` and `V ⊆ ∏_k L_{b_k/N}`, the graph of its Kummer-coordinate bijection
on `puC`-points is defined over `ℝ` (`IsRealConstructible`, hence `IsComplexConstructible`). -/
theorem kummerCoordComplexBijection_graph_isRealConstructible {n m : ℕ}
    (N : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    {U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    {V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m)}
    (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N b)
    (F : GammaGroundBijection U V) :
    IsRealConstructible
      {z : Fin (n + m) → ℂ | ∃ x : kummerCoordComplexImage N a U.carrier,
        Fin.append x.val (kummerCoordComplexBijection N N a b hU hV F x).val = z} := by
  let S_set : Set DiamondIntegral.Section8.Closed.ambient.N := closedRealLaurentKummerGround.S
  let UG_carrier : Set (Fin (n + m) → CanonicalRV.RVSort DiamondIntegral.Section8.Closed.ambient.N) :=
    {w | ∃ u : U, Fin.append u.val (F.map u).val = w}
  have hUG_eq : UG_carrier =
      (fun w : (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + m)).Carrier =>
        (KummerReal.rvSplitMap S_set n m ⟨w, Set.mem_univ _⟩).val) ⁻¹'
        {z | ∃ u : U, u.val = z.1 ∧ (F.map u).val = z.2} := by
    ext w
    simp only [UG_carrier, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u, ?_, ?_⟩
      · funext j; exact (Fin.append_left u.val (F.map u).val j).symm
      · funext k; exact (Fin.append_right u.val (F.map u).val k).symm
    · rintro ⟨u, hu1, hu2⟩
      refine ⟨u, ?_⟩
      rw [hu1, hu2]
      exact Fin.append_castAdd_natAdd
  have hUG_def : GammaGroundDefinable closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + m)) UG_carrier :=
    (F.map.graph_definable.preimage (KummerReal.rvSplitMap S_set n m)).congr
      (fun w => Iff.of_eq (congrArg (fun T => w ∈ T) hUG_eq.symm))
  let UG : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) (n + m)) :=
    ⟨UG_carrier, hUG_def⟩
  have hgraph_eq :
      {z : Fin (n + m) → ℂ | ∃ x : kummerCoordComplexImage N a U.carrier,
        Fin.append x.val (kummerCoordComplexBijection N N a b hU hV F x).val = z} =
      kummerCoordComplexImage N (Fin.append a b) UG.carrier := by
    ext z
    rw [mem_kummerCoordComplexImage_iff]
    constructor
    · rintro ⟨x, rfl⟩
      let u : U := ⟨((kummerCoordPuCEquivComplex N a).symm x.val).val, x.property⟩
      refine ⟨u, ?_⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp only [Fin.append_left]; rfl
      · simp only [Fin.append_right]
        have hv_eq :
            (F.map u).val =
              ((kummerCoordPuCEquivComplex N b).symm
                (kummerCoordComplexBijection N N a b hU hV F x).val).val := by
          have h := (kummerCoordPuCEquivComplex N b).symm_apply_apply
            ⟨(F.map u).val,
              ⟨hV (F.map u).property,
               (closedComplexPuiseuxHenselianSubstructure.traceEquivOfRVBijection F
                 ⟨u.val, ⟨u.property, ((kummerCoordPuCEquivComplex N a).symm x.val).property.2⟩⟩).property.2⟩⟩
          exact (congrArg Subtype.val h).symm
        rw [hv_eq]
        rfl
    · rintro ⟨u, hu⟩
      have hu_val : u.val = ((kummerCoordPuCEquivComplex N a).symm (z ∘ Fin.castAdd m)).val := by
        funext j
        rw [kummerCoordPuCEquivComplex_symm_apply]
        have h := congrFun hu (Fin.castAdd m j)
        simpa only [Fin.append_left, Function.comp_apply] using h
      have hxU : z ∘ Fin.castAdd m ∈ kummerCoordComplexImage N a U.carrier := by
        rw [mem_kummerCoordComplexImage_iff]
        change ((kummerCoordPuCEquivComplex N a).symm (z ∘ Fin.castAdd m)).val ∈ U.carrier
        rw [← hu_val]
        exact u.property
      refine ⟨⟨z ∘ Fin.castAdd m, hxU⟩, ?_⟩
      have hv_val : (F.map u).val = ((kummerCoordPuCEquivComplex N b).symm (z ∘ Fin.natAdd n)).val := by
        funext k
        rw [kummerCoordPuCEquivComplex_symm_apply]
        have h := congrFun hu (Fin.natAdd n k)
        simpa only [Fin.append_right, Function.comp_apply] using h
      have hu_sub : (⟨((kummerCoordPuCEquivComplex N a).symm (z ∘ Fin.castAdd m)).val, hxU⟩ : U) = u :=
        Subtype.ext hu_val.symm
      have hbij : (kummerCoordComplexBijection N N a b hU hV F ⟨z ∘ Fin.castAdd m, hxU⟩).val =
          z ∘ Fin.natAdd n := by
        change kummerCoordPuCEquivComplex N b
          ⟨(F.map ⟨((kummerCoordPuCEquivComplex N a).symm (z ∘ Fin.castAdd m)).val, hxU⟩).val, _⟩ =
          z ∘ Fin.natAdd n
        have hv_puC : (F.map ⟨((kummerCoordPuCEquivComplex N a).symm (z ∘ Fin.castAdd m)).val, hxU⟩).val ∈
            puCPoints (valueLineProductSet closedRealLaurentKummerGround N b) := by
          rw [hu_sub, hv_val]
          exact ((kummerCoordPuCEquivComplex N b).symm (z ∘ Fin.natAdd n)).property
        have hsub : (⟨(F.map ⟨((kummerCoordPuCEquivComplex N a).symm (z ∘ Fin.castAdd m)).val, hxU⟩).val,
            hv_puC⟩ : puCPoints (valueLineProductSet closedRealLaurentKummerGround N b)) =
            (kummerCoordPuCEquivComplex N b).symm (z ∘ Fin.natAdd n) :=
          Subtype.ext (by dsimp only; rw [hu_sub, hv_val])
        exact (congrArg (kummerCoordPuCEquivComplex N b) hsub).trans
          ((kummerCoordPuCEquivComplex N b).apply_symm_apply (z ∘ Fin.natAdd n))
      rw [hbij]
      exact Fin.append_castAdd_natAdd
  rw [hgraph_eq]
  exact kummerCoordComplexImage_isRealConstructible N (Fin.append a b) UG

theorem kummerCoordComplexBijection_graph_isComplexConstructible {n m : ℕ}
    (N : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    {U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n)}
    {V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m)}
    (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N b)
    (F : GammaGroundBijection U V) :
    IsComplexConstructible
      {z : Fin (n + m) → ℂ | ∃ x : kummerCoordComplexImage N a U.carrier,
        Fin.append x.val (kummerCoordComplexBijection N N a b hU hV F x).val = z} :=
  isRealConstructible_to_complex (kummerCoordComplexBijection_graph_isRealConstructible N a b hU hV F)

/-- **`δ_N`-equivariant form of `kummer_descent_real_bijection`**:
if `W ⊆ ℂ^n` and `W' ⊆ ℂ^m` are constructible and `δ_N`-invariant (weights `a`, `b`), and
`φ : W ≃ W'` is a `δ_N`-equivariant bijection with constructible graph, then `φ` descends to an
`ℝ((t))`-definable bijection `F : U → V` between descended sets `U ⊆ ∏_j L_{a_j/N}` and
`V ⊆ ∏_k L_{b_k/N}`. -/
theorem kummer_descent_real_bijection_of_deltaN {n m : ℕ} (N : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    (W : Set (Fin n → ℂ)) (W' : Set (Fin m → ℂ))
    (hW : IsComplexConstructible W) (hW' : IsComplexConstructible W')
    (hdeltaW : ∀ (g : deltaN N) (x : Fin n → ℂ), deltaNWeightedAction N a g x ∈ W ↔ x ∈ W)
    (hdeltaW' : ∀ (g : deltaN N) (y : Fin m → ℂ), deltaNWeightedAction N b g y ∈ W' ↔ y ∈ W')
    (φ : W ≃ W')
    (hG : IsComplexConstructible {z : Fin (n + m) → ℂ | ∃ x : W, Fin.append x.val (φ x).val = z})
    (hφ_delta : ∀ (g : deltaN N) (x : W),
      (φ ⟨deltaNWeightedAction N a g x.val, (hdeltaW g x.val).mpr x.property⟩).val =
        deltaNWeightedAction N b g (φ x).val) :
    ∃ (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
      (V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m))
      (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
      (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N b)
      (F : GammaGroundBijection U V)
      (hU_eq : kummerCoordComplexImage N a U.carrier = W),
      kummerCoordComplexImage N b V.carrier = W' ∧
      ∀ x : W,
        (kummerCoordComplexBijection N N a b hU hV F
          ⟨x.val, hU_eq.symm ▸ x.property⟩).val = (φ x).val :=
  kummer_descent_real_bijection N a b W W' hW hW'
    (fun x => by simpa only [deltaNWeightedAction_conj] using hdeltaW (deltaNConj N) x)
    (fun y => by simpa only [deltaNWeightedAction_conj] using hdeltaW' (deltaNConj N) y)
    (fun ζ x => by
      have h : deltaNWeightedAction N a (deltaNInl N ζ) x =
          fun j => ((ζ.val : ℂ) ^ (a j)) * x j := funext (deltaNWeightedAction_inl N a ζ x)
      simpa only [h] using hdeltaW (deltaNInl N ζ) x)
    (fun ζ y => by
      have h : deltaNWeightedAction N b (deltaNInl N ζ) y =
          fun k => ((ζ.val : ℂ) ^ (b k)) * y k := funext (deltaNWeightedAction_inl N b ζ y)
      simpa only [h] using hdeltaW' (deltaNInl N ζ) y)
    φ hG
    (fun x => by
      have h := hφ_delta (deltaNConj N) x
      simpa only [deltaNWeightedAction_conj] using h)
    (fun ζ x => by
      have ha : deltaNWeightedAction N a (deltaNInl N ζ) x.val =
          fun j => ((ζ.val : ℂ) ^ (a j)) * x.val j := funext (deltaNWeightedAction_inl N a ζ x.val)
      have hb : deltaNWeightedAction N b (deltaNInl N ζ) (φ x).val =
          fun k => ((ζ.val : ℂ) ^ (b k)) * (φ x).val k := funext (deltaNWeightedAction_inl N b ζ (φ x).val)
      have h := hφ_delta (deltaNInl N ζ) x
      simpa only [ha, hb] using h)

/-- **Part 6 (bijection descent between already-descended `ℝ((t))`-definable sets)**:
given any `ℝ((t))`-definable sets `U ⊆ ∏_j L_{a_j/N}` and `V ⊆ ∏_k L_{b_k/N}` with
`g_{r_N}(U(puC)) = W` and `g_{r_N}(V(puC)) = W'`, every bijection `φ : W ≃ W'` with constructible
graph that commutes with conjugation and with the `μ_N`-actions is, in Kummer coordinates, the
restriction to `puC`-points of an `ℝ((t))`-definable bijection `F : U → V`. -/
theorem kummer_descent_real_bijection_between {n m : ℕ} (N : ℕ+) (a : Fin n → ℤ) (b : Fin m → ℤ)
    (U : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n))
    (V : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m))
    (hU : U.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a)
    (hV : V.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N b)
    (φ : kummerCoordComplexImage N a U.carrier ≃ kummerCoordComplexImage N b V.carrier)
    (hG : IsComplexConstructible
      {z : Fin (n + m) → ℂ | ∃ x : kummerCoordComplexImage N a U.carrier,
        Fin.append x.val (φ x).val = z})
    (hφ_conj : ∀ x : kummerCoordComplexImage N a U.carrier,
      (φ ⟨complexTupleConj x.val,
        (kummerCoordComplexImage_conj_invariant N a U x.val).mpr x.property⟩).val =
        complexTupleConj (φ x).val)
    (hφ_mu : ∀ (ζ : rootsOfUnity (N : ℕ) ℂ) (x : kummerCoordComplexImage N a U.carrier),
      (φ ⟨fun j => ((ζ.val : ℂ) ^ (a j)) * x.val j,
        (kummerCoordComplexImage_muN_invariant N a U ζ x.val).mpr x.property⟩).val =
        fun k => ((ζ.val : ℂ) ^ (b k)) * (φ x).val k) :
    ∃ F : GammaGroundBijection U V,
      kummerCoordComplexBijection N N a b hU hV F = φ := by
  obtain ⟨U₀, V₀, hU₀, hV₀, F₀, hU₀_eq, hV₀_eq, hF₀_eq⟩ :=
    kummer_descent_real_bijection N a b
      (kummerCoordComplexImage N a U.carrier) (kummerCoordComplexImage N b V.carrier)
      (kummerCoordComplexImage_isComplexConstructible N a U)
      (kummerCoordComplexImage_isComplexConstructible N b V)
      (kummerCoordComplexImage_conj_invariant N a U)
      (kummerCoordComplexImage_conj_invariant N b V)
      (kummerCoordComplexImage_muN_invariant N a U)
      (kummerCoordComplexImage_muN_invariant N b V)
      φ hG hφ_conj hφ_mu
  have hU_car : U₀.carrier = U.carrier :=
    kummer_descent_real_set_unique N a U₀ U hU₀ hU hU₀_eq
  have hV_car : V₀.carrier = V.carrier :=
    kummer_descent_real_set_unique N b V₀ V hV₀ hV hV₀_eq
  let toFun : U → V := fun u =>
    ⟨(F₀.map ⟨u.val, hU_car.symm ▸ u.property⟩).val,
      hV_car ▸ (F₀.map ⟨u.val, hU_car.symm ▸ u.property⟩).property⟩
  have hgraph :
      {z : (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) n).Carrier ×
           (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) m).Carrier |
        ∃ u : U, u.val = z.1 ∧ (toFun u).val = z.2} =
      {z | ∃ u : U₀, u.val = z.1 ∧ (F₀.map u).val = z.2} := by
    ext ⟨u1, v1⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl, rfl⟩
      exact ⟨⟨u.val, hU_car.symm ▸ u.property⟩, rfl, rfl⟩
    · rintro ⟨u, rfl, rfl⟩
      exact ⟨⟨u.val, hU_car ▸ u.property⟩, rfl, rfl⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro u₁ u₂ h
      have hval : (F₀.map ⟨u₁.val, hU_car.symm ▸ u₁.property⟩).val =
          (F₀.map ⟨u₂.val, hU_car.symm ▸ u₂.property⟩).val := congrArg (fun v : V => v.val) h
      have h0 : F₀.map ⟨u₁.val, hU_car.symm ▸ u₁.property⟩ =
          F₀.map ⟨u₂.val, hU_car.symm ▸ u₂.property⟩ := Subtype.ext hval
      exact Subtype.ext (congrArg (fun u : U₀ => u.val) (F₀.bijective.1 h0))
    · intro v
      obtain ⟨u₀, hu₀⟩ := F₀.bijective.2 ⟨v.val, hV_car.symm ▸ v.property⟩
      refine ⟨⟨u₀.val, hU_car ▸ u₀.property⟩, ?_⟩
      apply Subtype.ext
      exact congrArg (fun w : V₀ => w.val) hu₀
  let F : GammaGroundBijection U V :=
    ⟨⟨toFun, F₀.map.graph_definable.congr (fun z => Iff.of_eq (congrArg (fun T => z ∈ T) hgraph.symm))⟩,
      hbij⟩
  refine ⟨F, ?_⟩
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have h0 := hF₀_eq x
  rw [← h0]
  -- Both `F` and `F₀` compute the exact same underlying RV tuple on `x`.
  rfl

end KummerDescentReal

end MotivicMilnor.Section3
