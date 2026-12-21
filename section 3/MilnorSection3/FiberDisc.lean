import MilnorSection2.Setting
import MilnorSection2.Integral
import MilnorSection2.Kummer
import MilnorSection3.RealGround
import MilnorSection3.Trace
import «section 8».SameType
import Section6.RVReductQE
import Section5.GammaSurjectivity
import Section5.GammaDimensionCriterion
import Section7.GammaLiftEquivalence
import Section3.ClosureConventions
import Section3.VFDefinableClosure

/-!
# Section 3 · Fiber over an `rv`-disc (Lemma 3.27A) and Example 3.28

Formalization of Lemma 3.27A and the nonarchimedean Milnor fiber identities
of Example 3.28 from *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin):

1. **Lemma 3.27A** (`lemma_3_27A`, `lemma_3_27A_bijection`, `lemma_3_27A_gammaGroundBijection`,
   `lemma_3_27A_vfClass`, `lemma_3_27A_integral`): in any `PaperGround` `S`, given a subfield
   `B ⊆ VF(S)`, a nonzero `a₀ ∈ VF(S)` with `v(a₀) ≠ 0` (`≠ 1` multiplicatively), `u = rv(a₀)`,
   and `f : Y → VF` with `Y ⊆ VF^n` satisfying
   - (i) `B`-parameters alone suffice to define `Y` and `f`, and
   - (ii) any `(B ∪ RV)`-formula satisfied by `a₀` is also satisfied by each `a ∈ u^♯`,
   there is an `S`-definable bijection `Φ : f⁻¹(u^♯) → u^♯ × f⁻¹(a₀)` whose first coordinate is
   `f`, giving `[f⁻¹(u^♯)] = [u^♯] [f⁻¹(a₀)]` in `K VF_*` and
   `∫ [f⁻¹(u^♯)] = [1] ∫ [f⁻¹(a₀)]` in `K RV[*]/(P − 1)`.
   The proof proceeds via `S₀ = dcl(B ∪ {a₀})`: by Forey–Yin Lemma 2.11, `S₀` is a definably closed
   VF-generated henselian substructure whose value group is nontrivial, so the lifting theorem
   underlying Theorem 2.4 gives an `S₀`-definable `U ∈ RV[≤n]` and bijection `g : f⁻¹(a₀) → 𝕃 U`;
   quantifier elimination (`RVReductQE.rvQFDefinitions_of_acvf`) defines `U` and `𝕃 U` using only
   `RV(S₀)`-parameters; condition (ii) transports `g` across `u^♯`.

2. **Condition (ii) for `B = ℝ, a₀ = t` over `ℝ((t))` and `B = ℂ, a₀ = t` over `ℂ((t))`**
   (Example 3.28): for any `a ∈ rv(t)^♯` and nonzero `p ∈ B[y]` with first nonzero coefficient
   `c_j`, `rv(p(a)) = rv(c_j) rv(t)^j = rv(p(t))`; quantifier elimination in one `VF`-variable
   then yields condition (ii) over both `closedRealLaurentKummerGround` and
   `closedPuiseuxKummerGround`.

3. **Example 3.28 for `f(x, y) = x⁶ + x²y² + y⁶` on `Y = 𝓜²`**:
   the definable bijection `𝒳 → rv(t)^♯ × (X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²)`, the class identity in `K VF_*`,
   and `∫ [𝒳] = [1] ∫ [X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²]` over both grounds, together with `X(ℝ⟨⟨t⟩⟩) ⊆ 𝓜(ℝ⟨⟨t⟩⟩)²`,
   `X(ℂ⟨⟨t⟩⟩) ⊄ 𝓜²`, the restricted real-Puiseux trace bijection, and
   `∫_{ℝ⟨⟨t⟩⟩} [𝒳¹] = [1] ∫_{ℝ⟨⟨t⟩⟩} [X]`.

## Namespace conventions

* Paper-level definitions and theorems live in `MotivicMilnor.Section3`.
* Auxiliary lemmas and constructions live in `MotivicMilnor.Section3.FiberDisc`.
* Following `MilnorSection2`, the value group `Γ` is written multiplicatively: `v(a₀) ≠ 0`
  additively is `P.v a₀ ≠ 1`, and `x ∈ 𝓜` (`v(x) > 0` additively) is `P.v x < 1` (equivalently
  `1 < Values.vfValueHom x`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section6 SpecialTransformations.Section6.RVGraphLanguage
open SpecialTransformations.Section7
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section8.SameType
open MotivicMilnor.Section2
open Algebra.GrothendieckAddGroup

namespace MotivicMilnor.Section3

/-! ### Part 1 · Definitions for Lemma 3.27A -/

section Defs

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The open ball (`rv`-fiber) `u^♯ = {a ∈ VF | rv(a) = u}` for `u ∈ RV`. -/
def rvDisc (u : RVInfinity M) : Set (VF M) :=
  {a : VF M | rv M a = u}

/-- The fiber `f⁻¹(a) = {x ∈ Y | f(x) = a}` of a function `f : Y → VF` over `a ∈ VF`. -/
def fiberOver {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M) (a : VF M) :
    Set (Fin n → VF M) :=
  {x | ∃ hx : x ∈ Y, f ⟨x, hx⟩ = a}

/-- The preimage `f⁻¹(D) = {x ∈ Y | f(x) ∈ D}` of a set `D ⊆ VF` under `f : Y → VF`. -/
def fiberOverSet {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M) (D : Set (VF M)) :
    Set (Fin n → VF M) :=
  {x | ∃ hx : x ∈ Y, f ⟨x, hx⟩ ∈ D}

/-- Definability of a subset `Y ⊆ VF^n` with parameters from `A ⊆ M` alone:
there is an `LRV[[A]]`-formula `φ` in `n` free variables realized in the ambient model `M`
whose realization on `VF^n` is `Y`. -/
def VFSetDefinableOver (A : Set M) {n : ℕ} (Y : Set (Fin n → VF M)) : Prop :=
  ∃ φ : (LRV[[A]]).Formula (Fin n),
    ∀ x : Fin n → VF M, x ∈ Y ↔ φ.Realize (fun i => (x i).val)

/-- Definability of a function `f : Y → VF` (`Y ⊆ VF^n`) with parameters from `A ⊆ M` alone:
there is an `LRV[[A]]`-formula `φ` in `n + 1` free variables realized in the ambient model `M`
whose realization on `VF^n × VF` is the graph of `f`. -/
def VFFunDefinableOver (A : Set M) {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M) : Prop :=
  ∃ φ : (LRV[[A]]).Formula (Fin n ⊕ Fin 1),
    ∀ (x : Fin n → VF M) (y : VF M),
      (∃ hx : x ∈ Y, f ⟨x, hx⟩ = y) ↔ φ.Realize (Sum.elim (fun i => (x i).val) ![y.val])

/-- Condition (ii) of Lemma 3.27A.

Stated directly as: every `LRV`-formula in one free variable with parameters from
`vfFieldNames B ∪ {x | iRV x}` realized by `a₀` in the ambient model `M` is also realized by
every `a ∈ VF` with `rv(a) = rv(a₀)`. -/
def FiberDiscConditionII (B : Subfield (VF M)) (a₀ : VF M) : Prop :=
  ∀ (φ : (LRV[[(vfFieldNames B ∪ {x : M | iRV x} : Set M)]]).Formula (Fin 1)),
    φ.Realize ![a₀.val] → ∀ a : VF M, rv M a = rv M a₀ → φ.Realize ![a.val]

end Defs

/-! ### Part 2 · Auxiliary machinery for Lemma 3.27A (`MotivicMilnor.Section3.FiberDisc`) -/

namespace FiberDisc

section GeneralHelpers

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! #### Basic definability helpers for `VFSetDefinableOver` and `VFFunDefinableOver` -/

omit hM in
theorem vfSetDefinableOver_mono {A A' : Set M} (hAA' : A ⊆ A') {n : ℕ}
    {Y : Set (Fin n → VF M)} (hY : VFSetDefinableOver A Y) :
    VFSetDefinableOver A' Y := by
  obtain ⟨φ, hφ⟩ := hY
  refine ⟨(LRV.lhomWithConstantsMap (Set.inclusion hAA')).onFormula φ, fun x => ?_⟩
  rw [LHom.realize_onFormula]
  exact hφ x

omit hM in
theorem vfFunDefinableOver_mono {A A' : Set M} (hAA' : A ⊆ A') {n : ℕ}
    {Y : Set (Fin n → VF M)} {f : Y → VF M} (hf : VFFunDefinableOver A f) :
    VFFunDefinableOver A' f := by
  obtain ⟨φ, hφ⟩ := hf
  refine ⟨(LRV.lhomWithConstantsMap (Set.inclusion hAA')).onFormula φ, fun x y => ?_⟩
  rw [LHom.realize_onFormula]
  exact hφ x y

/-- Raw code set of the family `(z, x)` where `x ∈ f⁻¹(z)` (`x ∈ Y` and `f(x) = z`),
as a subset of `Unit ⊕ (Fin n ⊕ Fin 0) → M`. -/
def familyCodes {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M) :
    Set (Unit ⊕ (Fin n ⊕ Fin 0) → M) :=
  {w | ∃ (x : Y), (∀ i : Fin n, (x.val i).val = w (.inr (.inl i))) ∧ (f x).val = w (.inl ())}

omit hM in
theorem mem_familyCodes_iff {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (a : VF M) (p : Mixed M n 0) :
    Sum.elim (fun _ : Unit => a.val) (mixedValues p) ∈ familyCodes f ↔ p.1 ∈ fiberOver f a := by
  constructor
  · rintro ⟨x, hx, hfa⟩
    have hpeq : x.val = p.1 := funext fun i => Subtype.ext (hx i)
    refine ⟨hpeq ▸ x.property, ?_⟩
    have hxeq : (⟨p.1, hpeq ▸ x.property⟩ : Y) = x := Subtype.ext hpeq.symm
    rw [hxeq]
    exact Subtype.ext hfa
  · rintro ⟨hpY, hfp⟩
    refine ⟨⟨p.1, hpY⟩, fun _ => rfl, congrArg Subtype.val hfp⟩

omit hM in
theorem familyCodes_domain {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    {y : M} {z : Fin n ⊕ Fin 0 → M} (h : Sum.elim (fun _ : Unit => y) z ∈ familyCodes f) :
    z ∈ (rawMixedSpace (M := M) n 0).domain := by
  obtain ⟨x, hx, _⟩ := h
  refine ⟨⟨x.val, funext fun i => hx i⟩, ⟨Fin.elim0, funext fun i => i.elim0⟩⟩

omit hM in
theorem iVF_coord_definable (A : Set M) {ι : Type*} (k : ι) :
    A.Definable LRV {w : ι → M | iVF (w k)} := by
  have hm : (∅ : Set M).Definable LRV {w : ι → M | iVF (w k)} :=
    (Set.empty_definable_iff (L := LRV) (M := M) (α := ι)).mpr
      ⟨Relations.formula₁ Rel.memVF (Term.var k), by ext w; simp [iVF]⟩
  exact hm.mono (Set.empty_subset A)

omit hM in
theorem familyCodes_definable {A : Set M} {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hf : VFFunDefinableOver A f) :
    A.Definable LRV (familyCodes f) := by
  obtain ⟨φ, hφ⟩ := hf
  have hraw : A.Definable LRV (Set.ofPred φ.Realize) := ⟨φ, rfl⟩
  let g : Fin n ⊕ Fin 1 → Unit ⊕ (Fin n ⊕ Fin 0) :=
    Sum.elim (fun i => .inr (.inl i)) (fun _ => .inl ())
  have h1 : A.Definable LRV {w : Unit ⊕ (Fin n ⊕ Fin 0) → M | φ.Realize (w ∘ g)} :=
    hraw.preimage_comp g
  have hvf_coords : A.Definable LRV
      {w : Unit ⊕ (Fin n ⊕ Fin 0) → M |
        iVF (w (.inl ())) ∧ ∀ i : Fin n, iVF (w (.inr (.inl i)))} := by
    have h0 := iVF_coord_definable (M := M) A (Sum.inl () : Unit ⊕ (Fin n ⊕ Fin 0))
    have hi := Set.definable_iInter_of_finite (fun i : Fin n =>
      iVF_coord_definable (M := M) A (Sum.inr (Sum.inl i) : Unit ⊕ (Fin n ⊕ Fin 0)))
    have hset : {w : Unit ⊕ (Fin n ⊕ Fin 0) → M |
        iVF (w (.inl ())) ∧ ∀ i : Fin n, iVF (w (.inr (.inl i)))} =
        {w | iVF (w (.inl ()))} ∩ ⋂ i : Fin n, {w | iVF (w (.inr (.inl i)))} := by
      ext w
      simp
    rw [hset]
    exact h0.inter hi
  have hset : familyCodes f =
      {w : Unit ⊕ (Fin n ⊕ Fin 0) → M |
        iVF (w (.inl ())) ∧ ∀ i : Fin n, iVF (w (.inr (.inl i)))} ∩
      {w : Unit ⊕ (Fin n ⊕ Fin 0) → M | φ.Realize (w ∘ g)} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, familyCodes]
    constructor
    · rintro ⟨x, hx, hfx⟩
      have hyvf : iVF (w (.inl ())) := hfx ▸ (f x).property
      have hxvf : ∀ i : Fin n, iVF (w (.inr (.inl i))) := fun i => (hx i) ▸ (x.val i).property
      refine ⟨⟨hyvf, hxvf⟩, ?_⟩
      have hcomp : w ∘ g = Sum.elim (fun i => (x.val i).val) ![(f x).val] := by
        funext k
        rcases k with i | j
        · exact (hx i).symm
        · fin_cases j; exact hfx.symm
      rw [hcomp]
      exact (hφ x.val (f x)).mp ⟨x.property, rfl⟩
    · rintro ⟨⟨hyvf, hxvf⟩, hφw⟩
      let x : Fin n → VF M := fun i => ⟨w (.inr (.inl i)), hxvf i⟩
      let y : VF M := ⟨w (.inl ()), hyvf⟩
      have hcomp : w ∘ g = Sum.elim (fun i => (x i).val) ![y.val] := by
        funext k
        rcases k with i | j
        · rfl
        · fin_cases j; rfl
      rw [hcomp] at hφw
      obtain ⟨hxY, hfx⟩ := (hφ x y).mpr hφw
      exact ⟨⟨x, hxY⟩, fun _ => rfl, congrArg Subtype.val hfx⟩
  rw [hset]
  exact hvf_coords.inter h1

omit hM in
theorem mem_mixedPreimage_iff {n r : ℕ} (A : Set (Mixed M n r)) (z : Fin n ⊕ Fin r → M) :
    z ∈ (rawMixedSpace (M := M) n r).preimage A ↔ ∃ p ∈ A, mixedValues p = z := by
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨_, h, mixedValues_decode ⟨z, hz⟩⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mixedValues_mem_domain p, by simpa only [decode_mixedValues] using hp⟩

omit hM in
theorem mem_mixedProdPreimage_iff {n r n' r' : ℕ}
    (Γ : Set (Mixed M n r × Mixed M n' r'))
    (x : Fin n ⊕ Fin r → M) (z : Fin n' ⊕ Fin r' → M) :
    (Sum.elim x z : (Fin n ⊕ Fin r) ⊕ (Fin n' ⊕ Fin r') → M) ∈
        ((rawMixedSpace (M := M) n r).prod (rawMixedSpace (M := M) n' r')).preimage Γ ↔
      ∃ p w, (p, w) ∈ Γ ∧ mixedValues p = x ∧ mixedValues w = z := by
  constructor
  · rintro ⟨⟨hx, hz⟩, h⟩
    exact ⟨_, _, h, mixedValues_decode ⟨x, hx⟩, mixedValues_decode ⟨z, hz⟩⟩
  · rintro ⟨p, w, hΓ, rfl, rfl⟩
    refine ⟨⟨mixedValues_mem_domain p, mixedValues_mem_domain w⟩, ?_⟩
    show ((rawMixedSpace (M := M) n r).decode ⟨mixedValues p, mixedValues_mem_domain p⟩,
      (rawMixedSpace (M := M) n' r').decode ⟨mixedValues w, mixedValues_mem_domain w⟩) ∈ Γ
    rw [decode_mixedValues, decode_mixedValues]
    exact hΓ

omit hM in
theorem fibre_familyCodes {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M) (a : VF M) :
    fibre (familyCodes f) (fun _ : Unit => a.val) =
      (rawMixedSpace (M := M) n 0).preimage {p : Mixed M n 0 | p.1 ∈ fiberOver f a} := by
  ext z
  rw [mem_mixedPreimage_iff]
  constructor
  · intro hz
    have hd := familyCodes_domain f hz
    let p : Mixed M n 0 := (rawMixedSpace (M := M) n 0).decode ⟨z, hd⟩
    refine ⟨p, ?_, mixedValues_decode ⟨z, hd⟩⟩
    change p.1 ∈ fiberOver f a
    rw [← mem_familyCodes_iff f a p, mixedValues_decode ⟨z, hd⟩]
    exact hz
  · rintro ⟨p, hp, rfl⟩
    exact (mem_familyCodes_iff f a p).mpr hp

omit hM in
theorem fiberPoint_mixedDefinable {A : Set M} {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hf : VFFunDefinableOver A f) {a : VF M} (ha : a.val ∈ A) :
    (rawMixedSpace (M := M) n 0).Definable A {p : Mixed M n 0 | p.1 ∈ fiberOver f a} := by
  have hfam := familyCodes_definable f hf
  have hmap : A.DefinableMap LRV
      (fun z : Fin n ⊕ Fin 0 → M =>
        (Sum.elim (fun _ : Unit => a.val) z : Unit ⊕ (Fin n ⊕ Fin 0) → M)) := by
    intro k
    rcases k with _ | i
    · exact LRV.definableFun_const _ ha
    · exact Set.DefinableFun.proj LRV
  have hpre : A.Definable LRV (fibre (familyCodes f) (fun _ : Unit => a.val)) :=
    hfam.preimage_map hmap
  rw [fibre_familyCodes f a] at hpre
  exact hpre

theorem fiberDisc_mixedDefinable {A : Set M} {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hf : VFFunDefinableOver A f) {a₀ : VF M} (hu : (rv M a₀).val ∈ A) :
    (rawMixedSpace (M := M) n 0).Definable A
      {p : Mixed M n 0 | p.1 ∈ fiberOverSet f (rvDisc (rv M a₀))} := by
  have hfam := familyCodes_definable f hf
  have hrv : A.DefinableFun LRV (fun w : Unit ⊕ (Fin n ⊕ Fin 0) → M => iRv (w (.inl ()))) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (show A.DefinableMap LRV (fun w : Unit ⊕ (Fin n ⊕ Fin 0) → M => ![w (.inl ())]) from
        fun j => by fin_cases j; exact Set.DefinableFun.proj LRV)
  have hcu : A.DefinableFun LRV (fun _ : Unit ⊕ (Fin n ⊕ Fin 0) → M => (rv M a₀).val) :=
    LRV.definableFun_const _ hu
  have heq : A.Definable LRV {w : Unit ⊕ (Fin n ⊕ Fin 0) → M | iRv (w (.inl ())) = (rv M a₀).val} :=
    hrv.ofPred_eq hcu
  have hpair : A.Definable LRV (familyCodes f ∩
      {w : Unit ⊕ (Fin n ⊕ Fin 0) → M | iRv (w (.inl ())) = (rv M a₀).val}) :=
    hfam.inter heq
  have hswap_pre : A.Definable LRV
      ((fun w : (Fin n ⊕ Fin 0) ⊕ Unit → M => w ∘ Equiv.sumComm Unit (Fin n ⊕ Fin 0)) ⁻¹'
        (familyCodes f ∩ {w : Unit ⊕ (Fin n ⊕ Fin 0) → M | iRv (w (.inl ())) = (rv M a₀).val})) :=
    hpair.preimage_comp (Equiv.sumComm Unit (Fin n ⊕ Fin 0))
  have hex := hswap_pre.exists_of_finite
  have hset : (rawMixedSpace (M := M) n 0).preimage
      {p : Mixed M n 0 | p.1 ∈ fiberOverSet f (rvDisc (rv M a₀))} =
      {z : Fin n ⊕ Fin 0 → M | ∃ y : Unit → M,
        Sum.elim z y ∘ Equiv.sumComm Unit (Fin n ⊕ Fin 0) ∈
          familyCodes f ∩ {w | iRv (w (.inl ())) = (rv M a₀).val}} := by
    ext z
    rw [mem_mixedPreimage_iff]
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    have helim (y : Unit → M) :
        Sum.elim z y ∘ Equiv.sumComm Unit (Fin n ⊕ Fin 0) = Sum.elim y z := by
      funext k
      rcases k with _ | i <;> rfl
    constructor
    · rintro ⟨p, ⟨hpY, hrvp⟩, rfl⟩
      refine ⟨fun _ => (f ⟨p.1, hpY⟩).val, ?_⟩
      rw [helim]
      exact ⟨(mem_familyCodes_iff f (f ⟨p.1, hpY⟩) p).mpr ⟨hpY, rfl⟩,
        congrArg Subtype.val hrvp⟩
    · rintro ⟨y, h⟩
      rw [helim] at h
      obtain ⟨⟨x, hx, hfx⟩, hrvy⟩ := h
      refine ⟨(x.val, Fin.elim0), ⟨x.property, ?_⟩, ?_⟩
      · change rv M (f x) = rv M a₀
        apply Subtype.ext
        change iRv (f x).val = (rv M a₀).val
        rw [hfx]
        exact hrvy
      · funext k
        rcases k with i | j
        · exact hx i
        · exact j.elim0
  change A.Definable LRV ((rawMixedSpace (M := M) n 0).preimage _)
  rw [hset]
  exact hex

theorem rvDisc_mixedDefinable {A : Set M} {a₀ : VF M} (hu : (rv M a₀).val ∈ A) :
    (rawMixedSpace (M := M) 1 0).Definable A
      {p : Mixed M 1 0 | p.1 0 ∈ rvDisc (rv M a₀)} := by
  have hrv : A.DefinableFun LRV (fun z : Fin 1 ⊕ Fin 0 → M => iRv (z (.inl 0))) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (show A.DefinableMap LRV (fun z : Fin 1 ⊕ Fin 0 → M => ![z (.inl 0)]) from
        fun j => by fin_cases j; exact Set.DefinableFun.proj LRV)
  have hcu : A.DefinableFun LRV (fun _ : Fin 1 ⊕ Fin 0 → M => (rv M a₀).val) :=
    LRV.definableFun_const _ hu
  have hdom : A.Definable LRV (rawMixedSpace (M := M) 1 0).domain :=
    (rawMixedSpace (M := M) 1 0).definable_domain A
  have hset : (rawMixedSpace (M := M) 1 0).preimage
      {p : Mixed M 1 0 | p.1 0 ∈ rvDisc (rv M a₀)} =
      (rawMixedSpace (M := M) 1 0).domain ∩ {z : Fin 1 ⊕ Fin 0 → M | iRv (z (.inl 0)) = (rv M a₀).val} := by
    ext z
    rw [mem_mixedPreimage_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mixedValues_mem_domain p, congrArg Subtype.val hp⟩
    · rintro ⟨hd, heq⟩
      let p : Mixed M 1 0 := (rawMixedSpace (M := M) 1 0).decode ⟨z, hd⟩
      refine ⟨p, ?_, mixedValues_decode ⟨z, hd⟩⟩
      change rv M (p.1 0) = rv M a₀
      apply Subtype.ext
      have h0 : (p.1 0).val = z (.inl (0 : Fin 1)) :=
        congrFun (mixedValues_decode ⟨z, hd⟩) (.inl (0 : Fin 1))
      change iRv (p.1 0).val = (rv M a₀).val
      rw [h0]
      exact heq
  change A.Definable LRV ((rawMixedSpace (M := M) 1 0).preimage _)
  rw [hset]
  exact hdom.inter (hrv.ofPred_eq hcu)

/-! #### Step 1 of Lemma 3.27A: `S₀ = dcl(B ∪ {a₀})` is henselian, VF-generated, and `PaperGround` -/

/-- The generating set `B ∪ {a₀}` inside `M` (without constants for `S`). -/
def dclGenSet (B : Subfield (VF M)) (a₀ : VF M) : Set M :=
  insert a₀.val (vfFieldNames B)

/-- The substructure `S₀ = dcl(B ∪ {a₀})` in the ambient model `M`. -/
def dclSubstructure (P : PaperGround M) (B : Subfield (VF M)) (a₀ : VF M) :
    LRV.Substructure M :=
  definableClosureSubstructure P.canonical (dclGenSet B a₀)

theorem dclSubstructure_carrier (P : PaperGround M) (B : Subfield (VF M)) (a₀ : VF M) :
    (dclSubstructure P B a₀ : Set M) = definableClosure (dclGenSet B a₀) := rfl

theorem dclGenSet_subset_S (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) :
    dclGenSet B a₀ ⊆ (P.S : Set M) := by
  rintro x (rfl | ⟨b, hb, rfl⟩)
  · exact (P.B₀.mem_iff a₀).mp ha₀S
  · exact (P.B₀.mem_iff b).mp (hB hb)

/-- `S₀ = dcl(B ∪ {a₀}) ⊆ S`. -/
theorem dclSubstructure_le_S (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) :
    dclSubstructure P B a₀ ≤ P.S := by
  intro x hx
  have hsub : x ∈ definableClosure (P.S : Set M) :=
    definableClosure_mono (dclGenSet_subset_S P B hB a₀ ha₀S) hx
  change x ∈ (P.S : Set M)
  rw [← P.dcl_closed]
  exact hsub

/-- `dcl(S₀) = S₀`. -/
theorem dclSubstructure_dcl_closed (P : PaperGround M) (B : Subfield (VF M)) (a₀ : VF M) :
    definableClosure (dclSubstructure P B a₀ : Set M) = (dclSubstructure P B a₀ : Set M) :=
  definableClosure_idempotent (dclGenSet B a₀)

/-- The underlying VF-subfield `VF(S₀)` of `S₀ = dcl(B ∪ {a₀})`. -/
def dclField (B : Subfield (VF M)) (a₀ : VF M) : Subfield (VF M) :=
  vfDefinableClosureField (dclGenSet B a₀)

theorem mem_dclField_iff (P : PaperGround M) (B : Subfield (VF M)) (a₀ : VF M) (x : VF M) :
    x ∈ dclField B a₀ ↔ x.val ∈ (dclSubstructure P B a₀ : Set M) := by
  constructor
  · intro hx
    exact ⟨.vf, hx⟩
  · rintro ⟨σ, hx⟩
    cases σ with
    | vf => exact hx
    | rv => exact (TypedModelMap.not_rv_of_vf x.property hx.algebraic.sorted).elim

/-- `VFFieldBase` structure witnessing that `dclField B a₀` is the VF-part of `S₀`. -/
def dclFieldBase (P : PaperGround M) (B : Subfield (VF M)) (a₀ : VF M) :
    VFFieldBase (dclSubstructure P B a₀ : Set M) where
  field := dclField B a₀
  mem_iff := mem_dclField_iff P B a₀

theorem a₀_mem_dclField (B : Subfield (VF M)) (a₀ : VF M) :
    a₀ ∈ dclField B a₀ :=
  definableClosureAt_of_mem (Set.mem_insert a₀.val (vfFieldNames B)) a₀.property

theorem subfield_le_dclField (B : Subfield (VF M)) (a₀ : VF M) :
    B ≤ dclField B a₀ := fun b hb =>
  definableClosureAt_of_mem (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩) b.property

/-- `VF(S₀)` is a henselian valued field (from `dcl(S₀) = S₀`). -/
theorem dclField_henselian (P : PaperGround M) (B : Subfield (VF M)) (a₀ : VF M) :
    HenselianLocalRing (P.v.comap (dclField B a₀).subtype).valuationSubring :=
  DiamondIntegral.Section2.henselian_of_definableClosure_eq P.v P.hv
    (dclSubstructure P B a₀ : Set M) (dclFieldBase P B a₀)
    (dclSubstructure_dcl_closed P B a₀)

theorem dclField_nontrivial_val (P : PaperGround M) (B : Subfield (VF M))
    (a₀ : VF M) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1) :
    ∃ x : dclField B a₀, x ≠ 0 ∧ P.v x.val ≠ 1 :=
  ⟨⟨a₀, a₀_mem_dclField B a₀⟩, fun h => ha₀ne (congrArg Subtype.val h), ha₀v⟩

theorem dclField_nontrivial_gamma (P : PaperGround M) (B : Subfield (VF M))
    (a₀ : VF M) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1) :
    ∃ x : (dclField B a₀)ˣ, vfFieldGammaMap (dclField B a₀) x ≠ 1 := by
  let a' : dclField B a₀ := ⟨a₀, a₀_mem_dclField B a₀⟩
  have ha'ne : a' ≠ 0 := fun h => ha₀ne (congrArg Subtype.val h)
  refine ⟨Units.mk0 a' ha'ne, fun h1 => ha₀v ?_⟩
  have hval : Values.vrv (CanonicalRV.encodedRv a₀) = Values.vrv (CanonicalRV.encodedRv (1 : VF M)) := by
    have hv1 : (vfFieldGammaMap (dclField B a₀) (Units.mk0 a' ha'ne)).val =
        (1 : Values.Gamma (M := M)).val := congrArg Subtype.val h1
    simpa only [vfFieldGammaMap_val, Units.val_mk0, a', Values.gamma_val_one,
      Values.vf_value_one] using hv1
  have hveq : P.v a₀ = P.v (1 : VF M) := (vfValue_eq_iff P.v P.hv a₀ 1).mp hval
  simpa only [map_one] using hveq

/-- By Forey–Yin Lemma 2.11, the VF-generated substructure of `VF(S₀)` is definably closed,
and hence coincides with `S₀ = dcl(B ∪ {a₀})`. -/
theorem dclSubstructure_eq_vfFieldSubstructure (P : PaperGround M) (B : Subfield (VF M))
    (a₀ : VF M) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1) :
    dclSubstructure P B a₀ = vfFieldSubstructure P.canonical (dclField B a₀) := by
  let S₀gen := vfFieldSubstructure P.canonical (dclField B a₀)
  have hdcl_gen : definableClosure (S₀gen : Set M) = (S₀gen : Set M) :=
    (DiamondIntegral.Section2.lemma_2_11 P.v P.hv P.canonical P.h00 S₀gen
      (vfFieldSubstructureBase P.canonical (dclField B a₀))
      (dclField_nontrivial_val P B a₀ ha₀ne ha₀v)).mpr
      (dclField_henselian P B a₀)
  apply le_antisymm
  · intro x hx
    have hgen_sub : dclGenSet B a₀ ⊆ (S₀gen : Set M) := by
      rintro y (rfl | ⟨b, hb, rfl⟩)
      · exact (vfFieldCarrier_vf (dclField B a₀) a₀).mpr (a₀_mem_dclField B a₀)
      · exact (vfFieldCarrier_vf (dclField B a₀) b).mpr (subfield_le_dclField B a₀ hb)
    change x ∈ (S₀gen : Set M)
    rw [← hdcl_gen]
    exact definableClosure_mono hgen_sub hx
  · rw [RealGround.vfFieldSubstructure_eq_closure]
    rw [Substructure.closure_le]
    rintro x ⟨y, hy, rfl⟩
    exact (mem_dclField_iff P B a₀ y).mp hy

theorem dclField_small (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) :
    Cardinal.mk (dclField B a₀) < P.κ := by
  let incl : dclField B a₀ → P.S := fun x =>
    ⟨x.val.val, dclSubstructure_le_S P B hB a₀ ha₀S ((mem_dclField_iff P B a₀ x.val).mp x.property)⟩
  have hinj : Function.Injective incl := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : P.S => z.val) h))
  exact (Cardinal.mk_le_of_injective hinj).trans_lt P.hsmall

/-- `S₀ = dcl(B ∪ {a₀})` as a `PaperGround M`, so Theorem 2.4 holds with `S₀` as parameter space. -/
def dclPaperGround (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1) :
    PaperGround M where
  context := vfFieldContext P.context P.canonical (dclField B a₀)
    (dclField_small P B hB a₀ ha₀S) (dclField_nontrivial_gamma P B a₀ ha₀ne ha₀v)
  gamma_eq := rfl
  canonical := P.canonical
  G := P.G
  gOrder := P.gOrder
  valued := P.valued
  hv := P.hv
  dcl_closed := by
    change definableClosure (vfFieldSubstructure P.canonical (dclField B a₀) : Set M) =
      (vfFieldSubstructure P.canonical (dclField B a₀) : Set M)
    rw [← dclSubstructure_eq_vfFieldSubstructure P B a₀ ha₀ne ha₀v]
    exact dclSubstructure_dcl_closed P B a₀

theorem dclPaperGround_S_eq (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1) :
    (dclPaperGround P B hB a₀ ha₀S ha₀ne ha₀v).S = dclSubstructure P B a₀ :=
  (dclSubstructure_eq_vfFieldSubstructure P B a₀ ha₀ne ha₀v).symm

/-! #### Step 2 of Lemma 3.27A: pure `RV(S₀)` parameters via QE (Yin Remark 2.27) -/

/-- The `RV`-part `RV(S₀) = {x ∈ S₀ | iRV x}` of an `LRV`-substructure `S₀`. -/
def rvSubSet (S₀ : LRV.Substructure M) : Set M :=
  {x : M | x ∈ S₀ ∧ iRV x}

/-- Language homomorphism embedding `RVBase[[SubRV S₀]]` into `LRV[[rvSubSet S₀]]`. -/
def rvBaseToLRV (S₀ : LRV.Substructure M) :
    RVBase[[SubRV (S₀ : Set M)]] →ᴸ LRV[[rvSubSet S₀]] where
  onFunction {n} f :=
    match f with
    | Sum.inl g => Sum.inl g.val
    | Sum.inr c =>
      match n with
      | 0 => Sum.inr ⟨c.val.val, c.property, c.val.property⟩
      | _ + 1 => isEmptyElim c
  onRelation {_} r :=
    match r with
    | Sum.inl g => Sum.inl g.val
    | Sum.inr c => isEmptyElim c

theorem rvBaseToLRV_realize_term (S₀ : LRV.Substructure M) {α : Type}
    (t : (RVBase[[SubRV (S₀ : Set M)]]).Term α) (u : α → RVInfinity M) :
    ((rvBaseToLRV S₀).onTerm t).realize (fun i => (u i).val) =
      (@Term.realize _ _ (ambientWithParameters S₀) _ u t).val := by
  induction t with
  | var i => rfl
  | @func n f ts ih =>
    cases f with
    | inl g =>
      change Structure.funMap (L := LRV) g.val
        (fun i => ((rvBaseToLRV S₀).onTerm (ts i)).realize (fun j => (u j).val)) =
        Structure.funMap (L := LRV) g.val
        (fun i => (@Term.realize _ _ (ambientWithParameters S₀) _ u (ts i)).val)
      congr 1
      exact funext ih
    | inr c =>
      cases n with
      | zero => rfl
      | succ k => exact isEmptyElim c

theorem rvBaseToLRV_realize_qf (S₀ : LRV.Substructure M) {α : Type} {k : ℕ}
    (φ : (RVBase[[SubRV (S₀ : Set M)]]).BoundedFormula α k) (hqf : φ.IsQF)
    (u : α → RVInfinity M) (xs : Fin k → RVInfinity M) :
    ((rvBaseToLRV S₀).onBoundedFormula φ).Realize (fun i => (u i).val) (fun i => (xs i).val) ↔
      @BoundedFormula.Realize _ _ (ambientWithParameters S₀) _ _ φ u xs := by
  induction hqf with
  | falsum => exact Iff.rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      have he1 := rvBaseToLRV_realize_term S₀ t₁ (Sum.elim u xs)
      have he2 := rvBaseToLRV_realize_term S₀ t₂ (Sum.elim u xs)
      have helim : (fun i => (Sum.elim u xs i).val) = Sum.elim (fun i => (u i).val) (fun i => (xs i).val) := by
        funext i; cases i <;> rfl
      rw [helim] at he1 he2
      change (((rvBaseToLRV S₀).onTerm t₁).realize (Sum.elim (fun i => (u i).val) (fun i => (xs i).val)) =
          ((rvBaseToLRV S₀).onTerm t₂).realize (Sum.elim (fun i => (u i).val) (fun i => (xs i).val))) ↔
        (@Term.realize _ _ (ambientWithParameters S₀) _ (Sum.elim u xs) t₁ =
          @Term.realize _ _ (ambientWithParameters S₀) _ (Sum.elim u xs) t₂)
      rw [he1, he2, Subtype.val_inj]
    | rel r ts =>
      cases r with
      | inl g =>
        have helim : (fun i => (Sum.elim u xs i).val) = Sum.elim (fun i => (u i).val) (fun i => (xs i).val) := by
          funext i; cases i <;> rfl
        have hts : (fun i => ((rvBaseToLRV S₀).onTerm (ts i)).realize
            (Sum.elim (fun j => (u j).val) (fun j => (xs j).val))) =
            (fun i => (@Term.realize _ _ (ambientWithParameters S₀) _ (Sum.elim u xs) (ts i)).val) := by
          funext i
          rw [← helim]
          exact rvBaseToLRV_realize_term S₀ (ts i) (Sum.elim u xs)
        change Structure.RelMap (L := LRV) g.val
            (fun i => ((rvBaseToLRV S₀).onTerm (ts i)).realize
              (Sum.elim (fun j => (u j).val) (fun j => (xs j).val))) ↔
          Structure.RelMap (L := LRV) g.val
            (fun i => (@Term.realize _ _ (ambientWithParameters S₀) _ (Sum.elim u xs) (ts i)).val)
        rw [hts]
      | inr c => exact isEmptyElim c
  | imp _ _ ih1 ih2 =>
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_imp]
    exact imp_congr ih1 ih2

/-- **Yin [*T-convex I*, Remark 2.27] (pure RV parameters via QE)**:
Every `S₀`-definable subset of `RV^q` (for an `LRV`-substructure `S₀`) is definable in `LRV`
with parameters from `RV(S₀)` alone. -/
theorem rvSet_definable_over_rvSubSet (hc : CanonicalStructure.IsCanonical (M := M))
    (S₀ : LRV.Substructure M) {q : ℕ} (U : Set (Fin q → RVInfinity M))
    (hU : (S₀ : Set M).Definable LRV (RawRVSet U)) :
    (rvSubSet S₀).Definable LRV (RawRVSet U) := by
  have hU_raw : RawDefinable (S₀ : Set M) (RawRVSet U) := by
    change @Set.Definable M (S₀ : Set M) LRV (CanonicalStructure.normalize (M := M)) _ (RawRVSet U)
    rw [SpecialTransformations.Section4.canonical_normalize_eq hc]
    exact hU
  obtain ⟨χ, hχqf, hχ⟩ := rvQFDefinitions_of_acvf S₀ q U hU_raw
  have hχdef : (rvSubSet S₀).Definable LRV
      (Set.ofPred ((rvBaseToLRV S₀).onFormula χ).Realize) := ⟨(rvBaseToLRV S₀).onFormula χ, rfl⟩
  have hsort : (rvSubSet S₀).Definable LRV {z : Fin q → M | ∀ i, iRV (z i)} :=
    sorted_definable (rvSubSet S₀) (fun _ => .rv)
  have hset : RawRVSet U =
      {z : Fin q → M | ∀ i, iRV (z i)} ∩ Set.ofPred ((rvBaseToLRV S₀).onFormula χ).Realize := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, RawRVSet]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun i => (u i).property, ?_⟩
      have hiff := rvBaseToLRV_realize_qf S₀ χ hχqf u Fin.elim0
      have he1 : (fun i : Fin 0 => (Fin.elim0 i : RVInfinity M).val) = (default : Fin 0 → M) :=
        Subsingleton.elim _ _
      have he2 : (Fin.elim0 : Fin 0 → RVInfinity M) = (default : Fin 0 → RVInfinity M) :=
        Subsingleton.elim _ _
      rw [he1, he2] at hiff
      exact hiff.mpr ((hχ u).mp hu)
    · rintro ⟨hz, hreal⟩
      let u : Fin q → RVInfinity M := fun i => ⟨z i, hz i⟩
      have hreal' : @Formula.Realize _ _ (ambientWithParameters S₀) _ χ u := by
        have hiff := rvBaseToLRV_realize_qf S₀ χ hχqf u Fin.elim0
        have he1 : (fun i : Fin 0 => (Fin.elim0 i : RVInfinity M).val) = (default : Fin 0 → M) :=
          Subsingleton.elim _ _
        have he2 : (Fin.elim0 : Fin 0 → RVInfinity M) = (default : Fin 0 → RVInfinity M) :=
          Subsingleton.elim _ _
        rw [he1, he2] at hiff
        exact hiff.mp hreal
      exact ⟨u, (hχ u).mpr hreal', rfl⟩
  rw [hset]
  exact hsort.inter hχdef

/-- For any `U : SpecialTransformations.Section5.GammaRVObject ⟨S₀, ∅⟩ k` over a substructure `S₀`,
the code set of its lift `𝕃 U` in `rawMixedSpace k (rvObjectArity U.object)` is definable with
parameters from `RV(S₀)` alone. -/
theorem gammaRVObject_lift_definable_over_rvSubSet
    (hc : CanonicalStructure.IsCanonical (M := M))
    (S₀ : LRV.Substructure M) {k : ℕ}
    (U : SpecialTransformations.Section5.GammaRVObject (M := M) ⟨(S₀ : Set M), ∅⟩ k) :
    (rvSubSet S₀).Definable LRV
      ((rawMixedSpace (M := M) k (SpecialTransformations.Section5.rvObjectArity U.object)).preimage
        U.lift) := by
  let l := SpecialTransformations.Section5.rvObjectArity U.object
  let W : Set (Fin (l + k) → RVInfinity M) :=
    {w | ∃ u : SpecialTransformations.Section5.rvObjectDomain U.object,
      u.val = (fun j => w (Fin.castAdd k j)) ∧
      gammaVolumeValue U u = (fun i => w (Fin.natAdd l i))}
  have hW_S₀ : (S₀ : Set M).Definable LRV (RawRVSet W) := by
    have hvg := U.volume_graph
    unfold SpecialTransformations.Section5.GammaGraphDefinable at hvg
    have hraw := (DiamondIntegral.Section5.emptyGamma_sorted_definable_iff hc (S₀ : Set M) _ _).mp hvg
    let idxMap : Fin ((0 + l) + (0 + k)) → Fin (l + k) :=
      Fin.addCases
        (Fin.addCases Fin.elim0 (fun j => Fin.castAdd k j))
        (Fin.addCases Fin.elim0 (fun i => Fin.natAdd l i))
    have hW_eq : RawRVSet W =
        (fun z : Fin (l + k) → M => z ∘ idxMap) ⁻¹'
          {z | ∃ (p : SpecialTransformations.Section5.Point (M := M) 0 l)
            (q : SpecialTransformations.Section5.Point (M := M) 0 k),
            (∃ x : SpecialTransformations.Section5.rvObjectDomain U.object,
              x.val = p.2 ∧ (SpecialTransformations.Section5.rvObjectVolume U.object x).val = q.2) ∧
            Fin.append (SpecialTransformations.Section5.gammaPointCode p)
              (SpecialTransformations.Section5.gammaPointCode q) = z} := by
      ext z
      simp only [RawRVSet, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨u, hu, hvol⟩, rfl⟩
        refine ⟨(Fin.elim0, fun j => w (Fin.castAdd k j)), (Fin.elim0, fun i => w (Fin.natAdd l i)),
          ⟨u, hu, hvol⟩, ?_⟩
        funext idx
        refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
        · simp only [Fin.append_left, SpecialTransformations.Section5.gammaPointCode,
            Function.comp_apply, idxMap, Fin.addCases_left]
          refine Fin.addCases (fun c => c.elim0) (fun j => ?_) a
          simp only [Fin.append_right, Fin.addCases_right]
        · simp only [Fin.append_right, SpecialTransformations.Section5.gammaPointCode,
            Function.comp_apply, idxMap, Fin.addCases_right]
          refine Fin.addCases (fun c => c.elim0) (fun i => ?_) b
          simp only [Fin.append_right, Fin.addCases_right]
      · rintro ⟨p, q, ⟨u, hu, hvol⟩, heq⟩
        have hz_left : ∀ j : Fin l, z (Fin.castAdd k j) = (p.2 j).val := fun j => by
          have h := congrFun heq (Fin.castAdd (0 + k) (Fin.natAdd 0 j))
          simp only [Fin.append_left, Fin.append_right, Function.comp_apply, idxMap,
            Fin.addCases_left, Fin.addCases_right,
            SpecialTransformations.Section5.gammaPointCode] at h
          exact h.symm
        have hz_right : ∀ i : Fin k, z (Fin.natAdd l i) = (q.2 i).val := fun i => by
          have h := congrFun heq (Fin.natAdd (0 + l) (Fin.natAdd 0 i))
          simp only [Fin.append_right, Function.comp_apply, idxMap,
            Fin.addCases_right,
            SpecialTransformations.Section5.gammaPointCode] at h
          exact h.symm
        let w : Fin (l + k) → RVInfinity M := Fin.append p.2 q.2
        refine ⟨w, ⟨u, ?_, ?_⟩, ?_⟩
        · rw [hu]
          funext j
          simp [w]
        · have hvol' : gammaVolumeValue U u =
              (SpecialTransformations.Section5.rvObjectVolume U.object u).val := rfl
          rw [hvol', hvol]
          funext i
          simp [w]
        · funext idx
          refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
          · simp only [w, Fin.append_left, hz_left]
          · simp only [w, Fin.append_right, hz_right]
    rw [hW_eq]
    exact hraw.1.preimage_comp idxMap
  have hW_rv : (rvSubSet S₀).Definable LRV (RawRVSet W) :=
    rvSet_definable_over_rvSubSet hc S₀ W hW_S₀
  have hdom : (rvSubSet S₀).Definable LRV (rawMixedSpace (M := M) k l).domain :=
    (rawMixedSpace (M := M) k l).definable_domain (rvSubSet S₀)
  let F : (Fin k ⊕ Fin l → M) → (Fin (l + k) → M) := fun z =>
    Fin.append (fun j => z (.inr j)) (fun i => iRv (z (.inl i)))
  have hF : (rvSubSet S₀).DefinableMap LRV F := by
    intro idx
    refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
    · have hf_eq : (fun z : Fin k ⊕ Fin l → M => F z (Fin.castAdd k j)) =
          (fun z : Fin k ⊕ Fin l → M => z (.inr j)) := funext fun z => Fin.append_left _ _ j
      rw [hf_eq]
      exact Set.DefinableFun.proj LRV
    · have hf_eq : (fun z : Fin k ⊕ Fin l → M => F z (Fin.natAdd l i)) =
          (fun z : Fin k ⊕ Fin l → M => iRv (z (.inl i))) := funext fun z => Fin.append_right _ _ i
      rw [hf_eq]
      exact (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
        (show (rvSubSet S₀).DefinableMap LRV (fun z : Fin k ⊕ Fin l → M => ![z (.inl i)]) from
          fun m => by fin_cases m; exact Set.DefinableFun.proj LRV)
  have hset : (rawMixedSpace (M := M) k l).preimage U.lift =
      (rawMixedSpace (M := M) k l).domain ∩ (F ⁻¹' RawRVSet W) := by
    ext z
    rw [mem_mixedPreimage_iff]
    simp only [Set.mem_inter_iff, Set.mem_preimage, RawRVSet]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨mixedValues_mem_domain p, ?_⟩
      obtain ⟨u, hu, hvol⟩ := volume_of_lift U ⟨p, hp⟩
      refine ⟨Fin.append p.2 (fun i => rv M (p.1 i)), ⟨u, ?_, ?_⟩, ?_⟩
      · rw [hu]; funext j; simp
      · rw [hvol]; funext i
        simp only [Fin.append_right, rv, SpecialTransformations.Section5.rv]
        exact Subtype.ext rfl
      · funext idx
        refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
        · simp only [Fin.append_left, F, mixedValues, Sum.elim_inr]; rfl
        · simp only [Fin.append_right, F, mixedValues, Sum.elim_inl, rv]; rfl
    · rintro ⟨hd, w, ⟨u, hu, hvol⟩, hwF⟩
      let p : Mixed M k l := (rawMixedSpace (M := M) k l).decode ⟨z, hd⟩
      refine ⟨p, ?_, mixedValues_decode ⟨z, hd⟩⟩
      have hpz : mixedValues p = z := mixedValues_decode ⟨z, hd⟩
      apply mem_lift_of_volume U p u
      · rw [hu]
        funext j
        apply Subtype.ext
        have h := congrFun hwF (Fin.castAdd k j)
        have h2 : (p.2 j).val = z (.inr j) := congrFun hpz (.inr j)
        dsimp only [F] at h
        rw [Fin.append_left] at h
        exact h.trans h2.symm
      · rw [hvol]
        funext i
        apply Subtype.ext
        have h := congrFun hwF (Fin.natAdd l i)
        have h2 : (p.1 i).val = z (.inl i) := congrFun hpz (.inl i)
        dsimp only [F] at h
        rw [Fin.append_right] at h
        change (w (Fin.natAdd l i)).val = iRv (p.1 i).val
        rw [h2]
        exact h
  rw [hset]
  exact hdom.inter (hW_rv.preimage_map hF)

/-! #### Step 3 of Lemma 3.27A: Lifting `f⁻¹(a₀)` over `S₀` and transporting along `u^♯` -/

/-- Index equivalence between `Fin (n + m)` and `Fin n ⊕ Fin m`. -/
def gammaPointToMixedEquiv (n m : ℕ) : Fin (n + m) ≃ Fin n ⊕ Fin m :=
  finSumFinEquiv.symm

omit hM in
theorem gammaPointCode_eq_mixedValues_comp {n m : ℕ}
    (p : SpecialTransformations.Section5.Point (M := M) n m) :
    SpecialTransformations.Section5.gammaPointCode p = mixedValues p ∘ gammaPointToMixedEquiv n m := by
  funext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · simp only [SpecialTransformations.Section5.gammaPointCode, gammaPointToMixedEquiv,
      Fin.append_left, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, mixedValues,
      Sum.elim_inl]
    rfl
  · simp only [SpecialTransformations.Section5.gammaPointCode, gammaPointToMixedEquiv,
      Fin.append_right, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, mixedValues,
      Sum.elim_inr]
    rfl

/-- Convert a `GammaIso ⟨S, ∅⟩` graph to `S.Definable LRV` on `rawMixedSpace` codes. -/
theorem gammaIso_graph_definable (hc : CanonicalStructure.IsCanonical (M := M))
    {S : Set M} {n m u w : ℕ}
    {A : Set (SpecialTransformations.Section5.Point (M := M) n m)}
    {C : Set (SpecialTransformations.Section5.Point (M := M) u w)}
    (e : SpecialTransformations.Section5.GammaIso (M := M) ⟨S, ∅⟩ A C) :
    S.Definable LRV
      (((rawMixedSpace (M := M) n m).prod (rawMixedSpace (M := M) u w)).preimage
        {z | ∃ a : A, a.val = z.1 ∧ (e.equiv a).val = z.2}) := by
  have hg := e.graph
  unfold SpecialTransformations.Section5.GammaGraphDefinable at hg
  have hraw := (DiamondIntegral.Section5.emptyGamma_sorted_definable_iff hc S _ _).mp hg
  let idx : Fin ((n + m) + (u + w)) → (Fin n ⊕ Fin m) ⊕ (Fin u ⊕ Fin w) :=
    fun k => Fin.addCases (fun a => .inl (gammaPointToMixedEquiv n m a))
      (fun b => .inr (gammaPointToMixedEquiv u w b)) k
  have hset : ((rawMixedSpace (M := M) n m).prod (rawMixedSpace (M := M) u w)).preimage
      {z | ∃ a : A, a.val = z.1 ∧ (e.equiv a).val = z.2} =
      (fun c : (Fin n ⊕ Fin m) ⊕ (Fin u ⊕ Fin w) → M => c ∘ idx) ⁻¹'
        {z | ∃ p q, (∃ a : A, a.val = p ∧ (e.equiv a).val = q) ∧
          Fin.append (SpecialTransformations.Section5.gammaPointCode p)
            (SpecialTransformations.Section5.gammaPointCode q) = z} := by
    ext c
    rw [← Sum.elim_comp_inl_inr c, mem_mixedProdPreimage_iff]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, q, ⟨a, rfl, hq⟩, hp, hqm⟩
      have hq' : (e.equiv a).val = q := hq
      refine ⟨a.val, (e.equiv a).val, ⟨a, rfl, rfl⟩, ?_⟩
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left, Function.comp_apply, idx, Fin.addCases_left]
        rw [gammaPointCode_eq_mixedValues_comp, Function.comp_apply, hp]
        rfl
      · simp only [Fin.append_right, Function.comp_apply, idx, Fin.addCases_right]
        rw [gammaPointCode_eq_mixedValues_comp, Function.comp_apply, hq', hqm]
        rfl
    · rintro ⟨p, q, ⟨a, rfl, hq⟩, heq⟩
      have hq' : (e.equiv a).val = q := hq
      refine ⟨a.val, (e.equiv a).val, ⟨a, rfl, rfl⟩, ?_, ?_⟩
      · funext k
        have hk := congrFun heq (Fin.castAdd (u + w) ((gammaPointToMixedEquiv n m).symm k))
        simp only [Fin.append_left, Function.comp_apply, idx, Fin.addCases_left,
          Equiv.apply_symm_apply, Sum.elim_inl] at hk
        rw [gammaPointCode_eq_mixedValues_comp, Function.comp_apply, Equiv.apply_symm_apply] at hk
        exact hk
      · funext k
        have hk := congrFun heq (Fin.natAdd (n + m) ((gammaPointToMixedEquiv u w).symm k))
        simp only [Fin.append_right, Function.comp_apply, idx, Fin.addCases_right,
          Equiv.apply_symm_apply, Sum.elim_inr] at hk
        rw [gammaPointCode_eq_mixedValues_comp, Function.comp_apply, Equiv.apply_symm_apply] at hk
        change mixedValues (e.equiv a).val k = c (.inr k)
        rw [hq']
        exact hk
  rw [hset]
  exact hraw.1.preimage_comp idx

/-- Main construction for Lemma 3.27A: produces an `S`-definable bijection
`Φ : f⁻¹(u^♯) ≃ u^♯ × f⁻¹(a₀)` whose first coordinate is `f`, following the paper's proof
step-by-step via `S₀ = dcl(B ∪ {a₀})`, Theorem 2.4 (`corollary_5_7_finite_gamma`),
pure-`RV(S₀)` definability of `U`, and transport via condition (ii). -/
theorem build_fiberDisc_bijection (P : PaperGround M)
    (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hf : VFFunDefinableOver (vfFieldNames B) f)
    (hii : FiberDiscConditionII B a₀) :
    ∃ Φ : fiberOverSet f (rvDisc (rv M a₀)) ≃ (rvDisc (rv M a₀) × fiberOver f a₀),
      (∀ x, (Φ x).1.val = f ⟨x.val, x.property.1⟩) ∧
      (vfFieldNames B ∪ rvSubSet (dclSubstructure P B a₀) ∪ {a₀.val}).Definable LRV
        {w : Fin n ⊕ (Fin 1 ⊕ Fin n) → M |
          ∃ x : fiberOverSet f (rvDisc (rv M a₀)),
            (∀ i, (x.val i).val = w (.inl i)) ∧
            ((Φ x).1.val).val = w (.inr (.inl 0)) ∧
            (∀ i, ((Φ x).2.val i).val = w (.inr (.inr i)))} := by
  -- Step 1: `S₀ = dcl(B ∪ {a₀})` is henselian, VF-generated, definably closed, with nontrivial `Γ`.
  let S₀ := dclSubstructure P B a₀
  let P₀ := dclPaperGround P B hB a₀ ha₀S ha₀ne ha₀v
  have hS₀_eq : (P₀.S : Set M) = (S₀ : Set M) :=
    congrArg SetLike.coe (dclPaperGround_S_eq P B hB a₀ ha₀S ha₀ne ha₀v)
  let B₀ : Base (M := M) := ⟨(S₀ : Set M), ∅⟩
  -- Step 2: `F₀ = f⁻¹(a₀)` as a `Point n 0` set definable over `B₀`, of VF-dim ≤ `n`.
  let F₀ : Set (SpecialTransformations.Section5.Point (M := M) n 0) :=
    {p | p.1 ∈ fiberOver f a₀}
  have ha₀_S₀ : a₀.val ∈ (S₀ : Set M) :=
    subset_definableClosure (dclGenSet B a₀) (Set.mem_insert _ _)
  have hB_S₀ : vfFieldNames B ⊆ (S₀ : Set M) :=
    (Set.subset_insert _ _).trans (subset_definableClosure (dclGenSet B a₀))
  have hF₀_raw : (S₀ : Set M).Definable LRV ((rawMixedSpace (M := M) n 0).preimage F₀) :=
    fiberPoint_mixedDefinable f (vfFunDefinableOver_mono hB_S₀ hf) ha₀_S₀
  have hF₀_def : SpecialTransformations.Section5.GammaSetDefinable B₀ F₀ := by
    unfold SpecialTransformations.Section5.GammaSetDefinable
    apply (DiamondIntegral.Section5.emptyGamma_sorted_definable_iff P.canonical (S₀ : Set M) _ _).mpr
    refine ⟨?_, ?_⟩
    · have heq : SpecialTransformations.Section5.gammaPointCode '' F₀ =
          (fun z : Fin (n + 0) → M => z ∘ (gammaPointToMixedEquiv n 0).symm) ⁻¹'
            ((rawMixedSpace (M := M) n 0).preimage F₀) := by
        ext z
        simp only [Set.mem_image, Set.mem_preimage]
        rw [mem_mixedPreimage_iff]
        constructor
        · rintro ⟨p, hp, rfl⟩
          refine ⟨p, hp, ?_⟩
          funext k
          rw [Function.comp_apply, gammaPointCode_eq_mixedValues_comp, Function.comp_apply,
            Equiv.apply_symm_apply]
        · rintro ⟨p, hp, hpeq⟩
          refine ⟨p, hp, ?_⟩
          rw [gammaPointCode_eq_mixedValues_comp, hpeq]
          funext k
          simp
      rw [heq]
      exact hF₀_raw.preimage_comp _
    · rintro z ⟨p, _, rfl⟩ k
      refine Fin.addCases (fun i => ?_) (fun j => j.elim0) k
      simp only [SpecialTransformations.Section5.gammaPointSort,
        SpecialTransformations.Section5.gammaPointCode, Fin.append_left, sortEval]
      exact (p.1 i).property
  have hF₀_dim : SpecialTransformations.Section5.GammaHasVFDimLE B₀ F₀ n :=
    (Classical.choice (SpecialTransformations.Section5.GammaIso.refl hF₀_def)).dimension_le
  have hF₀_fin : ∀ x : Fin n → VF M, {t : Fin 0 → RVInfinity M | (x, t) ∈ F₀}.Finite :=
    fun _ => Set.toFinite _
  -- Step 3: Apply the lifting theorem (Theorem 2.4 / Corollary 5.7) over `S₀`.
  have hS₀_small : Cardinal.mk (S₀ : Set M) < P.κ := by
    rw [← hS₀_eq]
    exact P₀.hsmall
  obtain ⟨U, ⟨e⟩⟩ := SpecialTransformations.Section5.Paper.corollary_5_7_finite_gamma
    P.hκ.le P.hs P.h00 B₀ hS₀_small (dclFieldBase P B a₀) F₀ hF₀_def hF₀_dim hF₀_fin
  let l : ℕ := SpecialTransformations.Section5.rvObjectArity U.object
  -- Step 4: Eliminate `S₀ = dcl(B ∪ {a₀})` parameters from `Graph(e)` and extract `a₀` into a variable.
  let Gcode : Set ((Fin n ⊕ Fin 0) ⊕ (Fin n ⊕ Fin l) → M) :=
    ((rawMixedSpace (M := M) n 0).prod (rawMixedSpace (M := M) n l)).preimage
      {z | ∃ a : F₀, a.val = z.1 ∧ (e.equiv a).val = z.2}
  have hGcode_S₀ : (S₀ : Set M).Definable LRV Gcode :=
    gammaIso_graph_definable P.canonical e
  have hGcode_gen : (dclGenSet B a₀).Definable LRV Gcode := by
    let idxEquiv : Fin ((n + 0) + (n + l)) ≃ ((Fin n ⊕ Fin 0) ⊕ (Fin n ⊕ Fin l)) :=
      (finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)
    have hfin : (S₀ : Set M).Definable LRV
        ((fun w : Fin ((n + 0) + (n + l)) → M => w ∘ idxEquiv.symm) ⁻¹' Gcode) :=
      hGcode_S₀.preimage_comp idxEquiv.symm
    have helim := SpecialTransformations.DefinableConstants.eliminate_parameters
      ((fun w : Fin ((n + 0) + (n + l)) → M => w ∘ idxEquiv.symm) ⁻¹' Gcode)
      (fun b hb => (mem_definableClosure_iff_raw P.canonical (dclGenSet B a₀) b).mp hb)
      hfin
    have hback := helim.preimage_comp idxEquiv
    have hset : Gcode =
        (fun w : ((Fin n ⊕ Fin 0) ⊕ (Fin n ⊕ Fin l)) → M => w ∘ idxEquiv) ⁻¹'
          ((fun w : Fin ((n + 0) + (n + l)) → M => w ∘ idxEquiv.symm) ⁻¹' Gcode) := by
      ext w
      simp only [Set.mem_preimage]
      have hcomp : (w ∘ idxEquiv) ∘ idxEquiv.symm = w := by
        funext k; simp
      rw [hcomp]
    rw [hset]
    exact hback
  obtain ⟨SG, hSG_B, hSG_iff⟩ :=
    definable_extract_param (L := LRV) (subset_refl (dclGenSet B a₀)) hGcode_gen
  -- Step 5: `𝕃 U` is definable with parameters from `RV(S₀)` alone (by QE / Yin Remark 2.27).
  let Ycode : Set (Fin n ⊕ Fin l → M) :=
    (rawMixedSpace (M := M) n l).preimage U.toGammaRVObject.lift
  have hYcode_rv : (rvSubSet S₀).Definable LRV Ycode :=
    gammaRVObject_lift_definable_over_rvSubSet P.canonical S₀ U.toGammaRVObject
  let SY : Set (Unit ⊕ (Fin n ⊕ Fin l) → M) :=
    (fun w : Unit ⊕ (Fin n ⊕ Fin l) → M => w ∘ Sum.inr) ⁻¹' Ycode
  have hSY_rv : (rvSubSet S₀).Definable LRV SY :=
    hYcode_rv.preimage_comp Sum.inr
  -- Step 6: The formula `θ(z)` with parameters in `B ∪ RV(S₀)` saying `SG_z` is a bijection `f⁻¹(z) → 𝕃 U`.
  let PBRV₀ : Set M := vfFieldNames B ∪ rvSubSet S₀
  let Good : Set (Unit → M) :=
    {z | BijGraph (fibre (familyCodes f) z) (fibre SY z) (fibre SG z)}
  have hGood_def : PBRV₀.Definable LRV Good :=
    bijGraph_definable
      ((familyCodes_definable f hf).mono Set.subset_union_left)
      (hSY_rv.mono Set.subset_union_right)
      (hSG_B.mono Set.subset_union_left)
  have hGcode_bij : BijGraph ((rawMixedSpace (M := M) n 0).preimage F₀) Ycode Gcode := by
    have hG : ∀ (x : Fin n ⊕ Fin 0 → M) (y : Fin n ⊕ Fin l → M),
        Sum.elim x y ∈ Gcode ↔ ∃ a : F₀, mixedValues a.val = x ∧ mixedValues (e.equiv a).val = y := by
      intro x y
      refine (mem_mixedProdPreimage_iff _ x y).trans ?_
      constructor
      · rintro ⟨p, q, ⟨a, rfl, hq⟩, hx, hy⟩
        exact ⟨a, hx, (congrArg mixedValues hq).trans hy⟩
      · rintro ⟨a, hx, hy⟩
        exact ⟨a.val, (e.equiv a).val, ⟨a, rfl, rfl⟩, hx, hy⟩
    rw [bijGraph_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      obtain ⟨a, rfl, rfl⟩ := (hG x y).mp h
      exact ⟨(mem_mixedPreimage_iff _ _).mpr ⟨a.val, a.property, rfl⟩,
        (mem_mixedPreimage_iff _ _).mpr ⟨(e.equiv a).val, (e.equiv a).property, rfl⟩⟩
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := (mem_mixedPreimage_iff _ _).mp hx
      exact ⟨_, (hG _ _).mpr ⟨⟨p, hp⟩, rfl, rfl⟩⟩
    · intro x y y' h1 h2
      obtain ⟨a, rfl, rfl⟩ := (hG x y).mp h1
      obtain ⟨a', ha', rfl⟩ := (hG _ y').mp h2
      have haa : a' = a := Subtype.ext (mixedValues_injective ha')
      rw [haa]
    · intro y hy
      obtain ⟨q, hq, rfl⟩ := (mem_mixedPreimage_iff _ _).mp hy
      obtain ⟨a, ha⟩ := e.equiv.surjective ⟨q, hq⟩
      exact ⟨_, (hG _ _).mpr ⟨a, rfl, by rw [ha]⟩⟩
    · intro x x' y h1 h2
      obtain ⟨a, rfl, rfl⟩ := (hG x y).mp h1
      obtain ⟨a', rfl, hy'⟩ := (hG x' _).mp h2
      have haa : a' = a := e.equiv.injective (Subtype.ext (mixedValues_injective hy'))
      rw [haa]
  have hGood_a₀ : (fun _ : Unit => a₀.val) ∈ Good := by
    change BijGraph _ _ _
    have h1 : fibre (familyCodes f) (fun _ : Unit => a₀.val) =
        (rawMixedSpace (M := M) n 0).preimage F₀ := fibre_familyCodes f a₀
    have h2 : fibre SY (fun _ : Unit => a₀.val) = Ycode := by
      ext z; simp [fibre, SY]
    have h3 : fibre SG (fun _ : Unit => a₀.val) = Gcode := by
      ext z; exact (hSG_iff z).symm
    rw [h1, h2, h3]
    exact hGcode_bij
  -- Step 7: Transport `Good` from `a₀` to every `a ∈ rvDisc (rv M a₀)` via condition (ii).
  have hPBRV₀_sub : PBRV₀ ⊆ (vfFieldNames B ∪ {x : M | iRV x} : Set M) :=
    Set.union_subset_union_right _ (fun _ h => h.2)
  have hGood1 : (vfFieldNames B ∪ {x : M | iRV x} : Set M).Definable LRV
      {z : Fin 1 → M | (fun _ : Unit => z 0) ∈ Good} :=
    (hGood_def.mono hPBRV₀_sub).preimage_comp (fun _ : Unit => (0 : Fin 1))
  obtain ⟨θ, hθ⟩ := hGood1
  have hGood_all : ∀ a : VF M, rv M a = rv M a₀ →
      BijGraph ((rawMixedSpace (M := M) n 0).preimage {p : Mixed M n 0 | p.1 ∈ fiberOver f a})
        Ycode (fibre SG (fun _ : Unit => a.val)) := by
    intro a ha
    have hθa₀ : θ.Realize ![a₀.val] := by
      have hm : (![a₀.val] : Fin 1 → M) ∈ {z : Fin 1 → M | (fun _ : Unit => z 0) ∈ Good} := hGood_a₀
      rw [hθ] at hm
      exact hm
    have hθa : θ.Realize ![a.val] := hii θ hθa₀ a ha
    have hma : (![a.val] : Fin 1 → M) ∈ {z : Fin 1 → M | (fun _ : Unit => z 0) ∈ Good} := by
      rw [hθ]; exact hθa
    have hga : (fun _ : Unit => a.val) ∈ Good := hma
    change BijGraph _ _ _ at hga
    have h1 : fibre (familyCodes f) (fun _ : Unit => a.val) =
        (rawMixedSpace (M := M) n 0).preimage {p : Mixed M n 0 | p.1 ∈ fiberOver f a} :=
      fibre_familyCodes f a
    have h2 : fibre SY (fun _ : Unit => a.val) = Ycode := by
      ext z; simp [fibre, SY]
    rwa [h1, h2] at hga
  -- Step 8: Define `Φ(x) = (f(x), g⁻¹(y))` where `y` is the unique element with `(f(x), (x, y)) ∈ SG`.
  have hex_y : ∀ x : fiberOverSet f (rvDisc (rv M a₀)),
      ∃ y : U.toGammaRVObject.lift,
        Sum.elim (mixedValues (x.val, Fin.elim0)) (mixedValues y.val) ∈
          fibre SG (fun _ : Unit => (f ⟨x.val, x.property.1⟩).val) := by
    intro x
    let a := f ⟨x.val, x.property.1⟩
    have ha : rv M a = rv M a₀ := x.property.2
    have hb := bijGraph_iff.mp (hGood_all a ha)
    have hxm : mixedValues (x.val, Fin.elim0) ∈
        (rawMixedSpace (M := M) n 0).preimage {p : Mixed M n 0 | p.1 ∈ fiberOver f a} :=
      (mem_mixedPreimage_iff _ _).mpr ⟨(x.val, Fin.elim0), ⟨x.property.1, rfl⟩, rfl⟩
    obtain ⟨yc, hyc⟩ := hb.2.1 _ hxm
    have hyY : yc ∈ Ycode := (hb.1 _ _ hyc).2
    obtain ⟨q, hq, rfl⟩ := (mem_mixedPreimage_iff _ _).mp hyY
    exact ⟨⟨q, hq⟩, hyc⟩
  let toY : fiberOverSet f (rvDisc (rv M a₀)) → U.toGammaRVObject.lift :=
    fun x => Classical.choose (hex_y x)
  have toY_spec (x : fiberOverSet f (rvDisc (rv M a₀))) :
      Sum.elim (mixedValues (x.val, Fin.elim0)) (mixedValues (toY x).val) ∈
        fibre SG (fun _ : Unit => (f ⟨x.val, x.property.1⟩).val) :=
    Classical.choose_spec (hex_y x)
  have hex_x : ∀ p : rvDisc (rv M a₀) × fiberOver f a₀,
      ∃ x : fiberOverSet f (rvDisc (rv M a₀)),
        f ⟨x.val, x.property.1⟩ = p.1.val ∧
        Sum.elim (mixedValues (x.val, Fin.elim0))
          (mixedValues (e.equiv ⟨(p.2.val, Fin.elim0), p.2.property⟩).val) ∈
            fibre SG (fun _ : Unit => p.1.val.val) := by
    rintro ⟨⟨a, ha⟩, ⟨x₀, hx₀⟩⟩
    have hb := bijGraph_iff.mp (hGood_all a ha)
    let y : U.toGammaRVObject.lift := e.equiv ⟨(x₀, Fin.elim0), hx₀⟩
    have hyY : mixedValues y.val ∈ Ycode :=
      (mem_mixedPreimage_iff _ _).mpr ⟨y.val, y.property, rfl⟩
    obtain ⟨xc, hxc⟩ := hb.2.2.2.1 _ hyY
    have hxdom := (hb.1 _ _ hxc).1
    obtain ⟨q, hq, rfl⟩ := (mem_mixedPreimage_iff _ _).mp hxdom
    have hq0 : q = (q.1, Fin.elim0) := Prod.ext rfl (funext fun i => i.elim0)
    rw [hq0] at hxc
    obtain ⟨hqY, hfq⟩ := hq
    refine ⟨⟨q.1, hqY, hfq.symm ▸ ha⟩, hfq, hxc⟩
  let invFun : rvDisc (rv M a₀) × fiberOver f a₀ → fiberOverSet f (rvDisc (rv M a₀)) :=
    fun p => Classical.choose (hex_x p)
  have invFun_spec (p : rvDisc (rv M a₀) × fiberOver f a₀) :=
    Classical.choose_spec (hex_x p)
  let toFun : fiberOverSet f (rvDisc (rv M a₀)) → rvDisc (rv M a₀) × fiberOver f a₀ :=
    fun x =>
      (⟨f ⟨x.val, x.property.1⟩, x.property.2⟩,
        ⟨(e.equiv.symm (toY x)).val.1, (e.equiv.symm (toY x)).property⟩)
  let Φ : fiberOverSet f (rvDisc (rv M a₀)) ≃ (rvDisc (rv M a₀) × fiberOver f a₀) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        let a := f ⟨x.val, x.property.1⟩
        have ha : rv M a = rv M a₀ := x.property.2
        have hb := bijGraph_iff.mp (hGood_all a ha)
        have hspec := invFun_spec (toFun x)
        have hpair : (⟨((toFun x).2.val, Fin.elim0), (toFun x).2.property⟩ : F₀) =
            e.equiv.symm (toY x) :=
          Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))
        have h2 : Sum.elim (mixedValues ((invFun (toFun x)).val, Fin.elim0))
            (mixedValues (toY x).val) ∈ fibre SG (fun _ : Unit => a.val) := by
          have hraw2 : Sum.elim (mixedValues ((invFun (toFun x)).val, Fin.elim0))
              (mixedValues (e.equiv ⟨((toFun x).2.val, Fin.elim0), (toFun x).2.property⟩).val) ∈
                fibre SG (fun _ : Unit => a.val) := hspec.2
          have heval : e.equiv ⟨((toFun x).2.val, Fin.elim0), (toFun x).2.property⟩ = toY x := by
            rw [hpair, Equiv.apply_symm_apply]
          rwa [heval] at hraw2
        have h3 := toY_spec x
        have heq := hb.2.2.2.2 _ _ _ h2 h3
        exact Subtype.ext (congrArg Prod.fst (mixedValues_injective heq))
      right_inv := fun p => by
        obtain ⟨⟨a, ha⟩, ⟨x₀, hx₀⟩⟩ := p
        have hspec := invFun_spec (⟨a, ha⟩, ⟨x₀, hx₀⟩)
        have hfa : f ⟨(invFun (⟨a, ha⟩, ⟨x₀, hx₀⟩)).val, (invFun (⟨a, ha⟩, ⟨x₀, hx₀⟩)).property.1⟩ = a :=
          hspec.1
        have hb := bijGraph_iff.mp (hGood_all a ha)
        have h1 : Sum.elim (mixedValues ((invFun (⟨a, ha⟩, ⟨x₀, hx₀⟩)).val, Fin.elim0))
            (mixedValues (toY (invFun (⟨a, ha⟩, ⟨x₀, hx₀⟩))).val) ∈
              fibre SG (fun _ : Unit => a.val) := by
          simpa only [hfa] using toY_spec (invFun (⟨a, ha⟩, ⟨x₀, hx₀⟩))
        have h2 := hspec.2
        have hy_eq : toY (invFun (⟨a, ha⟩, ⟨x₀, hx₀⟩)) =
            e.equiv ⟨(x₀, Fin.elim0), hx₀⟩ :=
          Subtype.ext (mixedValues_injective (hb.2.2.1 _ _ _ h1 h2))
        apply Prod.ext
        · exact Subtype.ext hfa
        · apply Subtype.ext
          change (e.equiv.symm (toY (invFun (⟨a, ha⟩, ⟨x₀, hx₀⟩)))).val.1 = x₀
          rw [hy_eq, Equiv.symm_apply_apply] }
  refine ⟨Φ, fun x => rfl, ?_⟩
  -- Step 9: Definability of the graph of `Φ` over `B ∪ RV(S₀) ∪ {a₀} ⊆ S`.
  let Par : Set M := vfFieldNames B ∪ rvSubSet S₀ ∪ {a₀.val}
  have hB_Par : vfFieldNames B ⊆ Par :=
    Set.subset_union_left.trans Set.subset_union_left
  have hrv_Par : rvSubSet S₀ ⊆ Par :=
    Set.subset_union_right.trans Set.subset_union_left
  have ha₀_Par : a₀.val ∈ Par := Set.mem_union_right _ (Set.mem_singleton _)
  have hu_Par : (rv M a₀).val ∈ Par :=
    hrv_Par ⟨S₀.fun_mem Fn.rvMap ![a₀.val] (fun i => by fin_cases i; exact ha₀_S₀),
      (rv M a₀).property⟩
  let ι := Fin n ⊕ (Fin 1 ⊕ Fin n)
  let κ := Fin n ⊕ Fin l
  let g1 : Unit ⊕ (Fin n ⊕ Fin 0) → ι ⊕ κ :=
    Sum.elim (fun _ => .inl (.inr (.inl 0)))
      (Sum.elim (fun i => .inl (.inl i)) (fun j => j.elim0))
  have hC1 : Par.Definable LRV {z : ι ⊕ κ → M | z ∘ g1 ∈ familyCodes f} :=
    ((familyCodes_definable f hf).mono hB_Par).preimage_comp g1
  have hrv_a : Par.DefinableFun LRV (fun z : ι ⊕ κ → M => iRv (z (.inl (.inr (.inl 0))))) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := M) (L := LRV) Fn.rvMap)).comp
      (show Par.DefinableMap LRV (fun z : ι ⊕ κ → M => ![z (.inl (.inr (.inl 0)))]) from
        fun j => by fin_cases j; exact Set.DefinableFun.proj LRV)
  have hC2 : Par.Definable LRV {z : ι ⊕ κ → M | iRv (z (.inl (.inr (.inl 0)))) = (rv M a₀).val} :=
    hrv_a.ofPred_eq (LRV.definableFun_const _ hu_Par)
  let g3 : Unit ⊕ ((Fin n ⊕ Fin 0) ⊕ (Fin n ⊕ Fin l)) → ι ⊕ κ :=
    Sum.elim (fun _ => .inl (.inr (.inl 0)))
      (Sum.elim (Sum.elim (fun i => .inl (.inl i)) (fun j => j.elim0))
        (fun k => .inr k))
  have hC3 : Par.Definable LRV {z : ι ⊕ κ → M | z ∘ g3 ∈ SG} :=
    (hSG_B.mono hB_Par).preimage_comp g3
  let F4 : (ι ⊕ κ → M) → (Unit ⊕ ((Fin n ⊕ Fin 0) ⊕ (Fin n ⊕ Fin l)) → M) := fun z k =>
    match k with
    | .inl () => a₀.val
    | .inr (.inl (.inl i)) => z (.inl (.inr (.inr i)))
    | .inr (.inl (.inr j)) => j.elim0
    | .inr (.inr m) => z (.inr m)
  have hF4 : Par.DefinableMap LRV F4 := by
    rintro (_ | ((i | j) | m))
    · exact LRV.definableFun_const _ ha₀_Par
    · exact Set.DefinableFun.proj LRV
    · exact j.elim0
    · exact Set.DefinableFun.proj LRV
  have hC4 : Par.Definable LRV {z : ι ⊕ κ → M | F4 z ∈ SG} :=
    (hSG_B.mono hB_Par).preimage_map hF4
  have hall : Par.Definable LRV
      {w : ι → M | ∃ yc : κ → M,
        Sum.elim w yc ∘ g1 ∈ familyCodes f ∧
        iRv (w (.inr (.inl 0))) = (rv M a₀).val ∧
        Sum.elim w yc ∘ g3 ∈ SG ∧
        F4 (Sum.elim w yc) ∈ SG} := by
    have hex := (hC1.inter (hC2.inter (hC3.inter hC4))).exists_of_finite
    have hset : {w : ι → M | ∃ yc : κ → M,
        Sum.elim w yc ∘ g1 ∈ familyCodes f ∧
        iRv (w (.inr (.inl 0))) = (rv M a₀).val ∧
        Sum.elim w yc ∘ g3 ∈ SG ∧
        F4 (Sum.elim w yc) ∈ SG} =
        {w : ι → M | ∃ yc : κ → M, Sum.elim w yc ∈
          {z : ι ⊕ κ → M | z ∘ g1 ∈ familyCodes f} ∩
            ({z | iRv (z (.inl (.inr (.inl 0)))) = (rv M a₀).val} ∩
              ({z | z ∘ g3 ∈ SG} ∩ {z | F4 z ∈ SG}))} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl]
    rw [hset]
    exact hex
  have hfinal_eq :
      {w : Fin n ⊕ (Fin 1 ⊕ Fin n) → M |
        ∃ x : fiberOverSet f (rvDisc (rv M a₀)),
          (∀ i, (x.val i).val = w (.inl i)) ∧
          ((Φ x).1.val).val = w (.inr (.inl 0)) ∧
          (∀ i, ((Φ x).2.val i).val = w (.inr (.inr i)))} =
      {w : ι → M | ∃ yc : κ → M,
        Sum.elim w yc ∘ g1 ∈ familyCodes f ∧
        iRv (w (.inr (.inl 0))) = (rv M a₀).val ∧
        Sum.elim w yc ∘ g3 ∈ SG ∧
        F4 (Sum.elim w yc) ∈ SG} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxw, haw, hx₀w⟩
      let y := toY x
      refine ⟨mixedValues y.val, ?_, ?_, ?_, ?_⟩
      · have hc : Sum.elim w (mixedValues y.val) ∘ g1 =
            Sum.elim (fun _ : Unit => (f ⟨x.val, x.property.1⟩).val) (mixedValues (x.val, Fin.elim0)) := by
          funext k
          rcases k with _ | (i | j)
          · exact haw.symm
          · exact (hxw i).symm
          · exact j.elim0
        rw [hc]
        exact (mem_familyCodes_iff f (f ⟨x.val, x.property.1⟩) (x.val, Fin.elim0)).mpr ⟨x.property.1, rfl⟩
      · rw [← haw]
        exact congrArg Subtype.val x.property.2
      · have hc : Sum.elim w (mixedValues y.val) ∘ g3 =
            Sum.elim (fun _ : Unit => (f ⟨x.val, x.property.1⟩).val)
              (Sum.elim (mixedValues (x.val, Fin.elim0)) (mixedValues y.val)) := by
          funext k
          rcases k with _ | ((i | j) | m)
          · exact haw.symm
          · exact (hxw i).symm
          · exact j.elim0
          · rfl
        rw [hc]
        exact toY_spec x
      · have hc : F4 (Sum.elim w (mixedValues y.val)) =
            Sum.elim (fun _ : Unit => a₀.val)
              (Sum.elim (mixedValues (e.equiv.symm y).val) (mixedValues y.val)) := by
          funext k
          rcases k with _ | ((i | j) | m)
          · rfl
          · exact (hx₀w i).symm
          · exact j.elim0
          · rfl
        rw [hc, ← hSG_iff]
        exact (mem_mixedProdPreimage_iff _ _ _).mpr
          ⟨(e.equiv.symm y).val, y.val, ⟨e.equiv.symm y, rfl, by simp⟩, rfl, rfl⟩
    · rintro ⟨yc, h1, h2, h3, h4⟩
      obtain ⟨xY, hxY, hfxY⟩ := h1
      have haw_eq : (f xY).val = w (.inr (.inl 0)) := hfxY
      have hx_mem : xY.val ∈ fiberOverSet f (rvDisc (rv M a₀)) :=
        ⟨xY.property, Subtype.ext (by change iRv (f xY).val = (rv M a₀).val; rw [haw_eq]; exact h2)⟩
      let x : fiberOverSet f (rvDisc (rv M a₀)) := ⟨xY.val, hx_mem⟩
      have ha : rv M (f xY) = rv M a₀ := x.property.2
      have hb := bijGraph_iff.mp (hGood_all (f xY) ha)
      have h3' : Sum.elim (mixedValues (x.val, Fin.elim0)) yc ∈
          fibre SG (fun _ : Unit => (f xY).val) := by
        have hc : Sum.elim (fun _ : Unit => (f xY).val)
            (Sum.elim (mixedValues (x.val, Fin.elim0)) yc) =
            Sum.elim w yc ∘ g3 := by
          funext k
          rcases k with _ | ((i | j) | m)
          · exact haw_eq
          · exact hxY i
          · exact j.elim0
          · rfl
        change Sum.elim _ _ ∈ SG
        rw [hc]
        exact h3
      have hy_eq : yc = mixedValues (toY x).val :=
        hb.2.2.1 _ _ _ h3' (toY_spec x)
      have h4' : Sum.elim
          (fun k : Fin n ⊕ Fin 0 => match k with | .inl i => w (.inr (.inr i)) | .inr j => j.elim0) yc ∈
          Gcode := by
        rw [hSG_iff]
        convert h4 using 1
        funext k
        rcases k with _ | ((i | j) | m) <;> rfl
      rw [hy_eq] at h4'
      obtain ⟨p₀, q₀, ⟨a', ha'p, ha'q⟩, hp₀, hq₀⟩ := (mem_mixedProdPreimage_iff _ _ _).mp h4'
      have ha'p' : a'.val = p₀ := ha'p
      have ha'q' : (e.equiv a').val = q₀ := ha'q
      have hq_eq : e.equiv a' = toY x :=
        Subtype.ext (mixedValues_injective (by rw [ha'q']; exact hq₀))
      have ha'_eq : a' = e.equiv.symm (toY x) := by
        rw [← hq_eq, Equiv.symm_apply_apply]
      refine ⟨x, fun i => hxY i, haw_eq, fun i => ?_⟩
      have hpi := congrFun hp₀ (.inl i)
      rw [← ha'p', ha'_eq] at hpi
      exact hpi
  rw [hfinal_eq]
  exact hall

end GeneralHelpers

end FiberDisc

/-! ### Part 3 · Grothendieck ring objects and Lemma 3.27A (`MotivicMilnor.Section3`) -/

section Lemma327A

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- The `rv`-disc `u^♯ = rv⁻¹(rv(a₀))` as a `GammaGroundFiniteVFObject` in `VF¹ × RV⁰` over `P`. -/
def rvDiscVFObj (P : PaperGround M) (a₀ : VF M) (ha₀S : a₀ ∈ P.field) :
    GammaGroundFiniteVFObject P.hc P.B_Γ where
  vfArity := 1
  rvArity := 0
  domain :=
    @GammaGroundDefSet.ofReal M _ _ P.hc P.B_Γ (rawMixedSpace (M := M) 1 0)
      { carrier := {p : Mixed M 1 0 | p.1 0 ∈ rvDisc (rv M a₀)}
        definable := FiberDisc.rvDisc_mixedDefinable
          (P.S.fun_mem Fn.rvMap ![a₀.val] (fun i => by fin_cases i; exact (P.B₀.mem_iff a₀).mp ha₀S)) }
  finite _ := Set.toFinite _

@[simp] theorem mem_rvDiscVFObj_iff (P : PaperGround M) (a₀ : VF M) (ha₀S : a₀ ∈ P.field)
    (q : Mixed M 1 0) :
    q ∈ (rvDiscVFObj P a₀ ha₀S).domain.carrier ↔ q.1 0 ∈ rvDisc (rv M a₀) :=
  Iff.rfl

/-- The fiber `f⁻¹(a₀)` as a `GammaGroundFiniteVFObject` in `VF^n × RV⁰` over `P`. -/
def fiberPointVFObj (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hf : VFFunDefinableOver (vfFieldNames B) f) :
    GammaGroundFiniteVFObject P.hc P.B_Γ where
  vfArity := n
  rvArity := 0
  domain :=
    @GammaGroundDefSet.ofReal M _ _ P.hc P.B_Γ (rawMixedSpace (M := M) n 0)
      { carrier := {p : Mixed M n 0 | p.1 ∈ fiberOver f a₀}
        definable := FiberDisc.fiberPoint_mixedDefinable f
          (FiberDisc.vfFunDefinableOver_mono
            (by rintro _ ⟨b, hb, rfl⟩; exact (P.B₀.mem_iff b).mp (hB hb)) hf)
          ((P.B₀.mem_iff a₀).mp ha₀S) }
  finite _ := Set.toFinite _

@[simp] theorem mem_fiberPointVFObj_iff (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hf : VFFunDefinableOver (vfFieldNames B) f) (q : Mixed M n 0) :
    q ∈ (fiberPointVFObj P B hB a₀ ha₀S f hf).domain.carrier ↔ q.1 ∈ fiberOver f a₀ :=
  Iff.rfl

/-- The thickened fiber `f⁻¹(u^♯)` (`u = rv(a₀)`) as a `GammaGroundFiniteVFObject` in
`VF^n × RV⁰` over `P`. -/
def fiberDiscVFObj (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hf : VFFunDefinableOver (vfFieldNames B) f) :
    GammaGroundFiniteVFObject P.hc P.B_Γ where
  vfArity := n
  rvArity := 0
  domain :=
    @GammaGroundDefSet.ofReal M _ _ P.hc P.B_Γ (rawMixedSpace (M := M) n 0)
      { carrier := {p : Mixed M n 0 | p.1 ∈ fiberOverSet f (rvDisc (rv M a₀))}
        definable := FiberDisc.fiberDisc_mixedDefinable f
          (FiberDisc.vfFunDefinableOver_mono
            (by rintro _ ⟨b, hb, rfl⟩; exact (P.B₀.mem_iff b).mp (hB hb)) hf)
          (P.S.fun_mem Fn.rvMap ![a₀.val] (fun i => by fin_cases i; exact (P.B₀.mem_iff a₀).mp ha₀S)) }
  finite _ := Set.toFinite _

@[simp] theorem mem_fiberDiscVFObj_iff (P : PaperGround M) (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hf : VFFunDefinableOver (vfFieldNames B) f) (q : Mixed M n 0) :
    q ∈ (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain.carrier ↔
      q.1 ∈ fiberOverSet f (rvDisc (rv M a₀)) :=
  Iff.rfl

namespace FiberDisc

/-- The definable singleton `{rv(a₀)} ⊆ RV¹`. -/
def rvSingletonDefSet (P : PaperGround M) (a₀ : VF M) (ha₀S : a₀ ∈ P.field) :
    DefSet (rawRVSpace (M := M) 1) P.B_Γ.real where
  carrier := {t : Fin 1 → CanonicalRV.RVSort M | t 0 = rv M a₀}
  definable := by
    have huS : (rv M a₀).val ∈ P.B_Γ.real :=
      P.S.fun_mem Fn.rvMap ![a₀.val] (fun i => by fin_cases i; exact (P.B₀.mem_iff a₀).mp ha₀S)
    have hdom := (rawRVSpace (M := M) 1).definable_domain P.B_Γ.real
    have heq := (Set.DefinableFun.proj (L := LRV) (A := P.B_Γ.real) (i := (0 : Fin 1))).ofPred_eq
      (LRV.definableFun_const (Fin 1) huS)
    have hset : (rawRVSpace (M := M) 1).preimage {t : Fin 1 → CanonicalRV.RVSort M | t 0 = rv M a₀} =
        (rawRVSpace (M := M) 1).domain ∩ {z : Fin 1 → M | z 0 = (rv M a₀).val} := by
      ext z
      simp only [Space.preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, ht⟩
        refine ⟨hz, ?_⟩
        have h0 : (((rawRVSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → CanonicalRV.RVSort M) 0).val =
            z (0 : Fin 1) :=
          congrFun (Space.ofEmbedding_decode rvValues rvValues_injective
            (rawRVSpace (M := M) 1).domain_definable ⟨z, hz⟩) (0 : Fin 1)
        change z (0 : Fin 1) = (rv M a₀).val
        rw [← h0]
        exact congrArg Subtype.val ht
      · rintro ⟨hz, heqz⟩
        refine ⟨hz, ?_⟩
        apply Subtype.ext
        have h0 : (((rawRVSpace (M := M) 1).decode ⟨z, hz⟩ : Fin 1 → CanonicalRV.RVSort M) 0).val =
            z (0 : Fin 1) :=
          congrFun (Space.ofEmbedding_decode rvValues rvValues_injective
            (rawRVSpace (M := M) 1).domain_definable ⟨z, hz⟩) (0 : Fin 1)
        exact h0.trans heqz
    change P.B_Γ.real.Definable LRV ((rawRVSpace (M := M) 1).preimage _)
    rw [hset]
    exact hdom.inter heq

/-- The singleton `RV[1]`-object `{u}` (`u = rv(a₀)`) with identity volume map `u ↦ u`,
whose lift is `u^♯ × {u} ≅ u^♯`. -/
def rvSingletonObj (P : PaperGround M) (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) :
    GammaGroundRVObject P.hc P.B_Γ 1 where
  arity := 1
  domain := GammaGroundDefSet.ofReal (rvSingletonDefSet P a₀ ha₀S)
  volume := GammaGroundMap.ofReal ((Map.id (rvSingletonDefSet P a₀ ha₀S)).toUniv)
  finite _ := Set.Subsingleton.finite fun a _ b _ => by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    exact a.property.trans b.property.symm
  nonzero a i := by
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    have ha : a.val 0 = rv M a₀ := a.property
    change (a.val 0).val ≠ iRVZero
    rw [ha]
    intro h0
    exact ha₀ne ((DiamondIntegral.Section2.rv_eq_zero_iff a₀).mp (Subtype.ext h0))

/-- The singletons `{u}` and `{1}` in `RV[1]` are isomorphic: `[{u}] = [1]` in `K₊RV[*]`. -/
theorem rvSingletonObj_class_eq_rvOne (P : PaperGround M)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) :
    gammaGroundRVSemiringClass (rvSingletonObj P a₀ ha₀S ha₀ne) = rvOneClass P := by
  let Fglob : Map (DefSet.univ (rawRVSpace (M := M) 1) P.B_Γ.real)
      (DefSet.univ (rawRVSpace (M := M) 1) P.B_Γ.real) :=
    Map.ofCodes (DefSet.univ (rawRVSpace (M := M) 1) P.B_Γ.real)
      (fun _ _ => (1 : CanonicalRV.RVSort M))
      (fun _ _ => iRVOne)
      (fun _ => by
        change P.B_Γ.real.DefinableFun LRV (fun _ : Fin 1 → M => iRVOne)
        simpa using rvConstantCode_definable (M := M) P.B_Γ.real (ι := Fin 1) true)
      (fun _ => ⟨fun _ => (1 : CanonicalRV.RVSort M), funext fun _ => RVOperations.one_val⟩)
      (fun _ => by
        apply rvValues_injective
        funext i
        have h0 := congrFun (Space.ofEmbedding_decode rvValues rvValues_injective
          (rawRVSpace (M := M) 1).domain_definable
          ⟨fun _ => iRVOne, ⟨fun _ => (1 : CanonicalRV.RVSort M), funext fun _ => RVOperations.one_val⟩⟩) i
        exact h0.trans RVOperations.one_val.symm)
  let F : GammaGroundMap (rvSingletonObj P a₀ ha₀S ha₀ne).domain (rvOneObj P).domain :=
    GammaGroundMap.ofGlobal _ _ Fglob
      (fun _ => (Integral.mem_rvOneDomain_iff P _).mpr RVOperations.one_val)
  have hbij : Function.Bijective F := by
    constructor
    · intro a b _
      apply Subtype.ext
      funext i
      have hi : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
      subst hi
      exact a.property.trans b.property.symm
    · intro b
      refine ⟨⟨fun _ : Fin 1 => rv M a₀, rfl⟩, ?_⟩
      apply Subtype.ext
      funext i
      have hi : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
      subst hi
      apply Subtype.ext
      change (1 : CanonicalRV.RVSort M).val = (b.val (0 : Fin 1)).val
      exact RVOperations.one_val.trans ((Integral.mem_rvOneDomain_iff P b.val).mp b.property).symm
  exact gammaGroundRVSemiringClass_iso
    (asIso (show rvSingletonObj P a₀ ha₀S ha₀ne ⟶ rvOneObj P from ⟨F, hbij⟩))

/-- The lift `𝕃({u})` is definably bijective to `u^♯` (`rvDiscVFObj`). -/
def rvSingletonLiftBijection (P : PaperGround M)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) :
    GammaGroundBijection
      (gammaGroundObjectLiftFinite (rvSingletonObj P a₀ ha₀S ha₀ne)).domain
      (rvDiscVFObj P a₀ ha₀S).domain where
  map := GammaGroundMap.ofGlobal _ _ (Integral.mixedForgetRV1 P.B_Γ.real) (fun q => by
    obtain ⟨u, _, hvol⟩ := q.property
    have hu : (u.val : Fin 1 → CanonicalRV.RVSort M) (0 : Fin 1) = rv M a₀ := u.property
    have h0 := congrFun hvol (0 : Fin 1)
    change rv M ((q.val.1 : Fin 1 → VF M) (0 : Fin 1)) = rv M a₀
    exact h0.symm.trans hu)
  bijective := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have h1 : a.val.1 = b.val.1 := congrArg (fun x => x.val.1) hab
      obtain ⟨ua, hua, hvola⟩ := a.property
      obtain ⟨ub, hub, hvolb⟩ := b.property
      have hvola' : ua.val = tupleRV M a.val.1 := hvola
      have hvolb' : ub.val = tupleRV M b.val.1 := hvolb
      have h2 : a.val.2 = b.val.2 := by
        calc a.val.2 = ua.val := hua.symm
          _ = tupleRV M a.val.1 := hvola'
          _ = tupleRV M b.val.1 := by rw [h1]
          _ = ub.val := hvolb'.symm
          _ = b.val.2 := hub
      exact Prod.ext h1 h2
    · intro y
      have hy : rv M ((y.val.1 : Fin 1 → VF M) (0 : Fin 1)) = rv M a₀ := y.property
      let t : Fin 1 → CanonicalRV.RVSort M := tupleRV M y.val.1
      have ht : t ∈ (rvSingletonObj P a₀ ha₀S ha₀ne).domain.carrier := hy
      refine ⟨⟨(y.val.1, t), ⟨⟨t, ht⟩, rfl, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext rfl (funext fun i => i.elim0)

/-- `∫ [u^♯] = [{u}] = [1]` in `K RV[*]/(P − 1)`. -/
theorem integral_rvDiscVFObj (P : PaperGround M)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) :
    theorem_2_4_vfIntegral P
        (of (gammaGroundVFSemiringClass (rvDiscVFObj P a₀ ha₀S))) =
      Ideal.Quotient.mk (ispIdeal P) (of (rvOneClass P)) := by
  have hcls : gammaGroundVFSemiringClass (rvDiscVFObj P a₀ ha₀S) =
      gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite (rvSingletonObj P a₀ ha₀S ha₀ne)) :=
    (gammaGroundVFSemiringClass_iso
      (asIso (show gammaGroundObjectLiftFinite (rvSingletonObj P a₀ ha₀S ha₀ne) ⟶
        rvDiscVFObj P a₀ ha₀S from rvSingletonLiftBijection P a₀ ha₀S ha₀ne))).symm
  rw [hcls, theorem_2_4_vfIntegral_lift_class, rvSingletonObj_class_eq_rvOne P a₀ ha₀S ha₀ne]

end FiberDisc

/-- **Lemma 3.27A (bijection part)**.

In Lean, `v(a₀) ≠ 0` (additive) is written multiplicatively as `P.v a₀ ≠ 1`. -/
theorem lemma_3_27A_bijection (P : PaperGround M)
    (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (_hY : VFSetDefinableOver (vfFieldNames B) Y)
    (hf : VFFunDefinableOver (vfFieldNames B) f)
    (hii : FiberDiscConditionII B a₀) :
    ∃ Φ : fiberOverSet f (rvDisc (rv M a₀)) ≃ (rvDisc (rv M a₀) × fiberOver f a₀),
      (∀ x, (Φ x).1.val = f ⟨x.val, x.property.1⟩) ∧
      (P.S : Set M).Definable LRV
        {w : Fin n ⊕ (Fin 1 ⊕ Fin n) → M |
          ∃ x : fiberOverSet f (rvDisc (rv M a₀)),
            (∀ i, (x.val i).val = w (.inl i)) ∧
            ((Φ x).1.val).val = w (.inr (.inl 0)) ∧
            (∀ i, ((Φ x).2.val i).val = w (.inr (.inr i)))} := by
  obtain ⟨Φ, hfst, hdef⟩ := FiberDisc.build_fiberDisc_bijection P B hB a₀ ha₀S ha₀ne ha₀v f hf hii
  have hsub : vfFieldNames B ∪ FiberDisc.rvSubSet (FiberDisc.dclSubstructure P B a₀) ∪ {a₀.val} ⊆
      (P.S : Set M) := by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact (P.B₀.mem_iff b).mp (hB hb)
    · intro x hx
      exact FiberDisc.dclSubstructure_le_S P B hB a₀ ha₀S hx.1
    · rintro _ rfl
      exact (P.B₀.mem_iff a₀).mp ha₀S
  exact ⟨Φ, hfst, hdef.mono hsub⟩

/-- **Lemma 3.27A (`GammaGroundBijection` form)**:
Packages the `S`-definable bijection `Φ : f⁻¹(u^♯) → u^♯ × f⁻¹(a₀)` whose first coordinate is `f`
as a `GammaGroundBijection` between `fiberDiscVFObj` and `(rvDiscVFObj).product (fiberPointVFObj)`. -/
theorem lemma_3_27A_gammaGroundBijection (P : PaperGround M)
    (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hY : VFSetDefinableOver (vfFieldNames B) Y)
    (hf : VFFunDefinableOver (vfFieldNames B) f)
    (hii : FiberDiscConditionII B a₀) :
    ∃ Φ : GammaGroundBijection
        (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain
        ((rvDiscVFObj P a₀ ha₀S).product (fiberPointVFObj P B hB a₀ ha₀S f hf)).domain,
      ∀ q : (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain,
        (Φ.map q).val.1 (Fin.castAdd n (0 : Fin 1)) = f ⟨q.val.1, q.property.1⟩ := by
  obtain ⟨e, hfst, hdef⟩ := lemma_3_27A_bijection P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii
  let toProd : (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain →
      ((rvDiscVFObj P a₀ ha₀S).product (fiberPointVFObj P B hB a₀ ha₀S f hf)).domain := fun q =>
    let res := e ⟨q.val.1, q.property⟩
    ⟨(Fin.append (fun _ : Fin 1 => res.1.val) res.2.val, Fin.elim0), by
      change (Fin.append (fun _ : Fin 1 => res.1.val) res.2.val, Fin.elim0) ∈
        (gammaGroundMixedProductDomain (rvDiscVFObj P a₀ ha₀S).domain
          (fiberPointVFObj P B hB a₀ ha₀S f hf).domain).carrier
      rw [mem_gammaGroundMixedProductDomain]
      refine ⟨?_, ?_⟩
      · change (Fin.append (fun _ : Fin 1 => res.1.val) res.2.val (Fin.castAdd n (0 : Fin 1))) ∈
          rvDisc (rv M a₀)
        rw [Fin.append_left]
        exact res.1.property
      · change (Fin.append (fun _ : Fin 1 => res.1.val) res.2.val ∘ Fin.natAdd 1) ∈ fiberOver f a₀
        have heq : Fin.append (fun _ : Fin 1 => res.1.val) res.2.val ∘ Fin.natAdd 1 = res.2.val := by
          funext i; exact Fin.append_right _ _ i
        rw [heq]
        exact res.2.property⟩
  have hbij : Function.Bijective toProd := by
    constructor
    · intro q₁ q₂ h
      have h1 : (toProd q₁).val.1 = (toProd q₂).val.1 := congrArg (fun z => z.val.1) h
      have he1 : (e ⟨q₁.val.1, q₁.property⟩).1 = (e ⟨q₂.val.1, q₂.property⟩).1 := by
        apply Subtype.ext
        have h0 : Fin.append (fun _ : Fin 1 => (e ⟨q₁.val.1, q₁.property⟩).1.val)
            (e ⟨q₁.val.1, q₁.property⟩).2.val (Fin.castAdd n (0 : Fin 1)) =
            Fin.append (fun _ : Fin 1 => (e ⟨q₂.val.1, q₂.property⟩).1.val)
            (e ⟨q₂.val.1, q₂.property⟩).2.val (Fin.castAdd n (0 : Fin 1)) :=
          congrFun h1 (Fin.castAdd n (0 : Fin 1))
        rwa [Fin.append_left, Fin.append_left] at h0
      have he2 : (e ⟨q₁.val.1, q₁.property⟩).2 = (e ⟨q₂.val.1, q₂.property⟩).2 := by
        apply Subtype.ext
        funext i
        have hi : Fin.append (fun _ : Fin 1 => (e ⟨q₁.val.1, q₁.property⟩).1.val)
            (e ⟨q₁.val.1, q₁.property⟩).2.val (Fin.natAdd 1 i) =
            Fin.append (fun _ : Fin 1 => (e ⟨q₂.val.1, q₂.property⟩).1.val)
            (e ⟨q₂.val.1, q₂.property⟩).2.val (Fin.natAdd 1 i) :=
          congrFun h1 (Fin.natAdd 1 i)
        rwa [Fin.append_right, Fin.append_right] at hi
      have hq := e.injective (Prod.ext he1 he2)
      exact Subtype.ext (Prod.ext (congrArg Subtype.val hq) (funext fun i => i.elim0))
    · rintro ⟨w, hw⟩
      have hw' : w ∈ (gammaGroundMixedProductDomain (rvDiscVFObj P a₀ ha₀S).domain
          (fiberPointVFObj P B hB a₀ ha₀S f hf).domain).carrier := hw
      rw [mem_gammaGroundMixedProductDomain] at hw'
      let a : rvDisc (rv M a₀) := ⟨w.1 (Fin.castAdd n (0 : Fin 1)), hw'.1⟩
      let x₀ : fiberOver f a₀ := ⟨w.1 ∘ Fin.natAdd 1, hw'.2⟩
      let x := e.symm (a, x₀)
      refine ⟨⟨(x.val, Fin.elim0), x.property⟩, ?_⟩
      apply Subtype.ext
      refine Prod.ext (funext fun idx : Fin (1 + n) => ?_) (funext fun i => i.elim0)
      change Fin.append (fun _ : Fin 1 => (e x).1.val) (e x).2.val idx = w.1 idx
      rw [Equiv.apply_symm_apply]
      refine Fin.addCases (fun i : Fin 1 => ?_) (fun j : Fin n => ?_) idx
      · have hi : i = 0 := Fin.fin_one_eq_zero i
        subst hi
        exact Fin.append_left (fun _ : Fin 1 => a.val) x₀.val 0
      · exact Fin.append_right (fun _ : Fin 1 => a.val) x₀.val j
  have hgraph : GammaGroundDefinable P.hc P.B_Γ
      ((rawMixedSpace (M := M) n 0).prod (rawMixedSpace (M := M) (1 + n) (0 + 0)))
      {z | ∃ q : (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain, q.val = z.1 ∧ (toProd q).val = z.2} := by
    apply GammaGroundDefinable.of_real
    let relIdx : Fin n ⊕ (Fin 1 ⊕ Fin n) → (Fin n ⊕ Fin 0) ⊕ (Fin (1 + n) ⊕ Fin (0 + 0)) :=
      Sum.elim (fun i => .inl (.inl i))
        (Sum.elim (fun j => .inr (.inl (Fin.castAdd n j)))
          (fun i => .inr (.inl (Fin.natAdd 1 i))))
    have hpre := hdef.preimage_comp relIdx
    have hset : ((rawMixedSpace (M := M) n 0).prod (rawMixedSpace (M := M) (1 + n) (0 + 0))).preimage
        {z | ∃ q : (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain, q.val = z.1 ∧ (toProd q).val = z.2} =
        (fun c : (Fin n ⊕ Fin 0) ⊕ (Fin (1 + n) ⊕ Fin (0 + 0)) → M => c ∘ relIdx) ⁻¹'
          {w : Fin n ⊕ (Fin 1 ⊕ Fin n) → M |
            ∃ x : fiberOverSet f (rvDisc (rv M a₀)),
              (∀ i, (x.val i).val = w (.inl i)) ∧
              ((e x).1.val).val = w (.inr (.inl 0)) ∧
              (∀ i, ((e x).2.val i).val = w (.inr (.inr i)))} := by
      ext c
      rw [← Sum.elim_comp_inl_inr c, FiberDisc.mem_mixedProdPreimage_iff]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, q, ⟨a, rfl, hqa⟩, hp, hq⟩
        have hqa' : (toProd a).val = q := hqa
        refine ⟨⟨a.val.1, a.property⟩, fun i => ?_, ?_, fun i => ?_⟩
        · exact congrFun hp (.inl i)
        · have h : (q.1 (Fin.castAdd n (0 : Fin 1))).val = c (.inr (.inl (Fin.castAdd n (0 : Fin 1)))) :=
            congrFun hq (.inl (Fin.castAdd n (0 : Fin 1)))
          rw [← hqa'] at h
          change ((e ⟨a.val.1, a.property⟩).1.val).val = c (.inr (.inl (Fin.castAdd n (0 : Fin 1))))
          have h0 : ((toProd a).val.1 (Fin.castAdd n (0 : Fin 1))) = (e ⟨a.val.1, a.property⟩).1.val := by
            dsimp only [toProd]
            exact Fin.append_left _ _ (0 : Fin 1)
          rw [← h0]
          exact h
        · have h : (q.1 (Fin.natAdd 1 i)).val = c (.inr (.inl (Fin.natAdd 1 i))) :=
            congrFun hq (.inl (Fin.natAdd 1 i))
          rw [← hqa'] at h
          change ((e ⟨a.val.1, a.property⟩).2.val i).val = c (.inr (.inl (Fin.natAdd 1 i)))
          have hi : ((toProd a).val.1 (Fin.natAdd 1 i)) = (e ⟨a.val.1, a.property⟩).2.val i := by
            dsimp only [toProd]
            exact Fin.append_right _ _ i
          rw [← hi]
          exact h
      · rintro ⟨x, hxw, haw, hx₀w⟩
        let a : (fiberDiscVFObj P B hB a₀ ha₀S f hf).domain := ⟨(x.val, Fin.elim0), x.property⟩
        refine ⟨a.val, (toProd a).val, ⟨a, rfl, rfl⟩, ?_, ?_⟩
        · funext k
          rcases k with i | j
          · exact hxw i
          · exact j.elim0
        · funext k
          rcases k with idx | j
          · refine Fin.addCases (fun i : Fin 1 => ?_) (fun i : Fin n => ?_) idx
            · have hi : i = 0 := Fin.fin_one_eq_zero i
              subst hi
              change ((toProd a).val.1 (Fin.castAdd n (0 : Fin 1))).val =
                c (.inr (.inl (Fin.castAdd n (0 : Fin 1))))
              have h0 : (toProd a).val.1 (Fin.castAdd n (0 : Fin 1)) = (e x).1.val := by
                dsimp only [toProd]
                exact Fin.append_left _ _ (0 : Fin 1)
              rw [h0]
              exact haw
            · change ((toProd a).val.1 (Fin.natAdd 1 i)).val = c (.inr (.inl (Fin.natAdd 1 i)))
              have hi : (toProd a).val.1 (Fin.natAdd 1 i) = (e x).2.val i := by
                dsimp only [toProd]
                exact Fin.append_right _ _ i
              rw [hi]
              exact hx₀w i
          · exact j.elim0
    change (P.S : Set M).Definable LRV
      (((rawMixedSpace (M := M) n 0).prod (rawMixedSpace (M := M) (1 + n) (0 + 0))).preimage _)
    rw [hset]
    exact hpre
  refine ⟨⟨⟨toProd, hgraph⟩, hbij⟩, fun q => ?_⟩
  change Fin.append (fun _ : Fin 1 => (e ⟨q.val.1, q.property⟩).1.val)
    (e ⟨q.val.1, q.property⟩).2.val (Fin.castAdd n (0 : Fin 1)) = f ⟨q.val.1, q.property.1⟩
  rw [Fin.append_left]
  exact hfst ⟨q.val.1, q.property⟩

/-- **Lemma 3.27A (identity in `K VF_*`)**.

Under the hypotheses of Lemma 3.27A, the class of `fiberDiscVFObj` in `K VF_*` equals the product
of the class of `rvDiscVFObj` at `a₀` and the class of `fiberPointVFObj`. -/
theorem lemma_3_27A_vfClass (P : PaperGround M)
    (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hY : VFSetDefinableOver (vfFieldNames B) Y)
    (hf : VFFunDefinableOver (vfFieldNames B) f)
    (hii : FiberDiscConditionII B a₀) :
    of (gammaGroundVFSemiringClass (fiberDiscVFObj P B hB a₀ ha₀S f hf)) =
      of (gammaGroundVFSemiringClass (rvDiscVFObj P a₀ ha₀S)) *
        of (gammaGroundVFSemiringClass (fiberPointVFObj P B hB a₀ ha₀S f hf)) := by
  obtain ⟨Φ, _⟩ := lemma_3_27A_gammaGroundBijection P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii
  have hpos : gammaGroundVFSemiringClass (fiberDiscVFObj P B hB a₀ ha₀S f hf) =
      gammaGroundVFSemiringClass (rvDiscVFObj P a₀ ha₀S) *
        gammaGroundVFSemiringClass (fiberPointVFObj P B hB a₀ ha₀S f hf) := by
    rw [← gammaGroundVFSemiringClass_product]
    exact gammaGroundVFSemiringClass_iso
      (asIso (show fiberDiscVFObj P B hB a₀ ha₀S f hf ⟶
        (rvDiscVFObj P a₀ ha₀S).product (fiberPointVFObj P B hB a₀ ha₀S f hf) from Φ))
  rw [hpos, ← of_mul_of]

/-- **Lemma 3.27A (integral identity in `K RV[*]/(P − 1)`)**.

Under the hypotheses of Lemma 3.27A (`FiberDiscConditionII B a₀`, `B ≤ P.field`, `a₀ ≠ 0`,
`P.v a₀ ≠ 1`, and `B`-definability of `Y` and `f`), the motivic integral of `fiberDiscVFObj`
equals `[1] * theorem_2_4_vfIntegral P [fiberPointVFObj]` in `K RV[*]/(P − 1)`. -/
theorem lemma_3_27A_integral (P : PaperGround M)
    (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hY : VFSetDefinableOver (vfFieldNames B) Y)
    (hf : VFFunDefinableOver (vfFieldNames B) f)
    (hii : FiberDiscConditionII B a₀) :
    theorem_2_4_vfIntegral P
        (of (gammaGroundVFSemiringClass (fiberDiscVFObj P B hB a₀ ha₀S f hf))) =
      Ideal.Quotient.mk (ispIdeal P) (of (rvOneClass P)) *
        theorem_2_4_vfIntegral P
          (of (gammaGroundVFSemiringClass (fiberPointVFObj P B hB a₀ ha₀S f hf))) := by
  rw [lemma_3_27A_vfClass P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii, map_mul,
    FiberDisc.integral_rvDiscVFObj P a₀ ha₀S ha₀ne]

/-- **Lemma 3.27A**.

Combines the three conclusions (`lemma_3_27A_bijection`, `lemma_3_27A_vfClass`,
`lemma_3_27A_integral`) into a single theorem. In Lean, the additive condition `v(a₀) ≠ 0` is
written multiplicatively as `P.v a₀ ≠ 1`. -/
theorem lemma_3_27A (P : PaperGround M)
    (B : Subfield (VF M)) (hB : B ≤ P.field)
    (a₀ : VF M) (ha₀S : a₀ ∈ P.field) (ha₀ne : a₀ ≠ 0) (ha₀v : P.v a₀ ≠ 1)
    {n : ℕ} {Y : Set (Fin n → VF M)} (f : Y → VF M)
    (hY : VFSetDefinableOver (vfFieldNames B) Y)
    (hf : VFFunDefinableOver (vfFieldNames B) f)
    (hii : FiberDiscConditionII B a₀) :
    (∃ Φ : fiberOverSet f (rvDisc (rv M a₀)) ≃ (rvDisc (rv M a₀) × fiberOver f a₀),
      (∀ x, (Φ x).1.val = f ⟨x.val, x.property.1⟩) ∧
      (P.S : Set M).Definable LRV
        {w : Fin n ⊕ (Fin 1 ⊕ Fin n) → M |
          ∃ x : fiberOverSet f (rvDisc (rv M a₀)),
            (∀ i, (x.val i).val = w (.inl i)) ∧
            ((Φ x).1.val).val = w (.inr (.inl 0)) ∧
            (∀ i, ((Φ x).2.val i).val = w (.inr (.inr i)))}) ∧
    of (gammaGroundVFSemiringClass (fiberDiscVFObj P B hB a₀ ha₀S f hf)) =
      of (gammaGroundVFSemiringClass (rvDiscVFObj P a₀ ha₀S)) *
        of (gammaGroundVFSemiringClass (fiberPointVFObj P B hB a₀ ha₀S f hf)) ∧
    theorem_2_4_vfIntegral P
        (of (gammaGroundVFSemiringClass (fiberDiscVFObj P B hB a₀ ha₀S f hf))) =
      Ideal.Quotient.mk (ispIdeal P) (of (rvOneClass P)) *
        theorem_2_4_vfIntegral P
          (of (gammaGroundVFSemiringClass (fiberPointVFObj P B hB a₀ ha₀S f hf))) :=
  ⟨lemma_3_27A_bijection P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii,
   lemma_3_27A_vfClass P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii,
   lemma_3_27A_integral P B hB a₀ ha₀S ha₀ne ha₀v f hY hf hii⟩

end Lemma327A

/-! ### Part 4 · Condition (ii) for `B = ℝ, a₀ = t` over `ℝ((t))` and `B = ℂ, a₀ = t` over `ℂ((t))` -/

section ConditionII

open HahnSeries
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.PuiseuxValues

namespace FiberDisc

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- `RVOperations.rvHom` coincides with `DiamondIntegral.Section2.rv M`. -/
theorem rvHom_apply_eq_rv (x : VF M) :
    RVOperations.rvHom (M := M) x = rv M x := rfl

theorem rv_mul_eq (x y : VF M) :
    rv M (x * y) = rv M x * rv M y :=
  RVOperations.rvHom.map_mul x y

theorem rv_pow_eq (x : VF M) (n : ℕ) :
    rv M (x ^ n) = (rv M x) ^ n :=
  RVOperations.rvHom.map_pow x n

/-- Value of a uniformizer `t` of a `KummerGround` satisfies `1 < Values.vfValueHom t`
(additive `v(t) > 0`). -/
theorem kummerUniformizer_one_lt_vfValueHom (K : KummerGround M) :
    (1 : Values.GammaTop (M := M)) < Values.vfValueHom K.uniformizer.val := by
  have hpos : (1 : Values.Gamma (M := M)) < K.tGamma := K.uniformizer_val_pos
  change (1 : Values.Gamma (M := M)).val < K.tGamma.val at hpos
  rw [Values.gamma_val_one] at hpos
  exact hpos

/-- Value of a uniformizer `t` of a `KummerGround` satisfies `K.v t ≠ 1` (additive `v(t) ≠ 0`). -/
theorem kummerUniformizer_val_ne_one (K : KummerGround M) :
    K.v K.uniformizer.val ≠ 1 := by
  intro hv1
  have hpos : (1 : Values.GammaTop (M := M)) < Values.vfValueHom K.uniformizer.val :=
    kummerUniformizer_one_lt_vfValueHom K
  have hveq : K.v K.uniformizer.val = K.v (1 : VF M) := by rw [hv1, map_one]
  have h1 : Values.vfValueHom K.uniformizer.val = 1 := by
    have hv := (vfValue_eq_iff K.v K.hv K.uniformizer.val 1).mpr hveq
    exact hv.trans Values.vf_value_one
  exact (ne_of_gt hpos) h1

theorem kummerUniformizer_val_ne_zero (K : KummerGround M) :
    K.uniformizer.val ≠ 0 :=
  fun h => K.uniformizer_ne_zero (Subtype.ext h)

/-- Factoring out `X ^ p.natTrailingDegree` from a nonzero polynomial `p` over a field:
`p = X ^ j * (C (p.coeff j) + X * r)` with `p.coeff j ≠ 0`. -/
theorem poly_factor_natTrailingDegree {F : Type*} [Field F] (p : Polynomial F) (_hp : p ≠ 0) :
    ∃ r : Polynomial F,
      p = Polynomial.X ^ p.natTrailingDegree *
        (Polynomial.C (p.coeff p.natTrailingDegree) + Polynomial.X * r) := by
  set j := p.natTrailingDegree
  have hdvd : Polynomial.X ^ j ∣ p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨q₀, hq₀⟩ := hdvd
  have hq₀c : q₀.coeff 0 = p.coeff j := by
    rw [hq₀, Polynomial.coeff_X_pow_mul']
    simp
  have hX : Polynomial.X ∣ q₀ - Polynomial.C (p.coeff j) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hq₀c, sub_self]
  obtain ⟨r, hr⟩ := hX
  refine ⟨r, ?_⟩
  have hq₀eq : q₀ = Polynomial.C (p.coeff j) + Polynomial.X * r := by
    rw [← hr]; ring
  calc p = Polynomial.X ^ j * q₀ := hq₀
    _ = Polynomial.X ^ j * (Polynomial.C (p.coeff j) + Polynomial.X * r) := by rw [hq₀eq]

theorem natTrailingDegree_map_eq_of_injective {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) (hf : Function.Injective f) (p : Polynomial F₁) :
    (p.map f).natTrailingDegree = p.natTrailingDegree := by
  have hsup : (p.map f).support = p.support := by
    ext k
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_map, ne_eq]
    constructor
    · intro h hk; exact h (by rw [hk, map_zero])
    · intro h hk; exact h (hf (hk.trans (map_zero f).symm))
  simp only [Polynomial.natTrailingDegree, Polynomial.trailingDegree, hsup]

end FiberDisc

/-- **Example 3.28 (polynomial leading-term identity, general subfield with trivial valuation)**.

Proved for any subfield `B ⊆ VF` on which the valuation is trivial (`v(c) = 1` for nonzero
`c ∈ B`), any `a₀` with `1 < Values.vfValueHom a₀` (additive `v(a₀) > 0`), and any
`a ∈ rv(a₀)^♯`, where `j = p.natTrailingDegree`. -/
theorem rv_eval_poly_eq_leading_of_trivial_val {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (B : Subfield (VF M)) (hB : ∀ c ∈ B, c ≠ 0 → Values.vfValueHom c = 1)
    {a₀ a : VF M} (ha₀ : 1 < Values.vfValueHom a₀) (ha : rv M a = rv M a₀)
    (p : Polynomial B) (hp : p ≠ 0) :
    rv M (p.eval₂ B.subtype a) =
      rv M (p.coeff p.natTrailingDegree : VF M) * (rv M a₀) ^ p.natTrailingDegree ∧
    rv M (p.eval₂ B.subtype a) = rv M (p.eval₂ B.subtype a₀) := by
  set j := p.natTrailingDegree
  set c : B := p.coeff j
  have hc0 : (c : VF M) ≠ 0 := by
    intro h0
    have hcz : c = 0 := Subtype.ext h0
    exact (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp) hcz
  obtain ⟨r, hr⟩ := FiberDisc.poly_factor_natTrailingDegree p hp
  have ha_val : 1 < Values.vfValueHom a := by
    have hv : Values.vfValueHom a = Values.vfValueHom a₀ := congrArg Values.vrv ha
    rwa [hv]
  have heval (x : VF M) (hx : 1 < Values.vfValueHom x) (hrx : rv M x = rv M a₀) :
      rv M (p.eval₂ B.subtype x) = rv M (c : VF M) * (rv M a₀) ^ j := by
    have hpx : p.eval₂ B.subtype x = x ^ j * ((c : VF M) + x * r.eval₂ B.subtype x) := by
      conv_lhs => rw [hr]
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      rfl
    rw [hpx, FiberDisc.rv_mul_eq, FiberDisc.rv_pow_eq, hrx,
      rv_const_add B hB c.property hc0 r hx, mul_comm]
  have h1 := heval a ha_val ha
  have h2 := heval a₀ ha₀ rfl
  exact ⟨h1, h1.trans h2.symm⟩

/-- **Condition (ii) of Lemma 3.27A for any subfield `B ⊆ VF` with trivial valuation and any
`a₀` with `v(a₀) > 0` (`1 < Values.vfValueHom a₀`)**, via quantifier elimination in one
`VF`-variable (`DiamondIntegral.Section8.SameType.same_type`). -/
theorem fiberDiscConditionII_of_trivial_val {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M)
    (B : Subfield (VF M)) (hB : ∀ c ∈ B, c ≠ 0 → Values.vfValueHom c = 1)
    {a₀ : VF M} (ha₀ : 1 < Values.vfValueHom a₀) :
    FiberDiscConditionII B a₀ := by
  intro φ hφa₀ a ha
  let C : Set M := vfFieldNames B ∪ {x : M | iRV x}
  have hC : ∀ c ∈ C, ∀ h : iVF c, (⟨c, h⟩ : VF M) ∈ B := by
    intro c hc hvf
    rcases hc with ⟨b, hb, rfl⟩ | hrv
    · exact hb
    · exact (TypedModelMap.not_rv_of_vf hvf hrv).elim
  let U : Set (Fin 1 → M) := Set.ofPred φ.Realize
  have hU : C.Definable LRV U := ⟨φ, rfl⟩
  have hiff := same_type B hB P.canonical hC (m := 0) U hU ha₀ ha.symm
    (Fin.elim0 : Fin 0 → M) (fun j => j.elim0)
  have hcons (x : VF M) : (Fin.cons x.val (Fin.elim0 : Fin 0 → M) : Fin 1 → M) = ![x.val] := by
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rfl
  rw [hcons a₀, hcons a] at hiff
  exact hiff.mp hφa₀

/-! #### The constant subfields `ℝ ⊆ ℝ((t))` and `ℂ ⊆ ℂ((t))` inside a Puiseux ambient -/

/-- The canonical embedding `ℝ ↪ VF U` of the real constant subfield into a Puiseux ambient `P`. -/
def ambientRealFieldHom (P : PuiseuxAmbient) : ℝ →+* VF P.N :=
  (ambientComplexFieldHom P.e).comp Complex.ofRealHom

/-- The embedded real constant subfield `ℝ ⊆ VF(U)` inside a Puiseux ambient `P`. -/
def ambientRealSubfield (P : PuiseuxAmbient) : Subfield (VF P.N) :=
  (ambientRealFieldHom P).fieldRange

/-- The embedded complex constant subfield `ℂ ⊆ VF(U)` inside a Puiseux ambient `P`. -/
def ambientComplexSubfield (P : PuiseuxAmbient) : Subfield (VF P.N) :=
  (ambientComplexFieldHom P.e).fieldRange

namespace FiberDisc

theorem ambientComplexFieldHom_eq_complexLaurent_C (P : PuiseuxAmbient) (c : ℂ) :
    ambientComplexFieldHom P.e c = ambientComplexLaurentHom P (HahnSeries.C c) := by
  change ambientPuiseuxFieldHom P.e (puiseuxConstant c) =
    ambientPuiseuxFieldHom P.e (laurentToPuiseux (k := ℂ) (n := 1) (by omega) (HahnSeries.C c))
  congr 1

theorem ambientRealFieldHom_eq_realLaurent_C (P : PuiseuxAmbient) (r : ℝ) :
    ambientRealFieldHom P r = ambientRealLaurentHom P (HahnSeries.C r) := by
  have hC : realLaurentToComplexLaurent (HahnSeries.C r) = HahnSeries.C (r : ℂ) := by
    ext z
    rw [realLaurentToComplexLaurent, RealGround.hahnMapRingHom_coeff,
      HahnSeries.C_apply, HahnSeries.C_apply]
    by_cases hz : z = 0
    · subst hz; simp [Complex.ofRealHom_eq_coe]
    · simp [hz]
  change ambientComplexFieldHom P.e (r : ℂ) =
    ambientComplexLaurentHom P (realLaurentToComplexLaurent (HahnSeries.C r))
  rw [hC, ambientComplexFieldHom_eq_complexLaurent_C]

end FiberDisc

/-- `ℝ ⊆ ℝ((t))` as subfields of `VF(U)`. -/
theorem ambientRealSubfield_le_realLaurent (P : PuiseuxAmbient) :
    ambientRealSubfield P ≤ (realLaurentKummerGround P).field := by
  rintro x ⟨r, rfl⟩
  rw [FiberDisc.ambientRealFieldHom_eq_realLaurent_C P r]
  exact ⟨HahnSeries.C r, rfl⟩

/-- `ℂ ⊆ ℂ((t))` as subfields of `VF(U)`. -/
theorem ambientComplexSubfield_le_complexLaurent (P : PuiseuxAmbient) :
    ambientComplexSubfield P ≤ (puiseuxKummerGround P).field := by
  rintro x ⟨c, rfl⟩
  rw [FiberDisc.ambientComplexFieldHom_eq_complexLaurent_C P c]
  exact ambientLaurentHom_mem P (HahnSeries.C c)

/-- Every nonzero element of `ℂ ⊆ VF(U)` has trivial valuation (`v = 0` additively, `1` multiplicatively). -/
theorem ambientComplexSubfield_trivial_val (P : PuiseuxAmbient) :
    ∀ x ∈ ambientComplexSubfield P, x ≠ 0 → Values.vfValueHom x = 1 := by
  rintro x ⟨c, rfl⟩ hx
  exact DiamondIntegral.Section8.Milnor.complex_value P c (fun h => hx (by rw [h, map_zero]))

/-- Every nonzero element of `ℝ ⊆ VF(U)` has trivial valuation (`v = 0` additively, `1` multiplicatively). -/
theorem ambientRealSubfield_trivial_val (P : PuiseuxAmbient) :
    ∀ x ∈ ambientRealSubfield P, x ≠ 0 → Values.vfValueHom x = 1 := by
  rintro x ⟨r, rfl⟩ hx
  exact ambientComplexSubfield_trivial_val P _ ⟨(r : ℂ), rfl⟩ hx

/-- **Example 3.28 polynomial leading-term identity over `ℝ((t))`**.

For any `PuiseuxAmbient` `P`, `a ∈ rvDisc (realLaurentKummerGround P).rvUniformizer`, and nonzero
polynomial `p ∈ ℝ[y]` with trailing degree `j = p.natTrailingDegree`, `rv(p(a))` equals both
`rv(p.coeff j) * rv(t)^j` and `rv(p(t))`. -/
theorem realLaurent_rv_poly_eq (P : PuiseuxAmbient)
    {a : VF P.N} (ha : a ∈ rvDisc (realLaurentKummerGround P).rvUniformizer)
    (p : Polynomial ℝ) (hp : p ≠ 0) :
    rv P.N (p.eval₂ (ambientRealFieldHom P) a) =
      rv P.N (ambientRealFieldHom P (p.coeff p.natTrailingDegree)) *
        (realLaurentKummerGround P).rvUniformizer ^ p.natTrailingDegree ∧
    rv P.N (p.eval₂ (ambientRealFieldHom P) a) =
      rv P.N (p.eval₂ (ambientRealFieldHom P) (realLaurentKummerGround P).uniformizer.val) := by
  let e : ℝ ≃+* ambientRealSubfield P := RealGround.ringEquivFieldRange (ambientRealFieldHom P)
  let p' : Polynomial (ambientRealSubfield P) := p.map e.toRingHom
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    exact (Polynomial.map_injective e.toRingHom e.injective) (by dsimp only [p'] at h0; rw [h0, Polynomial.map_zero])
  have hdeg : p'.natTrailingDegree = p.natTrailingDegree :=
    FiberDisc.natTrailingDegree_map_eq_of_injective e.toRingHom e.injective p
  have heval (x : VF P.N) : p'.eval₂ (ambientRealSubfield P).subtype x =
      p.eval₂ (ambientRealFieldHom P) x := by
    rw [Polynomial.eval₂_map]
    rfl
  have hcoeff : ((p'.coeff p'.natTrailingDegree : ambientRealSubfield P) : VF P.N) =
      ambientRealFieldHom P (p.coeff p.natTrailingDegree) := by
    rw [hdeg, Polynomial.coeff_map]
    rfl
  have h := rv_eval_poly_eq_leading_of_trivial_val (ambientRealSubfield P)
    (ambientRealSubfield_trivial_val P)
    (FiberDisc.kummerUniformizer_one_lt_vfValueHom (realLaurentKummerGround P)) ha p' hp'
  rw [heval a, heval _, hcoeff, hdeg] at h
  exact h

/-- **Example 3.28 polynomial leading-term identity over `ℂ((t))`**:
For `a ∈ rv(t)^♯` and nonzero `p = ∑_i c_i y^i ∈ ℂ[y]` with first nonzero coefficient `c_j`,
`rv(p(a)) = rv(c_j) rv(t)^j = rv(p(t))`. -/
theorem complexLaurent_rv_poly_eq (P : PuiseuxAmbient)
    {a : VF P.N} (ha : a ∈ rvDisc (puiseuxKummerGround P).rvUniformizer)
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    rv P.N (p.eval₂ (ambientComplexFieldHom P.e) a) =
      rv P.N (ambientComplexFieldHom P.e (p.coeff p.natTrailingDegree)) *
        (puiseuxKummerGround P).rvUniformizer ^ p.natTrailingDegree ∧
    rv P.N (p.eval₂ (ambientComplexFieldHom P.e) a) =
      rv P.N (p.eval₂ (ambientComplexFieldHom P.e) (puiseuxKummerGround P).uniformizer.val) := by
  let e : ℂ ≃+* ambientComplexSubfield P := RealGround.ringEquivFieldRange (ambientComplexFieldHom P.e)
  let p' : Polynomial (ambientComplexSubfield P) := p.map e.toRingHom
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    exact (Polynomial.map_injective e.toRingHom e.injective) (by dsimp only [p'] at h0; rw [h0, Polynomial.map_zero])
  have hdeg : p'.natTrailingDegree = p.natTrailingDegree :=
    FiberDisc.natTrailingDegree_map_eq_of_injective e.toRingHom e.injective p
  have heval (x : VF P.N) : p'.eval₂ (ambientComplexSubfield P).subtype x =
      p.eval₂ (ambientComplexFieldHom P.e) x := by
    rw [Polynomial.eval₂_map]
    rfl
  have hcoeff : ((p'.coeff p'.natTrailingDegree : ambientComplexSubfield P) : VF P.N) =
      ambientComplexFieldHom P.e (p.coeff p.natTrailingDegree) := by
    rw [hdeg, Polynomial.coeff_map]
    rfl
  have h := rv_eval_poly_eq_leading_of_trivial_val (ambientComplexSubfield P)
    (ambientComplexSubfield_trivial_val P)
    (FiberDisc.kummerUniformizer_one_lt_vfValueHom (puiseuxKummerGround P)) ha p' hp'
  rw [heval a, heval _, hcoeff, hdeg] at h
  exact h

/-- **Example 3.28 polynomial leading-term identity over `closedRealLaurentKummerGround`**.

For `a ∈ rvDisc closedRealLaurentKummerGround.rvUniformizer` and a nonzero real polynomial
`p ∈ ℝ[y]` with trailing degree `j = p.natTrailingDegree` and coefficient `c_j`,
`rv(p(a)) = rv(c_j) * rv(t)^j = rv(p(t))`. -/
theorem closedRealLaurent_rv_poly_eq
    {a : VF DiamondIntegral.Section8.Closed.ambient.N}
    (ha : a ∈ rvDisc closedRealLaurentKummerGround.rvUniformizer)
    (p : Polynomial ℝ) (hp : p ≠ 0) :
    rv DiamondIntegral.Section8.Closed.ambient.N
        (p.eval₂ (ambientRealFieldHom DiamondIntegral.Section8.Closed.ambient) a) =
      rv DiamondIntegral.Section8.Closed.ambient.N
          (ambientRealFieldHom DiamondIntegral.Section8.Closed.ambient
            (p.coeff p.natTrailingDegree)) *
        closedRealLaurentKummerGround.rvUniformizer ^ p.natTrailingDegree ∧
    rv DiamondIntegral.Section8.Closed.ambient.N
        (p.eval₂ (ambientRealFieldHom DiamondIntegral.Section8.Closed.ambient) a) =
      rv DiamondIntegral.Section8.Closed.ambient.N
        (p.eval₂ (ambientRealFieldHom DiamondIntegral.Section8.Closed.ambient)
          closedRealLaurentKummerGround.uniformizer.val) :=
  realLaurent_rv_poly_eq DiamondIntegral.Section8.Closed.ambient ha p hp

/-- **Example 3.28 polynomial leading-term identity over `closedPuiseuxKummerGround`**:
For `a ∈ rv(t)^♯` and nonzero `p = ∑_i c_i y^i ∈ ℂ[y]` with first nonzero coefficient `c_j`,
`rv(p(a)) = rv(c_j) rv(t)^j = rv(p(t))`. -/
theorem closedPuiseux_rv_poly_eq
    {a : VF DiamondIntegral.Section8.Closed.ambient.N}
    (ha : a ∈ rvDisc closedPuiseuxKummerGround.rvUniformizer)
    (p : Polynomial ℂ) (hp : p ≠ 0) :
    rv DiamondIntegral.Section8.Closed.ambient.N
        (p.eval₂ (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e) a) =
      rv DiamondIntegral.Section8.Closed.ambient.N
          (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e
            (p.coeff p.natTrailingDegree)) *
        closedPuiseuxKummerGround.rvUniformizer ^ p.natTrailingDegree ∧
    rv DiamondIntegral.Section8.Closed.ambient.N
        (p.eval₂ (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e) a) =
      rv DiamondIntegral.Section8.Closed.ambient.N
        (p.eval₂ (ambientComplexFieldHom DiamondIntegral.Section8.Closed.ambient.e)
          closedPuiseuxKummerGround.uniformizer.val) :=
  complexLaurent_rv_poly_eq DiamondIntegral.Section8.Closed.ambient ha p hp

/-- **Condition (ii) of Lemma 3.27A for `B = ℝ`, `a₀ = t` over `S = ℝ((t))`** (any Puiseux ambient `P`). -/
theorem realLaurent_conditionII (P : PuiseuxAmbient) :
    FiberDiscConditionII (ambientRealSubfield P) (realLaurentKummerGround P).uniformizer.val :=
  fiberDiscConditionII_of_trivial_val (realLaurentKummerGround P).toPaperGround
    (ambientRealSubfield P) (ambientRealSubfield_trivial_val P)
    (FiberDisc.kummerUniformizer_one_lt_vfValueHom (realLaurentKummerGround P))

/-- **Condition (ii) of Lemma 3.27A for `B = ℝ`, `a₀ = t` over `closedRealLaurentKummerGround`**. -/
theorem closedRealLaurent_conditionII :
    FiberDiscConditionII (ambientRealSubfield DiamondIntegral.Section8.Closed.ambient)
      closedRealLaurentKummerGround.uniformizer.val :=
  realLaurent_conditionII DiamondIntegral.Section8.Closed.ambient

/-- **Condition (ii) of Lemma 3.27A for `B = ℂ`, `a₀ = t` over `S = ℂ((t))`** (any Puiseux ambient `P`). -/
theorem complexLaurent_conditionII (P : PuiseuxAmbient) :
    FiberDiscConditionII (ambientComplexSubfield P) (puiseuxKummerGround P).uniformizer.val :=
  fiberDiscConditionII_of_trivial_val (puiseuxKummerGround P).toPaperGround
    (ambientComplexSubfield P) (ambientComplexSubfield_trivial_val P)
    (FiberDisc.kummerUniformizer_one_lt_vfValueHom (puiseuxKummerGround P))

/-- **Condition (ii) of Lemma 3.27A for `B = ℂ`, `a₀ = t` over `closedPuiseuxKummerGround`**. -/
theorem closedPuiseux_conditionII :
    FiberDiscConditionII (ambientComplexSubfield DiamondIntegral.Section8.Closed.ambient)
      closedPuiseuxKummerGround.uniformizer.val :=
  complexLaurent_conditionII DiamondIntegral.Section8.Closed.ambient

end ConditionII

/-! ### Part 5 · Example 3.28 for `f(x, y) = x⁶ + x²y² + y⁶` on `Y = 𝓜²` -/

section Example328

open HahnSeries
open DiamondIntegral.Section5.PuiseuxOriginal

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-- The polynomial `f(x, y) = x⁶ + x²y² + y⁶` of Example 3.28 on `VF²`. -/
def example328Poly (x : Fin 2 → VF M) : VF M :=
  (x 0) ^ 6 + (x 0) ^ 2 * (x 1) ^ 2 + (x 1) ^ 6

/-- The polydisc `𝓜² = {(x, y) ∈ VF² | v(x) > 0 ∧ v(y) > 0}` (multiplicatively `P.v x < 1 ∧ P.v y < 1`). -/
def maximalIdealSq (P : PaperGround M) : Set (Fin 2 → VF M) :=
  {x | P.v (x 0) < 1 ∧ P.v (x 1) < 1}

/-- The restriction of `f(x, y) = x⁶ + x²y² + y⁶` to `Y = 𝓜²`. -/
def example328Map (P : PaperGround M) : maximalIdealSq P → VF M :=
  fun x => example328Poly x.val

/-- The nonarchimedean Milnor fiber `𝒳 = f⁻¹(rv(t)^♯) ∩ 𝓜²` of `f(x, y) = x⁶ + x²y² + y⁶` at the
origin over a `KummerGround` `K`. -/
def example328MilnorFiber (K : KummerGround M) : Set (Fin 2 → VF M) :=
  fiberOverSet (example328Map K.toPaperGround) (rvDisc K.rvUniformizer)

/-- The curve `X : x⁶ + x²y² + y⁶ = t` in `VF²` over a `KummerGround` `K`. -/
def example328Curve (K : KummerGround M) : Set (Fin 2 → VF M) :=
  {x | example328Poly x = K.uniformizer.val}

/-- The intersection `X ∩ 𝓜² = f⁻¹(t) ∩ 𝓜²` of the curve `X : f(x, y) = t` with `𝓜²`. -/
def example328CurveInMaximal (K : KummerGround M) : Set (Fin 2 → VF M) :=
  fiberOver (example328Map K.toPaperGround) K.uniformizer.val

namespace FiberDisc

/-- Term for `t ^ 2` in `LRV` (`vfMul t t`). -/
def termSq {α : Type} (t : LRV.Term α) : LRV.Term α :=
  Term.func Fn.vfMul ![t, t]

/-- Term for `t ^ 6` in `LRV` (`(t²) * ((t²) * (t²))`). -/
def termPow6 {α : Type} (t : LRV.Term α) : LRV.Term α :=
  Term.func Fn.vfMul ![termSq t, Term.func Fn.vfMul ![termSq t, termSq t] ]

/-- Term for `x⁶ + x²y² + y⁶` in `LRV`. -/
def termExample328 {α : Type} (tx ty : LRV.Term α) : LRV.Term α :=
  Term.func Fn.vfAdd
    ![Term.func Fn.vfAdd ![termPow6 tx, Term.func Fn.vfMul ![termSq tx, termSq ty] ], termPow6 ty]

theorem realize_termSq {α : Type} (v : α → M) (t : LRV.Term α) (a : VF M)
    (ha : t.realize v = a.val) :
    (termSq t).realize v = (a ^ 2).val := by
  have hsq : a ^ 2 = a * a := sq a
  rw [hsq]
  change Structure.funMap (L := LRV) Fn.vfMul (fun i => (![t, t] i).realize v) = iVFMul a.val a.val
  have heq : (fun i : Fin 2 => (![t, t] i).realize v) = ![a.val, a.val] := by
    funext i; fin_cases i <;> exact ha
  rw [heq]
  rfl

theorem realize_termPow6 {α : Type} (v : α → M) (t : LRV.Term α) (a : VF M)
    (ha : t.realize v = a.val) :
    (termPow6 t).realize v = (a ^ 6).val := by
  have h6 : a ^ 6 = a ^ 2 * (a ^ 2 * a ^ 2) := by ring
  rw [h6]
  have hsq := realize_termSq v t a ha
  have hinner : (Term.func Fn.vfMul ![termSq t, termSq t]).realize v = (a ^ 2 * a ^ 2).val := by
    change Structure.funMap (L := LRV) Fn.vfMul (fun i => (![termSq t, termSq t] i).realize v) =
      iVFMul (a ^ 2).val (a ^ 2).val
    have heq : (fun i : Fin 2 => (![termSq t, termSq t] i).realize v) = ![(a ^ 2).val, (a ^ 2).val] := by
      funext i; fin_cases i <;> exact hsq
    rw [heq]; rfl
  change Structure.funMap (L := LRV) Fn.vfMul
      (fun i => (![termSq t, Term.func Fn.vfMul ![termSq t, termSq t] ] i).realize v) =
    iVFMul (a ^ 2).val (a ^ 2 * a ^ 2).val
  have heq : (fun i : Fin 2 => (![termSq t, Term.func Fn.vfMul ![termSq t, termSq t] ] i).realize v) =
      ![(a ^ 2).val, (a ^ 2 * a ^ 2).val] := by
    funext i; fin_cases i
    · exact hsq
    · exact hinner
  rw [heq]; rfl

theorem realize_termExample328 {α : Type} (v : α → M) (tx ty : LRV.Term α) (x y : VF M)
    (hx : tx.realize v = x.val) (hy : ty.realize v = y.val) :
    (termExample328 tx ty).realize v = (x ^ 6 + x ^ 2 * y ^ 2 + y ^ 6).val := by
  have hx2 := realize_termSq v tx x hx
  have hy2 := realize_termSq v ty y hy
  have hx6 := realize_termPow6 v tx x hx
  have hy6 := realize_termPow6 v ty y hy
  have hmid : (Term.func Fn.vfMul ![termSq tx, termSq ty]).realize v = (x ^ 2 * y ^ 2).val := by
    change Structure.funMap (L := LRV) Fn.vfMul (fun i => (![termSq tx, termSq ty] i).realize v) =
      iVFMul (x ^ 2).val (y ^ 2).val
    have heq : (fun i : Fin 2 => (![termSq tx, termSq ty] i).realize v) = ![(x ^ 2).val, (y ^ 2).val] := by
      funext i; fin_cases i
      · exact hx2
      · exact hy2
    rw [heq]; rfl
  have hleft : (Term.func Fn.vfAdd ![termPow6 tx, Term.func Fn.vfMul ![termSq tx, termSq ty] ]).realize v =
      (x ^ 6 + x ^ 2 * y ^ 2).val := by
    change Structure.funMap (L := LRV) Fn.vfAdd
        (fun i => (![termPow6 tx, Term.func Fn.vfMul ![termSq tx, termSq ty] ] i).realize v) =
      iVFAdd (x ^ 6).val (x ^ 2 * y ^ 2).val
    have heq : (fun i : Fin 2 => (![termPow6 tx, Term.func Fn.vfMul ![termSq tx, termSq ty] ] i).realize v) =
        ![(x ^ 6).val, (x ^ 2 * y ^ 2).val] := by
      funext i; fin_cases i
      · exact hx6
      · exact hmid
    rw [heq]; rfl
  change Structure.funMap (L := LRV) Fn.vfAdd
      (fun i => (![Term.func Fn.vfAdd ![termPow6 tx, Term.func Fn.vfMul ![termSq tx, termSq ty] ],
        termPow6 ty] i).realize v) =
    iVFAdd (x ^ 6 + x ^ 2 * y ^ 2).val (y ^ 6).val
  have heq : (fun i : Fin 2 =>
      (![Term.func Fn.vfAdd ![termPow6 tx, Term.func Fn.vfMul ![termSq tx, termSq ty] ],
        termPow6 ty] i).realize v) =
      ![(x ^ 6 + x ^ 2 * y ^ 2).val, (y ^ 6).val] := by
    funext i; fin_cases i
    · exact hleft
    · exact hy6
  rw [heq]; rfl

/-- Formula in `LRV` (no parameters) expressing `v(t) < 1` (`t ∈ 𝓜`), i.e. `¬ Rel.rvLe (rv(t), rv(1))`. -/
def formulaInMaximal {α : Type} (t : LRV.Term α) : LRV.Formula α :=
  ∼(Relations.formula₂ (L := LRV) Rel.rvLe
    (Term.func Fn.rvMap ![t])
    (Term.func Fn.rvMap ![Term.func Fn.vfOne Fin.elim0]))

theorem realize_formulaInMaximal (P : PaperGround M) {α : Type} (v : α → M)
    (t : LRV.Term α) (x : VF M) (hx : t.realize v = x.val) :
    (formulaInMaximal t).Realize v ↔ P.v x < 1 := by
  have h1 : (Term.func (L := LRV) Fn.vfOne Fin.elim0 : LRV.Term α).realize v = (1 : VF M).val := by
    change Structure.funMap (L := LRV) Fn.vfOne _ = Structure.funMap (L := LRV) Fn.vfOne _
    congr 1; funext i; exact i.elim0
  have hr1 : (Term.func (L := LRV) Fn.rvMap ![t]).realize v = iRv x.val := by
    change Structure.funMap (L := LRV) Fn.rvMap (fun i => (![t] i).realize v) = iRv x.val
    have heq : (fun i : Fin 1 => (![t] i).realize v) = ![x.val] := by
      funext i; fin_cases i; exact hx
    rw [heq]; rfl
  have hr2 : (Term.func (L := LRV) Fn.rvMap ![Term.func Fn.vfOne Fin.elim0]).realize v =
      iRv (1 : VF M).val := by
    change Structure.funMap (L := LRV) Fn.rvMap
        (fun i => (![Term.func (L := LRV) Fn.vfOne Fin.elim0] i).realize v) =
      iRv (1 : VF M).val
    have heq : (fun i : Fin 1 => (![Term.func (L := LRV) Fn.vfOne Fin.elim0] i).realize v) =
        ![(1 : VF M).val] := by
      funext i; fin_cases i; exact h1
    rw [heq]; rfl
  simp only [formulaInMaximal, Formula.realize_not, Formula.realize_rel₂, hr1, hr2]
  change ¬ VFValued.predV (1 : VF M) x ↔ P.v x < 1
  rw [P.hv 1 x, map_one, not_le]

/-- `Y = 𝓜²` is definable without parameters (`∅`). -/
theorem maximalIdealSq_definableOver_empty (P : PaperGround M) :
    VFSetDefinableOver (∅ : Set M) (maximalIdealSq P) := by
  let φ₀ : LRV.Formula (Fin 2) :=
    formulaInMaximal (Term.var (0 : Fin 2)) ⊓ formulaInMaximal (Term.var (1 : Fin 2))
  refine ⟨(LRV.lhomWithConstants (∅ : Set M)).onFormula φ₀, fun x => ?_⟩
  rw [LHom.realize_onFormula]
  simp only [φ₀, Formula.realize_inf]
  exact and_congr
    (realize_formulaInMaximal P _ (Term.var 0) (x 0) rfl).symm
    (realize_formulaInMaximal P _ (Term.var 1) (x 1) rfl).symm

/-- `f(x, y) = x⁶ + x²y² + y⁶` restricted to `Y = 𝓜²` is definable without parameters (`∅`). -/
theorem example328Map_definableOver_empty (P : PaperGround M) :
    VFFunDefinableOver (∅ : Set M) (example328Map P) := by
  let tx : LRV.Term (Fin 2 ⊕ Fin 1) := Term.var (.inl 0)
  let ty : LRV.Term (Fin 2 ⊕ Fin 1) := Term.var (.inl 1)
  let tz : LRV.Term (Fin 2 ⊕ Fin 1) := Term.var (.inr 0)
  let φ₀ : LRV.Formula (Fin 2 ⊕ Fin 1) :=
    (formulaInMaximal tx ⊓ formulaInMaximal ty) ⊓ (termExample328 tx ty).equal tz
  refine ⟨(LRV.lhomWithConstants (∅ : Set M)).onFormula φ₀, fun x y => ?_⟩
  rw [LHom.realize_onFormula]
  simp only [φ₀, Formula.realize_inf, Formula.realize_equal]
  have h1 := realize_formulaInMaximal P (Sum.elim (fun i => (x i).val) ![y.val]) tx (x 0) rfl
  have h2 := realize_formulaInMaximal P (Sum.elim (fun i => (x i).val) ![y.val]) ty (x 1) rfl
  have h3 := realize_termExample328 (Sum.elim (fun i => (x i).val) ![y.val]) tx ty (x 0) (x 1) rfl rfl
  rw [h1, h2, h3]
  change (∃ hx : x ∈ maximalIdealSq P, example328Poly x = y) ↔
    (P.v (x 0) < 1 ∧ P.v (x 1) < 1) ∧ (example328Poly x).val = y.val
  constructor
  · rintro ⟨hx, hfy⟩
    exact ⟨hx, congrArg Subtype.val hfy⟩
  · rintro ⟨hx, hfy⟩
    exact ⟨hx, Subtype.ext hfy⟩

/-- The full function `f(x, y) = x⁶ + x²y² + y⁶` on `VF²` is definable without parameters (`∅`). -/
theorem example328Poly_definableOver_empty :
    VFFunDefinableOver (∅ : Set M) (fun x : (Set.univ : Set (Fin 2 → VF M)) => example328Poly x.val) := by
  let tx : LRV.Term (Fin 2 ⊕ Fin 1) := Term.var (.inl 0)
  let ty : LRV.Term (Fin 2 ⊕ Fin 1) := Term.var (.inl 1)
  let tz : LRV.Term (Fin 2 ⊕ Fin 1) := Term.var (.inr 0)
  let φ₀ : LRV.Formula (Fin 2 ⊕ Fin 1) := (termExample328 tx ty).equal tz
  refine ⟨(LRV.lhomWithConstants (∅ : Set M)).onFormula φ₀, fun x y => ?_⟩
  rw [LHom.realize_onFormula]
  simp only [φ₀, Formula.realize_equal]
  have h3 := realize_termExample328 (Sum.elim (fun i => (x i).val) ![y.val]) tx ty (x 0) (x 1) rfl rfl
  rw [h3]
  change (∃ _ : x ∈ Set.univ, example328Poly x = y) ↔ (example328Poly x).val = y.val
  constructor
  · rintro ⟨_, hfy⟩; exact congrArg Subtype.val hfy
  · intro hfy; exact ⟨trivial, Subtype.ext hfy⟩

theorem maximalIdealSq_definableOver (P : PaperGround M) (A : Set M) :
    VFSetDefinableOver A (maximalIdealSq P) :=
  vfSetDefinableOver_mono (Set.empty_subset A) (maximalIdealSq_definableOver_empty P)

theorem example328Map_definableOver (P : PaperGround M) (A : Set M) :
    VFFunDefinableOver A (example328Map P) :=
  vfFunDefinableOver_mono (Set.empty_subset A) (example328Map_definableOver_empty P)

end FiberDisc

/-- The nonarchimedean Milnor fiber `𝒳 = f⁻¹(rv(t)^♯) ∩ 𝓜²` of `f(x, y) = x⁶ + x²y² + y⁶` as a
`GammaGroundFiniteVFObject` in `VF² × RV⁰` over a `KummerGround` `K`. -/
def example328MilnorFiberVFObj (K : KummerGround M) :
    GammaGroundFiniteVFObject K.hc K.B_Γ where
  vfArity := 2
  rvArity := 0
  domain :=
    @GammaGroundDefSet.ofReal M _ _ K.hc K.B_Γ (rawMixedSpace (M := M) 2 0)
      { carrier := {p : Mixed M 2 0 | p.1 ∈ example328MilnorFiber K}
        definable := FiberDisc.fiberDisc_mixedDefinable (example328Map K.toPaperGround)
          (FiberDisc.example328Map_definableOver K.toPaperGround (K.S : Set M))
          K.rvUniformizer_mem_S }
  finite _ := Set.toFinite _

/-- The intersection `X(ℂ⟨⟨t⟩⟩) ∩ 𝓜² = f⁻¹(t) ∩ 𝓜²` as a `GammaGroundFiniteVFObject` in `VF² × RV⁰`
over a `KummerGround` `K`. -/
def example328CurveInMaximalVFObj (K : KummerGround M) :
    GammaGroundFiniteVFObject K.hc K.B_Γ where
  vfArity := 2
  rvArity := 0
  domain :=
    @GammaGroundDefSet.ofReal M _ _ K.hc K.B_Γ (rawMixedSpace (M := M) 2 0)
      { carrier := {p : Mixed M 2 0 | p.1 ∈ example328CurveInMaximal K}
        definable := FiberDisc.fiberPoint_mixedDefinable (example328Map K.toPaperGround)
          (FiberDisc.example328Map_definableOver K.toPaperGround (K.S : Set M))
          ((K.B₀.mem_iff K.uniformizer.val).mp K.uniformizer.property) }
  finite _ := Set.toFinite _

/-- The curve `X : x⁶ + x²y² + y⁶ = t` as a `GammaGroundFiniteVFObject` in `VF² × RV⁰` over a
`KummerGround` `K`. -/
def example328CurveVFObj (K : KummerGround M) :
    GammaGroundFiniteVFObject K.hc K.B_Γ where
  vfArity := 2
  rvArity := 0
  domain :=
    @GammaGroundDefSet.ofReal M _ _ K.hc K.B_Γ (rawMixedSpace (M := M) 2 0)
      { carrier := {p : Mixed M 2 0 | p.1 ∈ example328Curve K}
        definable := by
          have h := FiberDisc.fiberPoint_mixedDefinable
            (fun x : (Set.univ : Set (Fin 2 → VF M)) => example328Poly x.val)
            (FiberDisc.vfFunDefinableOver_mono (Set.empty_subset (K.S : Set M))
              FiberDisc.example328Poly_definableOver_empty)
            ((K.B₀.mem_iff K.uniformizer.val).mp K.uniformizer.property)
          have hset : {p : Mixed M 2 0 | p.1 ∈ example328Curve K} =
              {p : Mixed M 2 0 | p.1 ∈ fiberOver (fun x : (Set.univ : Set (Fin 2 → VF M)) => example328Poly x.val)
                K.uniformizer.val} := by
            ext p
            simp [example328Curve, fiberOver]
          rw [hset]
          exact h }
  finite _ := Set.toFinite _

/-! #### Example 3.28 over `S = ℝ((t))` (`realLaurentKummerGround` / `closedRealLaurentKummerGround`) -/

/-- **Example 3.28 (bijection over `S = ℝ((t))`, arbitrary Puiseux ambient `P`)**.

Produces a `GammaGroundBijection` from `example328MilnorFiberVFObj` to the product of
`rvDiscVFObj` (at `t`) and `example328CurveInMaximalVFObj` over `realLaurentKummerGround P`,
whose first output coordinate equals `example328Poly`. -/
theorem example_3_28_real_bijection_ambient (P : PuiseuxAmbient) :
    ∃ Φ : GammaGroundBijection
        (example328MilnorFiberVFObj (realLaurentKummerGround P)).domain
        ((rvDiscVFObj (realLaurentKummerGround P).toPaperGround
            (realLaurentKummerGround P).uniformizer.val
            (realLaurentKummerGround P).uniformizer.property).product
          (example328CurveInMaximalVFObj (realLaurentKummerGround P))).domain,
      ∀ q : (example328MilnorFiberVFObj (realLaurentKummerGround P)).domain,
        (Φ.map q).val.1 (Fin.castAdd 2 (0 : Fin 1)) = example328Poly q.val.1 :=
  lemma_3_27A_gammaGroundBijection
    (realLaurentKummerGround P).toPaperGround
    (ambientRealSubfield P)
    (ambientRealSubfield_le_realLaurent P)
    (realLaurentKummerGround P).uniformizer.val
    (realLaurentKummerGround P).uniformizer.property
    (FiberDisc.kummerUniformizer_val_ne_zero (realLaurentKummerGround P))
    (FiberDisc.kummerUniformizer_val_ne_one (realLaurentKummerGround P))
    (example328Map (realLaurentKummerGround P).toPaperGround)
    (FiberDisc.maximalIdealSq_definableOver _ _)
    (FiberDisc.example328Map_definableOver _ _)
    (realLaurent_conditionII P)

/-- **Example 3.28 (bijection over `closedRealLaurentKummerGround`)**. -/
theorem example_3_28_real_bijection :
    ∃ Φ : GammaGroundBijection
        (example328MilnorFiberVFObj closedRealLaurentKummerGround).domain
        ((rvDiscVFObj closedRealLaurentKummerGround.toPaperGround
            closedRealLaurentKummerGround.uniformizer.val
            closedRealLaurentKummerGround.uniformizer.property).product
          (example328CurveInMaximalVFObj closedRealLaurentKummerGround)).domain,
      ∀ q : (example328MilnorFiberVFObj closedRealLaurentKummerGround).domain,
        (Φ.map q).val.1 (Fin.castAdd 2 (0 : Fin 1)) = example328Poly q.val.1 :=
  example_3_28_real_bijection_ambient DiamondIntegral.Section8.Closed.ambient

/-- **Example 3.28 (`K VF_*` identity over `S = ℝ((t))`, arbitrary Puiseux ambient `P`)**:
`[𝒳] = [rv(t)^♯] [X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²]` in `K VF_*`. -/
theorem example_3_28_real_vfClass_ambient (P : PuiseuxAmbient) :
    of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj (realLaurentKummerGround P))) =
      of (gammaGroundVFSemiringClass
        (rvDiscVFObj (realLaurentKummerGround P).toPaperGround
          (realLaurentKummerGround P).uniformizer.val
          (realLaurentKummerGround P).uniformizer.property)) *
      of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj (realLaurentKummerGround P))) :=
  lemma_3_27A_vfClass
    (realLaurentKummerGround P).toPaperGround
    (ambientRealSubfield P)
    (ambientRealSubfield_le_realLaurent P)
    (realLaurentKummerGround P).uniformizer.val
    (realLaurentKummerGround P).uniformizer.property
    (FiberDisc.kummerUniformizer_val_ne_zero (realLaurentKummerGround P))
    (FiberDisc.kummerUniformizer_val_ne_one (realLaurentKummerGround P))
    (example328Map (realLaurentKummerGround P).toPaperGround)
    (FiberDisc.maximalIdealSq_definableOver _ _)
    (FiberDisc.example328Map_definableOver _ _)
    (realLaurent_conditionII P)

/-- **Example 3.28 (equation (3.19), the identity for the thickened fibre, over `S = ℝ((t))`, arbitrary Puiseux ambient `P`)**. -/
theorem example_3_28_real_integral_ambient (P : PuiseuxAmbient) :
    theorem_2_4_vfIntegral (realLaurentKummerGround P).toPaperGround
        (of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj (realLaurentKummerGround P)))) =
      Ideal.Quotient.mk (ispIdeal (realLaurentKummerGround P).toPaperGround)
          (of (rvOneClass (realLaurentKummerGround P).toPaperGround)) *
        theorem_2_4_vfIntegral (realLaurentKummerGround P).toPaperGround
          (of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj (realLaurentKummerGround P)))) :=
  lemma_3_27A_integral
    (realLaurentKummerGround P).toPaperGround
    (ambientRealSubfield P)
    (ambientRealSubfield_le_realLaurent P)
    (realLaurentKummerGround P).uniformizer.val
    (realLaurentKummerGround P).uniformizer.property
    (FiberDisc.kummerUniformizer_val_ne_zero (realLaurentKummerGround P))
    (FiberDisc.kummerUniformizer_val_ne_one (realLaurentKummerGround P))
    (example328Map (realLaurentKummerGround P).toPaperGround)
    (FiberDisc.maximalIdealSq_definableOver _ _)
    (FiberDisc.example328Map_definableOver _ _)
    (realLaurent_conditionII P)

/-- **Example 3.28 (`K VF_*` identity over `closedRealLaurentKummerGround`)**:
`[𝒳] = [rv(t)^♯] [X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²]` in `K VF_*`. -/
theorem example_3_28_real_vfClass :
    of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj closedRealLaurentKummerGround)) =
      of (gammaGroundVFSemiringClass
        (rvDiscVFObj closedRealLaurentKummerGround.toPaperGround
          closedRealLaurentKummerGround.uniformizer.val
          closedRealLaurentKummerGround.uniformizer.property)) *
      of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj closedRealLaurentKummerGround)) :=
  example_3_28_real_vfClass_ambient DiamondIntegral.Section8.Closed.ambient

/-- **Example 3.28 (equation (3.19), the identity for the thickened fibre, over `closedRealLaurentKummerGround`)**. -/
theorem example_3_28_real_integral :
    theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround
        (of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj closedRealLaurentKummerGround))) =
      Ideal.Quotient.mk (ispIdeal closedRealLaurentKummerGround.toPaperGround)
          (of (rvOneClass closedRealLaurentKummerGround.toPaperGround)) *
        theorem_2_4_vfIntegral closedRealLaurentKummerGround.toPaperGround
          (of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj closedRealLaurentKummerGround))) :=
  example_3_28_real_integral_ambient DiamondIntegral.Section8.Closed.ambient

/-! #### Example 3.28 over `S = ℂ((t))` (`puiseuxKummerGround` / `closedPuiseuxKummerGround`) -/

/-- **Example 3.28 (bijection over `S = ℂ((t))`, arbitrary Puiseux ambient `P`)**:
`ℂ((t))`-definable bijection `𝒳 → rv(t)^♯ × (X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²)` whose first coordinate is `f`. -/
theorem example_3_28_complex_bijection_ambient (P : PuiseuxAmbient) :
    ∃ Φ : GammaGroundBijection
        (example328MilnorFiberVFObj (puiseuxKummerGround P)).domain
        ((rvDiscVFObj (puiseuxKummerGround P).toPaperGround
            (puiseuxKummerGround P).uniformizer.val
            (puiseuxKummerGround P).uniformizer.property).product
          (example328CurveInMaximalVFObj (puiseuxKummerGround P))).domain,
      ∀ q : (example328MilnorFiberVFObj (puiseuxKummerGround P)).domain,
        (Φ.map q).val.1 (Fin.castAdd 2 (0 : Fin 1)) = example328Poly q.val.1 :=
  lemma_3_27A_gammaGroundBijection
    (puiseuxKummerGround P).toPaperGround
    (ambientComplexSubfield P)
    (ambientComplexSubfield_le_complexLaurent P)
    (puiseuxKummerGround P).uniformizer.val
    (puiseuxKummerGround P).uniformizer.property
    (FiberDisc.kummerUniformizer_val_ne_zero (puiseuxKummerGround P))
    (FiberDisc.kummerUniformizer_val_ne_one (puiseuxKummerGround P))
    (example328Map (puiseuxKummerGround P).toPaperGround)
    (FiberDisc.maximalIdealSq_definableOver _ _)
    (FiberDisc.example328Map_definableOver _ _)
    (complexLaurent_conditionII P)

/-- **Example 3.28 (bijection over `closedPuiseuxKummerGround`)**. -/
theorem example_3_28_complex_bijection :
    ∃ Φ : GammaGroundBijection
        (example328MilnorFiberVFObj closedPuiseuxKummerGround).domain
        ((rvDiscVFObj closedPuiseuxKummerGround.toPaperGround
            closedPuiseuxKummerGround.uniformizer.val
            closedPuiseuxKummerGround.uniformizer.property).product
          (example328CurveInMaximalVFObj closedPuiseuxKummerGround)).domain,
      ∀ q : (example328MilnorFiberVFObj closedPuiseuxKummerGround).domain,
        (Φ.map q).val.1 (Fin.castAdd 2 (0 : Fin 1)) = example328Poly q.val.1 :=
  example_3_28_complex_bijection_ambient DiamondIntegral.Section8.Closed.ambient

/-- **Example 3.28 (`K VF_*` identity over `S = ℂ((t))`, arbitrary Puiseux ambient `P`)**:
`[𝒳] = [rv(t)^♯] [X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²]` in `K VF_*`. -/
theorem example_3_28_complex_vfClass_ambient (P : PuiseuxAmbient) :
    of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj (puiseuxKummerGround P))) =
      of (gammaGroundVFSemiringClass
        (rvDiscVFObj (puiseuxKummerGround P).toPaperGround
          (puiseuxKummerGround P).uniformizer.val
          (puiseuxKummerGround P).uniformizer.property)) *
      of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj (puiseuxKummerGround P))) :=
  lemma_3_27A_vfClass
    (puiseuxKummerGround P).toPaperGround
    (ambientComplexSubfield P)
    (ambientComplexSubfield_le_complexLaurent P)
    (puiseuxKummerGround P).uniformizer.val
    (puiseuxKummerGround P).uniformizer.property
    (FiberDisc.kummerUniformizer_val_ne_zero (puiseuxKummerGround P))
    (FiberDisc.kummerUniformizer_val_ne_one (puiseuxKummerGround P))
    (example328Map (puiseuxKummerGround P).toPaperGround)
    (FiberDisc.maximalIdealSq_definableOver _ _)
    (FiberDisc.example328Map_definableOver _ _)
    (complexLaurent_conditionII P)

/-- **Example 3.28 (equation (3.19), the identity for the thickened fibre, over `S = ℂ((t))`, arbitrary Puiseux ambient `P`)**. -/
theorem example_3_28_complex_integral_ambient (P : PuiseuxAmbient) :
    theorem_2_4_vfIntegral (puiseuxKummerGround P).toPaperGround
        (of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj (puiseuxKummerGround P)))) =
      Ideal.Quotient.mk (ispIdeal (puiseuxKummerGround P).toPaperGround)
          (of (rvOneClass (puiseuxKummerGround P).toPaperGround)) *
        theorem_2_4_vfIntegral (puiseuxKummerGround P).toPaperGround
          (of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj (puiseuxKummerGround P)))) :=
  lemma_3_27A_integral
    (puiseuxKummerGround P).toPaperGround
    (ambientComplexSubfield P)
    (ambientComplexSubfield_le_complexLaurent P)
    (puiseuxKummerGround P).uniformizer.val
    (puiseuxKummerGround P).uniformizer.property
    (FiberDisc.kummerUniformizer_val_ne_zero (puiseuxKummerGround P))
    (FiberDisc.kummerUniformizer_val_ne_one (puiseuxKummerGround P))
    (example328Map (puiseuxKummerGround P).toPaperGround)
    (FiberDisc.maximalIdealSq_definableOver _ _)
    (FiberDisc.example328Map_definableOver _ _)
    (complexLaurent_conditionII P)

/-- **Example 3.28 (`K VF_*` identity over `closedPuiseuxKummerGround`)**:
`[𝒳] = [rv(t)^♯] [X(ℂ⟨⟨t⟩⟩) ∩ 𝓜²]` in `K VF_*`. -/
theorem example_3_28_complex_vfClass :
    of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj closedPuiseuxKummerGround)) =
      of (gammaGroundVFSemiringClass
        (rvDiscVFObj closedPuiseuxKummerGround.toPaperGround
          closedPuiseuxKummerGround.uniformizer.val
          closedPuiseuxKummerGround.uniformizer.property)) *
      of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj closedPuiseuxKummerGround)) :=
  example_3_28_complex_vfClass_ambient DiamondIntegral.Section8.Closed.ambient

/-- **Example 3.28 (equation (3.19), the identity for the thickened fibre, over `closedPuiseuxKummerGround`)**. -/
theorem example_3_28_complex_integral :
    theorem_2_4_vfIntegral closedPuiseuxKummerGround.toPaperGround
        (of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj closedPuiseuxKummerGround))) =
      Ideal.Quotient.mk (ispIdeal closedPuiseuxKummerGround.toPaperGround)
          (of (rvOneClass closedPuiseuxKummerGround.toPaperGround)) *
        theorem_2_4_vfIntegral closedPuiseuxKummerGround.toPaperGround
          (of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj closedPuiseuxKummerGround))) :=
  example_3_28_complex_integral_ambient DiamondIntegral.Section8.Closed.ambient

/-! #### Additional facts of Example 3.28: `X(ℝ⟨⟨t⟩⟩) ⊆ 𝓜(ℝ⟨⟨t⟩⟩)²`, `X(ℂ⟨⟨t⟩⟩) ⊄ 𝓜²`, and `∫_{ℝ⟨⟨t⟩⟩}` -/

namespace FiberDisc

/-- For any nonzero Hahn series `u : HahnSeries ℚ ℝ`, `u ^ 2` has order `2 * u.order` and
strictly positive leading coefficient `(u.leadingCoeff) ^ 2`. -/
theorem hahn_sq_order_and_leading {u : HahnSeries ℚ ℝ} (hu : u ≠ 0) :
    (u ^ 2).order = 2 * u.order ∧ (u ^ 2).coeff (2 * u.order) = (u.leadingCoeff) ^ 2 := by
  have hord : (u * u).order = u.order + u.order := HahnSeries.order_mul hu hu
  have hlc : (u * u).leadingCoeff = u.leadingCoeff * u.leadingCoeff := HahnSeries.leadingCoeff_mul u u
  rw [sq, sq]
  refine ⟨by rw [hord]; ring, ?_⟩
  have h2 : 2 * u.order = (u * u).order := by rw [hord]; ring
  rw [h2, ← HahnSeries.leadingCoeff_eq, hlc]

theorem hahn_pow6_order_and_leading {u : HahnSeries ℚ ℝ} (hu : u ≠ 0) :
    (u ^ 6).order = 6 * u.order ∧ (u ^ 6).coeff (6 * u.order) = (u.leadingCoeff) ^ 6 := by
  have h2ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h4ne : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
  have h2 := hahn_sq_order_and_leading hu
  have h4ord : (u ^ 4).order = 4 * u.order := by
    have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
    rw [this, HahnSeries.order_mul h2ne h2ne, h2.1]; ring
  have h6ord : (u ^ 6).order = 6 * u.order := by
    have : u ^ 6 = u ^ 4 * u ^ 2 := by ring
    rw [this, HahnSeries.order_mul h4ne h2ne, h4ord, h2.1]; ring
  have h6lc : (u ^ 6).leadingCoeff = (u.leadingCoeff) ^ 6 := by
    have : u ^ 6 = u * (u * (u * (u * (u * u)))) := by ring
    rw [this, HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_mul,
      HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_mul]
    ring
  refine ⟨h6ord, ?_⟩
  rw [← h6ord, ← HahnSeries.leadingCoeff_eq, h6lc]

theorem hahn_pow6_coeff_nonneg {u : HahnSeries ℚ ℝ} (hu : u ≠ 0) {q : ℚ} (hq : q ≤ 6 * u.order) :
    0 ≤ (u ^ 6).coeff q := by
  have h6 := hahn_pow6_order_and_leading hu
  rcases eq_or_lt_of_le hq with rfl | hlt
  · rw [h6.2]
    exact even_iff_two_dvd.mpr (by decide : 2 ∣ 6) |>.pow_nonneg _
  · have h6ne : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    have hltTop : (q : WithTop ℚ) < (u ^ 6).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero h6ne, h6.1]
      exact WithTop.coe_lt_coe.mpr hlt
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hltTop]

theorem hahn_sq_mul_sq_coeff_nonneg {u v : HahnSeries ℚ ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    {q : ℚ} (hq : q ≤ 2 * u.order + 2 * v.order) :
    0 ≤ (u ^ 2 * v ^ 2).coeff q := by
  have h2u : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have h2v : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hord : (u ^ 2 * v ^ 2).order = 2 * u.order + 2 * v.order := by
    rw [HahnSeries.order_mul h2u h2v, (hahn_sq_order_and_leading hu).1,
      (hahn_sq_order_and_leading hv).1]
  rcases eq_or_lt_of_le hq with rfl | hlt
  · rw [← hord, ← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_mul]
    have hlcu : (u ^ 2).leadingCoeff = (u.leadingCoeff) ^ 2 := by
      rw [HahnSeries.leadingCoeff_eq, (hahn_sq_order_and_leading hu).1, (hahn_sq_order_and_leading hu).2]
    have hlcv : (v ^ 2).leadingCoeff = (v.leadingCoeff) ^ 2 := by
      rw [HahnSeries.leadingCoeff_eq, (hahn_sq_order_and_leading hv).1, (hahn_sq_order_and_leading hv).2]
    rw [hlcu, hlcv]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · have hne : u ^ 2 * v ^ 2 ≠ 0 := mul_ne_zero h2u h2v
    have hltTop : (q : WithTop ℚ) < (u ^ 2 * v ^ 2).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, hord]
      exact WithTop.coe_lt_coe.mpr hlt
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hltTop]

/-- In `HahnSeries ℚ ℝ`, any solution `(u, v)` to `u⁶ + u²v² + v⁶ = single 1 1` has all
coefficients at nonpositive exponents equal to `0` (i.e. lies in `𝓜²`). -/
theorem realHahn_example328_pos_order (u v : HahnSeries ℚ ℝ)
    (heq : u ^ 6 + u ^ 2 * v ^ 2 + v ^ 6 = HahnSeries.single (1 : ℚ) (1 : ℝ)) :
    (∀ q : ℚ, q ≤ 0 → u.coeff q = 0) ∧ (∀ q : ℚ, q ≤ 0 → v.coeff q = 0) := by
  have coeff_zero_of_order_pos : ∀ (w : HahnSeries ℚ ℝ), (w ≠ 0 → 0 < w.order) →
      ∀ q : ℚ, q ≤ 0 → w.coeff q = 0 := by
    intro w hw q hq
    by_cases hw0 : w = 0
    · rw [hw0, coeff_zero]
    · apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw0]
      exact WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hq (hw hw0))
  have hs_ord : (HahnSeries.single (1 : ℚ) (1 : ℝ)).order = 1 :=
    HahnSeries.order_single one_ne_zero
  by_cases hu0 : u = 0
  · subst hu0
    have hv6 : v ^ 6 = HahnSeries.single (1 : ℚ) (1 : ℝ) := by simpa using heq
    have hv0 : v ≠ 0 := by
      intro h; rw [h, zero_pow (by decide)] at hv6
      exact (HahnSeries.single_ne_zero one_ne_zero) hv6.symm
    have hvord : 0 < v.order := by
      have h6 := (hahn_pow6_order_and_leading hv0).1
      rw [hv6, hs_ord] at h6
      linarith
    exact ⟨fun q _ => by simp, coeff_zero_of_order_pos v (fun _ => hvord)⟩
  · by_cases hv0 : v = 0
    · subst hv0
      have hu6 : u ^ 6 = HahnSeries.single (1 : ℚ) (1 : ℝ) := by simpa using heq
      have huord : 0 < u.order := by
        have h6 := (hahn_pow6_order_and_leading hu0).1
        rw [hu6, hs_ord] at h6
        linarith
      exact ⟨coeff_zero_of_order_pos u (fun _ => huord), fun q _ => by simp⟩
    · have hmin_pos : 0 < min u.order v.order := by
        by_contra hle
        push Not at hle
        set m := min u.order v.order
        have hm_le_u : m ≤ u.order := min_le_left _ _
        have hm_le_v : m ≤ v.order := min_le_right _ _
        have h6m_le_u : 6 * m ≤ 6 * u.order := by linarith
        have h6m_le_v : 6 * m ≤ 6 * v.order := by linarith
        have h6m_le_uv : 6 * m ≤ 2 * u.order + 2 * v.order := by linarith
        have h1 : 0 ≤ (u ^ 6).coeff (6 * m) := hahn_pow6_coeff_nonneg hu0 h6m_le_u
        have h2 : 0 ≤ (u ^ 2 * v ^ 2).coeff (6 * m) := hahn_sq_mul_sq_coeff_nonneg hu0 hv0 h6m_le_uv
        have h3 : 0 ≤ (v ^ 6).coeff (6 * m) := hahn_pow6_coeff_nonneg hv0 h6m_le_v
        have hstrict : 0 < (u ^ 6).coeff (6 * m) + (u ^ 2 * v ^ 2).coeff (6 * m) + (v ^ 6).coeff (6 * m) := by
          rcases min_cases u.order v.order with ⟨hm, _⟩ | ⟨hm, _⟩
          · have hmeq : m = u.order := hm
            have hpos : 0 < (u ^ 6).coeff (6 * m) := by
              rw [hmeq, (hahn_pow6_order_and_leading hu0).2]
              have hne : u.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hu0
              have : (u.leadingCoeff) ^ 6 = ((u.leadingCoeff) ^ 3) ^ 2 := by ring
              rw [this]
              exact sq_pos_of_ne_zero (pow_ne_zero 3 hne)
            linarith
          · have hmeq : m = v.order := hm
            have hpos : 0 < (v ^ 6).coeff (6 * m) := by
              rw [hmeq, (hahn_pow6_order_and_leading hv0).2]
              have hne : v.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hv0
              have : (v.leadingCoeff) ^ 6 = ((v.leadingCoeff) ^ 3) ^ 2 := by ring
              rw [this]
              exact sq_pos_of_ne_zero (pow_ne_zero 3 hne)
            linarith
        have hcoeff_eq := congrArg (fun s : HahnSeries ℚ ℝ => s.coeff (6 * m)) heq
        rw [coeff_add, coeff_add] at hcoeff_eq
        have hne1 : 6 * m ≠ (1 : ℚ) := by linarith
        rw [coeff_single_of_ne hne1] at hcoeff_eq
        linarith
      exact ⟨coeff_zero_of_order_pos u (fun _ => lt_of_lt_of_le hmin_pos (min_le_left _ _)),
        coeff_zero_of_order_pos v (fun _ => lt_of_lt_of_le hmin_pos (min_le_right _ _))⟩

end FiberDisc

/-- **Example 3.28 (`X ⊆ 𝓜(ℝ⟨⟨t⟩⟩)²`)**.

Over `realLaurentKummerGround P`, the `ℝ⟨⟨t⟩⟩`-trace of `example328CurveVFObj` coincides with the
`ℝ⟨⟨t⟩⟩`-trace of `example328CurveInMaximalVFObj`, so every `ℝ⟨⟨t⟩⟩`-point of `X` has both
coordinates in the maximal ideal. -/
theorem example_3_28_realCurve_subset_maximalIdealSq (P : PuiseuxAmbient) :
    (realPuiseuxHenselianSubstructure P).trace
        (example328CurveVFObj (realLaurentKummerGround P)).domain.carrier =
      (realPuiseuxHenselianSubstructure P).trace
        (example328CurveInMaximalVFObj (realLaurentKummerGround P)).domain.carrier := by
  ext p
  constructor
  · rintro ⟨hpX, hpM⟩
    have hx_mem : (p.1 : Fin 2 → VF P.N) (0 : Fin 2) ∈ ambientRealPuiseuxSubfield P := by
      have h0 := hpM.1 (0 : Fin 2)
      exact (vfFieldCarrier_vf (ambientRealPuiseuxSubfield P) ((p.1 : Fin 2 → VF P.N) (0 : Fin 2))).mp h0
    have hy_mem : (p.1 : Fin 2 → VF P.N) (1 : Fin 2) ∈ ambientRealPuiseuxSubfield P := by
      have h1 := hpM.1 (1 : Fin 2)
      exact (vfFieldCarrier_vf (ambientRealPuiseuxSubfield P) ((p.1 : Fin 2 → VF P.N) (1 : Fin 2))).mp h1
    obtain ⟨rx, hrx⟩ := hx_mem
    obtain ⟨ry, hry⟩ := hy_mem
    have ht_eq : (realLaurentKummerGround P).uniformizer.val =
        ambientRealPuiseuxHom P (realLaurentToRealPuiseux (HahnSeries.single (1 : ℤ) (1 : ℝ))) := by
      change ambientRealLaurentHom P (HahnSeries.single (1 : ℤ) (1 : ℝ)) = _
      rw [ambientRealLaurentHom_eq_comp_realPuiseux]
      rfl
    have hpoly : rx ^ 6 + rx ^ 2 * ry ^ 2 + ry ^ 6 =
        realLaurentToRealPuiseux (HahnSeries.single (1 : ℤ) (1 : ℝ)) := by
      apply (ambientRealPuiseuxHom P).injective
      simp only [map_add, map_mul, map_pow, hrx, hry, ← ht_eq]
      exact hpX
    have hsingle : ((realLaurentToRealPuiseux (HahnSeries.single (1 : ℤ) (1 : ℝ)) : RealPuiseux) :
        HahnSeries ℚ ℝ) = HahnSeries.single (1 : ℚ) (1 : ℝ) := by
      ext q
      change (laurentToRational (k := ℝ) (n := 1) (by omega)
        (HahnSeries.single (1 : ℤ) (1 : ℝ))).coeff q = _
      by_cases hq : q = 1
      · subst hq
        have h1 : rationalExponentMap 1 (1 : ℤ) = (1 : ℚ) := by
          change (1 : ℚ) / (1 : ℕ) = 1; simp
        have hc : (laurentToRational (k := ℝ) (n := 1) (by omega)
            (HahnSeries.single (1 : ℤ) (1 : ℝ))).coeff (rationalExponentMap 1 1) =
            (HahnSeries.single (1 : ℤ) (1 : ℝ)).coeff 1 := HahnSeries.embDomain_coeff
        rw [← h1, hc, coeff_single_same, coeff_single_same]
      · rw [coeff_single_of_ne hq]
        by_cases hmem : q ∈ Set.range (rationalExponentMap 1)
        · obtain ⟨z, rfl⟩ := hmem
          have hz1 : z ≠ 1 := by
            intro h1; apply hq; subst h1; change (1 : ℚ) / (1 : ℕ) = 1; simp
          have hc : (laurentToRational (k := ℝ) (n := 1) (by omega)
              (HahnSeries.single (1 : ℤ) (1 : ℝ))).coeff (rationalExponentMap 1 z) =
              (HahnSeries.single (1 : ℤ) (1 : ℝ)).coeff z := HahnSeries.embDomain_coeff
          rw [hc, coeff_single_of_ne hz1]
        · exact HahnSeries.embDomain_of_notMem_range hmem
    have hEqHahn : (rx : HahnSeries ℚ ℝ) ^ 6 + (rx : HahnSeries ℚ ℝ) ^ 2 * (ry : HahnSeries ℚ ℝ) ^ 2 +
        (ry : HahnSeries ℚ ℝ) ^ 6 = HahnSeries.single (1 : ℚ) (1 : ℝ) := by
      have hval := congrArg (fun s : RealPuiseux => (s : HahnSeries ℚ ℝ)) hpoly
      simpa only [Subfield.coe_add, Subfield.coe_mul, SubmonoidClass.coe_pow, hsingle] using hval
    have ⟨hux, huy⟩ := FiberDisc.realHahn_example328_pos_order rx.val ry.val hEqHahn
    have hvx : (realLaurentKummerGround P).v ((p.1 : Fin 2 → VF P.N) (0 : Fin 2)) < 1 := by
      rw [← hrx]
      exact (Trace.ambientRealPuiseuxHom_val_lt_one_iff P (realLaurentKummerGround P).v
        (realLaurentKummerGround P).hv rx).mpr hux
    have hvy : (realLaurentKummerGround P).v ((p.1 : Fin 2 → VF P.N) (1 : Fin 2)) < 1 := by
      rw [← hry]
      exact (Trace.ambientRealPuiseuxHom_val_lt_one_iff P (realLaurentKummerGround P).v
        (realLaurentKummerGround P).hv ry).mpr huy
    exact ⟨⟨⟨hvx, hvy⟩, hpX⟩, hpM⟩
  · rintro ⟨⟨_, hpX⟩, hpM⟩
    exact ⟨hpX, hpM⟩

/-- **Example 3.28 (`X(ℂ⟨⟨t⟩⟩)` is not contained in `𝓜²`)**.

Shown in the ambient algebraically closed valued field `VF(U)` of any `KummerGround` `K`:
for every `x ∈ VF` there is `y ∈ VF` with `f(x, y) = t`, and in particular taking `x = t⁻¹`
gives a point of `X` outside `𝓜²` (with `v(x) < 0` additively, i.e., `1 < K.v x`). -/
theorem example_3_28_complexCurve_not_subset_maximalIdealSq (K : KummerGround M) :
    (∀ x : VF M, ∃ y : VF M, ![x, y] ∈ example328Curve K) ∧
    ¬ example328Curve K ⊆ maximalIdealSq K.toPaperGround := by
  letI : IsAlgClosed (VF M) := VFAlgClosed.isAlgClosed_vfType
  have hfiber : ∀ x : VF M, ∃ y : VF M, ![x, y] ∈ example328Curve K := by
    intro x
    let g : Polynomial (VF M) :=
      Polynomial.X ^ 6 + Polynomial.C (x ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (x ^ 6 - K.uniformizer.val)
    have hdeg : g.natDegree = 6 := by
      have hlt : (Polynomial.C (x ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (x ^ 6 - K.uniformizer.val)).natDegree < (Polynomial.X ^ 6 : Polynomial (VF M)).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have h1 : (Polynomial.C (x ^ 2) * Polynomial.X ^ 2).natDegree ≤ 2 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
        have h2 : (Polynomial.C (x ^ 6 - K.uniformizer.val)).natDegree = 0 :=
          Polynomial.natDegree_C _
        have h3 := Polynomial.natDegree_add_le
          (Polynomial.C (x ^ 2) * Polynomial.X ^ 2) (Polynomial.C (x ^ 6 - K.uniformizer.val))
        omega
      have heq : g = Polynomial.X ^ 6 +
          (Polynomial.C (x ^ 2) * Polynomial.X ^ 2 + Polynomial.C (x ^ 6 - K.uniformizer.val)) := by
        dsimp only [g]; ring
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hdeg0 : g.degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root g hdeg0
    refine ⟨y, ?_⟩
    have hy' : y ^ 6 + x ^ 2 * y ^ 2 + (x ^ 6 - K.uniformizer.val) = 0 := by
      simpa [g] using hy
    change x ^ 6 + x ^ 2 * y ^ 2 + y ^ 6 = K.uniformizer.val
    linear_combination hy'
  refine ⟨hfiber, ?_⟩
  intro hsub
  obtain ⟨y, hy⟩ := hfiber (K.uniformizer.val)⁻¹
  have hmem := hsub hy
  have hlt1 : K.v (K.uniformizer.val)⁻¹ < 1 := hmem.1
  have ht_pos : (1 : Values.GammaTop (M := M)) < Values.vfValueHom K.uniformizer.val :=
    FiberDisc.kummerUniformizer_one_lt_vfValueHom K
  have ht_lt1 : K.v K.uniformizer.val < 1 := by
    have h1 : iLe (iRv (1 : VF M).val) (iRv K.uniformizer.val.val) := by
      have hle : Values.vrv (rv M (1 : VF M)) ≤ Values.vrv (rv M K.uniformizer.val) := by
        change Values.vfValueHom (1 : VF M) ≤ Values.vfValueHom K.uniformizer.val
        rw [map_one]
        exact ht_pos.le
      exact (Values.vrv_le_iff (rv M (1 : VF M)) (rv M K.uniformizer.val)).mp hle
    have h2 : ¬ iLe (iRv K.uniformizer.val.val) (iRv (1 : VF M).val) := by
      have hnle : ¬ Values.vrv (rv M K.uniformizer.val) ≤ Values.vrv (rv M (1 : VF M)) := by
        change ¬ Values.vfValueHom K.uniformizer.val ≤ Values.vfValueHom (1 : VF M)
        rw [map_one]
        exact not_le_of_gt ht_pos
      exact mt (Values.vrv_le_iff (rv M K.uniformizer.val) (rv M (1 : VF M))).mpr hnle
    have hv1 : K.v K.uniformizer.val ≤ 1 := by
      simpa only [map_one] using (K.hv K.uniformizer.val 1).mp h1
    have hv2 : ¬ (1 ≤ K.v K.uniformizer.val) := by
      simpa only [map_one] using mt (K.hv 1 K.uniformizer.val).mpr h2
    exact lt_of_le_of_ne hv1 (fun h => hv2 h.symm.le)
  have ht_ne0 : K.uniformizer.val ≠ 0 := FiberDisc.kummerUniformizer_val_ne_zero K
  have hmul : K.v K.uniformizer.val * K.v (K.uniformizer.val)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht_ne0, map_one]
  have hlt_prod : K.v K.uniformizer.val * K.v (K.uniformizer.val)⁻¹ < 1 := by
    calc K.v K.uniformizer.val * K.v (K.uniformizer.val)⁻¹
        ≤ K.v K.uniformizer.val * 1 := mul_le_mul_of_nonneg_left hlt1.le zero_le
      _ = K.v K.uniformizer.val := mul_one _
      _ < 1 := ht_lt1
  exact (ne_of_lt hlt_prod) hmul

/-- **Example 3.28 (real-Puiseux trace bijection via functional closedness)**.

There is a bijection between the `ℝ⟨⟨t⟩⟩`-trace of `example328MilnorFiberVFObj` and the
`ℝ⟨⟨t⟩⟩`-trace of the product of `rvDiscVFObj` (at `t`) and `example328CurveVFObj` over
`closedRealLaurentKummerGround`. -/
theorem example_3_28_realTrace_bijection :
    Nonempty
      (closedRealPuiseuxHenselianSubstructure.trace
          (example328MilnorFiberVFObj closedRealLaurentKummerGround).domain.carrier ≃
        closedRealPuiseuxHenselianSubstructure.trace
          ((rvDiscVFObj closedRealLaurentKummerGround.toPaperGround
              closedRealLaurentKummerGround.uniformizer.val
              closedRealLaurentKummerGround.uniformizer.property).product
            (example328CurveVFObj closedRealLaurentKummerGround)).domain.carrier) := by
  obtain ⟨Φ, _⟩ := example_3_28_real_bijection
  let e1 := closedRealPuiseuxHenselianSubstructure.traceEquivOfMixedBijection Φ
  have htr : closedRealPuiseuxHenselianSubstructure.trace
        (example328CurveVFObj closedRealLaurentKummerGround).domain.carrier =
      closedRealPuiseuxHenselianSubstructure.trace
        (example328CurveInMaximalVFObj closedRealLaurentKummerGround).domain.carrier :=
    example_3_28_realCurve_subset_maximalIdealSq DiamondIntegral.Section8.Closed.ambient
  let e2 :
      closedRealPuiseuxHenselianSubstructure.trace
        ((rvDiscVFObj closedRealLaurentKummerGround.toPaperGround
            closedRealLaurentKummerGround.uniformizer.val
            closedRealLaurentKummerGround.uniformizer.property).product
          (example328CurveInMaximalVFObj closedRealLaurentKummerGround)).domain.carrier ≃
      closedRealPuiseuxHenselianSubstructure.trace
        ((rvDiscVFObj closedRealLaurentKummerGround.toPaperGround
            closedRealLaurentKummerGround.uniformizer.val
            closedRealLaurentKummerGround.uniformizer.property).product
          (example328CurveVFObj closedRealLaurentKummerGround)).domain.carrier :=
    { toFun := fun ⟨w, hw, hwM⟩ => by
        have hw' := (mem_gammaGroundMixedProductDomain _ _ w).mp hw
        have hright : (w.1 ∘ Fin.natAdd 1, w.2 ∘ Fin.natAdd 0) ∈
            closedRealPuiseuxHenselianSubstructure.trace
              (example328CurveInMaximalVFObj closedRealLaurentKummerGround).domain.carrier :=
          ⟨hw'.2, fun i => hwM.1 (Fin.natAdd 1 i), fun j => j.elim0⟩
        have hright' := (Set.ext_iff.mp htr _).mpr hright
        exact ⟨w, (mem_gammaGroundMixedProductDomain _ _ w).mpr ⟨hw'.1, hright'.1⟩, hwM⟩
      invFun := fun ⟨w, hw, hwM⟩ => by
        have hw' := (mem_gammaGroundMixedProductDomain _ _ w).mp hw
        have hright : (w.1 ∘ Fin.natAdd 1, w.2 ∘ Fin.natAdd 0) ∈
            closedRealPuiseuxHenselianSubstructure.trace
              (example328CurveVFObj closedRealLaurentKummerGround).domain.carrier :=
          ⟨hw'.2, fun i => hwM.1 (Fin.natAdd 1 i), fun j => j.elim0⟩
        have hright' := (Set.ext_iff.mp htr _).mp hright
        exact ⟨w, (mem_gammaGroundMixedProductDomain _ _ w).mpr ⟨hw'.1, hright'.1⟩, hwM⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e1.trans e2⟩

/-- **Example 3.28 (`∫_{ℝ⟨⟨t⟩⟩} [𝒳¹] = [1] ∫_{ℝ⟨⟨t⟩⟩} [X]`)**.

In the trace Grothendieck ring over `closedRealPuiseuxHenselianSubstructure`, the integral of the
Milnor fiber object `example328MilnorFiberVFObj closedRealLaurentKummerGround` equals `[1]` times
the integral of the curve object `example328CurveVFObj closedRealLaurentKummerGround`. -/
theorem example_3_28_realTrace_integral :
    traceVFIntegral closedRealPuiseuxHenselianSubstructure
        (of (traceVFSemiringClass
          (closedRealPuiseuxHenselianSubstructure.vfTraceObj
            (example328MilnorFiberVFObj closedRealLaurentKummerGround)))) =
      Ideal.Quotient.mk (ispIdealM closedRealPuiseuxHenselianSubstructure)
          (of (rvOneClassM closedRealPuiseuxHenselianSubstructure)) *
        traceVFIntegral closedRealPuiseuxHenselianSubstructure
          (of (traceVFSemiringClass
            (closedRealPuiseuxHenselianSubstructure.vfTraceObj
              (example328CurveVFObj closedRealLaurentKummerGround)))) := by
  let M := closedRealPuiseuxHenselianSubstructure
  have hcomm := RingHom.congr_fun (traceVFIntegral_commutes_with_vfIntegral M)
    (of (gammaGroundVFSemiringClass (example328MilnorFiberVFObj closedRealLaurentKummerGround)))
  have hcommX := RingHom.congr_fun (traceVFIntegral_commutes_with_vfIntegral M)
    (of (gammaGroundVFSemiringClass (example328CurveInMaximalVFObj closedRealLaurentKummerGround)))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    vfTraceRingHom_of, vfTraceHom_class] at hcomm hcommX
  have hX_obj : M.vfTraceObj (example328CurveInMaximalVFObj closedRealLaurentKummerGround) =
      M.vfTraceObj (example328CurveVFObj closedRealLaurentKummerGround) := by
    have htr : M.trace (example328CurveInMaximalVFObj closedRealLaurentKummerGround).domain.carrier =
        M.trace (example328CurveVFObj closedRealLaurentKummerGround).domain.carrier :=
      (example_3_28_realCurve_subset_maximalIdealSq DiamondIntegral.Section8.Closed.ambient).symm
    change TraceVFObj.mk 2 0
        (M.trace (example328CurveInMaximalVFObj closedRealLaurentKummerGround).domain.carrier) _ =
      TraceVFObj.mk 2 0
        (M.trace (example328CurveVFObj closedRealLaurentKummerGround).domain.carrier) _
    simp only [htr]
  rw [hcomm, example_3_28_real_integral, map_mul, ← hcommX, hX_obj]
  congr 1
  rw [rvQuotientTraceRingHom_mk, rvTraceRingHom_of, rvTraceHom_class]

end Example328

end MotivicMilnor.Section3
