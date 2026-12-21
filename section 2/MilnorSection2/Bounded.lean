import MilnorSection2.Setting
import MilnorSection2.ValueHull
import MilnorSection2.Tensor
import «section 2».Boundedness
import «section 3».Section2GammaLinearityDischarged
import «section 3».GammaGroundMeasuredVFData
import «section 4».RVBoundedPositiveTensor
import «section 4».RVBoundedDecomposition
import «section 4».RVStrictBoundedComparison
import «section 4».RVBoundedTensorComparison
import «section 4».GammaBoundedMapImage
import FubiniTheorems.Prerequisites.Euler.Section3TensorComparisonSquares
import FubiniTheorems.Prerequisites.Euler.Section3GammaCodeBridge
import «section 6».DefinableInvariance
import «section 6».DiamondCategory
import «section 6».DiamondGroupoid
import «section 6».MeasuredRVLiftGeometry
import «section 7».Remark728
import «section 7».Corollary727Rings

/-!
# Section 2 · Bounded objects, (2.3), invariance, and the diamond category `μVF^◇[*]`

Formalization of the four paragraphs of Section 2 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin) between Theorem 2.4 and Notation 2.5, in the standing setting
`PaperGround M` (`MilnorSection2/Setting.lean`).

## Conventions and encodings

* **Multiplicative value group and order convention**:
  The paper writes `Γ` additively (`0`, `γ + δ`, `−γ`, `v(0) = ∞`) with valuation order (`v(a) > 0`
  for `a ∈ M`). In `special_transformations`, `fubini_theorems`, and `diamond_integral`:
  - `GammaInfinity M = Values.GammaTop (M := M)` and `Gamma M = Values.Gamma (M := M)` carry the
    **paper's valuation order** (`Values.infinity` is the top element, `vfValue 0 = Values.infinity`,
    `Values.vrv (rvZero M) = Values.infinity`, and `a ∈ M` iff `(1 : Gamma M).val < vfValue a`),
    while the group operation on `Gamma M` is written **multiplicatively** (`1` is additive `0`,
    `γ * δ` is `γ + δ`, `γ⁻¹` is `−γ`). Thus `[γ, ∞]` is `Set.Icc γ.val Values.infinity`
    (equivalently `{x | γ.val ≤ x}`), `[−γ, γ]` is `Set.Icc (γ⁻¹).val γ.val`, and `Γ^+` is
    `{γ : Gamma M | 1 ≤ γ}` (and strictly positive elements `{γ : Gamma M | 1 < γ}`).
  - By contrast, Mathlib's `Valuation (VF M) P.G` (`P.v`) uses Krull order, which reverses the
    valuation order (`vfValue a ≤ vfValue b ↔ P.v b ≤ P.v a`, `a ∈ M ↔ P.v a < 1`).
* **Doubly bounded `RV` conventions**:
  `DiamondIntegral.Section4.RVBoundedCharts.BoundedChart` (used for `RVBoundedPositiveTensor` and
  `RVBoundedRing`) bounds only the nonzero `RV` coordinates, leaving `∞ = iRVZero` coordinates
  unconstrained, whereas the literal doubly bounded box `[γ⁻¹, γ]^n` excludes `∞`
  (`RVStrictBoundedComparison.StrictChart`). `rvStrictBoundedEquiv` records
  `RVStrictBoundedComparison.equivalence`, showing the two rings are canonically isomorphic.
* **Tensor product in (2.3)**:
  As in [Forey–Yin, §3–4] and `MilnorSection2/Tensor.lean`, `⊗` denotes the balanced tensor product
  over `K₊μΓ^fin[*]` (`RVBoundedPositiveTensor.FinitePositive P.B_Γ`). The positive homomorphism
  `muPsiDB` is `RVBoundedPositiveTensor.comparison P.B_Γ`, and its groupification `muPsiDBGroup`
  (`RVBoundedBalancedTensor.comparison P.B_Γ`) is proved to be the restriction of `muPsiGroup P`
  from `MilnorSection2/Tensor.lean` (`muPsiDBGroup_restriction_of_muPsiGroup`).
* **Finite subsets in Example 1**:
  The empty set `∅ ⊆ VF` is vacuously `γ`-invariant (the empty union of polydiscs); the assertion
  that finite subsets of `VF` fail to be invariant is formalized for nonempty finite subsets
  (`A.Nonempty`, `A.Finite`).
* **Diamond category `μVF^◇[k]` as a `CategoryTheory.Groupoid`**:
  `DiamondVFObject P k` is `DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) (P.S : Set M) k`.
  In `diamond_integral`, `DiamondCategory.Morphism` carries an explicit chosen exceptional set
  `bad`; `DiamondVFMorphism P A B` packages the underlying definable map `f : Map A.carrier B.carrier`
  together with the proposition that it is witnessed by a `DiamondCategory.Morphism P.G A B`. Thus
  morphisms are literally honest definable bijections closed under identity, composition, and
  two-sided inversion, giving an honest `CategoryTheory.Groupoid (DiamondVFObject P k)` instance
  without passing to any quotient category.
* **Auxiliary namespace**:
  All helper definitions and lemmas live in `MotivicMilnor.Section2.Bounded`; only the paper's
  definitions and assertions live in `MotivicMilnor.Section2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section6 DiamondIntegral.Section7
open Algebra.GrothendieckAddGroup
open scoped BigOperators TensorProduct

namespace MotivicMilnor.Section2

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]

/-! ### Auxiliary lemmas and constructions (`MotivicMilnor.Section2.Bounded`) -/

namespace Bounded

/-- Reversal bridge between the valuation order on `GammaInfinity M` (`vfValue`) and Mathlib's
Krull order on `P.v : Valuation (VF M) P.G`. -/
theorem vfValue_le_iff_v_ge (P : PaperGround M) (a b : VF M) :
    vfValue a ≤ vfValue b ↔ P.v b ≤ P.v a := by
  rw [← P.hv b a]
  exact (Values.vf_pred_iff_gamma_le b a).symm

/-- Reversal bridge for strict inequality: `(1 : Gamma M).val < vfValue a ↔ P.v a < 1`. -/
theorem one_lt_vfValue_iff_v_lt_one (P : PaperGround M) (a : VF M) :
    (1 : Gamma M).val < vfValue a ↔ P.v a < 1 := by
  have h1 : vfValue (1 : VF M) = (1 : Gamma M).val := Values.vf_value_one
  rw [← h1, lt_iff_le_not_ge, lt_iff_le_not_ge, vfValue_le_iff_v_ge P 1 a,
    vfValue_le_iff_v_ge P a 1, map_one]

/-- Over `PaperGround M`, every `P.B_Γ`-definable set is already `(P.S : Set M)`-definable, because
`P.gamma_eq` ensures every `γ ∈ P.B_Γ.gamma = Γ(S)` has a nonzero `RV`-representative in `P.S`
(`remark_2_1_point_in_S_rv`). -/
theorem gammaGroundDefinable_B_Γ_iff_real (P : PaperGround M) (Q : Space LRV M) (A : Set Q.Carrier) :
    GammaGroundDefinable P.hc P.B_Γ Q A ↔ Q.Definable (P.S : Set M) A := by
  constructor
  · rintro ⟨k, γ, hγ, hA⟩
    let V := (volumeGammaSpace P.hc).power (Fin k)
    choose t htv htS using fun i : Fin k => (remark_2_1_point_in_S_rv P (γ i)).mpr (hγ i)
    let raw : V.Index → M := fun ij => (t ij.1).val.val
    have hdom : raw ∈ V.domain := fun i =>
      ⟨(t i).val.property, fun h0 => (t i).property (Subtype.ext h0)⟩
    have hdec : V.decode ⟨raw, hdom⟩ = γ := by
      funext i
      exact Subtype.ext (congrArg Subtype.val (htv i))
    have hreal : Q.Definable (realCodeParameters P.B_Γ.real ⟨raw, hdom⟩) A :=
      hA.over_real_code ⟨raw, hdom⟩ hdec
    have hsub : realCodeParameters P.B_Γ.real ⟨raw, hdom⟩ ⊆ (P.S : Set M) := by
      rintro x (hx | ⟨⟨i, _⟩, rfl⟩)
      · exact hx
      · exact htS i
    exact hreal.mono Q hsub
  · intro h
    exact GammaGroundDefinable.of_real h

/-- Helper: there exists a strictly positive element `1 < η` in `Gamma M` (from `P.gamma_nontrivial`). -/
theorem exists_gt_one (P : PaperGround M) : ∃ η : Gamma M, (1 : Gamma M) < η := by
  obtain ⟨γ, _, hne⟩ := P.gamma_nontrivial
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨γ⁻¹, one_lt_inv'.mpr hlt⟩
  · exact ⟨γ, hgt⟩

/-- Helper: `vfValue` of a sum satisfies the ultrametric inequality
`min (vfValue a) (vfValue b) ≤ vfValue (a + b)`. -/
theorem vfValue_min_le_add (a b : VF M) :
    min (vfValue a) (vfValue b) ≤ vfValue (a + b) := by
  have h := vfValue_min_le_sub a (-b)
  rw [sub_neg_eq_add, vfValue_neg] at h
  exact h

/-- Helper: strict monotonicity of powers `n ↦ η ^ n` for `1 < η` in `Gamma M`. -/
theorem pow_strictMono {η : Gamma M} (hη : (1 : Gamma M) < η) :
    StrictMono (fun n : ℕ => η ^ n) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [pow_succ]
  exact lt_mul_of_one_lt_right' (η ^ n) hη

/-- Graph of the volume form `ω` of a measured `VF`-object `(A, ω) ∈ μVF[k]` inside
`ValuedCoordinates k A.arity 1`. -/
def muVFGraph {P : PaperGround M} {k : ℕ} (A : GammaGroundMeasuredVFData P.hc P.B_Γ k) :
    Set (ValuedCoordinates (M := M) k A.arity 1) :=
  {p | ∃ h : p.1 ∈ A.domain.carrier, p.2 0 = (gammaGroundFormValue A.form ⟨p.1, h⟩).val}

/-- Ambient valued-coordinate set of a `VF`-object `A ∈ VF[k]` inside
`ValuedCoordinates A.vfArity A.rvArity 0`. -/
def vfObjectSet [TopologicalSpace (VF M)] {P : PaperGround M} {k : ℕ}
    (A : GammaGroundVFObject P.hc P.B_Γ k) :
    Set (ValuedCoordinates (M := M) A.vfArity A.rvArity 0) :=
  {p | p.1 ∈ A.domain.carrier}

/-- Ambient valued-coordinate set of an `RV`-subset `U ⊆ RV_∞^n` inside
`ValuedCoordinates 0 n 0`. -/
def rvDomainSet {n : ℕ} (U : Set (Fin n → RVInfinity M)) :
    Set (ValuedCoordinates (M := M) 0 n 0) :=
  {p | p.1.2 ∈ U}

/-- Graph of `f = U.volume` for an `RV`-object `(U, f) ∈ RV[k]` inside
`ValuedCoordinates 0 (U.arity + k) 0`. -/
def rvObjectGraph {P : PaperGround M} {k : ℕ} (U : GammaGroundRVObject P.hc P.B_Γ k) :
    Set (ValuedCoordinates (M := M) 0 (U.arity + k) 0) :=
  {p | ∃ u : U.domain, p.1.2 = Fin.append u.val (U.volume u).val}

/-- Graph of the volume form `ω = U.form` for a measured `RV`-object `(U, f, ω) ∈ μRV[k]` inside
`ValuedCoordinates 0 U.underlying.arity 1`. -/
def muRVFormGraph {P : PaperGround M} {k : ℕ} (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) :
    Set (ValuedCoordinates (M := M) 0 U.underlying.arity 1) :=
  {p | ∃ u : U.underlying.domain, p.1.2 = u.val ∧ p.2 0 = (gammaGroundFormValue U.form u).val}

/-- Combined graph of `(f, ω)` for a measured `RV`-object `(U, f, ω) ∈ μRV[k]` inside
`ValuedCoordinates 0 (U.underlying.arity + k) 1`. -/
def muRVObjectGraph {P : PaperGround M} {k : ℕ} (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) :
    Set (ValuedCoordinates (M := M) 0 (U.underlying.arity + k) 1) :=
  {p | ∃ u : U.underlying.domain,
    p.1.2 = Fin.append u.val (U.underlying.volume u).val ∧
    p.2 0 = (gammaGroundFormValue U.form u).val}

/-- Ambient valued-coordinate set of a `Γ`-object `I ∈ Γ[k]` inside
`ValuedCoordinates 0 0 k`. -/
def gammaObjectSet {P : PaperGround M} {k : ℕ} (I : GammaGroundGammaObject P.hc P.B_Γ k) :
    Set (ValuedCoordinates (M := M) 0 0 k) :=
  {p | ∃ a : I.Carrier, p.2 = fun i => (I.coordinates a i).val}

/-- Graph of the volume form `ω` of a measured `Γ`-object `(I, ω) ∈ μΓ[k]` inside
`ValuedCoordinates 0 0 (k + 1)`. -/
def muGammaObjectGraph {P : PaperGround M} {k : ℕ} (I : GammaGroundMeasuredGammaObject P.hc P.B_Γ k) :
    Set (ValuedCoordinates (M := M) 0 0 (k + 1)) :=
  {p | ∃ a : I.underlying.Carrier,
    p.2 = Fin.snoc (fun i => (I.underlying.coordinates a i).val) (I.weight a).val}

/-- Coordinatewise unpacking of `valuationCoordinates p i` for `p : ValuedCoordinates n m l`. -/
theorem forall_valuationCoordinates_iff {n m l : ℕ} (p : ValuedCoordinates (M := M) n m l)
    (Q : GammaInfinity M → Prop) :
    (∀ i : Fin (n + m + l), Q (valuationCoordinates p i)) ↔
      (∀ i : Fin n, Q (vfValue (p.1.1 i))) ∧
      (∀ j : Fin m, Q (Values.vrv (p.1.2 j))) ∧
      (∀ r : Fin l, Q (p.2 r)) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_, fun r => ?_⟩
    · simpa [valuationCoordinates, Fin.append_left, coordinateValues] using
        h ((i.castAdd m).castAdd l)
    · simpa [valuationCoordinates, Fin.append_left, Fin.append_right] using
        h ((Fin.natAdd n j).castAdd l)
    · simpa [valuationCoordinates, Fin.append_right] using
        h (Fin.natAdd (n + m) r)
  · rintro ⟨hVF, hRV, hG⟩ i
    refine Fin.addCases ?_ (fun r => ?_) i
    · intro k
      refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · simpa [valuationCoordinates, Fin.append_left, coordinateValues] using hVF a
      · simpa [valuationCoordinates, Fin.append_left, Fin.append_right] using hRV b
    · simpa [valuationCoordinates, Fin.append_right] using hG r

/-- Equivalence between `IsDoublyBounded (rvDomainSet U)` and `RVValueDoublyBounded U`. -/
theorem isDoublyBounded_rvDomainSet_iff {n : ℕ} (U : Set (Fin n → RVInfinity M)) :
    DiamondIntegral.Section2.IsDoublyBounded (rvDomainSet U) ↔ RVValueDoublyBounded U := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, fun u hu j => ?_⟩
    have hp : ((Fin.elim0, u), Fin.elim0) ∈ rvDomainSet U := hu
    have hall := (doublyBoundedBy_iff γ (rvDomainSet U)).mp hγ _ hp
    exact ((forall_valuationCoordinates_iff ((Fin.elim0, u), Fin.elim0)
      (fun x => (γ⁻¹).val ≤ x ∧ x ≤ γ.val)).mp hall).2.1 j
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, (doublyBoundedBy_iff γ (rvDomainSet U)).mpr fun p hp => ?_⟩
    refine (forall_valuationCoordinates_iff p (fun x => (γ⁻¹).val ≤ x ∧ x ≤ γ.val)).mpr
      ⟨fun i => i.elim0, fun j => hγ p.1.2 hp j, fun r => r.elim0⟩

/-- Equivalence between `IsBounded` on `vfProjection A` and `VFBounded A`. -/
def vfProjection {n m : ℕ} (A : Set (Mixed M n m)) : Set (ValuedCoordinates (M := M) n 0 0) :=
  {p | p.1.1 ∈ Prod.fst '' A}

/-- Equivalence between `IsDoublyBounded` on `rvProjection A` and `RVSupportDoublyBounded A`. -/
def rvProjection {n m : ℕ} (A : Set (Mixed M n m)) : Set (ValuedCoordinates (M := M) 0 m 0) :=
  {p | p.1.2 ∈ Prod.snd '' A}

theorem isBounded_vfProjection_iff {n m : ℕ} (A : Set (Mixed M n m)) :
    DiamondIntegral.Section2.IsBounded (vfProjection A) ↔ VFBounded A := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, fun q hq i => ?_⟩
    have hp : ((q.1, Fin.elim0), Fin.elim0) ∈ vfProjection A := ⟨q, hq, rfl⟩
    have hall := (boundedBy_iff γ (vfProjection A)).mp hγ _ hp
    exact ((forall_valuationCoordinates_iff ((q.1, Fin.elim0), Fin.elim0) (fun x => γ.val ≤ x)).mp hall).1 i
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, (boundedBy_iff γ (vfProjection A)).mpr fun p hp => ?_⟩
    obtain ⟨q, hq, hqp⟩ := hp
    refine (forall_valuationCoordinates_iff p (fun x => γ.val ≤ x)).mpr
      ⟨fun i => hqp ▸ hγ q hq i, fun j => j.elim0, fun r => r.elim0⟩

theorem isDoublyBounded_rvProjection_iff {n m : ℕ} (A : Set (Mixed M n m)) :
    DiamondIntegral.Section2.IsDoublyBounded (rvProjection A) ↔ RVSupportDoublyBounded A := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, fun q hq j => ?_⟩
    have hp : ((Fin.elim0, q.2), Fin.elim0) ∈ rvProjection A := ⟨q, hq, rfl⟩
    have hall := (doublyBoundedBy_iff γ (rvProjection A)).mp hγ _ hp
    exact ((forall_valuationCoordinates_iff ((Fin.elim0, q.2), Fin.elim0)
      (fun x => (γ⁻¹).val ≤ x ∧ x ≤ γ.val)).mp hall).2.1 j
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, (doublyBoundedBy_iff γ (rvProjection A)).mpr fun p hp => ?_⟩
    obtain ⟨q, hq, hqp⟩ := hp
    refine (forall_valuationCoordinates_iff p (fun x => (γ⁻¹).val ≤ x ∧ x ≤ γ.val)).mpr
      ⟨fun i => i.elim0, fun j => hqp ▸ hγ q hq j, fun r => r.elim0⟩

/-- A `GammaGroundMeasuredRVObject` whose domain is `RVValueDoublyBounded` charts to a
`RVStrictBoundedComparison.StrictChart` (both `DomainBounded` and `InfinityFree`). -/
def strictChartOfDoublyBounded {P : PaperGround M} {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k)
    (hU : RVValueDoublyBounded U.underlying.domain.carrier) :
    RVStrictBoundedComparison.StrictChart P.B_Γ k where
  toChart := Section3MeasuredRVChartBridge.chart U
  domain_bounded := by
    obtain ⟨β, hβ⟩ := hU
    refine ⟨β, fun u hu i hnz => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hu
    have hval := hβ t ht i
    have hnz_t : t i ≠ rvZero M := RVValueDoublyBounded.nonzero ⟨β, hβ⟩ t ht i
    have heq : (codeValue (t i).val).val = Values.vrv (t i) :=
      nonzero_rv_codeValue_val (t i) hnz_t
    change (β⁻¹).val ≤ (codeValue (t i).val).val ∧ (codeValue (t i).val).val ≤ β.val
    rw [heq]
    exact hval
  infinity_free := by
    intro u hu i
    obtain ⟨t, ht, rfl⟩ := hu
    intro h0
    exact RVValueDoublyBounded.nonzero hU t ht i (Subtype.ext h0)

/-- Shorthand for `DiamondCategory.Morphism P.G A B` with the valuation instance `P.valued`. -/
abbrev DiamondMorphismRaw (P : PaperGround M) {n : ℕ}
    (A B : DiamondCategory.VFObject (M := M) (P.S : Set M) n) :=
  letI := P.valued
  DiamondCategory.Morphism P.G A B

/-- Shorthand for `DiamondCategory.ObjectFactorization P.G A B f` with `P.valued`. -/
abbrev DiamondObjectFactorizationRaw (P : PaperGround M) {n : ℕ}
    (A B : DiamondCategory.VFObject (M := M) (P.S : Set M) n) (f : Map A.carrier B.carrier) :=
  letI := P.valued
  DiamondCategory.ObjectFactorization P.G A B f

/-- Shorthand for `DiamondCategory.UnaryFactorization P.G A B f` with `P.valued`. -/
abbrev DiamondUnaryFactorizationRaw (P : PaperGround M) {n r s : ℕ}
    (A : DefSet (rawMixedSpace (M := M) n r) (P.S : Set M))
    (B : DefSet (rawMixedSpace (M := M) n s) (P.S : Set M)) (f : Map A B) :=
  letI := P.valued
  DiamondCategory.UnaryFactorization P.G A B f

/-- Shorthand for `DiamondCategory.Isomorphic P.G A B` with `P.valued`. -/
abbrev DiamondIsomorphicRaw (P : PaperGround M) {n : ℕ}
    (A B : DiamondCategory.VFObject (M := M) (P.S : Set M) n) :=
  letI := P.valued
  DiamondCategory.Isomorphic P.G A B

/-- Underlying definable map of a `DiamondMorphismRaw P A B` (resolving `P.valued`). -/
def DiamondMorphismRaw.toMap {P : PaperGround M} {n : ℕ}
    {A B : DiamondCategory.VFObject (M := M) (P.S : Set M) n}
    (Φ : DiamondMorphismRaw P A B) : Map A.carrier B.carrier := by
  letI : Valued (VF M) P.G := P.valued
  exact Φ.map

theorem DiamondMorphismRaw.toBijective {P : PaperGround M} {n : ℕ}
    {A B : DiamondCategory.VFObject (M := M) (P.S : Set M) n}
    (Φ : DiamondMorphismRaw P A B) : Function.Bijective Φ.toMap := by
  letI : Valued (VF M) P.G := P.valued
  exact Φ.bijective

theorem DiamondMorphismRaw.toChain {P : PaperGround M} {n : ℕ}
    {A B : DiamondCategory.VFObject (M := M) (P.S : Set M) n}
    (Φ : DiamondMorphismRaw P A B) : DiamondObjectFactorizationRaw P A B Φ.toMap := by
  letI : Valued (VF M) P.G := P.valued
  exact Φ.chain

/-- Exact-map version of `DiamondGroupoid.morphism_of_generic`: produces a witness
`Φ : DiamondCategory.Morphism P.G A B` whose underlying map is literally `f`. -/
theorem morphism_of_generic_exact (P : PaperGround M) {n : ℕ}
    {A B : DiamondCategory.VFObject (M := M) (P.S : Set M) n}
    (f : Map A.carrier B.carrier) (hb : Function.Bijective f)
    (hF : DiamondObjectFactorizationRaw P A B f)
    (hgen : ∀ p : A.carrier, AlgebraicIndependent (vfParameterField (P.S : Set M)) p.val.1 →
      ∃ L, HasMixedVFDerivativeAt f p L ∧
        vfValue (LinearMap.toMatrix' L).det =
          (gammaMapValue A.form p / gammaMapValue B.form (f p)).val) :
    ∃ Φ : DiamondMorphismRaw P A B, Φ.toMap = f := by
  letI : Valued (VF M) P.G := P.valued
  letI : CharZero (VF M) := P.charZero
  by_cases hn : n = 0
  · subst hn
    exact ⟨{
      map := f
      bijective := hb
      chain := hF
      bad := DefSet.empty _ (P.S : Set M)
      bad_subset := Set.empty_subset _
      bad_small := Or.inr rfl
      measure := fun p _ => hgen p algebraicIndependent_empty_type }, rfl⟩
  · obtain ⟨E, hEsub, hEdim, hE⟩ := exists_mixedGammaJacobian_exception P.hc P.hs P.hsmall
      (Nat.pos_of_ne_zero hn) f (gammaMapDiv P.hc A.form (B.form.comp f)) hgen
    exact ⟨{
      map := f
      bijective := hb
      chain := hF
      bad := E
      bad_subset := hEsub
      bad_small := Or.inl hEdim
      measure := fun p hp => hE p hp }, rfl⟩

/-- Exact-map inverse witness for a `DiamondCategory.Morphism`: the inverse definable map
`Φ.toMap.inverse Φ.toBijective` is itself witnessed by a `DiamondCategory.Morphism`. -/
theorem morphism_inv_exact (P : PaperGround M) {n : ℕ}
    {A B : DiamondCategory.VFObject (M := M) (P.S : Set M) n}
    (Φ : DiamondMorphismRaw P A B) :
    ∃ Ψ : DiamondMorphismRaw P B A, Ψ.toMap = Φ.toMap.inverse Φ.toBijective := by
  letI : Valued (VF M) P.G := P.valued
  letI : CharZero (VF M) := P.charZero
  let g := Φ.map.inverse Φ.bijective
  have hg : Function.Bijective g := DiamondGroupoid.inverse_bijective Φ.map Φ.bijective
  refine morphism_of_generic_exact P g hg
    (DiamondGroupoid.chain_inverse P.h00 P.hc P.hκ.le P.hs P.hsmall P.hv Φ.chain Φ.bijective)
    (fun q hq => ?_)
  have hp := independent_map_of_finiteFibres P.hc g (Map.finiteFibres_of_injective hg.1) q hq
  obtain ⟨L, hL, hdet⟩ := DiamondGroupoid.Morphism.generic P.hc Φ (g q) hp
  obtain ⟨D, hD⟩ := mixedDifferentiableAt_of_independent P.hc P.hκ.le P.hs P.hsmall P.hv g q hq
  have hfq : Φ.map (g q) = q := Map.apply_inverse Φ.map Φ.bijective q
  have hD' : HasMixedVFDerivativeAt g (Φ.map (g q)) D := by
    rw [hfq]
    exact hD
  have hprod := mixedVFJacobian_inverse_product Φ.map g (Map.inverse_apply Φ.map Φ.bijective)
    (g q) L D hL hD'
  refine ⟨D, hD, ?_⟩
  have h1 : vfValue (LinearMap.toMatrix' D).det * vfValue (LinearMap.toMatrix' L).det = 1 := by
    have h := congrArg Values.vfValueHom hprod
    rw [map_mul, map_one] at h
    exact h
  rw [hdet, hfq] at h1
  rw [eq_inv_of_mul_eq_one_left h1, ← Values.gamma_val_inv]
  change ((gammaMapValue A.form (g q) / gammaMapValue B.form q)⁻¹).val =
    (gammaMapValue B.form q / gammaMapValue A.form (g q)).val
  rw [inv_div]

/-- Exact-map composition witness for two `DiamondCategory.Morphism`s: the composite definable map
`Ψ.toMap.comp Φ.toMap` is witnessed by a `DiamondCategory.Morphism`. -/
theorem morphism_comp_exact (P : PaperGround M) {n : ℕ}
    {A B C : DiamondCategory.VFObject (M := M) (P.S : Set M) n}
    (Φ : DiamondMorphismRaw P A B) (Ψ : DiamondMorphismRaw P B C) :
    ∃ Χ : DiamondMorphismRaw P A C, Χ.toMap = Ψ.toMap.comp Φ.toMap := by
  letI : Valued (VF M) P.G := P.valued
  refine morphism_of_generic_exact P (Ψ.map.comp Φ.map) (Ψ.bijective.comp Φ.bijective)
    (DiamondCategory.ObjectFactorization.comp Φ.chain Ψ.chain) (fun p hp => ?_)
  obtain ⟨L, hL, hJ⟩ := DiamondGroupoid.Morphism.generic P.hc Φ p hp
  have hq := independent_map_of_finiteFibres P.hc Φ.map (Map.finiteFibres_of_injective Φ.bijective.1) p hp
  obtain ⟨D, hD, hK⟩ := DiamondGroupoid.Morphism.generic P.hc Ψ (Φ.map p) hq
  refine ⟨D.comp L, mixedDerivative_comp Φ.map Ψ.map p hL hD, ?_⟩
  rw [LinearMap.toMatrix'_comp, Matrix.det_mul]
  change Values.vfValueHom (_ * _) = _
  rw [map_mul]
  change vfValue (LinearMap.toMatrix' D).det * vfValue (LinearMap.toMatrix' L).det = _
  rw [hK, hJ, ← Values.gamma_val_mul]
  apply congrArg (fun z : Gamma M => z.val)
  change (gammaMapValue B.form (Φ.map p) / gammaMapValue C.form (Ψ.map (Φ.map p))) *
      (gammaMapValue A.form p / gammaMapValue B.form (Φ.map p)) =
    gammaMapValue A.form p / gammaMapValue C.form (Ψ.map (Φ.map p))
  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end Bounded

/-! ### Part 1: Bounded and doubly bounded sets & objects; Lemma 2.41 consequence -/

/-- A set `A` (possibly involving `Γ`-coordinates) is bounded when applying `v`, `vrv`, and `id` on
the `VF`-, `RV`-, and `Γ`-coordinates sends `A` into a box `[γ, ∞]^n` for some `γ ∈ Γ`.

Encoded via `DiamondIntegral.Section2.IsBounded` on
`ValuedCoordinates n m l = VF^n × RV_∞^m × Γ_∞^l`. Here `GammaInfinity M = Values.GammaTop M`
carries the paper's valuation order (`Values.infinity` at top), so `x ∈ [γ, ∞]` means
`γ.val ≤ x`. -/
def IsBoundedSet (_P : PaperGround M) {n m l : ℕ}
    (A : Set (ValuedCoordinates (M := M) n m l)) : Prop :=
  DiamondIntegral.Section2.IsBounded A

/-- A set `A` (possibly involving `Γ`-coordinates) is doubly bounded when its image under `v`,
`vrv`, and `id` in the `VF`-, `RV`-, and `Γ`-coordinates lies in a box `[−γ, γ]^n` for some
`γ ∈ Γ`.

Encoded via `DiamondIntegral.Section2.IsDoublyBounded` on `ValuedCoordinates n m l`. Since `Gamma M`
is written multiplicatively in the Lean libraries, the additive box `[−γ, γ]^n` is
`[γ⁻¹, γ]^n = Set.Icc (γ⁻¹).val γ.val` in each coordinate (which automatically excludes `∞`). -/
def IsDoublyBoundedSet (_P : PaperGround M) {n m l : ℕ}
    (A : Set (ValuedCoordinates (M := M) n m l)) : Prop :=
  DiamondIntegral.Section2.IsDoublyBounded A

/-- Box characterization of `IsBoundedSet`: `valim(A) ⊆ [γ, ∞]^{n+m+l}` for some `γ ∈ Γ`. -/
theorem isBoundedSet_iff_box (P : PaperGround M) {n m l : ℕ}
    (A : Set (ValuedCoordinates (M := M) n m l)) :
    IsBoundedSet P A ↔
      ∃ γ : Gamma M, valim A ⊆ {x | ∀ i, x i ∈ Set.Icc γ.val Values.infinity} := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, fun x hx i => ⟨hγ x hx i, Values.le_infinity _⟩⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, fun x hx i => (hγ hx i).1⟩

/-- Box characterization of `IsDoublyBoundedSet`: `valim(A) ⊆ [γ⁻¹, γ]^{n+m+l}` (additively
`[−γ, γ]^{n+m+l}`) for some `γ ∈ Γ`. -/
theorem isDoublyBoundedSet_iff_box (P : PaperGround M) {n m l : ℕ}
    (A : Set (ValuedCoordinates (M := M) n m l)) :
    IsDoublyBoundedSet P A ↔
      ∃ γ : Gamma M, valim A ⊆ {x | ∀ i, x i ∈ Set.Icc (γ⁻¹).val γ.val} :=
  Iff.rfl

/-- Explicit coordinatewise characterization of `IsBoundedSet` after applying `v`, `vrv`, `id` in
the `VF`-, `RV`-, `Γ`-coordinates, respectively. -/
theorem isBoundedSet_iff_coords (P : PaperGround M) {n m l : ℕ}
    (A : Set (ValuedCoordinates (M := M) n m l)) :
    IsBoundedSet P A ↔
      ∃ γ : Gamma M, ∀ p ∈ A,
        (∀ i, γ.val ≤ vfValue (p.1.1 i)) ∧
        (∀ j, γ.val ≤ Values.vrv (p.1.2 j)) ∧
        (∀ r, γ.val ≤ p.2 r) := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, fun p hp => (Bounded.forall_valuationCoordinates_iff p _).mp ?_⟩
    exact (boundedBy_iff γ A).mp hγ p hp
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, (boundedBy_iff γ A).mpr fun p hp => ?_⟩
    exact (Bounded.forall_valuationCoordinates_iff p _).mpr (hγ p hp)

/-- Explicit coordinatewise characterization of `IsDoublyBoundedSet` after applying `v`, `vrv`, `id`
in the `VF`-, `RV`-, `Γ`-coordinates, respectively. -/
theorem isDoublyBoundedSet_iff_coords (P : PaperGround M) {n m l : ℕ}
    (A : Set (ValuedCoordinates (M := M) n m l)) :
    IsDoublyBoundedSet P A ↔
      ∃ γ : Gamma M, ∀ p ∈ A,
        (∀ i, (γ⁻¹).val ≤ vfValue (p.1.1 i) ∧ vfValue (p.1.1 i) ≤ γ.val) ∧
        (∀ j, (γ⁻¹).val ≤ Values.vrv (p.1.2 j) ∧ Values.vrv (p.1.2 j) ≤ γ.val) ∧
        (∀ r, (γ⁻¹).val ≤ p.2 r ∧ p.2 r ≤ γ.val) := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, fun p hp =>
      (Bounded.forall_valuationCoordinates_iff p (fun x => (γ⁻¹).val ≤ x ∧ x ≤ γ.val)).mp ?_⟩
    exact (doublyBoundedBy_iff γ A).mp hγ p hp
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, (doublyBoundedBy_iff γ A).mpr fun p hp => ?_⟩
    exact (Bounded.forall_valuationCoordinates_iff p (fun x => (γ⁻¹).val ≤ x ∧ x ≤ γ.val)).mpr
      (hγ p hp)

/-- Every doubly bounded set is bounded (with lower bound `γ⁻¹`). -/
theorem isDoublyBoundedSet_imp_isBoundedSet (P : PaperGround M) {n m l : ℕ}
    {A : Set (ValuedCoordinates (M := M) n m l)} (hA : IsDoublyBoundedSet P A) :
    IsBoundedSet P A := by
  obtain ⟨γ, hγ⟩ := hA
  exact ⟨γ⁻¹, fun x hx i => (hγ x hx i).1⟩

/-- Every doubly bounded set avoids `0` in `VF`-coordinates, `∞ = rv(0)` in `RV`-coordinates, and
`∞` in `Γ`-coordinates. -/
theorem isDoublyBoundedSet_no_infinity (P : PaperGround M) {n m l : ℕ}
    {A : Set (ValuedCoordinates (M := M) n m l)} (hA : IsDoublyBoundedSet P A)
    {p : ValuedCoordinates (M := M) n m l} (hp : p ∈ A) :
    (∀ i, p.1.1 i ≠ 0) ∧ (∀ j, p.1.2 j ≠ rvZero M) ∧ (∀ r, p.2 r ≠ Values.infinity) := by
  obtain ⟨γ, hγ⟩ := hA
  exact ⟨fun i => hγ.vf_ne_zero hp i, fun j => hγ.rv_ne_zero hp j,
    fun r => hγ.gamma_ne_infinity hp r⟩

/-- Boundedness of an object `(A, ω) ∈ μVF[k]`: defined as boundedness of the graph
`Bounded.muVFGraph A` of `ω`. -/
def IsBoundedMuVFObject (P : PaperGround M) {k : ℕ}
    (A : GammaGroundMeasuredVFData P.hc P.B_Γ k) : Prop :=
  IsBoundedSet P (Bounded.muVFGraph A)

/-- Double boundedness of an object `(A, ω) ∈ μVF[k]`: defined as double boundedness of the graph
`Bounded.muVFGraph A` of `ω`. -/
def IsDoublyBoundedMuVFObject (P : PaperGround M) {k : ℕ}
    (A : GammaGroundMeasuredVFData P.hc P.B_Γ k) : Prop :=
  IsDoublyBoundedSet P (Bounded.muVFGraph A)

/-- Boundedness of an object `A ∈ VF[k]`, defined as `IsBoundedSet P (Bounded.vfObjectSet A)`
(the analogous condition in `VF[k]` to the graph condition in `μVF[k]`). -/
def IsBoundedVFObject (P : PaperGround M) {k : ℕ} :
    letI := P.valued
    GammaGroundVFObject P.hc P.B_Γ k → Prop := by
  letI := P.valued
  exact fun A => IsBoundedSet P (Bounded.vfObjectSet A)

/-- Double boundedness of an object in `VF[k]`. -/
def IsDoublyBoundedVFObject (P : PaperGround M) {k : ℕ} :
    letI := P.valued
    GammaGroundVFObject P.hc P.B_Γ k → Prop := by
  letI := P.valued
  exact fun A => IsDoublyBoundedSet P (Bounded.vfObjectSet A)

/-- Boundedness of an object `(U, f) ∈ RV[k]` (the graph of `f` is bounded). -/
def IsBoundedRVObject (P : PaperGround M) {k : ℕ}
    (U : GammaGroundRVObject P.hc P.B_Γ k) : Prop :=
  IsBoundedSet P (Bounded.rvObjectGraph U)

/-- Double boundedness of an object `(U, f) ∈ RV[k]` (the graph of `f` is doubly bounded). -/
def IsDoublyBoundedRVObject (P : PaperGround M) {k : ℕ}
    (U : GammaGroundRVObject P.hc P.B_Γ k) : Prop :=
  IsDoublyBoundedSet P (Bounded.rvObjectGraph U)

/-- Boundedness of a measured `RV`-object `(U, f, ω) ∈ μRV[k]`, defined as boundedness of
`Bounded.muRVObjectGraph U` (combining the graphs of `f` and `ω`). -/
def IsBoundedMuRVObject (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) : Prop :=
  IsBoundedSet P (Bounded.muRVObjectGraph U)

/-- Double boundedness of an object `(U, f, ω) ∈ μRV[k]`. -/
def IsDoublyBoundedMuRVObject (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) : Prop :=
  IsDoublyBoundedSet P (Bounded.muRVObjectGraph U)

/-- Boundedness of an object `I ∈ Γ[k]`. -/
def IsBoundedGammaObject (P : PaperGround M) {k : ℕ}
    (I : GammaGroundGammaObject P.hc P.B_Γ k) : Prop :=
  IsBoundedSet P (Bounded.gammaObjectSet I)

/-- Double boundedness of an object `I ∈ Γ[k]`. -/
def IsDoublyBoundedGammaObject (P : PaperGround M) {k : ℕ}
    (I : GammaGroundGammaObject P.hc P.B_Γ k) : Prop :=
  IsDoublyBoundedSet P (Bounded.gammaObjectSet I)

/-- Boundedness of an object `(I, ω) ∈ μΓ[k]` (the graph of `ω` is bounded). -/
def IsBoundedMuGammaObject (P : PaperGround M) {k : ℕ}
    (I : GammaGroundMeasuredGammaObject P.hc P.B_Γ k) : Prop :=
  IsBoundedSet P (Bounded.muGammaObjectGraph I)

/-- Double boundedness of an object `(I, ω) ∈ μΓ[k]` (the graph of `ω` is doubly bounded). -/
def IsDoublyBoundedMuGammaObject (P : PaperGround M) {k : ℕ}
    (I : GammaGroundMeasuredGammaObject P.hc P.B_Γ k) : Prop :=
  IsDoublyBoundedSet P (Bounded.muGammaObjectGraph I)

/-- Characterization of boundedness for `(U, f, ω) ∈ μRV[k]`: `IsBoundedMuRVObject P U` holds if
and only if the graphs of `f` (`IsBoundedRVObject P U.underlying`) and `ω`
(`Bounded.muRVFormGraph U`) are both bounded. -/
theorem isBoundedMuRVObject_iff_graphs (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) :
    IsBoundedMuRVObject P U ↔
      IsBoundedRVObject P U.underlying ∧ IsBoundedSet P (Bounded.muRVFormGraph U) := by
  rw [IsBoundedMuRVObject, IsBoundedRVObject, isBoundedSet_iff_coords, isBoundedSet_iff_coords,
    isBoundedSet_iff_coords]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨γ, ?_⟩, ⟨γ, ?_⟩⟩
    · rintro p ⟨u, hu⟩
      let q : ValuedCoordinates (M := M) 0 (U.underlying.arity + k) 1 :=
        ((Fin.elim0, Fin.append u.val (U.underlying.volume u).val),
          fun _ => (gammaGroundFormValue U.form u).val)
      have hq := hγ q ⟨u, rfl, rfl⟩
      refine ⟨fun i => i.elim0, fun j => ?_, fun r => r.elim0⟩
      rw [hu]
      exact hq.2.1 j
    · rintro p ⟨u, hu, hω⟩
      let q : ValuedCoordinates (M := M) 0 (U.underlying.arity + k) 1 :=
        ((Fin.elim0, Fin.append u.val (U.underlying.volume u).val),
          fun _ => (gammaGroundFormValue U.form u).val)
      have hq := hγ q ⟨u, rfl, rfl⟩
      refine ⟨fun i => i.elim0, fun j => ?_, fun r => ?_⟩
      · rw [hu]
        simpa [q, Fin.append_left] using hq.2.1 (Fin.castAdd k j)
      · have hr : r = 0 := Subsingleton.elim _ _
        subst hr
        rw [hω]
        exact hq.2.2 0
  · rintro ⟨⟨γ₁, hγ₁⟩, ⟨γ₂, hγ₂⟩⟩
    refine ⟨min γ₁ γ₂, ?_⟩
    rintro p ⟨u, hu, hω⟩
    have h1 := hγ₁ ((Fin.elim0, Fin.append u.val (U.underlying.volume u).val), Fin.elim0) ⟨u, rfl⟩
    have h2 := hγ₂ ((Fin.elim0, u.val), fun _ => (gammaGroundFormValue U.form u).val) ⟨u, rfl, rfl⟩
    have hm1 : (min γ₁ γ₂).val ≤ γ₁.val := min_le_left γ₁ γ₂
    have hm2 : (min γ₁ γ₂).val ≤ γ₂.val := min_le_right γ₁ γ₂
    refine ⟨fun i => i.elim0, fun j => ?_, fun r => ?_⟩
    · rw [hu]
      exact hm1.trans (h1.2.1 j)
    · have hr : r = 0 := Subsingleton.elim _ _
      subst hr
      rw [hω]
      exact hm2.trans (h2.2.2 0)

/-- Doubly bounded counterpart of `isBoundedMuRVObject_iff_graphs`: an object `(U, f, ω) ∈ μRV[k]`
is doubly bounded iff the graphs of `f` and `ω` are both doubly bounded. -/
theorem isDoublyBoundedMuRVObject_iff_graphs (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) :
    IsDoublyBoundedMuRVObject P U ↔
      IsDoublyBoundedRVObject P U.underlying ∧ IsDoublyBoundedSet P (Bounded.muRVFormGraph U) := by
  rw [IsDoublyBoundedMuRVObject, IsDoublyBoundedRVObject, isDoublyBoundedSet_iff_coords,
    isDoublyBoundedSet_iff_coords, isDoublyBoundedSet_iff_coords]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨γ, ?_⟩, ⟨γ, ?_⟩⟩
    · rintro p ⟨u, hu⟩
      let q : ValuedCoordinates (M := M) 0 (U.underlying.arity + k) 1 :=
        ((Fin.elim0, Fin.append u.val (U.underlying.volume u).val),
          fun _ => (gammaGroundFormValue U.form u).val)
      have hq := hγ q ⟨u, rfl, rfl⟩
      refine ⟨fun i => i.elim0, fun j => ?_, fun r => r.elim0⟩
      rw [hu]
      exact hq.2.1 j
    · rintro p ⟨u, hu, hω⟩
      let q : ValuedCoordinates (M := M) 0 (U.underlying.arity + k) 1 :=
        ((Fin.elim0, Fin.append u.val (U.underlying.volume u).val),
          fun _ => (gammaGroundFormValue U.form u).val)
      have hq := hγ q ⟨u, rfl, rfl⟩
      refine ⟨fun i => i.elim0, fun j => ?_, fun r => ?_⟩
      · rw [hu]
        simpa [q, Fin.append_left] using hq.2.1 (Fin.castAdd k j)
      · have hr : r = 0 := Subsingleton.elim _ _
        subst hr
        rw [hω]
        exact hq.2.2 0
  · rintro ⟨⟨γ₁, hγ₁⟩, ⟨γ₂, hγ₂⟩⟩
    refine ⟨max γ₁ γ₂, ?_⟩
    rintro p ⟨u, hu, hω⟩
    have h1 := hγ₁ ((Fin.elim0, Fin.append u.val (U.underlying.volume u).val), Fin.elim0) ⟨u, rfl⟩
    have h2 := hγ₂ ((Fin.elim0, u.val), fun _ => (gammaGroundFormValue U.form u).val) ⟨u, rfl, rfl⟩
    have hi1 : ((max γ₁ γ₂)⁻¹).val ≤ (γ₁⁻¹).val := inv_le_inv_iff.mpr (le_max_left γ₁ γ₂)
    have hi2 : ((max γ₁ γ₂)⁻¹).val ≤ (γ₂⁻¹).val := inv_le_inv_iff.mpr (le_max_right γ₁ γ₂)
    have hm1 : γ₁.val ≤ (max γ₁ γ₂).val := le_max_left γ₁ γ₂
    have hm2 : γ₂.val ≤ (max γ₁ γ₂).val := le_max_right γ₁ γ₂
    refine ⟨fun i => i.elim0, fun j => ?_, fun r => ?_⟩
    · rw [hu]
      exact ⟨hi1.trans (h1.2.1 j).1, (h1.2.1 j).2.trans hm1⟩
    · have hr : r = 0 := Subsingleton.elim _ _
      subst hr
      rw [hω]
      exact ⟨hi2.trans (h2.2.2 0).1, (h2.2.2 0).2.trans hm2⟩

/-- `RV`-valued case of [Forey–Yin, Lemma 2.41] instantiated in `PaperGround M`: every `S`-definable
function `f : U → RV` on a doubly bounded definable set `U ⊆ RV_∞^n` has doubly bounded image. -/
theorem lemma_2_41_rv (P : PaperGround M) {n : ℕ}
    (U : Set (Fin n → RVInfinity M)) (hU : (P.S : Set M).Definable LRV (rvInputValues '' U))
    (f : (Fin n → RVInfinity M) → RV M) (hf : (P.S : Set M).Definable LRV (rvScalarFunctionGraph U f))
    (hbounded : RVValueDoublyBounded U) :
    ∃ γ : Gamma M, ∀ u ∈ U, (γ⁻¹).val ≤ Values.vrv (f u).val ∧ Values.vrv (f u).val ≤ γ.val :=
  lemma_2_41_discharged P.hc P.h00 P.hκ.le P.hs (P.S : Set M) P.hsmall P.hΓ U hU f hf hbounded

/-- `Γ`-valued case of [Forey–Yin, Lemma 2.41] instantiated in `PaperGround M`: every `S`-definable
function `f : U → Γ` on a doubly bounded definable set `U ⊆ RV_∞^n` has doubly bounded image. -/
theorem lemma_2_41_gamma (P : PaperGround M) {n : ℕ}
    (U : Set (Fin n → RVInfinity M)) (hU : (P.S : Set M).Definable LRV (rvInputValues '' U))
    (f : (Fin n → RVInfinity M) → Gamma M) (hf : (P.S : Set M).Definable LRV (rvGammaFunctionGraph U f))
    (hbounded : RVValueDoublyBounded U) :
    ∃ γ : Gamma M, ∀ u ∈ U, γ⁻¹ ≤ f u ∧ f u ≤ γ :=
  lemma_2_41_gamma_discharged P.hc P.h00 P.hκ.le P.hs (P.S : Set M) P.hsmall P.hΓ U hU f hf hbounded

/-- By [Forey–Yin, Lemma 2.41], for any measured `RV`-object `(U, f, ω) ∈ μRV[k]` over
`PaperGround M`, double boundedness of the domain `U` implies double boundedness of the images of
both `f` and `ω`. -/
theorem muRVObject_images_doublyBounded (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k)
    (hU : RVValueDoublyBounded U.underlying.domain.carrier) :
    RVValueDoublyBounded (Set.range fun u : U.underlying.domain => (U.underlying.volume u).val) ∧
      ∃ γ : Gamma M, ∀ u : U.underlying.domain,
        γ⁻¹ ≤ gammaGroundFormValue U.form u ∧ gammaGroundFormValue U.form u ≤ γ := by
  let a : RVBoundedCharts.BoundedChart P.B_Γ k :=
    (Bounded.strictChartOfDoublyBounded U hU).toBoundedChart
  obtain ⟨β, hβ⟩ := RVBoundedDecomposition.coordinate_image_bounded P.hc P.h00 P.hκ.le P.hs
    P.hsmall P.context.small_gamma P.context.nontrivial_definable_gamma a
  obtain ⟨γ, hγ⟩ := RVBoundedDecomposition.volume_image_bounded P.hc P.h00 P.hκ.le P.hs
    P.hsmall P.context.small_gamma P.context.nontrivial_definable_gamma a
  constructor
  · refine ⟨β, ?_⟩
    rintro _ ⟨u, rfl⟩ i
    have hu : rvValues u.val ∈ a.domain := ⟨u.val, u.property, rfl⟩
    have h := hβ (rvValues u.val) hu i
    have hraw : Section3RVCodeBridge.rawMap U.underlying.volume (rvValues u.val) i =
        ((U.underlying.volume u).val i).val :=
      congrFun (Section3RVCodeBridge.rawMap_apply U.underlying.volume u) i
    have hval : (codeValue ((U.underlying.volume u).val i).val).val =
        Values.vrv ((U.underlying.volume u).val i) :=
      nonzero_rv_codeValue_val ((U.underlying.volume u).val i)
        (fun h0 => U.underlying.nonzero u i (congrArg Subtype.val h0))
    have h1 : (β⁻¹).val ≤ (codeValue (Section3RVCodeBridge.rawMap U.underlying.volume (rvValues u.val) i)).val := h.1
    have h2 : (codeValue (Section3RVCodeBridge.rawMap U.underlying.volume (rvValues u.val) i)).val ≤ β.val := h.2
    rw [hraw, hval] at h1 h2
    exact ⟨h1, h2⟩
  · refine ⟨γ, fun u => ?_⟩
    have hu : rvValues u.val ∈ a.domain := ⟨u.val, u.property, rfl⟩
    have h := hγ (rvValues u.val) hu
    change γ⁻¹ ≤ Section3RVFormBridge.rawForm U.form (rvValues u.val) ∧
      Section3RVFormBridge.rawForm U.form (rvValues u.val) ≤ γ at h
    rw [Section3RVFormBridge.rawForm_apply] at h
    simpa [gammaGroundFormValue, gammaCarrier] using h

/-- Consequence of `muRVObject_images_doublyBounded` for unmeasured `RV`-objects `(U, f) ∈ RV[k]`:
if `U` is doubly bounded, then `f(U)` is doubly bounded. -/
theorem rvObject_volume_image_doublyBounded (P : PaperGround M) {k : ℕ}
    (U : GammaGroundRVObject P.hc P.B_Γ k) (hU : RVValueDoublyBounded U.domain.carrier) :
    RVValueDoublyBounded (Set.range fun u : U.domain => (U.volume u).val) :=
  (muRVObject_images_doublyBounded P ⟨U, gammaGroundOneForm U.domain⟩ hU).1

/-- Consequence of [Forey–Yin, Lemma 2.41]: an object `(U, f) ∈ RV[k]` is doubly bounded iff its
domain `U` is doubly bounded. -/
theorem isDoublyBoundedRVObject_iff_domain (P : PaperGround M) {k : ℕ}
    (U : GammaGroundRVObject P.hc P.B_Γ k) :
    IsDoublyBoundedRVObject P U ↔ RVValueDoublyBounded U.domain.carrier := by
  rw [IsDoublyBoundedRVObject, isDoublyBoundedSet_iff_coords]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, fun u hu i => ?_⟩
    have h := hγ ((Fin.elim0, Fin.append u (U.volume ⟨u, hu⟩).val), Fin.elim0) ⟨⟨u, hu⟩, rfl⟩
    simpa [Fin.append_left] using h.2.1 (Fin.castAdd k i)
  · intro hU
    obtain ⟨β₂, hβ₂⟩ := rvObject_volume_image_doublyBounded P U hU
    obtain ⟨β₁, hβ₁⟩ := hU
    refine ⟨max β₁ β₂, ?_⟩
    rintro p ⟨u, hu⟩
    have hi1 : ((max β₁ β₂)⁻¹).val ≤ (β₁⁻¹).val := inv_le_inv_iff.mpr (le_max_left β₁ β₂)
    have hi2 : ((max β₁ β₂)⁻¹).val ≤ (β₂⁻¹).val := inv_le_inv_iff.mpr (le_max_right β₁ β₂)
    have hm1 : β₁.val ≤ (max β₁ β₂).val := le_max_left β₁ β₂
    have hm2 : β₂.val ≤ (max β₁ β₂).val := le_max_right β₁ β₂
    refine ⟨fun i => i.elim0, fun j => ?_, fun r => r.elim0⟩
    rw [hu]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa [Fin.append_left] using
        ⟨hi1.trans (hβ₁ u.val u.property a).1, (hβ₁ u.val u.property a).2.trans hm1⟩
    · have hb := hβ₂ (U.volume u).val ⟨u, rfl⟩ b
      simpa [Fin.append_right] using ⟨hi2.trans hb.1, hb.2.trans hm2⟩

/-- Consequence of [Forey–Yin, Lemma 2.41]: an object `(U, f, ω) ∈ μRV[k]` is doubly bounded iff its
domain `U` is doubly bounded. -/
theorem isDoublyBoundedMuRVObject_iff_domain (P : PaperGround M) {k : ℕ}
    (U : GammaGroundMeasuredRVObject P.hc P.B_Γ k) :
    IsDoublyBoundedMuRVObject P U ↔ RVValueDoublyBounded U.underlying.domain.carrier := by
  rw [isDoublyBoundedMuRVObject_iff_graphs, isDoublyBoundedRVObject_iff_domain]
  constructor
  · exact And.left
  · intro hU
    refine ⟨hU, ?_⟩
    obtain ⟨β₂, hβ₂⟩ := (muRVObject_images_doublyBounded P U hU).2
    obtain ⟨β₁, hβ₁⟩ := hU
    rw [isDoublyBoundedSet_iff_coords]
    refine ⟨max β₁ β₂, ?_⟩
    rintro p ⟨u, hu, hω⟩
    have hi1 : ((max β₁ β₂)⁻¹).val ≤ (β₁⁻¹).val := inv_le_inv_iff.mpr (le_max_left β₁ β₂)
    have hi2 : ((max β₁ β₂)⁻¹).val ≤ (β₂⁻¹).val := inv_le_inv_iff.mpr (le_max_right β₁ β₂)
    have hm1 : β₁.val ≤ (max β₁ β₂).val := le_max_left β₁ β₂
    have hm2 : β₂.val ≤ (max β₁ β₂).val := le_max_right β₁ β₂
    refine ⟨fun i => i.elim0, fun j => ?_, fun r => ?_⟩
    · rw [hu]
      exact ⟨hi1.trans (hβ₁ u.val u.property j).1, (hβ₁ u.val u.property j).2.trans hm1⟩
    · have hr : r = 0 := Subsingleton.elim _ _
      subst hr
      rw [hω]
      exact ⟨hi2.trans (hβ₂ u).1, (hβ₂ u).2.trans hm2⟩

/-- Consequence of [Forey–Yin, Lemma 2.41] for measured `Γ`-objects `(I, ω) ∈ μΓ[k]`: if the
underlying set `I` is doubly bounded, then the image of the volume form `ω` is doubly bounded. -/
theorem muGammaObject_form_image_doublyBounded (P : PaperGround M) {k : ℕ}
    (I : GammaGroundMeasuredGammaObject P.hc P.B_Γ k)
    (hI : IsDoublyBoundedGammaObject P I.underlying) :
    ∃ γ : Gamma M, ∀ a : I.underlying.Carrier, γ⁻¹ ≤ I.weight a ∧ I.weight a ≤ γ := by
  have hpiece : ∀ t : Fin I.underlying.tags,
      ∃ γ : Gamma M, ∀ g : I.underlying.piece t,
        γ⁻¹ ≤ gammaGroundFormValue (I.form t) g ∧ gammaGroundFormValue (I.form t) g ≤ γ := by
    intro t
    let G := I.underlying.piece t
    let f := Classical.choose (gammaGroundGammaForm_total_function G (I.form t))
    have hf : FullGammaFunction (integrationGammaBase P.B_Γ) f :=
      (Classical.choose_spec (gammaGroundGammaForm_total_function G (I.form t))).1
    have hfval : ∀ g : G, f g.val = gammaGroundFormValue (I.form t) g :=
      (Classical.choose_spec (gammaGroundGammaForm_total_function G (I.form t))).2
    have hGdef : GammaOrderLogic.GammaDefinable P.B_Γ G.carrier :=
      (Section3GammaCodeBridge.native_iff G.carrier).mp G.definable
    have hfdef : GammaDefinableMaps.MapDefinable P.B_Γ f :=
      (Section3GammaCodeBridge.function_iff f).mp hf
    have hGbdd : ∃ β : Values.Gamma (M := M),
        ∀ u : Fin k → Values.Gamma (M := M), u ∈ (G.carrier : Set (Fin k → Values.Gamma (M := M))) →
          ∀ i, β⁻¹ ≤ u i ∧ u i ≤ β := by
      obtain ⟨β, hβ⟩ := (isDoublyBoundedSet_iff_coords P _).mp hI
      refine ⟨β, fun u hu i => ?_⟩
      have h := hβ ((Fin.elim0, Fin.elim0), fun j => (I.underlying.coordinates ⟨t, ⟨u, hu⟩⟩ j).val)
        ⟨⟨t, ⟨u, hu⟩⟩, rfl⟩
      simpa [GammaGroundGammaObject.coordinates, gammaCarrier] using h.2.2 i
    obtain ⟨γ, hγ⟩ := GammaBoundedMapImage.bounded_map_image P.hc P.h00
      (DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine (M := M))
      P.hκ.le P.hs P.B_Γ P.hsmall P.context.small_gamma P.context.nontrivial_definable_gamma
      G.carrier hGdef f hfdef hGbdd
    exact ⟨γ, fun g => hfval g ▸ hγ g.val g.property⟩
  choose γ hγ using hpiece
  refine ⟨∏ t, max (γ t) 1, fun a => ?_⟩
  obtain ⟨c1, c2⟩ := RVBoundedDecomposition.common_bound γ a.1
  exact ⟨c1.trans (hγ a.1 a.2).1, (hγ a.1 a.2).2.trans c2⟩

/-- Consequence of [Forey–Yin, Lemma 2.41]: a measured `Γ`-object `(I, ω) ∈ μΓ[k]` is doubly bounded
iff its underlying `Γ`-object `I` is doubly bounded. -/
theorem isDoublyBoundedMuGammaObject_iff_domain (P : PaperGround M) {k : ℕ}
    (I : GammaGroundMeasuredGammaObject P.hc P.B_Γ k) :
    IsDoublyBoundedMuGammaObject P I ↔ IsDoublyBoundedGammaObject P I.underlying := by
  rw [IsDoublyBoundedMuGammaObject, IsDoublyBoundedGammaObject,
    isDoublyBoundedSet_iff_coords, isDoublyBoundedSet_iff_coords]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rintro p ⟨a, hp⟩
    have h := hγ ((Fin.elim0, Fin.elim0),
        Fin.snoc (fun i => (I.underlying.coordinates a i).val) (I.weight a).val) ⟨a, rfl⟩
    refine ⟨fun i => i.elim0, fun j => j.elim0, fun r => ?_⟩
    rw [hp]
    simpa [Fin.snoc_castSucc] using h.2.2 r.castSucc
  · intro hI
    obtain ⟨β₁, hβ₁⟩ := hI
    obtain ⟨β₂, hβ₂⟩ := muGammaObject_form_image_doublyBounded P I
      ((isDoublyBoundedSet_iff_coords P _).mpr ⟨β₁, hβ₁⟩)
    refine ⟨max β₁ β₂, ?_⟩
    rintro p ⟨a, hp⟩
    have hi1 : ((max β₁ β₂)⁻¹).val ≤ (β₁⁻¹).val := inv_le_inv_iff.mpr (le_max_left β₁ β₂)
    have hi2 : ((max β₁ β₂)⁻¹).val ≤ (β₂⁻¹).val := inv_le_inv_iff.mpr (le_max_right β₁ β₂)
    have hm1 : β₁.val ≤ (max β₁ β₂).val := le_max_left β₁ β₂
    have hm2 : β₂.val ≤ (max β₁ β₂).val := le_max_right β₁ β₂
    refine ⟨fun i => i.elim0, fun j => j.elim0, fun r => ?_⟩
    rw [hp]
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simp only [Fin.snoc_last]
      exact ⟨hi2.trans (hβ₂ a).1, (hβ₂ a).2.trans hm2⟩
    · simp only [Fin.snoc_castSucc]
      have h := hβ₁ ((Fin.elim0, Fin.elim0), fun j => (I.underlying.coordinates a j).val) ⟨a, rfl⟩
      exact ⟨hi1.trans (h.2.2 i).1, (h.2.2 i).2.trans hm1⟩

/-- Chart-level consequence of [Forey–Yin, Lemma 2.41] (`RVBoundedDecomposition`): for any doubly
bounded measured `RV` chart `a` in `diamond_integral/section 4`, both its coordinate map `f` and
its volume form `ω` have doubly bounded images. -/
theorem muRVChart_images_doublyBounded (P : PaperGround M) {k : ℕ}
    (a : RVBoundedCharts.BoundedChart P.B_Γ k) :
    (∃ β : Gamma M, ∀ u ∈ a.domain, ∀ i,
      β⁻¹ ≤ codeValue (a.coordinate u i) ∧ codeValue (a.coordinate u i) ≤ β) ∧
    (∃ β : Gamma M, ∀ u ∈ a.domain, β⁻¹ ≤ a.volume u ∧ a.volume u ≤ β) :=
  ⟨RVBoundedDecomposition.coordinate_image_bounded P.hc P.h00 P.hκ.le P.hs
      P.hsmall P.context.small_gamma P.context.nontrivial_definable_gamma a,
    RVBoundedDecomposition.volume_image_bounded P.hc P.h00 P.hκ.le P.hs
      P.hsmall P.context.small_gamma P.context.nontrivial_definable_gamma a⟩

/-! ### Part 2: The full subcategories `RV^db[*]`, `μRV^db[*]`, `μΓ^db[*]` and equation (2.3) -/

/-- The object property cutting out the full subcategory `RV^db[k]` of doubly bounded objects of
`RV[k]`. -/
def rvDoublyBoundedProperty (P : PaperGround M) (k : ℕ) :
    ObjectProperty (GammaGroundRVObject P.hc P.B_Γ k) :=
  fun U => IsDoublyBoundedRVObject P U

/-- The full subcategory `RV^db[k]` of doubly bounded objects of `RV[k]` (inheriting `Category` and
`Groupoid` instances from `gammaGroundRVObjectGroupoid`). -/
abbrev RVDBObject (P : PaperGround M) (k : ℕ) :=
  (rvDoublyBoundedProperty P k).FullSubcategory

/-- The `ObjectProperty` selecting doubly bounded objects `U` (`IsDoublyBoundedMuRVObject P U`)
to form the full subcategory `μRV^db[k]` inside `μRV[k]`. -/
def muRVDoublyBoundedProperty (P : PaperGround M) (k : ℕ) :
    ObjectProperty (GammaGroundMeasuredRVObject P.hc P.B_Γ k) :=
  fun U => IsDoublyBoundedMuRVObject P U

/-- The full subcategory `μRV^db[k]` of doubly bounded objects in `μRV[k]`, inheriting `Category`
and `Groupoid` instances from `gammaGroundMeasuredRVGroupoid`. -/
abbrev MuRVDBObject (P : PaperGround M) (k : ℕ) :=
  (muRVDoublyBoundedProperty P k).FullSubcategory

/-- The `ObjectProperty` selecting doubly bounded objects `I` (`IsDoublyBoundedMuGammaObject P I`)
to form the full subcategory `μΓ^db[k]` inside `μΓ[k]`. -/
def muGammaDoublyBoundedProperty (P : PaperGround M) (k : ℕ) :
    ObjectProperty (GammaGroundMeasuredGammaObject P.hc P.B_Γ k) :=
  fun I => IsDoublyBoundedMuGammaObject P I

/-- The full subcategory `μΓ^db[k]` of doubly bounded objects in `μΓ[k]`, inheriting `Category`
and `Groupoid` instances from `gammaGroundMeasuredGammaGroupoid`. -/
abbrev MuGammaDBObject (P : PaperGround M) (k : ℕ) :=
  (muGammaDoublyBoundedProperty P k).FullSubcategory

/-- The chart-level objects of `μRV^db[k]` as defined in `diamond_integral/section 4`
(`RVBoundedCharts.BoundedChart`, bounding all nonzero `RV` coordinates). -/
abbrev MuRVDBChart (P : PaperGround M) (k : ℕ) :=
  RVBoundedCharts.BoundedChart P.B_Γ k

/-- The strict (infinity-free) chart-level objects of `μRV^db[k]` as defined in
`diamond_integral/section 4` (`RVStrictBoundedComparison.StrictChart`, matching the literal box
`[γ⁻¹, γ]^n` with no `∞` coordinates). -/
abbrev MuRVDBStrictChart (P : PaperGround M) (k : ℕ) :=
  RVStrictBoundedComparison.StrictChart P.B_Γ k

/-- The chart-level objects of `μΓ^db[k]` as defined in `diamond_integral/section 4`
(`GammaBoundedRVCharts.BoundedChart`). -/
abbrev MuGammaDBChart (P : PaperGround M) (k : ℕ) :=
  GammaBoundedRVCharts.BoundedChart P.B_Γ k

/-- Every object of the categorical full subcategory `MuRVDBObject P k` yields a strict
(infinity-free) doubly bounded measured `RV` chart in `diamond_integral/section 4`. -/
def muRVDBObjectToStrictChart (P : PaperGround M) {k : ℕ} (U : MuRVDBObject P k) :
    MuRVDBStrictChart P k :=
  Bounded.strictChartOfDoublyBounded U.obj ((isDoublyBoundedMuRVObject_iff_domain P U.obj).mp U.property)

/-- Equivalence between the strict (infinity-free) doubly bounded Grothendieck ring
`RVStrictBoundedComparison.StrictRing P.B_Γ` and `diamond_integral`'s bounded Grothendieck ring
`RVBoundedRing.Ring P.B_Γ` (`RVStrictBoundedComparison.equivalence`). -/
def rvStrictBoundedEquiv (P : PaperGround M) :
    RVStrictBoundedComparison.StrictRing P.B_Γ ≃+* RVBoundedRing.Ring P.B_Γ :=
  RVStrictBoundedComparison.equivalence P.B_Γ

/-- Equation (2.3): the restricted comparison homomorphism `K₊μRES[*] ⊗ K₊μΓ^db[*] →+* K₊μRV^db[*]`
(cf. Proposition 2.3 and [Forey–Yin, Remark 4.10]).

Here `⊗` is the balanced tensor product over `K₊μΓ^fin[*]`
(`RVBoundedPositiveTensor.FinitePositive`), and the positive semirings are
`RVBoundedPositiveTensor.RESPositive`, `GammaPositive`, and `RVPositive` over `P.B_Γ` from
`diamond_integral/section 4`. -/
def muPsiDB (P : PaperGround M) :
    RVBoundedPositiveTensor.Source P.B_Γ →+* RVBoundedPositiveTensor.RVPositive P.B_Γ :=
  RVBoundedPositiveTensor.comparison P.B_Γ

/-- Action of (2.3) `muPsiDB` on pure tensor generators `[a] ⊗ [b]`: sends a measured `RES` chart
`a` of degree `k` and a doubly bounded measured `Γ` chart `b` of degree `n` to the product chart
`[a × b^♯]` in degree `n + k`. -/
theorem muPsiDB_apply_generators (P : PaperGround M) {k n : ℕ}
    (a : RVMeasuredCharts.RESChart P.B_Γ k) (b : MuGammaDBChart P n) :
    muPsiDB P ((RVBoundedPositiveTensor.resRelations P.B_Γ).cls ⟨k, a⟩ ⊗ₜ[RVBoundedPositiveTensor.FinitePositive P.B_Γ]
        (RVBoundedPositiveTensor.gammaRelations P.B_Γ).cls ⟨n, b⟩) =
      (RVBoundedPositiveTensor.rvRelations P.B_Γ).cls
        ⟨n + k, RVBoundedCharts.product (RVBoundedCharts.ofRES a) (GammaBoundedRVCharts.sharp b)⟩ :=
  RVBoundedPositiveTensor.comparison_charts P.B_Γ a b

/-- Equation (2.3): the positive semiring homomorphism `muPsiDB P : K₊μRES[*] ⊗ K₊μΓ^db[*] →+*
K₊μRV^db[*]` is surjective (cf. Proposition 2.3 and [Forey–Yin, Remark 4.10]), proved via
`RVBoundedDecomposition.positive_comparison_surjective`. -/
theorem muPsiDB_surjective (P : PaperGround M) : Function.Surjective (muPsiDB P) :=
  RVBoundedDecomposition.positive_comparison_surjective P.hc P.h00 P.hκ.le P.hs P.B_Γ
    P.hsmall P.context.small_gamma P.context.nontrivial_definable_gamma

/-- Groupified (Grothendieck ring) version of (2.3):
`K μRES[*] ⊗_{K μΓ^fin[*]} K μΓ^db[*] → K μRV^db[*]` (`RVBoundedBalancedTensor.comparison`). -/
def muPsiDBGroup (P : PaperGround M) :
    RVBoundedBalancedTensor.Source P.B_Γ →+* RVBoundedRing.Ring P.B_Γ :=
  (RVBoundedBalancedTensor.comparison P.B_Γ).toRingHom

/-- Surjectivity of the groupified homomorphism `K μRES[*] ⊗ K μΓ^db[*] → K μRV^db[*]`, via
`RVBoundedDecomposition.comparison_surjective`. -/
theorem muPsiDBGroup_surjective (P : PaperGround M) : Function.Surjective (muPsiDBGroup P) :=
  RVBoundedDecomposition.comparison_surjective P.hc P.h00 P.hκ.le P.hs P.B_Γ
    P.hsmall P.context.small_gamma P.context.nontrivial_definable_gamma

/-- Compatibility of (2.3) `muPsiDB` with its groupification `muPsiDBGroup` on pure tensors. -/
theorem muPsiDB_toRing (P : PaperGround M)
    (x : RVBoundedPositiveTensor.RESPositive P.B_Γ)
    (y : RVBoundedPositiveTensor.GammaPositive P.B_Γ) :
    muPsiDBGroup P (RVBoundedPositiveTensor.resToRing P.B_Γ x ⊗ₜ[GammaFiniteRVPresentation.ChartRing P.B_Γ]
        RVBoundedPositiveTensor.gammaToRing P.B_Γ y) =
      RVBoundedPositiveTensor.rvToRing P.B_Γ
        (muPsiDB P (x ⊗ₜ[RVBoundedPositiveTensor.FinitePositive P.B_Γ] y)) :=
  RVBoundedPositiveTensor.comparison_toRing P.B_Γ x y

/-- Compatibility of the groupified bounded map `muPsiDBGroup P` with `muPsiGroup P` (from
`MilnorSection2/Tensor.lean`): under the Section 3 ↔ Section 4 chart equivalences, `muPsiDBGroup P`
equals the restriction of `muPsiGroup P` along the inclusion of doubly bounded classes into the full
measured rings. -/
theorem muPsiDBGroup_restriction_of_muPsiGroup (P : PaperGround M) :
    (muPsiGroup P).comp
        ((Section3TensorRingEquivalences.measured P.hc P.B_Γ).toRingHom.comp
          (RVBoundedTensorComparison.toFull P.B_Γ).toRingHom) =
      ((Section3RVRingEquivalences.measured P.hc P.B_Γ).toRingHom.comp
        (RVBoundedMaps.forget P.B_Γ)).comp (muPsiDBGroup P) := by
  apply RingHom.ext
  intro x
  change muPsiGroup P (Section3TensorRingEquivalences.measured P.hc P.B_Γ
      (RVBoundedTensorComparison.toFull P.B_Γ x)) =
    Section3RVRingEquivalences.measured P.hc P.B_Γ
      (RVBoundedMaps.forget P.B_Γ (RVBoundedBalancedTensor.comparison P.B_Γ x))
  have h1 : muPsiGroup P (Section3TensorRingEquivalences.measured P.hc P.B_Γ
        (RVBoundedTensorComparison.toFull P.B_Γ x)) =
      Section3RVRingEquivalences.measured P.hc P.B_Γ
        (RVFiniteBalancedTensor.comparison P.B_Γ (RVBoundedTensorComparison.toFull P.B_Γ x)) :=
    Section3TensorComparisonSquares.measured P.hc P.B_Γ (RVBoundedTensorComparison.toFull P.B_Γ x)
  have h2 : RVFiniteBalancedTensor.comparison P.B_Γ (RVBoundedTensorComparison.toFull P.B_Γ x) =
      RVBoundedMaps.forget P.B_Γ (RVBoundedBalancedTensor.comparison P.B_Γ x) :=
    AlgHom.congr_fun (RVBoundedTensorComparison.comparison_square P.B_Γ) x
  rw [h1, h2]

/-! ### Part 3: `M_γ`, polydiscs of radius `γ`, `γ`-invariant sets, examples, proper invariant sets -/

/-- Open disc around `0` of radius `γ ∈ Γ`: `openBallZero P γ = {a : VF M | γ.val < vfValue a}`.
Here `vfValue` takes values in `GammaInfinity M` with the valuation order (`v(0) = ∞`). -/
def openBallZero (_P : PaperGround M) (γ : Gamma M) : Set (VF M) :=
  {a : VF M | γ.val < vfValue a}

/-- `M_γ` is an additive subgroup of `VF M` (so its translates `a + M_γ` are genuine additive
cosets). -/
def openBallZeroAddSubgroup (P : PaperGround M) (γ : Gamma M) : AddSubgroup (VF M) where
  carrier := openBallZero P γ
  zero_mem' := gamma_lt_value_zero γ
  add_mem' {a b} ha hb := (lt_min ha hb).trans_le (Bounded.vfValue_min_le_add a b)
  neg_mem' {a} ha := by
    change γ.val < Values.vfValueHom (-a)
    rw [vfValue_neg]
    exact ha

/-- For `γ : Fin n → Gamma M`, the open polydisc `M_γ` around `0` in `VF^n` consisting of tuples `a`
with `a i ∈ openBallZero P (γ i)` for every `i`. -/
def openPolydiscZero (P : PaperGround M) {n : ℕ} (γ : Fin n → Gamma M) : Set (Fin n → VF M) :=
  {a : Fin n → VF M | ∀ i, a i ∈ openBallZero P (γ i)}

/-- `M_γ` for `γ ∈ Γ^n` is literally the Cartesian product `∏_i M_{γ_i}`. -/
theorem openPolydiscZero_eq_pi (P : PaperGround M) {n : ℕ} (γ : Fin n → Gamma M) :
    openPolydiscZero P γ = Set.univ.pi (fun i => openBallZero P (γ i)) := by
  ext a
  simp [openPolydiscZero]

/-- `M_γ` is an additive subgroup of `VF^n`. -/
def openPolydiscZeroAddSubgroup (P : PaperGround M) {n : ℕ} (γ : Fin n → Gamma M) :
    AddSubgroup (Fin n → VF M) where
  carrier := openPolydiscZero P γ
  zero_mem' i := (openBallZeroAddSubgroup P (γ i)).zero_mem'
  add_mem' ha hb i := (openBallZeroAddSubgroup P (γ i)).add_mem' (ha i) (hb i)
  neg_mem' ha i := (openBallZeroAddSubgroup P (γ i)).neg_mem' (ha i)

/-- Polydisc of radius `γ ∈ Γ^n` centered at `a ∈ VF^n`: the additive coset `a + M_γ` of
`openPolydiscZero P γ` in `VF^n`. -/
def polydiscOfRadius (P : PaperGround M) {n : ℕ} (a : Fin n → VF M) (γ : Fin n → Gamma M) :
    Set (Fin n → VF M) :=
  (fun m => a + m) '' openPolydiscZero P γ

/-- Membership in the coset `a + M_γ` is equivalent to `x - a ∈ M_γ`. -/
theorem mem_polydiscOfRadius_iff (P : PaperGround M) {n : ℕ}
    (a x : Fin n → VF M) (γ : Fin n → Gamma M) :
    x ∈ polydiscOfRadius P a γ ↔ x - a ∈ openPolydiscZero P γ := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    simpa only [add_sub_cancel_left] using hm
  · intro h
    exact ⟨x - a, h, add_sub_cancel a x⟩

/-- Membership in the polydisc `a + M_γ` coincides with `DiamondIntegral.Section6.Congruent γ a x`. -/
theorem mem_polydiscOfRadius_iff_congruent (P : PaperGround M) {n : ℕ}
    (a x : Fin n → VF M) (γ : Fin n → Gamma M) :
    x ∈ polydiscOfRadius P a γ ↔ Congruent γ a x := by
  rw [mem_polydiscOfRadius_iff]
  constructor
  · intro h i
    have hi : (γ i).val < Values.vfValueHom (x i - a i) := h i
    rwa [vfValue_sub_comm] at hi
  · intro h i
    have hi : (γ i).val < Values.vfValueHom (a i - x i) := h i
    rwa [vfValue_sub_comm] at hi

/-- A subset `A ⊆ VF^n` is `γ`-invariant (`IsGammaInvariant P γ A`) if there exists a set of
centers `C ⊆ VF^n` such that `A` equals the union of the polydiscs `polydiscOfRadius P a γ` over
`a ∈ C`. -/
def IsGammaInvariant (P : PaperGround M) {n : ℕ} (γ : Fin n → Gamma M)
    (A : Set (Fin n → VF M)) : Prop :=
  ∃ C : Set (Fin n → VF M), A = ⋃ a ∈ C, polydiscOfRadius P a γ

/-- Equivalence between `IsGammaInvariant P γ A` (being a union of polydiscs of radius `γ`) and
`DiamondIntegral.Section6.AlphaInvariant γ A` (invariance under the congruence relation `Congruent γ`). -/
theorem isGammaInvariant_iff_alphaInvariant (P : PaperGround M) {n : ℕ}
    (γ : Fin n → Gamma M) (A : Set (Fin n → VF M)) :
    IsGammaInvariant P γ A ↔ AlphaInvariant γ A := by
  constructor
  · rintro ⟨C, rfl⟩ x y hxy
    simp only [Set.mem_iUnion, mem_polydiscOfRadius_iff_congruent]
    constructor
    · rintro ⟨c, hc, hcx⟩
      exact ⟨c, hc, hcx.trans hxy⟩
    · rintro ⟨c, hc, hcy⟩
      exact ⟨c, hc, hcy.trans hxy.symm⟩
  · intro hA
    refine ⟨A, ?_⟩
    ext x
    simp only [Set.mem_iUnion, mem_polydiscOfRadius_iff_congruent]
    constructor
    · intro hx
      exact ⟨x, hx, DiamondIntegral.Section6.Congruent.refl γ x⟩
    · rintro ⟨a, ha, hax⟩
      exact (hA a x hax).mp ha

/-- One-dimensional (`VF`-sort) version of `IsGammaInvariant`: a subset `A ⊆ VF` is `γ`-invariant
(for `γ ∈ Γ`) if it is a union of open discs (cosets of `M_γ`) of radius `γ`. -/
def IsScalarGammaInvariant (P : PaperGround M) (γ : Gamma M) (A : Set (VF M)) : Prop :=
  ∃ C : Set (VF M), A = ⋃ a ∈ C, (fun m => a + m) '' openBallZero P γ

/-- Equivalence between `IsScalarGammaInvariant P γ A` on `VF` and `IsGammaInvariant` on `VF^1`. -/
theorem isScalarGammaInvariant_iff_vf1 (P : PaperGround M) (γ : Gamma M) (A : Set (VF M)) :
    IsScalarGammaInvariant P γ A ↔
      IsGammaInvariant P (fun _ : Fin 1 => γ) {x : Fin 1 → VF M | x 0 ∈ A} := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨{c : Fin 1 → VF M | c 0 ∈ C}, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, mem_polydiscOfRadius_iff,
      openPolydiscZero]
    constructor
    · rintro ⟨c, hc, m, hm, hcm⟩
      refine ⟨fun _ => c, hc, fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      change x 0 - c ∈ openBallZero P γ
      rw [← hcm, add_sub_cancel_left]
      exact hm
    · rintro ⟨c, hc, hxc⟩
      exact ⟨c 0, hc, x 0 - c 0, hxc 0, add_sub_cancel (c 0) (x 0)⟩
  · rintro ⟨C, hC⟩
    refine ⟨{c : VF M | (fun _ : Fin 1 => c) ∈ C}, ?_⟩
    ext a
    have hmem := Set.ext_iff.mp hC (fun _ : Fin 1 => a)
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, mem_polydiscOfRadius_iff,
      openPolydiscZero] at hmem ⊢
    rw [hmem]
    constructor
    · rintro ⟨c, hc, hac⟩
      refine ⟨c 0, ?_, a - c 0, hac 0, add_sub_cancel (c 0) a⟩
      have hceq : (fun _ : Fin 1 => c 0) = c := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rfl
      rwa [hceq]
    · rintro ⟨c, hc, m, hm, hcm⟩
      refine ⟨fun _ => c, hc, fun i => ?_⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      change a - c ∈ openBallZero P γ
      rw [← hcm, add_sub_cancel_left]
      exact hm

/-- The maximal ideal `M = M_0 = {a ∈ VF | v(a) > 0}` (written multiplicatively as
`openBallZero P 1 = {a ∈ VF | 1 < vfValue a}`). -/
def maximalIdeal (P : PaperGround M) : Set (VF M) :=
  openBallZero P 1

/-- In Mathlib's Krull valuation `P.v`, `a ∈ maximalIdeal P ↔ P.v a < 1`. -/
theorem mem_maximalIdeal_iff_v_lt_one (P : PaperGround M) (a : VF M) :
    a ∈ maximalIdeal P ↔ P.v a < 1 :=
  Bounded.one_lt_vfValue_iff_v_lt_one P a

/-- The punctured maximal ideal `M ∖ 0 = {a ∈ VF | a ∈ M ∧ a ≠ 0}`. -/
def puncturedMaximalIdeal (P : PaperGround M) : Set (VF M) :=
  maximalIdeal P \ {0}

/-- No nonempty finite subset `A ⊆ VF` is `γ`-invariant for any `γ ∈ Γ` (such sets would only be
invariant at radius `∞`, which is excluded). Note that `∅` is vacuously `γ`-invariant as the empty
union of discs. -/
theorem nonempty_finite_not_invariant (P : PaperGround M) {A : Set (VF M)}
    (hne : A.Nonempty) (hfin : A.Finite) :
    ¬ ∃ γ : Gamma M, IsScalarGammaInvariant P γ A := by
  rintro ⟨γ, C, hC⟩
  obtain ⟨a, ha⟩ := hne
  have ha' : a ∈ ⋃ c ∈ C, (fun m => c + m) '' openBallZero P γ := hC ▸ ha
  obtain ⟨c, hc, m₀, hm₀, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_image] using ha'
  obtain ⟨η, hη⟩ := Bounded.exists_gt_one P
  have hval : ∀ k : ℕ, ∃ b : VF M, vfValue b = (γ * η ^ (k + 1)).val := fun k =>
    vfValue_surjective (γ * η ^ (k + 1)).val
  choose b hb using hval
  have hmem : ∀ k : ℕ, c + b k ∈ A := by
    intro k
    rw [hC]
    refine Set.mem_iUnion₂.mpr ⟨c, hc, b k, ?_, rfl⟩
    change γ.val < vfValue (b k)
    rw [hb k]
    have hpow : (1 : Gamma M) < η ^ (k + 1) := by
      have := Bounded.pow_strictMono hη (Nat.succ_pos k)
      simpa only [pow_zero] using this
    exact lt_mul_of_one_lt_right' γ hpow
  have hinj : Function.Injective (fun k : ℕ => c + b k) := by
    intro k₁ k₂ h
    have hbeq : b k₁ = b k₂ := add_left_cancel h
    have hv := (hb k₁).symm.trans ((congrArg vfValue hbeq).trans (hb k₂))
    have hge : γ * η ^ (k₁ + 1) = γ * η ^ (k₂ + 1) := Subtype.ext hv
    have hp : η ^ (k₁ + 1) = η ^ (k₂ + 1) := mul_left_cancel hge
    exact Nat.succ_injective ((Bounded.pow_strictMono hη).injective hp)
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

/-- Higher-dimensional counterpart of `nonempty_finite_not_invariant`: for `n ≥ 1`, no nonempty
finite subset of `VF^n` is `γ`-invariant for any `γ ∈ Γ^n`. -/
theorem nonempty_finite_vf_not_invariant (P : PaperGround M) {n : ℕ} (hn : 0 < n)
    {A : Set (Fin n → VF M)} (hne : A.Nonempty) (hfin : A.Finite) :
    ¬ ∃ γ : Fin n → Gamma M, IsGammaInvariant P γ A := by
  rintro ⟨γ, hγ⟩
  have hα : AlphaInvariant γ A := (isGammaInvariant_iff_alphaInvariant P γ A).mp hγ
  obtain ⟨a, ha⟩ := hne
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨η, hη⟩ := Bounded.exists_gt_one P
  have hval : ∀ k : ℕ, ∃ b : VF M, vfValue b = (γ i₀ * η ^ (k + 1)).val := fun k =>
    vfValue_surjective (γ i₀ * η ^ (k + 1)).val
  choose b hb using hval
  let pt : ℕ → Fin n → VF M := fun k i => if i = i₀ then a i + b k else a i
  have hmem : ∀ k : ℕ, pt k ∈ A := by
    intro k
    refine (hα a (pt k) fun i => ?_).mp ha
    by_cases hi : i = i₀
    · subst hi
      change (γ i₀).val < Values.vfValueHom (a i₀ - (a i₀ + b k))
      rw [sub_add_cancel_left, vfValue_neg]
      change (γ i₀).val < vfValue (b k)
      rw [hb k]
      have hpow : (1 : Gamma M) < η ^ (k + 1) := by
        have := Bounded.pow_strictMono hη (Nat.succ_pos k)
        simpa only [pow_zero] using this
      exact lt_mul_of_one_lt_right' (γ i₀) hpow
    · change (γ i).val < Values.vfValueHom (a i - if i = i₀ then a i + b k else a i)
      rw [ite_eq_right hi, sub_self]
      exact gamma_lt_value_zero (γ i)
  have hinj : Function.Injective pt := by
    intro k₁ k₂ h
    have h0 := congrFun h i₀
    simp only [pt, ↓reduceIte] at h0
    have hbeq : b k₁ = b k₂ := add_left_cancel h0
    have hv := (hb k₁).symm.trans ((congrArg vfValue hbeq).trans (hb k₂))
    have hge : γ i₀ * η ^ (k₁ + 1) = γ i₀ * η ^ (k₂ + 1) := Subtype.ext hv
    have hp : η ^ (k₁ + 1) = η ^ (k₂ + 1) := mul_left_cancel hge
    exact Nat.succ_injective ((Bounded.pow_strictMono hη).injective hp)
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

/-- Characterization of when the maximal ideal `M` is `γ`-invariant: `IsScalarGammaInvariant P γ M`
holds if and only if `(1 : Gamma M) ≤ γ` (additively `0 ≤ γ`, i.e., `γ ∈ Γ^+`). -/
theorem maximalIdeal_gammaInvariant_iff (P : PaperGround M) (γ : Gamma M) :
    IsScalarGammaInvariant P γ (maximalIdeal P) ↔ (1 : Gamma M) ≤ γ := by
  rw [isScalarGammaInvariant_iff_vf1, isGammaInvariant_iff_alphaInvariant]
  constructor
  · intro hα
    by_contra hlt
    have hγ : γ < (1 : Gamma M) := lt_of_not_ge hlt
    have h0 : (fun _ : Fin 1 => (0 : VF M)) ∈ {x : Fin 1 → VF M | x 0 ∈ maximalIdeal P} :=
      gamma_lt_value_zero (1 : Gamma M)
    have hcong : Congruent (fun _ : Fin 1 => γ) (fun _ => (0 : VF M)) (fun _ => (1 : VF M)) := by
      intro i
      change γ.val < Values.vfValueHom ((0 : VF M) - 1)
      rw [zero_sub, vfValue_neg]
      have h1val : Values.vfValueHom (1 : VF M) = (1 : Gamma M).val := Values.vf_value_one
      rw [h1val]
      exact hγ
    have h1 : (1 : VF M) ∈ maximalIdeal P := (hα _ _ hcong).mp h0
    have h1val : vfValue (1 : VF M) = (1 : Gamma M).val := Values.vf_value_one
    have h1' : (1 : Gamma M).val < vfValue (1 : VF M) := h1
    rw [h1val] at h1'
    exact lt_irrefl _ h1'
  · intro hγ x y hxy
    have hstep : ∀ u v : Fin 1 → VF M, Congruent (fun _ : Fin 1 => γ) u v →
        u 0 ∈ maximalIdeal P → v 0 ∈ maximalIdeal P := by
      intro u v huv hu
      have hdiff : (1 : Gamma M).val < vfValue (v 0 - u 0) := by
        have h1 : γ.val < Values.vfValueHom (u 0 - v 0) := huv 0
        rw [vfValue_sub_comm] at h1
        exact (show (1 : Gamma M).val ≤ γ.val from hγ).trans_lt h1
      have hsum := Bounded.vfValue_min_le_add (u 0) (v 0 - u 0)
      rw [add_sub_cancel] at hsum
      exact (lt_min hu hdiff).trans_le hsum
    exact ⟨hstep x y hxy, hstep y x hxy.symm⟩

/-- For any `γ ∈ Γ^+` (written multiplicatively as `(1 : Gamma M) ≤ γ`, covering strict `1 < γ` as
well), the maximal ideal `M` is `γ`-invariant. -/
theorem maximalIdeal_gammaInvariant (P : PaperGround M) {γ : Gamma M} (hγ : (1 : Gamma M) ≤ γ) :
    IsScalarGammaInvariant P γ (maximalIdeal P) :=
  (maximalIdeal_gammaInvariant_iff P γ).mpr hγ

/-- The punctured maximal ideal `M ∖ 0` fails to be `γ`-invariant for every `γ ∈ Γ` (and thus for
every `γ ∈ Γ^+`), since any open disc around a point near `0` of fixed radius eventually captures
`0`. -/
theorem puncturedMaximalIdeal_not_gammaInvariant (P : PaperGround M) (γ : Gamma M) :
    ¬ IsScalarGammaInvariant P γ (puncturedMaximalIdeal P) := by
  rw [isScalarGammaInvariant_iff_vf1, isGammaInvariant_iff_alphaInvariant]
  intro hα
  obtain ⟨η, hη⟩ := Bounded.exists_gt_one P
  let δ : Gamma M := max 1 γ * η
  have h1δ : (1 : Gamma M) < δ :=
    (le_max_left (1 : Gamma M) γ).trans_lt (lt_mul_of_one_lt_right' (max 1 γ) hη)
  have hγδ : γ < δ :=
    (le_max_right (1 : Gamma M) γ).trans_lt (lt_mul_of_one_lt_right' (max 1 γ) hη)
  obtain ⟨a, ha⟩ := vfValue_surjective δ.val
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, (vfValue_eq_infinity_iff (0 : VF M)).mpr rfl] at ha
    exact δ.property ha.symm
  have haM : a ∈ puncturedMaximalIdeal P := ⟨by change (1 : Gamma M).val < vfValue a; rw [ha]; exact h1δ, ha0⟩
  have hcong : Congruent (fun _ : Fin 1 => γ) (fun _ => a) (fun _ => (0 : VF M)) := by
    intro i
    change γ.val < Values.vfValueHom (a - 0)
    rw [sub_zero]
    change γ.val < vfValue a
    rw [ha]
    exact hγδ
  have h0M : (0 : VF M) ∈ puncturedMaximalIdeal P := (hα _ _ hcong).mp haM
  exact h0M.2 rfl

/-- For every `a ∈ M ∖ 0`, the largest open disc centered at `a` inside `M ∖ 0` has radius
`v(a)`: `a + M_{v(a)} ⊆ M ∖ 0`, whereas `0 ∈ a + M_γ` whenever `γ < v(a)`, so `a + M_γ ⊈ M ∖ 0`.
As `a` approaches `0`, these radii `v(a)` grow without bound toward `∞`. -/
theorem puncturedMaximalIdeal_max_openDisc_radius (P : PaperGround M)
    {a : VF M} (ha : a ∈ puncturedMaximalIdeal P) :
    (fun m => a + m) '' openBallZero P (finiteValue a ha.2) ⊆ puncturedMaximalIdeal P ∧
      ∀ γ : Gamma M, γ < finiteValue a ha.2 →
        ¬ ((fun m => a + m) '' openBallZero P γ ⊆ puncturedMaximalIdeal P) := by
  constructor
  · rintro _ ⟨m, hm, rfl⟩
    have h1a : (1 : Gamma M).val < vfValue a := ha.1
    have hma : vfValue a < vfValue m := hm
    have h1m : (1 : Gamma M).val < vfValue m := h1a.trans hma
    refine ⟨(lt_min h1a h1m).trans_le (Bounded.vfValue_min_le_add a m), fun hz => ?_⟩
    have hm_eq : m = -a := eq_neg_of_add_eq_zero_right hz
    have hveq : vfValue m = vfValue a := by
      rw [hm_eq]
      exact vfValue_neg a
    exact lt_irrefl _ (hveq ▸ hma)
  · intro γ hγ hsub
    have h0in : (0 : VF M) ∈ (fun m => a + m) '' openBallZero P γ := by
      refine ⟨-a, ?_, add_neg_cancel a⟩
      change γ.val < Values.vfValueHom (-a)
      rw [vfValue_neg]
      exact hγ
    exact (hsub h0in).2 rfl

/-- A set `A ⊆ VF^n × RV_∞^m` is proper invariant when it is invariant, its `VF`-projection `A_VF`
is bounded, and its `RV`-projection `A_RV` is doubly bounded.

Encoded via `DiamondIntegral.Section6.ProperInvariant (P.S : Set M) A`
([Forey–Yin, Definition 6.2]): `A` is `S`-definable, `A_VF` is bounded, `A_RV` is doubly bounded,
and each `VF`-fibre `A_t` is `α_t`-invariant for a `t`-definable radius `α_t ∈ Γ^n`. -/
def IsProperInvariant (P : PaperGround M) {n m : ℕ} (A : Set (Mixed M n m)) : Prop :=
  DiamondIntegral.Section6.ProperInvariant (P.S : Set M) A

/-- Characterization of `IsProperInvariant P A` in terms of `IsBoundedSet`, `IsDoublyBoundedSet`,
and `IsGammaInvariant`. -/
theorem isProperInvariant_iff (P : PaperGround M) {n m : ℕ} (A : Set (Mixed M n m)) :
    IsProperInvariant P A ↔
      (rawMixedSpace (M := M) n m).Definable (P.S : Set M) A ∧
      IsBoundedSet P (Bounded.vfProjection A) ∧
      IsDoublyBoundedSet P (Bounded.rvProjection A) ∧
      ∀ t : Fin m → RVInfinity M, ∃ α : Fin n → Gamma M,
        NamedRadii (P.S : Set M) t α ∧ IsGammaInvariant P α (vfFibre A t) := by
  constructor
  · intro hA
    refine ⟨hA.definable, (Bounded.isBounded_vfProjection_iff A).mpr hA.vfBounded,
      (Bounded.isDoublyBounded_rvProjection_iff A).mpr hA.rvBounded, fun t => ?_⟩
    obtain ⟨α, hαdef, hα⟩ := hA.radii t
    exact ⟨α, hαdef, (isGammaInvariant_iff_alphaInvariant P α (vfFibre A t)).mpr hα⟩
  · rintro ⟨hdef, hVF, hRV, hradii⟩
    refine ⟨hdef, (Bounded.isBounded_vfProjection_iff A).mp hVF,
      (Bounded.isDoublyBounded_rvProjection_iff A).mp hRV, fun t => ?_⟩
    obtain ⟨α, hαdef, hα⟩ := hradii t
    exact ⟨α, hαdef, (isGammaInvariant_iff_alphaInvariant P α (vfFibre A t)).mp hα⟩

/-- For any doubly bounded `RV`-object `U : RVDBObject P k` (`U ∈ RV^db[k]`), its lift `𝕃 U`
(`gammaGroundObjectLift U.obj`) is doubly bounded (not merely proper invariant). -/
theorem rvLift_isDoublyBounded (P : PaperGround M) {k : ℕ} (U : RVDBObject P k) :
    IsDoublyBoundedSet P
      {p : ValuedCoordinates (M := M) k U.obj.arity 0 |
        p.1 ∈ (gammaGroundObjectLift U.obj).carrier} := by
  have hdom : RVValueDoublyBounded U.obj.domain.carrier :=
    (isDoublyBoundedRVObject_iff_domain P U.obj).mp U.property
  obtain ⟨β₂, hβ₂⟩ := rvObject_volume_image_doublyBounded P U.obj hdom
  obtain ⟨β₁, hβ₁⟩ := hdom
  rw [isDoublyBoundedSet_iff_coords]
  refine ⟨max β₁ β₂, ?_⟩
  rintro p ⟨u, hu, hvol⟩
  have hi1 : ((max β₁ β₂)⁻¹).val ≤ (β₁⁻¹).val := inv_le_inv_iff.mpr (le_max_left β₁ β₂)
  have hi2 : ((max β₁ β₂)⁻¹).val ≤ (β₂⁻¹).val := inv_le_inv_iff.mpr (le_max_right β₁ β₂)
  have hm1 : β₁.val ≤ (max β₁ β₂).val := le_max_left β₁ β₂
  have hm2 : β₂.val ≤ (max β₁ β₂).val := le_max_right β₁ β₂
  refine ⟨fun i => ?_, fun j => ?_, fun r => r.elim0⟩
  · have hv : vfValue (p.1.1 i) = Values.vrv ((U.obj.volume u).val i) := by
      change Values.vrv (tupleRV M p.1.1 i) = _
      rw [← hvol]
    rw [hv]
    have hb := hβ₂ (U.obj.volume u).val ⟨u, rfl⟩ i
    exact ⟨hi2.trans hb.1, hb.2.trans hm2⟩
  · rw [← hu]
    exact ⟨hi1.trans (hβ₁ u.val u.property j).1, (hβ₁ u.val u.property j).2.trans hm1⟩

/-- For any doubly bounded `RV`-object `U : RVDBObject P k` (`U ∈ RV^db[k]`), its lift `𝕃 U`
(`gammaGroundObjectLift U.obj`) has proper invariant carrier. -/
theorem rvLift_isProperInvariant (P : PaperGround M) {k : ℕ} (U : RVDBObject P k) :
    IsProperInvariant P (gammaGroundObjectLift U.obj).carrier := by
  letI : Valued (VF M) P.G := P.valued
  have hdef : (rawMixedSpace (M := M) k U.obj.arity).Definable (P.S : Set M)
      (gammaGroundObjectLift U.obj).carrier :=
    (Bounded.gammaGroundDefinable_B_Γ_iff_real P _ _).mp (gammaGroundObjectLift U.obj).definable
  obtain ⟨γ, hγ⟩ := (isDoublyBoundedSet_iff_coords P _).mp (rvLift_isDoublyBounded P U)
  have hVF : VFBounded (gammaGroundObjectLift U.obj).carrier :=
    ⟨γ⁻¹, fun q hq i => (hγ (q, Fin.elim0) hq).1 i |>.1⟩
  have hRV : RVSupportDoublyBounded (gammaGroundObjectLift U.obj).carrier :=
    ⟨γ, fun q hq j => (hγ (q, Fin.elim0) hq).2.1 j⟩
  refine (lemma_6_5 P.h00 P.hc P.hκ P.hs P.hv _ hdef hVF hRV).mpr fun t => ?_
  by_cases ht : t ∈ U.obj.domain.carrier
  · let u : U.obj.domain := ⟨t, ht⟩
    have hfib : vfFibre (gammaGroundObjectLift U.obj).carrier t =
        {x : Fin k → VF M | SpecialTransformations.Section4.tupleRV x = (U.obj.volume u).val} := by
      ext x
      constructor
      · rintro ⟨v, hv, hvol⟩
        have hvu : v = u := Subtype.ext hv
        exact hvol.symm.trans (congrArg (fun w => (U.obj.volume w).val) hvu)
      · intro hx
        exact ⟨u, rfl, hx.symm⟩
    rw [hfib]
    exact nonzero_rvTupleFibre_isClopen P.hv (U.obj.volume u).val (U.obj.nonzero u)
  · have hfib : vfFibre (gammaGroundObjectLift U.obj).carrier t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨u, hu, _⟩
      change u.val = t at hu
      exact ht (hu ▸ u.property)
    rw [hfib]
    exact isClopen_empty

/-- Real-base (`Section 3/6`) counterpart of `rvLift_isProperInvariant` and `rvLift_isDoublyBounded`:
for any `S`-definable `U : DiamondIntegral.Section3.RVObject (P.S : Set M) k` with doubly bounded
domain, `objectLift U` (= `rvLift U.toCompanion.obj`) is both proper invariant and doubly
bounded. -/
theorem realRVLift_isProperInvariant_and_doublyBounded (P : PaperGround M) {k : ℕ}
    (U : DiamondIntegral.Section3.RVObject (M := M) (P.S : Set M) k)
    (hU : RVValueDoublyBounded U.domain.carrier) :
    IsProperInvariant P (objectLift U).carrier ∧
      IsDoublyBoundedSet P
        {p : ValuedCoordinates (M := M) k U.arity 0 | p.1 ∈ (objectLift U).carrier} := by
  let U' : RVDBObject P k :=
    ⟨GammaGroundRVObject.ofReal U,
      (isDoublyBoundedRVObject_iff_domain P (GammaGroundRVObject.ofReal U)).mpr hU⟩
  have hcarr : (gammaGroundObjectLift U'.obj).carrier = (objectLift U).carrier := rfl
  exact ⟨hcarr ▸ rvLift_isProperInvariant P U', hcarr ▸ rvLift_isDoublyBounded P U'⟩

/-! ### Part 4: The diamond category `μVF^◇[k]`, groupoid structure, and `K μVF^◇[*] → K VF_*` -/

/-- Objects of the subcategory `μVF^◇[k]` of `μVF[k]` over `PaperGround M`, namely proper invariant
measured objects; see [Forey–Yin, Definitions 6.1, 6.2, 6.24] for the full category construction.
Definitionally `DiamondIntegral.Section6.DiamondCategory.VFObject (M := M) (P.S : Set M) k`. -/
def DiamondVFObject (P : PaperGround M) (k : ℕ) : Type :=
  DiamondCategory.VFObject (M := M) (P.S : Set M) k

namespace DiamondVFObject

/-- Number of `RV`-label coordinates of an object of `μVF^◇[k]`. -/
abbrev labels {P : PaperGround M} {k : ℕ} (A : DiamondVFObject P k) : ℕ :=
  DiamondCategory.VFObject.labels A

/-- Underlying `S`-definable mixed set of an object of `μVF^◇[k]`. -/
abbrev carrier {P : PaperGround M} {k : ℕ} (A : DiamondVFObject P k) :
    DefSet (rawMixedSpace (M := M) k A.labels) (P.S : Set M) :=
  DiamondCategory.VFObject.carrier A

/-- Proper covariant `Γ`-valued volume form of an object of `μVF^◇[k]`. -/
abbrev form {P : PaperGround M} {k : ℕ} (A : DiamondVFObject P k) :
    Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (P.S : Set M)) :=
  DiamondCategory.VFObject.form A

/-- Proper invariance of the underlying set of an object of `μVF^◇[k]`. -/
theorem proper {P : PaperGround M} {k : ℕ} (A : DiamondVFObject P k) :
    IsProperInvariant P A.carrier.carrier :=
  DiamondCategory.VFObject.proper A

end DiamondVFObject

/-- A morphism `A ⟶ B` in `μVF^◇[k]` between proper invariant measured objects: an `S`-definable
map `map : Map A.carrier B.carrier` witnessed by a `DiamondCategory.Morphism P.G A B`, meaning it
factors inside `μVF^◇[k]` into relatively unary proper covariant homeomorphisms and preserves the
`Γ`-Jacobian measure identity away from a definable subset of smaller `VF`-dimension. Every such
morphism is a genuine bijection and is invertible in `μVF^◇[k]`. -/
structure DiamondVFMorphism (P : PaperGround M) {k : ℕ}
    (A B : DiamondVFObject P k) where
  /-- The underlying `S`-definable map `A → B`. -/
  map : Map A.carrier B.carrier
  /-- Existence of a `DiamondCategory.Morphism` witness realizing `map`. -/
  exists_witness : ∃ Φ : Bounded.DiamondMorphismRaw P A B, Φ.toMap = map

namespace DiamondVFMorphism

@[ext] theorem ext {P : PaperGround M} {k : ℕ} {A B : DiamondVFObject P k}
    {f g : DiamondVFMorphism P A B} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Every morphism `f : DiamondVFMorphism P A B` in `μVF^◇[k]` is a genuine bijection on the
underlying sets, rather than only an essential bijection. -/
theorem bijective {P : PaperGround M} {k : ℕ} {A B : DiamondVFObject P k}
    (f : DiamondVFMorphism P A B) : Function.Bijective f.map := by
  obtain ⟨Φ, hΦ⟩ := f.exists_witness
  exact hΦ ▸ Φ.toBijective

/-- Every morphism in `μVF^◇[k]` factors inside `μVF^◇[k]` as a composition of relatively unary
proper covariant homeomorphisms (`DiamondCategory.ObjectFactorization`). -/
theorem chain {P : PaperGround M} {k : ℕ} {A B : DiamondVFObject P k}
    (f : DiamondVFMorphism P A B) :
    Bounded.DiamondObjectFactorizationRaw P A B f.map := by
  obtain ⟨Φ, hΦ⟩ := f.exists_witness
  exact hΦ ▸ Φ.toChain

/-- Forgetting intermediate volume forms, every morphism in `μVF^◇[k]` factors as a composition of
relatively unary proper covariant homeomorphisms (`DiamondCategory.UnaryFactorization`). -/
theorem factor {P : PaperGround M} {k : ℕ} {A B : DiamondVFObject P k}
    (f : DiamondVFMorphism P A B) :
    Bounded.DiamondUnaryFactorizationRaw P A.carrier B.carrier f.map := by
  letI : Valued (VF M) P.G := P.valued
  exact f.chain.toUnary

/-- The identity morphism of an object of `μVF^◇[k]`. -/
def id (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k) : DiamondVFMorphism P A A where
  map := Map.id A.carrier
  exists_witness := by
    letI : Valued (VF M) P.G := P.valued
    exact ⟨DiamondCategory.Morphism.id A, rfl⟩

/-- Composition of morphisms in `μVF^◇[k]`. -/
def comp {P : PaperGround M} {k : ℕ} {A B C : DiamondVFObject P k}
    (g : DiamondVFMorphism P B C) (f : DiamondVFMorphism P A B) :
    DiamondVFMorphism P A C where
  map := g.map.comp f.map
  exists_witness := by
    obtain ⟨Φ, hΦ⟩ := f.exists_witness
    obtain ⟨Ψ, hΨ⟩ := g.exists_witness
    obtain ⟨Χ, hΧ⟩ := Bounded.morphism_comp_exact P Φ Ψ
    exact ⟨Χ, by rw [hΧ, hΦ, hΨ]⟩

/-- Every morphism `f : A ⟶ B` in `μVF^◇[k]` has a two-sided inverse `B ⟶ A` in `μVF^◇[k]`. -/
def inv {P : PaperGround M} {k : ℕ} {A B : DiamondVFObject P k}
    (f : DiamondVFMorphism P A B) : DiamondVFMorphism P B A where
  map := f.map.inverse f.bijective
  exists_witness := by
    obtain ⟨Φ, hΦ⟩ := f.exists_witness
    obtain ⟨Ψ, hΨ⟩ := Bounded.morphism_inv_exact P Φ
    refine ⟨Ψ, ?_⟩
    rw [hΨ]
    ext q
    have h1 : Φ.toMap (Φ.toMap.inverse Φ.toBijective q) = q :=
      Map.apply_inverse Φ.toMap Φ.toBijective q
    have h2 : f.map (f.map.inverse f.bijective q) = q :=
      Map.apply_inverse f.map f.bijective q
    have h1' : f.map (Φ.toMap.inverse Φ.toBijective q) = q :=
      (congrArg (fun g : Map A.carrier B.carrier => g (Φ.toMap.inverse Φ.toBijective q)) hΦ.symm).trans h1
    exact congrArg Subtype.val (f.bijective.1 (h1'.trans h2.symm))

/-- Left inverse identity: `f.inv ∘ f = id_A`. -/
theorem inv_comp_self {P : PaperGround M} {k : ℕ} {A B : DiamondVFObject P k}
    (f : DiamondVFMorphism P A B) :
    f.inv.comp f = DiamondVFMorphism.id P A := by
  ext a
  exact congrArg Subtype.val (Map.inverse_apply f.map f.bijective a)

/-- Right inverse identity: `f ∘ f.inv = id_B`. -/
theorem self_comp_inv {P : PaperGround M} {k : ℕ} {A B : DiamondVFObject P k}
    (f : DiamondVFMorphism P A B) :
    f.comp f.inv = DiamondVFMorphism.id P B := by
  ext b
  exact congrArg Subtype.val (Map.apply_inverse f.map f.bijective b)

end DiamondVFMorphism

/-- `CategoryTheory.Groupoid` instance on `μVF^◇[k]` (`DiamondVFObject P k`) with morphisms
`DiamondVFMorphism P A B`. Every morphism admits an inverse directly, avoiding the quotient-category
construction of [Forey–Yin, Remark 3.7]. -/
instance diamondVFGroupoid (P : PaperGround M) (k : ℕ) :
    CategoryTheory.Groupoid (DiamondVFObject P k) where
  Hom A B := DiamondVFMorphism P A B
  id A := DiamondVFMorphism.id P A
  comp f g := DiamondVFMorphism.comp g f
  inv f := DiamondVFMorphism.inv f
  id_comp f := by
    apply DiamondVFMorphism.ext
    ext a
    rfl
  comp_id f := by
    apply DiamondVFMorphism.ext
    ext a
    rfl
  assoc f g h := by
    apply DiamondVFMorphism.ext
    ext a
    rfl
  inv_comp f := DiamondVFMorphism.self_comp_inv f
  comp_inv f := DiamondVFMorphism.inv_comp_self f

/-- Existence of a morphism in the groupoid `DiamondVFObject P k` coincides with
`DiamondCategory.Isomorphic P.G`. -/
theorem nonempty_diamondVFMorphism_iff_isomorphic (P : PaperGround M) {k : ℕ}
    (A B : DiamondVFObject P k) :
    Nonempty (A ⟶ B) ↔ Bounded.DiamondIsomorphicRaw P A B := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨Φ, _⟩ := f.exists_witness
    exact ⟨Φ⟩
  · rintro ⟨Φ⟩
    exact ⟨⟨Bounded.DiamondMorphismRaw.toMap Φ, ⟨Φ, rfl⟩⟩⟩

/-- Subcategory inclusion on objects `μVF^◇[k] ↪ μVF[k]` (`Corollary727.forgetMVF`): sends a proper
invariant measured object to the corresponding object of `μVF[k]` over `P.B_Γ`. -/
def diamondToMuVF (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k) :
    GammaGroundMeasuredVFData P.hc P.B_Γ k :=
  Corollary727.forgetMVF P.context P.hc A

/-- Forgetful functor `μVF^◇[k] ⥤ VF_*` (forgetting the volume form): sends an object `A` to
`Remark728.forgetVF P.hc P.context A` and a morphism `f : A ⟶ B` to the honest definable bijection
`f.map` in `GammaGroundFiniteVFObject P.hc P.B_Γ`. -/
def diamondForgetFunctor (P : PaperGround M) (k : ℕ) :
    DiamondVFObject P k ⥤ GammaGroundFiniteVFObject P.hc P.B_Γ where
  obj A := Remark728.forgetVF P.hc P.context A
  map f := (⟨GammaGroundMap.ofReal (hc := P.hc) (ground := P.B_Γ) f.map, f.bijective⟩ :
      GammaGroundBijection _ _)
  map_id A := by
    apply GammaGroundBijection.ext
    apply GammaGroundMap.ext
    intro a
    rfl
  map_comp f g := by
    apply GammaGroundBijection.ext
    apply GammaGroundMap.ext
    intro a
    rfl

/-- The Grothendieck ring `K μVF^◇[*]` of the diamond category `μVF^◇[*]`, as defined in
`diamond_integral/section 7` (`Theorem726.KVF`). -/
abbrev DiamondKVFRing (P : PaperGround M) :=
  @Theorem726.KVF M _ _ P.G P.gOrder P.valued
    P.h00 P.hc P.κ P.hκ P.hs P.hv P.S P.hsmall P.hΓ

/-- The class `[A]` of an object `A : DiamondVFObject P k` in `K μVF^◇[*]`. -/
def diamondKVFClass (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k) :
    DiamondKVFRing P :=
  @DiamondRing.ringClass M _ _ (P.S : Set M) P.G P.gOrder P.valued P.hc
    (@Theorem726.unitObj M _ _ P.G P.gOrder P.valued
      P.h00 P.hc P.κ P.hκ P.hs P.hv P.S P.hsmall P.hΓ) k A

/-- Forgetful ring homomorphism `K μVF^◇[*] →+* K VF_*` (`Corollary727Rings.topLeft`), dropping
the volume form (`Remark728.forgetVF`). Since morphisms in `μVF^◇[k]` are actual bijections,
this map is well-defined on Grothendieck rings. -/
def forgetDiamondToVF (P : PaperGround M) :
    DiamondKVFRing P →+* GammaGroundVFGrothendieckRing P.hc P.B_Γ :=
  @Corollary727Rings.topLeft M _ _ P.G P.gOrder P.valued P.context P.hc P.hv P.hΓ

/-- Action of the forgetful homomorphism `K μVF^◇[*] →+* K VF_*` on object classes `[A]`:
forgets the volume form of `A` to its class in `K VF_*`. -/
theorem forgetDiamondToVF_class (P : PaperGround M) {k : ℕ} (A : DiamondVFObject P k) :
    forgetDiamondToVF P (diamondKVFClass P A) =
      Algebra.GrothendieckAddGroup.of
        (gammaGroundVFSemiringClass (Remark728.forgetVF P.hc P.context A)) :=
  @Corollary727Rings.topLeft_ringClass M _ _ P.G P.gOrder P.valued P.context P.hc P.hv P.hΓ k A

end MotivicMilnor.Section2
