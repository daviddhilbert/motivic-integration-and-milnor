import MilnorSection2.Setting
import MilnorSection2.ValueHull
import MilnorSection2.Kummer
import «section 2».CMinimality
import «section 2».GammaStableEmbedding
import FubiniTheorems.Prerequisites.Grothendieck.ResidueGammaTupleRectangles
import Section6.RVReductQE
import Section4.ResidueNormalization

/-!
# Section 2 · Remark 2.2 (C-minimality, orthogonality of `K` and `Γ`, stable embeddedness)

Formalization of Remark 2.2 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin), in
its corrected form, in the standing setting `PaperGround M`.

All three pillars are proved unconditionally in the standing setting `PaperGround M` from the
upstream formalizations (`diamond_integral`, `fubini_theorems`, `special_transformations`):

* **C-minimality**: from `DiamondIntegral.Section2.c_minimal_ground_base`, transferred to valuative
  discs on `VF M` (open discs, closed discs including singletons `{a}` at radius `∞`, and `VF`
  itself at radius `-∞`, with arbitrary centers and radii in `M`).
* **Orthogonality between `K` and `Γ`**: from
  `DiamondIntegral.Section3.residue_gamma_tuple_finite_rectangles` (in `fubini_theorems`), yielding
  a finite union of products `A' × A'' ⊆ K^k × Γ^{n-k}` with `S`-definable (and indeed
  `K(S)`-definable and `Γ(S)`-definable) factors, and deducing finiteness of the image when `A` is
  the graph of a function on either projection.
* **Stable embeddedness of `RV`, `K`, and `Γ`**:
  - For `RV`: from `SpecialTransformations.Section6.RVGraphLanguage.rvQFDefinitions_of_acvf`, giving
    both quantifier-free definability in the pure `RV`-language `RVBase` with parameters in `RV(S)`
    (resp. `RV(U)` for `U`-definable sets) and `LRV`-definability over `RV(S)` (resp. `RV(U)`).
  - For `K`: from `SpecialTransformations.Section4.ResiduePurity.normalizedResidueSet_definable`,
    giving both definability in the pure ring language `Language.ring` with parameters in `K(S)`
    (resp. `K(U)`) and `LRV`-definability over `K(S)` (resp. `K(U)`).
  - For `Γ`: from `DiamondIntegral.Section2.GammaStable.gamma_stably_embedded`, giving a finite
    Boolean combination of multiplicative half-spaces with constants in `Γ(S)` (resp. `Γ(U)`),
    definability over the pure `Γ(S)`-parameter base `⟨∅, Γ(S)⟩` (no real parameters), and
    `LRV`-definability over `RV(S)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.Section6
open SpecialTransformations.Section6.RVAbstraction
open SpecialTransformations.Section6.RVGraphLanguage
open SpecialTransformations.Section8
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3
open IntegrationInACVF.Section3 IntegrationInACVF.Section3ACVF

namespace MotivicMilnor.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Encodings of valuative discs, `K`- and `(K, Γ)`-subsets, and sort parameter sets -/

/-- A valuative disc in `VF M` (allowing arbitrary parameters from the ambient model `M` to name
the center and radius): `VF` itself (radius `-∞`), a closed disc `{x | v(x - a) ≤ γ}` (which
includes singletons `{a}` at `γ = 0`, i.e., additive radius `∞`), or an open disc
`{x | v(x - a) < γ}`. -/
def IsValuativeDisc (P : PaperGround M) (D : Set (VF M)) : Prop :=
  D = Set.univ ∨
    (∃ (a : VF M) (γ : P.G), D = {x : VF M | P.v (x - a) ≤ γ}) ∨
    (∃ (a : VF M) (γ : P.G), D = {x : VF M | P.v (x - a) < γ})

/-- The `RV`-sort elements of a parameter set `S ⊆ M`, representing `RV(S)`. -/
def rvParameters (S : Set M) : Set M :=
  {x : M | iRV x ∧ x ∈ S}

/-- The residue-field (`K`-sort) elements of a parameter set `S ⊆ M`, representing `K(S)` inside
the ambient model `M`. -/
def kParameters (S : Set M) : Set M :=
  {x : M | x ∈ S ∧ ∃ a : ModelResidue M, (residueRV a).val = x}

/-- The pure `Γ(S)`-parameter base `⟨∅, Γ(S)⟩` (no real parameters, only `Γ(S)`-parameters). -/
def gammaOnlyBase (P : PaperGround M) : ParameterBase M :=
  ⟨∅, (P.gamma : Set (Gamma M))⟩

/-- The `LRV`-carrier subset of `M^k` representing a subset `A ⊆ K^k` via the canonical embedding
`residueRV : ModelResidue M → RVInfinity M ⊆ M`. -/
def resCodeSet {k : ℕ} (A : Set (Fin k → ModelResidue M)) : Set (Fin k → M) :=
  {z | ∃ a ∈ A, (fun i => (residueRV (a i)).val) = z}

/-- The full `LRV`-code preimage in `M^(k + l)` representing a subset `A ⊆ K^k × Γ^l`: the first
`k` coordinates encode a tuple in `K^k` via `residueRV`, and the last `l` coordinates range over
all nonzero `RV`-code representatives of the `Γ^l`-coordinates. -/
def resGammaCodeSet {k l : ℕ}
    (A : Set ((Fin k → ModelResidue M) × (Fin l → Gamma M))) :
    Set (Fin k ⊕ Fin l → M) :=
  {z | ∃ a : Fin k → ModelResidue M,
    (fun i => (residueRV (a i)).val) = z ∘ Sum.inl ∧
    GammaSyntax.Proper (z ∘ Sum.inr) ∧
    (a, GammaSyntax.decode (z ∘ Sum.inr)) ∈ A}

namespace Pillars

/-! ### Helper lemmas for C-minimality -/

/-- Pullback of a finite Boolean combination along any function is a finite Boolean combination of
the pulled-back generators. -/
theorem isBoolComb_preimage {α β : Type*} {B : Set (Set β)} {f : α → β} {s : Set β}
    (hs : IsBoolComb B s) : IsBoolComb ((fun b => f ⁻¹' b) '' B) (f ⁻¹' s) := by
  induction hs with
  | basic hb => exact .basic ⟨_, hb, rfl⟩
  | univ => exact .univ
  | compl _ ih => exact .compl ih
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂

/-- Monotonicity of `IsBoolComb` in the generating family. -/
theorem isBoolComb_mono {α : Type*} {B₁ B₂ : Set (Set α)} (hsub : B₁ ⊆ B₂) {s : Set α}
    (hs : IsBoolComb B₁ s) : IsBoolComb B₂ s := by
  induction hs with
  | basic hb => exact .basic (hsub hb)
  | univ => exact .univ
  | compl _ ih => exact .compl ih
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂

/-- Every `IsBall C` in the ambient model `M` pulls back along `Subtype.val : VF M → M` to a
valuative disc `IsValuativeDisc P` in `VF M`. -/
theorem isValuativeDisc_preimage_of_isBall (P : PaperGround M) {C : Set M} (hC : IsBall C) :
    IsValuativeDisc P (Subtype.val ⁻¹' C) := by
  rcases hC with rfl | hCl | hOp
  · left
    ext x
    exact ⟨fun _ => trivial, fun _ => x.property⟩
  · rcases hCl with ⟨a, t, ha, ht, ht0, rfl⟩
    obtain ⟨b, hb⟩ := CanonicalRV.encodedRv_surjective (⟨t, ht⟩ : CanonicalRV.RVSort M)
    right; left
    refine ⟨⟨a, ha⟩, P.v b, ?_⟩
    ext x
    change (iVF x.val ∧ iLe t (iRv (iVFAdd x.val (iVFNeg a)))) ↔ P.v (x - ⟨a, ha⟩) ≤ P.v b
    rw [and_iff_right x.property, ← P.hv (x - ⟨a, ha⟩) b]
    have htb : (CanonicalRV.encodedRv b).val = t := congrArg Subtype.val hb
    change iLe t (CanonicalRV.encodedRv (x - ⟨a, ha⟩)).val ↔
      iLe (CanonicalRV.encodedRv b).val (CanonicalRV.encodedRv (x - ⟨a, ha⟩)).val
    rw [htb]
  · rcases hOp with ⟨a, t, ha, ht, ht0, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨b, hb⟩ := CanonicalRV.encodedRv_surjective (⟨t, ht⟩ : CanonicalRV.RVSort M)
      right; right
      refine ⟨⟨a, ha⟩, P.v b, ?_⟩
      ext x
      have htb : (CanonicalRV.encodedRv b).val = t := congrArg Subtype.val hb
      change (iVF x.val ∧ iLe t (CanonicalRV.encodedRv (x - ⟨a, ha⟩)).val ∧
          ¬ iLe (CanonicalRV.encodedRv (x - ⟨a, ha⟩)).val t) ↔ P.v (x - ⟨a, ha⟩) < P.v b
      rw [and_iff_right x.property, lt_iff_le_not_ge, ← P.hv (x - ⟨a, ha⟩) b, ← P.hv b (x - ⟨a, ha⟩)]
      change (iLe t (CanonicalRV.encodedRv (x - ⟨a, ha⟩)).val ∧
          ¬ iLe (CanonicalRV.encodedRv (x - ⟨a, ha⟩)).val t) ↔
        (iLe (CanonicalRV.encodedRv b).val (CanonicalRV.encodedRv (x - ⟨a, ha⟩)).val ∧
          ¬ iLe (CanonicalRV.encodedRv (x - ⟨a, ha⟩)).val (CanonicalRV.encodedRv b).val)
      rw [htb]
    · right; left
      refine ⟨⟨a, ha⟩, 0, ?_⟩
      ext x
      change (iVF x.val ∧ x.val = a) ↔ P.v (x - ⟨a, ha⟩) ≤ 0
      rw [and_iff_right x.property, le_zero_iff, Valuation.zero_iff, sub_eq_zero]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Every `IsBoolComb B s` is cut out by a Boolean function of membership in finitely many sets from
`B`. -/
theorem isBoolComb_iff_exists_fintype {α : Type*} {B : Set (Set α)} {s : Set α} :
    IsBoolComb B s →
      ∃ (ι : Type) (_ : Fintype ι) (D : ι → Set α) (f : (ι → Bool) → Bool),
        (∀ i, D i ∈ B) ∧ ∀ x : α, x ∈ s ↔ f (fun i => decide (x ∈ D i)) = true := by
  intro hs
  induction hs with
  | basic hb =>
    exact ⟨PUnit, inferInstance, fun _ => _, fun g => g ⟨⟩, fun _ => hb, fun x => by simp⟩
  | univ =>
    exact ⟨PEmpty, inferInstance, PEmpty.elim, fun _ => true, fun i => i.elim, fun x => by simp⟩
  | compl _ ih =>
    obtain ⟨ι, hfin, D, f, hD, hf⟩ := ih
    refine ⟨ι, hfin, D, fun g => !f g, hD, fun x => ?_⟩
    simp only [Set.mem_compl_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hf x]
  | union _ _ ih₁ ih₂ =>
    obtain ⟨ι₁, hfin₁, D₁, f₁, hD₁, hf₁⟩ := ih₁
    obtain ⟨ι₂, hfin₂, D₂, f₂, hD₂, hf₂⟩ := ih₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim D₁ D₂,
      fun g => f₁ (g ∘ Sum.inl) || f₂ (g ∘ Sum.inr), ?_, fun x => ?_⟩
    · rintro (i | j)
      · exact hD₁ i
      · exact hD₂ j
    · simp only [Set.mem_union, Bool.or_eq_true, hf₁ x, hf₂ x]
      rfl

/-- Equivalence between raw `S`-definability of `Subtype.val '' A` and sorted definability
`DefinableAt (P.S : Set M) .vf (Subtype.val '' A)`. -/
theorem definableAt_vf_of_raw (P : PaperGround M) {A : Set (VF M)}
    (hA : (P.S : Set M).Definable₁ LRV (Subtype.val '' A)) :
    DefinableAt (P.S : Set M) .vf (Subtype.val '' A) := by
  rw [definableAt_iff_normalized_raw]
  refine ⟨?_, ?_⟩
  · change @Set.Definable M (P.S : Set M) LRV (CanonicalStructure.normalize (M := M)) (Fin 1)
      {z : Fin 1 → M | z 0 ∈ Subtype.val '' A}
    rw [normalize_eq_of_isCanonical P.canonical]
    exact hA
  · rintro _ ⟨x, _, rfl⟩
    exact x.property

/-! ### Helper lemmas for stable embeddedness of `RV` -/

/-- Translation of an `RVBase[[SubRV S]]`-term in `Fin q ⊕ Fin 0` into an `LRV`-term using only
parameters from `rvParameters S`. -/
def rvBaseTermToLRV (S : LRV.Substructure M) {q : ℕ} :
    (RVBase[[SubRV (S : Set M)]]).Term (Fin q ⊕ Fin 0) →
      LRV.Term ((rvParameters (S : Set M) ⊕ Fin q) ⊕ Fin 0)
  | .var (.inl i) => .var (.inl (.inr i))
  | .var (.inr j) => j.elim0
  | .func (.inl f) ts => .func f.val (fun j => rvBaseTermToLRV S (ts j))
  | @Term.func _ _ 0 (.inr c) _ => .var (.inl (.inl ⟨c.val.val, c.val.property, c.property⟩))
  | @Term.func _ _ (_ + 1) (.inr c) _ => isEmptyElim c

theorem realize_rvBaseTermToLRV (S : LRV.Substructure M) {q : ℕ}
    (t : (RVBase[[SubRV (S : Set M)]]).Term (Fin q ⊕ Fin 0)) (u : Fin q → RVInfinity M) :
    (rvBaseTermToLRV S t).realize (Sum.elim (Sum.elim Subtype.val (fun i => (u i).val)) default) =
      (@Term.realize _ (RVInfinity M) (ambientWithParameters S) _ (Sum.elim u default) t).val := by
  induction t with
  | var x =>
    rcases x with i | j
    · rfl
    · exact j.elim0
  | @func n f ts ih =>
    cases f with
    | inl f =>
      change Structure.funMap (L := LRV) f.val _ = Structure.funMap (L := LRV) f.val _
      exact congrArg (Structure.funMap (L := LRV) f.val) (funext ih)
    | inr c =>
      cases n with
      | zero => rfl
      | succ n => exact isEmptyElim c

/-- Translation of a quantifier-free `RVBase[[SubRV S]]`-formula into an `LRV`-formula using only
parameters from `rvParameters S`. -/
theorem exists_rvBaseQFToLRV (S : LRV.Substructure M) {q : ℕ}
    {φ : (RVBase[[SubRV (S : Set M)]]).Formula (Fin q)} (hq : φ.IsQF) :
    ∃ ψ : LRV.Formula (rvParameters (S : Set M) ⊕ Fin q),
      ∀ u : Fin q → RVInfinity M,
        ψ.Realize (Sum.elim Subtype.val (fun i => (u i).val)) ↔
          @Formula.Realize _ (RVInfinity M) (ambientWithParameters S) _ φ u := by
  induction hq with
  | falsum => exact ⟨.falsum, fun _ => Iff.rfl⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t s =>
      refine ⟨BoundedFormula.equal (rvBaseTermToLRV S t) (rvBaseTermToLRV S s), fun u => ?_⟩
      change (rvBaseTermToLRV S t).realize _ = (rvBaseTermToLRV S s).realize _ ↔
        @Term.realize _ (RVInfinity M) (ambientWithParameters S) _ (Sum.elim u default) t =
          @Term.realize _ (RVInfinity M) (ambientWithParameters S) _ (Sum.elim u default) s
      rw [realize_rvBaseTermToLRV, realize_rvBaseTermToLRV, Subtype.val_inj]
    | @rel n r ts =>
      cases r with
      | inl r =>
        refine ⟨BoundedFormula.rel r.val (fun j => rvBaseTermToLRV S (ts j)), fun u => ?_⟩
        change Structure.RelMap (L := LRV) r.val _ ↔ Structure.RelMap (L := LRV) r.val _
        exact iff_of_eq (congrArg (Structure.RelMap (L := LRV) r.val)
          (funext fun j => realize_rvBaseTermToLRV S (ts j) u))
      | inr r => exact isEmptyElim r
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁⟩ := ih₁
    obtain ⟨ψ₂, hψ₂⟩ := ih₂
    refine ⟨BoundedFormula.imp ψ₁ ψ₂, fun u => ?_⟩
    exact imp_congr (hψ₁ u) (hψ₂ u)

/-- Any subset `U ⊆ RV^q` defined by a quantifier-free `RVBase[[SubRV S]]`-formula has `RawRVSet U`
definable in `LRV` using parameters only from `rvParameters S`. -/
theorem rawRVSet_definable_over_rvParameters (S : LRV.Substructure M) {q : ℕ}
    (U : Set (Fin q → RVInfinity M))
    (hU : ∃ φ : (RVBase[[SubRV (S : Set M)]]).Formula (Fin q), φ.IsQF ∧
      ∀ u, u ∈ U ↔ @Formula.Realize _ _ (ambientWithParameters S) _ φ u) :
    (rvParameters (S : Set M)).Definable LRV (RawRVSet U) := by
  obtain ⟨φ, hq, hφ⟩ := hU
  obtain ⟨ψ, hψ⟩ := exists_rvBaseQFToLRV S hq
  have hmemRV : (rvParameters (S : Set M)).Definable LRV
      {z : Fin q → M | ∀ i : Fin q, iRV (z i)} := by
    rw [Set.ofPred_forall]
    refine Set.definable_iInter_of_finite fun i => ?_
    refine Set.definable_iff_exists_formula_sum.mpr
      ⟨Relations.formula₁ (Rel.memRV : LRV.Relations 1) (.var (.inr i)), ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, Formula.realize_rel₁]
    rfl
  have hbody : (rvParameters (S : Set M)).Definable LRV
      {z : Fin q → M | ψ.Realize (Sum.elim Subtype.val z)} :=
    Set.definable_iff_exists_formula_sum.mpr ⟨ψ, rfl⟩
  convert hmemRV.inter hbody using 1
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun i => (u i).property, (hψ u).mpr ((hφ u).mp hu)⟩
  · rintro ⟨hz, hr⟩
    let u : Fin q → RVInfinity M := fun i => ⟨z i, hz i⟩
    refine ⟨u, (hφ u).mpr ((hψ u).mp hr), rfl⟩

/-- Over a canonical `LRV`-structure, raw definability agrees with `SpecialTransformations.Section4.RawDefinable`. -/
theorem section4_rawDefinable_of_canonical (P : PaperGround M) (T : Set M) {q : ℕ}
    {A : Set (Fin q → M)} (hA : T.Definable LRV A) :
    SpecialTransformations.Section4.RawDefinable T A := by
  change @Set.Definable M T LRV (CanonicalStructure.normalize (M := M)) (Fin q) A
  rw [normalize_eq_of_isCanonical P.canonical]
  exact hA

/-! ### Helper lemmas for stable embeddedness of `K` -/

/-- The `LRV`-predicate characterizing elements of the residue field `K ⊆ RV ⊆ M`:
`iRV x ∧ (x = iRVZero ∨ iUnits x)`. -/
def inKFormula {α : Type} {n : ℕ} (t : LRV.Term (α ⊕ Fin n)) : LRV.BoundedFormula α n :=
  (Relations.boundedFormula₁ (Rel.memRV : LRV.Relations 1) t) ⊓
    ((t.bdEqual (Term.func (Fn.rvZero : LRV.Functions 0) Fin.elim0)) ⊔
      (Relations.boundedFormula₁ (Rel.memUnits : LRV.Relations 1) t))

theorem realize_inKFormula {α : Type} {n : ℕ} (t : LRV.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (inKFormula t).Realize v xs ↔
      ∃ a : ModelResidue M, (residueRV a).val = t.realize (Sum.elim v xs) := by
  have h1 : (Relations.boundedFormula₁ (Rel.memRV : LRV.Relations 1) t).Realize v xs ↔
      iRV (t.realize (Sum.elim v xs)) := by
    rw [BoundedFormula.realize_rel₁]
    rfl
  have h2 : (t.bdEqual (Term.func (Fn.rvZero : LRV.Functions 0) Fin.elim0)).Realize v xs ↔
      t.realize (Sum.elim v xs) = iRVZero := by
    rw [BoundedFormula.realize_bdEqual]
    have hzero : (Term.func (Fn.rvZero : LRV.Functions 0) Fin.elim0 :
        LRV.Term (α ⊕ Fin n)).realize (Sum.elim v xs) = iRVZero := by
      change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
      congr 1; funext i; exact i.elim0
    rw [hzero]
  have h3 : (Relations.boundedFormula₁ (Rel.memUnits : LRV.Relations 1) t).Realize v xs ↔
      iUnits (t.realize (Sum.elim v xs)) := by
    rw [BoundedFormula.realize_rel₁]
    rfl
  simp only [inKFormula, BoundedFormula.realize_inf, BoundedFormula.realize_sup, h1, h2, h3]
  constructor
  · rintro ⟨hrv, hx⟩
    let c : CanonicalRV.RVSort M := ⟨t.realize (Sum.elim v xs), hrv⟩
    have hc : ValuedModelMap.inK c := by
      rcases hx with h0 | hu
      · right; exact Subtype.ext h0
      · left; exact hu
    obtain ⟨a, ha⟩ := exists_residueRV hc
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    rw [← ha]
    refine ⟨(residueRV a).property, ?_⟩
    rcases residueRV_inK a with hu | h0
    · right; exact hu
    · left; exact congrArg Subtype.val h0

/-- Translation of a `Language.ring`-term over a residue subfield `E` into an `LRV`-term over the
corresponding `LRV`-parameter set `{x : M | ∃ a ∈ E, (residueRV a).val = x}`. -/
def ringTermToLRV (E : Subfield (ModelResidue M)) {k n : ℕ} :
    Language.ring.Term ((E ⊕ Fin k) ⊕ Fin n) →
      LRV.Term (({x : M | ∃ a ∈ E, (residueRV a).val = x} ⊕ Fin k) ⊕ Fin n)
  | .var (.inl (.inl a)) => .var (.inl (.inl ⟨(residueRV a.val).val, a.val, a.property, rfl⟩))
  | .var (.inl (.inr i)) => .var (.inl (.inr i))
  | .var (.inr j) => .var (.inr j)
  | .func .zero _ => .func Fn.rvZero Fin.elim0
  | .func .one _ => .func Fn.rvOne Fin.elim0
  | .func .add ts => .func Fn.kAdd ![ringTermToLRV E (ts 0), ringTermToLRV E (ts 1)]
  | .func .mul ts => .func Fn.rvMul ![ringTermToLRV E (ts 0), ringTermToLRV E (ts 1)]
  | .func .neg ts => .func Fn.kNeg ![ringTermToLRV E (ts 0)]

theorem realize_ringTermToLRV (E : Subfield (ModelResidue M)) {k n : ℕ}
    (t : Language.ring.Term ((E ⊕ Fin k) ⊕ Fin n))
    (u : Fin k → ModelResidue M) (xs : Fin n → ModelResidue M) :
    letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
    (ringTermToLRV E t).realize
        (Sum.elim (Sum.elim Subtype.val (fun i => (residueRV (u i)).val))
          (fun j => (residueRV (xs j)).val)) =
      (residueRV (t.realize (Sum.elim (Sum.elim Subtype.val u) xs))).val := by
  letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
  induction t with
  | var v =>
    rcases v with (a | i) | j <;> rfl
  | func f ts ih =>
    cases f with
    | zero =>
      have h0 : (Term.func (L := Language.ring) FirstOrder.ringFunc.zero ts).realize
          (Sum.elim (Sum.elim Subtype.val u) xs) = (0 : ModelResidue M) := rfl
      rw [h0, residueRV_zero, RVOperations.zero_val]
      change Structure.funMap (L := LRV) Fn.rvZero _ = Structure.funMap (L := LRV) Fn.rvZero _
      congr 1; funext i; exact i.elim0
    | one =>
      have h1 : (Term.func (L := Language.ring) FirstOrder.ringFunc.one ts).realize
          (Sum.elim (Sum.elim Subtype.val u) xs) = (1 : ModelResidue M) := rfl
      rw [h1, residueRV_one, RVOperations.one_val]
      change Structure.funMap (L := LRV) Fn.rvOne _ = Structure.funMap (L := LRV) Fn.rvOne _
      congr 1; funext i; exact i.elim0
    | add =>
      have ha : (Term.func (L := Language.ring) FirstOrder.ringFunc.add ts).realize
          (Sum.elim (Sum.elim Subtype.val u) xs) =
        (ts 0).realize (Sum.elim (Sum.elim Subtype.val u) xs) +
          (ts 1).realize (Sum.elim (Sum.elim Subtype.val u) xs) := rfl
      rw [ha, residueRV_add]
      change Structure.funMap (L := LRV) Fn.kAdd _ =
        Structure.funMap (L := LRV) Fn.kAdd _
      congr 1; funext i; fin_cases i
      · exact ih 0
      · exact ih 1
    | mul =>
      have hm : (Term.func (L := Language.ring) FirstOrder.ringFunc.mul ts).realize
          (Sum.elim (Sum.elim Subtype.val u) xs) =
        (ts 0).realize (Sum.elim (Sum.elim Subtype.val u) xs) *
          (ts 1).realize (Sum.elim (Sum.elim Subtype.val u) xs) := rfl
      rw [hm, residueRV_mul, RVOperations.mul_val]
      change Structure.funMap (L := LRV) Fn.rvMul _ =
        Structure.funMap (L := LRV) Fn.rvMul _
      congr 1; funext i; fin_cases i
      · exact ih 0
      · exact ih 1
    | neg =>
      have hn : (Term.func (L := Language.ring) FirstOrder.ringFunc.neg ts).realize
          (Sum.elim (Sum.elim Subtype.val u) xs) =
        -((ts 0).realize (Sum.elim (Sum.elim Subtype.val u) xs)) := rfl
      rw [hn, residueRV_neg]
      change Structure.funMap (L := LRV) Fn.kNeg _ =
        Structure.funMap (L := LRV) Fn.kNeg _
      congr 1; funext i; fin_cases i
      exact ih 0

/-- Translation of a `Language.ring`-bounded formula over a residue subfield `E` into an
`LRV`-bounded formula with quantifiers relativized to `K ⊆ RV`. -/
def ringBoundedFormulaToLRV (E : Subfield (ModelResidue M)) {k : ℕ} :
    ∀ {n : ℕ}, Language.ring.BoundedFormula (E ⊕ Fin k) n →
      LRV.BoundedFormula ({x : M | ∃ a ∈ E, (residueRV a).val = x} ⊕ Fin k) n
  | _, .falsum => .falsum
  | _, .equal t s => .equal (ringTermToLRV E t) (ringTermToLRV E s)
  | _, .rel r _ => isEmptyElim r
  | _, .imp φ ψ => .imp (ringBoundedFormulaToLRV E φ) (ringBoundedFormulaToLRV E ψ)
  | n, .all φ =>
    .all ((inKFormula (.var (.inr (Fin.last n)))).imp (ringBoundedFormulaToLRV E φ))

theorem realize_ringBoundedFormulaToLRV (E : Subfield (ModelResidue M)) {k : ℕ} :
    ∀ {n : ℕ} (φ : Language.ring.BoundedFormula (E ⊕ Fin k) n)
      (u : Fin k → ModelResidue M) (xs : Fin n → ModelResidue M),
      letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
      (ringBoundedFormulaToLRV E φ).Realize
          (Sum.elim Subtype.val (fun i => (residueRV (u i)).val))
          (fun j => (residueRV (xs j)).val) ↔
        φ.Realize (Sum.elim Subtype.val u) xs := by
  letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
  intro n φ
  induction φ with
  | falsum => intro _ _; exact Iff.rfl
  | equal t s =>
    intro u xs
    change (ringTermToLRV E t).realize _ = (ringTermToLRV E s).realize _ ↔
      t.realize (Sum.elim (Sum.elim Subtype.val u) xs) =
        s.realize (Sum.elim (Sum.elim Subtype.val u) xs)
    rw [realize_ringTermToLRV, realize_ringTermToLRV, Subtype.val_inj, residueRV_injective.eq_iff]
  | rel r _ => exact isEmptyElim r
  | imp _ _ ih₁ ih₂ =>
    intro u xs
    simp only [ringBoundedFormulaToLRV, BoundedFormula.realize_imp, ih₁, ih₂]
  | @all m φ ih =>
    intro u xs
    simp only [ringBoundedFormulaToLRV, BoundedFormula.realize_all, BoundedFormula.realize_imp]
    constructor
    · intro h a
      let P_E : Set M := {x : M | ∃ a ∈ E, (residueRV a).val = x}
      have hK : (inKFormula (α := P_E ⊕ Fin k) (.var (.inr (Fin.last m)))).Realize
          (Sum.elim (Subtype.val : P_E → M) (fun i => (residueRV (u i)).val))
          (Fin.snoc (fun j => (residueRV (xs j)).val) (residueRV a).val) := by
        rw [realize_inKFormula]
        exact ⟨a, by simp [Fin.snoc_last]⟩
      have hsnoc : Fin.snoc (fun j => (residueRV (xs j)).val) (residueRV a).val =
          (fun j => (residueRV (Fin.snoc (α := fun _ => ModelResidue M) xs a j)).val) := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro i; simp [Fin.snoc_castSucc]
      exact (ih u (Fin.snoc xs a)).mp (hsnoc ▸ h (residueRV a).val hK)
    · intro h x hx
      rw [realize_inKFormula] at hx
      obtain ⟨a, ha⟩ := hx
      have hxa : (residueRV a).val = x := by simpa [Fin.snoc_last] using ha
      have hsnoc : Fin.snoc (fun j => (residueRV (xs j)).val) x =
          (fun j => (residueRV (Fin.snoc (α := fun _ => ModelResidue M) xs a j)).val) := by
        rw [← hxa]
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc_last]
        · intro i; simp [Fin.snoc_castSucc]
      rw [hsnoc]
      exact (ih u (Fin.snoc xs a)).mpr (h a)

/-- Any subset `U ⊆ K^n` definable in the pure ring language over a subfield `E ≤ K` has
`resCodeSet U` definable in `LRV` using parameters only from `E` (embedded in `M`). -/
theorem resCodeSet_definable_of_ring (E : Subfield (ModelResidue M)) {n : ℕ}
    (U : Set (Fin n → ModelResidue M))
    (hU : letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
          (E : Set (ModelResidue M)).Definable Language.ring U) :
    {x : M | ∃ a ∈ E, (residueRV a).val = x}.Definable LRV (resCodeSet U) := by
  letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hU
  let P_E : Set M := {x : M | ∃ a ∈ E, (residueRV a).val = x}
  have hinK : P_E.Definable LRV
      {z : Fin n → M | ∀ i : Fin n, ∃ a : ModelResidue M, (residueRV a).val = z i} := by
    rw [Set.ofPred_forall]
    refine Set.definable_iInter_of_finite fun i => ?_
    refine Set.definable_iff_exists_formula_sum.mpr ⟨inKFormula (.var (.inl (.inr i))), ?_⟩
    ext z
    simpa only [Set.mem_ofPred_eq, Formula.Realize, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr] using
      (realize_inKFormula (.var (.inl (.inr i))) (Sum.elim (Subtype.val : P_E → M) z) default).symm
  have hbody : P_E.Definable LRV
      {z : Fin n → M | (ringBoundedFormulaToLRV E φ).Realize (Sum.elim Subtype.val z) default} :=
    Set.definable_iff_exists_formula_sum.mpr ⟨ringBoundedFormulaToLRV E φ, rfl⟩
  have hzero : (fun j : Fin 0 => (residueRV (Fin.elim0 j)).val) = (default : Fin 0 → M) :=
    Subsingleton.elim _ _
  convert hinK.inter hbody using 1
  ext z
  constructor
  · rintro ⟨a, haU, rfl⟩
    refine ⟨fun i => ⟨a i, rfl⟩, ?_⟩
    have hreal : φ.Realize (Sum.elim Subtype.val a) := by
      have hm : a ∈ {x : Fin n → ModelResidue M | φ.Realize (Sum.elim Subtype.val x)} := hφ ▸ haU
      exact hm
    show (ringBoundedFormulaToLRV E φ).Realize
      (Sum.elim Subtype.val (fun i => (residueRV (a i)).val)) default
    rw [← hzero]
    exact (realize_ringBoundedFormulaToLRV E φ a Fin.elim0).mpr hreal
  · rintro ⟨hz, hr⟩
    choose a ha using hz
    have hza : (fun i => (residueRV (a i)).val) = z := funext ha
    rw [← hza] at hr
    have hr' : (ringBoundedFormulaToLRV E φ).Realize
        (Sum.elim Subtype.val (fun i => (residueRV (a i)).val))
        (fun j : Fin 0 => (residueRV (Fin.elim0 j)).val) := by
      rw [hzero]; exact hr
    have hreal : φ.Realize (Sum.elim Subtype.val a) :=
      (realize_ringBoundedFormulaToLRV E φ a Fin.elim0).mp hr'
    refine ⟨a, ?_, hza⟩
    rw [hφ]
    exact hreal

/-- For any `LRV.Substructure B`, the embedded `residueParameterField B` equals `kParameters B`. -/
theorem residueParameterField_embedded_eq_kParameters (B : LRV.Substructure M) :
    {x : M | ∃ a ∈ residueParameterField B, (residueRV a).val = x} = kParameters (B : Set M) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, a, rfl⟩
  · rintro ⟨hxB, a, rfl⟩
    exact ⟨a, hxB, rfl⟩

/-- Stable embeddedness of `K` for any `LRV.Substructure B`: every `B`-definable subset `U ⊆ K^n`
is definable in `Language.ring` with parameters from `K(B) = residueParameterField B`. -/
theorem residue_definable_over_substructure (P : PaperGround M) (B : LRV.Substructure M) {n : ℕ}
    (U : Set (Fin n → ModelResidue M)) (hU : (B : Set M).Definable LRV (resCodeSet U)) :
    letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
    (residueParameterField B : Set (ModelResidue M)).Definable Language.ring U := by
  letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
  let E := residueParameterField B
  let A_rv : Set (Fin n → CanonicalRV.RVSort M) := {t | ∃ a ∈ U, (fun i => residueRV (a i)) = t}
  have hpre : (rawRVSpace (M := M) n).preimage A_rv = resCodeSet U := by
    ext z
    constructor
    · rintro ⟨⟨t, rfl⟩, a, haU, hat⟩
      rw [decode_rvValues] at hat
      refine ⟨a, haU, ?_⟩
      funext i
      exact congrArg Subtype.val (congrFun hat i)
    · rintro ⟨a, haU, rfl⟩
      refine ⟨⟨fun i => residueRV (a i), rfl⟩, a, haU, ?_⟩
      change (fun i => residueRV (a i)) =
        (rawRVSpace (M := M) n).decode ⟨rvValues (fun i => residueRV (a i)), ⟨_, rfl⟩⟩
      rw [decode_rvValues]
  let A : DefSet (rawRVSpace (M := M) n) (B : Set M) :=
    { carrier := A_rv
      definable := by
        change (B : Set M).Definable LRV ((rawRVSpace (M := M) n).preimage A_rv)
        rw [hpre]
        exact hU }
  let A' : DefSet (rawRVSpace (M := M) n) (residueExtendedBase B E) :=
    A.extend Set.subset_union_left
  let s : Fin n → CanonicalRV.RVSort M := fun _ => 1
  have hs (i : Fin n) : s i ∈ extendedCoefficients B E := by
    apply extendedCoefficients_base B E
    change (1 : CanonicalRV.RVSort M).val ∈ B
    rw [RVOperations.one_val]
    exact SubstructureRVGroup.rvOne_mem B
  have hD := normalizedResidueSet_definable P.canonical B E le_rfl A' s hs
  have hset : normalizedResidueSet A' s = U := by
    ext a
    change (residueScale s a ∈ A_rv ∧ residueZeroPattern s a) ↔ a ∈ U
    have hscale : residueScale s a = fun i => residueRV (a i) := by
      funext i
      change (1 : CanonicalRV.RVSort M) * residueRV (a i) = residueRV (a i)
      exact one_mul _
    have hzero : residueZeroPattern s a := fun _ h => (one_ne_zero h).elim
    rw [hscale, and_iff_left hzero]
    constructor
    · rintro ⟨b, hbU, hba⟩
      have heq : b = a := funext fun i => residueRV_injective (congrFun hba i)
      exact heq ▸ hbU
    · intro haU
      exact ⟨a, haU, rfl⟩
  exact hset ▸ hD

/-! ### Helper lemmas for stable embeddedness of `Γ` -/

/-- Over `PaperGround M`, the value group of the substructure `P.S` is precisely `P.gamma = Γ(S)`. -/
theorem substructureValues_S_eq_gamma (P : PaperGround M) :
    GammaStable.substructureValues P.S = (P.gamma : Set (Gamma M)) := by
  ext δ
  constructor
  · rintro ⟨c, hcS, hc0, hcv⟩
    obtain ⟨a, ha⟩ := P.rv_surjective_in_field c hcS
    have ha0 : a ≠ 0 := by
      intro h0
      apply hc0
      rw [← ha, h0]
      exact Subtype.ext ((congrArg Subtype.val (rv_eq_zero_iff (0 : VF M) |>.mpr rfl)).trans
        RVOperations.zero_val.symm)
    refine (mem_gamma_iff_exists_field P δ).mpr ⟨a, ha0, ?_⟩
    rw [← hcv, ← ha]
    rfl
  · intro hδ
    obtain ⟨a, ha0, hγ⟩ := (mem_gamma_iff_exists_field P δ).mp hδ
    have haS : a.val.val ∈ P.S := (P.B₀.mem_iff a.val).mp a.property
    let c : CanonicalRV.RVSort M := rv M a.val
    have hcS : c.val ∈ P.S :=
      P.S.fun_mem Fn.rvMap ![a.val.val] (by intro i; fin_cases i; exact haS)
    have hc0 : c ≠ 0 := by
      intro h0
      have h0' : rv M a.val = rvZero M :=
        h0.trans (Subtype.ext RVOperations.zero_val)
      exact ha0 (Subtype.ext ((rv_eq_zero_iff a.val).mp h0'))
    exact ⟨c, hcS, hc0, hγ.symm⟩

/-- Relabeling commutes with `GammaStable.prodTerm`. -/
theorem relabel_prodTerm {α β : Type} (g : α → β) :
    ∀ (k : ℕ) (ts : Fin k → LRV.Term α) (m : Fin k → ℤ),
      GammaStable.prodTerm k (fun i => (ts i).relabel g) m =
        (GammaStable.prodTerm k ts m).relabel g := by
  have hpow : ∀ (n : ℕ) (s : LRV.Term α),
      GammaStable.powTerm (s.relabel g) n = (GammaStable.powTerm s n).relabel g := by
    intro n s
    induction n with
    | zero =>
      change Term.func (L := LRV) Fn.rvOne _ = Term.func (L := LRV) Fn.rvOne _
      congr 1; funext i; exact i.elim0
    | succ n ih =>
      change Term.func (L := LRV) Fn.rvMul _ = Term.func (L := LRV) Fn.rvMul _
      congr 1; funext j; fin_cases j
      · exact ih
      · rfl
  have hzpow : ∀ (a : ℤ) (s : LRV.Term α),
      GammaStable.zpowTerm (s.relabel g) a = (GammaStable.zpowTerm s a).relabel g := by
    intro a s
    cases a with
    | ofNat n => exact hpow n s
    | negSucc n =>
      have hinv : GammaStable.rvInvTerm (s.relabel g) = (GammaStable.rvInvTerm s).relabel g := by
        change Term.func (L := LRV) Fn.rvInv _ = Term.func (L := LRV) Fn.rvInv _
        congr 1; funext j; fin_cases j; rfl
      change GammaStable.powTerm (GammaStable.rvInvTerm (s.relabel g)) (n + 1) =
        (GammaStable.powTerm (GammaStable.rvInvTerm s) (n + 1)).relabel g
      rw [hinv]
      exact hpow (n + 1) _
  intro k
  induction k with
  | zero =>
    intro ts m
    change Term.func (L := LRV) Fn.rvOne _ = Term.func (L := LRV) Fn.rvOne _
    congr 1; funext i; exact i.elim0
  | succ k ih =>
    intro ts m
    change Term.func (L := LRV) Fn.rvMul _ = Term.func (L := LRV) Fn.rvMul _
    congr 1; funext j; fin_cases j
    · exact hzpow (m 0) (ts 0)
    · exact ih (fun i => ts i.succ) (fun i => m i.succ)

/-- Every `HalfspaceBoolean Δ X` subset of `Γ^k` has its `RV`-code preimage `GammaStable.codeSet X`
definable over the pure `Γ`-parameter base `⟨∅, Δ⟩` (no real parameters at all). -/
theorem definableOverBase_gammaOnly_of_halfspaceBoolean (P : PaperGround M) {k : ℕ}
    {Δ : Set (Gamma M)} {X : Set (Fin k → Gamma M)} (hX : GammaStable.HalfspaceBoolean Δ X) :
    GammaParameters.DefinableOverBase (⟨∅, Δ⟩ : ParameterBase M) (fun _ : Fin k => .rv)
      (GammaStable.codeSet X) := by
  let B : ParameterBase M := ⟨∅, Δ⟩
  have hProper : GammaParameters.DefinableOverBase B (fun _ : Fin k => .rv)
      {a : Fin k → M | GammaSyntax.Proper a} := by
    refine ⟨0, Fin.elim0, fun i => i.elim0, (GammaParameters.with_zero_iff ∅ Fin.elim0 _ _).mpr ?_⟩
    rw [definableOver_iff_normalized_raw]
    refine ⟨?_, fun a ha i => (ha i).1⟩
    rw [normalize_eq_of_isCanonical P.canonical]
    exact GammaStable.proper_definable_raw ∅ k
  induction hX with
  | halfspace m δ hδ =>
    let R : GammaParameters.Relation (∅ : Set M) 1 k (fun _ => .rv) :=
      { carrier := {p | GammaParameters.Proper p.1 ∧ GammaSyntax.Proper p.2 ∧
          iLe ((GammaStable.prodTerm k (fun i => Term.var (Sum.inr i)) m :
              LRV.Term ((∅ : Set M) ⊕ Fin k)).realize (Sum.elim Subtype.val p.2)) (p.1 0)}
        definable := by
          rw [normalize_eq_of_isCanonical P.canonical]
          have h1 : (∅ : Set M).Definable LRV
              {z : Fin 1 ⊕ Fin k → M | GammaSyntax.Proper (z ∘ Sum.inl)} :=
            (GammaStable.proper_definable_raw ∅ 1).preimage_comp Sum.inl
          have h2 : (∅ : Set M).Definable LRV
              {z : Fin 1 ⊕ Fin k → M | GammaSyntax.Proper (z ∘ Sum.inr)} :=
            (GammaStable.proper_definable_raw ∅ k).preimage_comp Sum.inr
          have h3 : (∅ : Set M).Definable LRV
              {z : Fin 1 ⊕ Fin k → M |
                iLe ((GammaStable.prodTerm k (fun i => Term.var (Sum.inr i)) m :
                    LRV.Term ((∅ : Set M) ⊕ Fin k)).realize (Sum.elim Subtype.val (z ∘ Sum.inr)))
                  (z (Sum.inl 0))} := by
            let t : LRV.Term ((∅ : Set M) ⊕ (Fin 1 ⊕ Fin k)) :=
              GammaStable.prodTerm k (fun i => Term.var (Sum.inr (Sum.inr i))) m
            refine Set.definable_iff_exists_formula_sum.mpr
              ⟨Relations.formula₂ (Rel.rvLe : LRV.Relations 2) t (Term.var (Sum.inr (Sum.inl 0))),
                ?_⟩
            ext z
            simp only [Set.mem_ofPred_eq, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr]
            have ht :
                (GammaStable.prodTerm k (fun i => Term.var (Sum.inr i)) m :
                    LRV.Term ((∅ : Set M) ⊕ Fin k)).realize (Sum.elim Subtype.val (z ∘ Sum.inr)) =
                  t.realize (Sum.elim Subtype.val z) := by
              have hre : t = (GammaStable.prodTerm k (fun i => Term.var (Sum.inr i)) m :
                    LRV.Term ((∅ : Set M) ⊕ Fin k)).relabel (Sum.map id Sum.inr) :=
                relabel_prodTerm (Sum.map id Sum.inr) k (fun i => Term.var (Sum.inr i)) m
              rw [hre, Term.realize_relabel]
              congr 1; funext x; cases x <;> rfl
            rw [ht]
            rfl
          exact h1.inter (h2.inter h3)
        proper := fun p hp => ⟨hp.1, fun i => (hp.2.1 i).1⟩
        invariant := fun t u htu b => by
          have hval : Values.vrv (t 0).val = Values.vrv (u 0).val := by
            have h0 : GammaParameters.values t 0 = GammaParameters.values u 0 := congrFun htu 0
            have ht0 := GammaParameters.codeValue_raw (t 0)
            have hu0 := GammaParameters.codeValue_raw (u 0)
            have hdec : GammaParameters.codeValue (t 0).val.val =
                GammaParameters.codeValue (u 0).val.val :=
              ht0.trans (h0.trans hu0.symm)
            exact (nonzero_rv_codeValue_val (t 0).val
              (fun h => (t 0).property (congrArg Subtype.val h))).symm.trans
              ((congrArg Subtype.val hdec).trans
                (nonzero_rv_codeValue_val (u 0).val
                  (fun h => (u 0).property (congrArg Subtype.val h))))
          by_cases hb : GammaSyntax.Proper b
          · refine and_congr ⟨fun _ => GammaParameters.rawTuple_proper u,
              fun _ => GammaParameters.rawTuple_proper t⟩ (and_congr Iff.rfl ?_)
            have hr := GammaStable.realize_prodTerm (Sum.elim (Subtype.val : (∅ : Set M) → M) b) k
              (fun i => Term.var (Sum.inr i)) m (GammaStable.properCode hb) (fun _ => rfl)
            rw [hr]
            change iLe (∏ i, GammaStable.properCode hb i ^ m i).val (t 0).val.val ↔
              iLe (∏ i, GammaStable.properCode hb i ^ m i).val (u 0).val.val
            rw [← Values.vrv_le_iff, ← Values.vrv_le_iff, hval]
          · exact ⟨fun h => (hb h.2.1).elim, fun h => (hb h.2.1).elim⟩ }
    refine ⟨1, ![δ], fun i => by fin_cases i; exact hδ, ⟨R, ?_⟩⟩
    ext a
    change (GammaParameters.Proper (GammaParameters.rawTuple (GammaParameters.representatives ![δ])) ∧
      GammaSyntax.Proper a ∧ iLe _ (GammaParameters.rawTuple (GammaParameters.representatives ![δ]) 0)) ↔
      GammaSyntax.Proper a ∧ ∏ i, GammaSyntax.decode a i ^ m i ≤ δ
    rw [and_iff_right (GammaParameters.rawTuple_proper _)]
    refine and_congr_right fun ha => ?_
    let c : GammaParameters.Code (M := M) := GammaParameters.representatives ![δ] 0
    have hcv : Values.vrv c.val = δ.val := by
      have hc0 := GammaParameters.representatives_values (![δ] : Fin 1 → Gamma M)
      have h0 : (GammaParameters.values (GammaParameters.representatives ![δ]) 0) = δ :=
        congrFun hc0 0
      exact (nonzero_rv_codeValue_val c.val
        (fun h => c.property (congrArg Subtype.val h))).symm.trans
        (congrArg Subtype.val ((GammaParameters.codeValue_raw c).trans h0))
    rw [GammaStable.realize_prodTerm (Sum.elim Subtype.val a) k
      (fun i => Term.var (Sum.inr i)) m (GammaStable.properCode ha) (fun _ => rfl)]
    change iLe (∏ i, GammaStable.properCode ha i ^ m i).val c.val.val ↔ _
    rw [← Values.vrv_le_iff, hcv, ← GammaStable.decode_prod_val ha m]
    rfl
  | compl _ ih =>
    rw [GammaStable.codeSet_compl]
    exact (integrationGammaDefinable_iff (fun _ ha i => (ha.1 i).1)).mpr
      ((integrationGammaDefinable hProper).inter (integrationGammaDefinable ih).compl)
  | inter _ _ ihX ihY =>
    rw [GammaStable.codeSet_inter]
    exact GammaParameters.DefinableOverBase.inter ihX ihY
  | univ =>
    rw [GammaStable.codeSet_univ]
    exact hProper

/-- Monotonicity of `GammaStable.HalfspaceBoolean` in the constant set `Δ`. -/
theorem halfspaceBoolean_mono {k : ℕ} {Δ₁ Δ₂ : Set (Gamma M)} (hsub : Δ₁ ⊆ Δ₂)
    {X : Set (Fin k → Gamma M)} (hX : GammaStable.HalfspaceBoolean Δ₁ X) :
    GammaStable.HalfspaceBoolean Δ₂ X := by
  induction hX with
  | halfspace m δ hδ => exact .halfspace m δ (hsub hδ)
  | compl _ ih => exact .compl ih
  | inter _ _ ih₁ ih₂ => exact .inter ih₁ ih₂
  | univ => exact .univ

/-- Every term in `((α ⊕ β) ⊕ Fin n)` mentions only finitely many `α`-parameters. -/
def termBoundLeftFinset {L : Language} {α β : Type} {n : ℕ} :
    L.Term ((α ⊕ β) ⊕ Fin n) → Finset α
  | .var (.inl (.inl a)) => {a}
  | .var (.inl (.inr _)) => ∅
  | .var (.inr _) => ∅
  | .func _ ts => Finset.univ.biUnion fun i => termBoundLeftFinset (ts i)

/-- Every bounded formula in `(α ⊕ β)` mentions only finitely many `α`-parameters. -/
def boundedFormulaLeftFinset {L : Language} {α β : Type} :
    ∀ {n : ℕ}, L.BoundedFormula (α ⊕ β) n → Finset α
  | _, .falsum => ∅
  | _, .equal t s => termBoundLeftFinset t ∪ termBoundLeftFinset s
  | _, .rel _ ts => Finset.univ.biUnion fun i => termBoundLeftFinset (ts i)
  | _, .imp φ ψ => boundedFormulaLeftFinset φ ∪ boundedFormulaLeftFinset ψ
  | _, .all φ => boundedFormulaLeftFinset φ

/-- Restricting a term's `α`-parameters to a `Finset` containing all its left variables. -/
def termBoundRestrictLeft {L : Language} {α β : Type} {n : ℕ} {F : Finset α} :
    ∀ t : L.Term ((α ⊕ β) ⊕ Fin n), termBoundLeftFinset t ⊆ F → L.Term ((F ⊕ β) ⊕ Fin n)
  | .var (.inl (.inl a)), h => .var (.inl (.inl ⟨a, h (Finset.mem_singleton_self a)⟩))
  | .var (.inl (.inr b)), _ => .var (.inl (.inr b))
  | .var (.inr j), _ => .var (.inr j)
  | .func f ts, h => .func f fun i => termBoundRestrictLeft (ts i)
      (Finset.Subset.trans
        (Finset.subset_biUnion_of_mem (fun j => termBoundLeftFinset (ts j)) (Finset.mem_univ i)) h)

theorem realize_termBoundRestrictLeft {L : Language} {N : Type*} [L.Structure N] {α β : Type}
    {n : ℕ} {F : Finset α} (v : α → N) (w : β → N) (xs : Fin n → N)
    (t : L.Term ((α ⊕ β) ⊕ Fin n)) (h : termBoundLeftFinset t ⊆ F) :
    (termBoundRestrictLeft t h).realize (Sum.elim (Sum.elim (fun a : F => v a.val) w) xs) =
      t.realize (Sum.elim (Sum.elim v w) xs) := by
  induction t with
  | var x => rcases x with (a | b) | j <;> rfl
  | func f ts ih =>
    change Structure.funMap f _ = Structure.funMap f _
    exact congrArg (Structure.funMap f) (funext fun i => ih i _)

/-- Restricting a bounded formula's `α`-parameters to a `Finset` containing all its left
variables. -/
def boundedFormulaRestrictLeft {L : Language} {α β : Type} {F : Finset α} :
    ∀ {n : ℕ} (φ : L.BoundedFormula (α ⊕ β) n),
      boundedFormulaLeftFinset φ ⊆ F → L.BoundedFormula (F ⊕ β) n
  | _, .falsum, _ => .falsum
  | _, .equal t s, h => .equal
      (termBoundRestrictLeft t (Finset.Subset.trans Finset.subset_union_left h))
      (termBoundRestrictLeft s (Finset.Subset.trans Finset.subset_union_right h))
  | _, .rel r ts, h => .rel r fun i =>
      termBoundRestrictLeft (ts i)
        (Finset.Subset.trans
          (Finset.subset_biUnion_of_mem (fun j => termBoundLeftFinset (ts j)) (Finset.mem_univ i)) h)
  | _, .imp φ ψ, h => .imp
      (boundedFormulaRestrictLeft φ (Finset.Subset.trans Finset.subset_union_left h))
      (boundedFormulaRestrictLeft ψ (Finset.Subset.trans Finset.subset_union_right h))
  | _, .all φ, h => .all (boundedFormulaRestrictLeft φ h)

theorem realize_boundedFormulaRestrictLeft {L : Language} {N : Type*} [L.Structure N]
    {α β : Type} {F : Finset α} (v : α → N) (w : β → N) :
    ∀ {n : ℕ} (φ : L.BoundedFormula (α ⊕ β) n) (h : boundedFormulaLeftFinset φ ⊆ F)
      (xs : Fin n → N),
      (boundedFormulaRestrictLeft φ h).Realize (Sum.elim (fun a : F => v a.val) w) xs ↔
        φ.Realize (Sum.elim v w) xs := by
  intro n φ
  induction φ with
  | falsum => intro _ _; exact Iff.rfl
  | equal t s =>
    intro h xs
    change (termBoundRestrictLeft t _).realize _ = (termBoundRestrictLeft s _).realize _ ↔
      t.realize _ = s.realize _
    rw [realize_termBoundRestrictLeft, realize_termBoundRestrictLeft]
  | rel r ts =>
    intro h xs
    change Structure.RelMap r _ ↔ Structure.RelMap r _
    exact iff_of_eq (congrArg (Structure.RelMap r)
      (funext fun i => realize_termBoundRestrictLeft v w xs (ts i) _))
  | imp φ ψ ih₁ ih₂ =>
    intro h xs
    simp only [boundedFormulaRestrictLeft, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    intro h xs
    simp only [boundedFormulaRestrictLeft, BoundedFormula.realize_all]
    exact forall_congr' fun a => ih h (Fin.snoc xs a)

/-- Any set definable with arbitrary parameters from `M` is already definable over some finite
subset `F : Finset M`. -/
theorem definable_univ_exists_finset {L : Language} {N : Type} [L.Structure N] {ι : Type}
    {A : Set (ι → N)} (hA : (Set.univ : Set N).Definable L A) :
    ∃ F : Finset N, (F : Set N).Definable L A := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
  let F₀ : Finset (Set.univ : Set N) := boundedFormulaLeftFinset φ
  let F : Finset N := F₀.image Subtype.val
  refine ⟨F, Set.definable_iff_exists_formula_sum.mpr ?_⟩
  let φ' : L.Formula (F₀ ⊕ ι) := boundedFormulaRestrictLeft φ Finset.Subset.rfl
  let g : F₀ ⊕ ι → (F : Set N) ⊕ ι :=
    Sum.map (fun a => ⟨a.val.val, Finset.mem_image_of_mem Subtype.val a.property⟩) id
  refine ⟨φ'.relabel g, ?_⟩
  ext w
  rw [hφ, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
  have hcomp : Sum.elim Subtype.val w ∘ g =
      Sum.elim (fun a : F₀ => a.val.val) w := by
    funext x
    cases x <;> rfl
  rw [hcomp]
  exact (realize_boundedFormulaRestrictLeft Subtype.val w φ Finset.Subset.rfl Fin.elim0).symm

/-! ### Helper lemmas for orthogonality of `K` and `Γ` -/

/-- The `K`-subset of `M` (`{x : M | ∃ a : ModelResidue M, (residueRV a).val = x}`) is definable
over `P.BT = (P.S, ∅)`. -/
theorem resFieldSet_definableAtBase (P : PaperGround M) :
    GammaParameters.DefinableAtBase P.BT .rv
      {x : M | ∃ a : ModelResidue M, (residueRV a).val = x} := by
  rw [GammaParameters.at_base_empty_iff, definableAt_iff_normalized_raw]
  refine ⟨?_, ?_⟩
  · change @Set.Definable M (P.S : Set M) LRV (CanonicalStructure.normalize (M := M)) (Fin 1) _
    rw [normalize_eq_of_isCanonical P.canonical]
    refine Set.definable_iff_exists_formula_sum.mpr ⟨inKFormula (.var (.inl (.inr 0))), ?_⟩
    ext z
    simpa only [Set.mem_ofPred_eq, Formula.Realize, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr] using
      (realize_inKFormula (.var (.inl (.inr 0)))
        (Sum.elim (Subtype.val : ↥(P.S : Set M) → M) z) default).symm
  · rintro _ ⟨a, rfl⟩
    exact (residueRV a).property

/-- The valuation image `vrv '' K ⊆ Γ_∞` has at most two elements (`∞` and `1`), hence is finite. -/
theorem resFieldSet_vrv_finite :
    (Values.vrv '' {t : CanonicalRV.RVSort M |
      t.val ∈ {x : M | ∃ a : ModelResidue M, (residueRV a).val = x}}).Finite := by
  refine ((Set.finite_singleton (1 : GammaInfinity M)).insert
    (Values.infinity (M := M))).subset ?_
  rintro _ ⟨t, ⟨a, ha⟩, rfl⟩
  have hta : t = residueRV a := Subtype.ext ha.symm
  rw [hta]
  by_cases ha0 : a = 0
  · left
    rw [ha0, residueRV_zero]
    exact (Values.vrv_eq_infinity_iff (0 : CanonicalRV.RVSort M)).mpr RVOperations.zero_val
  · right
    exact Set.mem_singleton_iff.mpr (Kummer.vrv_residueRV_of_ne_zero ha0)

/-- The `K`-projection of an `S`-definable subset `A ⊆ K^k × Γ^l` is definable over `P.BT`. -/
theorem resGamma_fst_definableOverBase (P : PaperGround M) {k l : ℕ}
    {A : Set ((Fin k → ModelResidue M) × (Fin l → Gamma M))}
    (hA : (P.S : Set M).Definable LRV (resGammaCodeSet A)) :
    GammaParameters.DefinableOverBase P.BT (fun _ : Fin k => .rv)
      (resCodeSet (Prod.fst '' A)) := by
  rw [GammaParameters.base_empty_iff, definableOver_iff_normalized_raw]
  refine ⟨?_, ?_⟩
  · rw [normalize_eq_of_isCanonical P.canonical]
    have himg : (P.S : Set M).Definable LRV ((fun z : Fin k ⊕ Fin l → M => z ∘ Sum.inl) ''
        resGammaCodeSet A) := hA.image_comp Sum.inl
    convert himg using 1
    ext x
    constructor
    · rintro ⟨a, ⟨⟨a', γ⟩, hA', rfl⟩, rfl⟩
      obtain ⟨c, hc, hdec⟩ := GammaStable.exists_code_tuple γ
      exact ⟨Sum.elim (fun i => (residueRV (a' i)).val) c,
        ⟨a', rfl, hc, hdec.symm ▸ hA'⟩, rfl⟩
    · rintro ⟨z, ⟨a, ha, hc, hz⟩, rfl⟩
      exact ⟨a, ⟨(a, GammaSyntax.decode (z ∘ Sum.inr)), hz, rfl⟩, ha⟩
  · rintro _ ⟨a, _, rfl⟩ i
    exact (residueRV (a i)).property

/-- Equivalence between `resGammaCodeSet A` and the `mixedGammaTupleDefinable` relation `R`. -/
theorem resGamma_mixedGammaTupleDefinable (P : PaperGround M) {k l : ℕ}
    {A : Set ((Fin k → ModelResidue M) × (Fin l → Gamma M))}
    (hA : (P.S : Set M).Definable LRV (resGammaCodeSet A)) :
    mixedGammaTupleDefinable P.BT
      (fun (x : Fin k → M) (γ : Fin l → Gamma M) =>
        ∃ a : Fin k → ModelResidue M, (fun i => (residueRV (a i)).val) = x ∧ (a, γ) ∈ A) := by
  have hnorm : @Set.Definable M P.BT.real LRV (CanonicalStructure.normalize (M := M))
      (Fin k ⊕ Fin l) (resGammaCodeSet A) := by
    rw [normalize_eq_of_isCanonical P.canonical]
    exact hA
  have hfull := FullBaseAtomicity.OverBase.of_real (B := integrationGammaBase P.BT) hnorm
  refine FullBaseAtomicity.OverBase.congr hfull fun z => ?_
  change z ∈ resGammaCodeSet A ↔
    GammaSyntax.Proper (z ∘ Sum.inr) ∧
      ∃ a : Fin k → ModelResidue M,
        (fun i => (residueRV (a i)).val) = z ∘ Sum.inl ∧ (a, GammaSyntax.decode (z ∘ Sum.inr)) ∈ A
  exact ⟨fun ⟨a, ha, hp, hmem⟩ => ⟨hp, a, ha, hmem⟩,
    fun ⟨hp, a, ha, hmem⟩ => ⟨a, ha, hp, hmem⟩⟩

/-- Conversion from `FullGammaSyntax.Definable (integrationGammaBase P.BT)` to raw `P.S`-definability
of `GammaStable.codeSet`. -/
theorem gammaCodeSet_definable_of_fullGammaSyntax (P : PaperGround M) {l : ℕ}
    {X : Set (Fin l → Gamma M)}
    (hX : FullGammaSyntax.Definable (integrationGammaBase P.BT) (fun γ => γ ∈ X)) :
    (P.S : Set M).Definable LRV (GammaStable.codeSet X) := by
  have hproper : ∀ b ∈ GammaStable.codeSet X, ∀ i : Fin l, sortEval .rv (b i) :=
    fun _ hb i => (hb.1 i).1
  have hover : GammaParameters.DefinableOverBase P.BT (fun _ : Fin l => .rv)
      (GammaStable.codeSet X) :=
    (integrationGammaDefinable_iff hproper).mpr hX
  have hnorm := ((definableOver_iff_normalized_raw (P.S : Set M) (fun _ : Fin l => .rv) _).mp
    ((GammaParameters.base_empty_iff (P.S : Set M) (fun _ : Fin l => .rv) _).mp hover)).1
  change @Set.Definable M (P.S : Set M) LRV (CanonicalStructure.normalize (M := M)) (Fin l) _ at hnorm
  rwa [normalize_eq_of_isCanonical P.canonical] at hnorm

end Pillars

/-! ### Remark 2.2 · Part 1: C-minimality -/

/-- **Remark 2.2 (C-minimality, valuative-disc form on `VF M`)**.

Any `S`-definable subset `A ⊆ VF M` lies in the Boolean closure (`IsBoolComb`) generated by
valuative discs `IsValuativeDisc P` (open discs, closed discs including singletons `{a}`, and `VF`
itself, with arbitrary centers and radii in the ambient model `M`). -/
theorem remark_2_2_cMinimal (P : PaperGround M) (A : Set (VF M))
    (hA : (P.S : Set M).Definable₁ LRV (Subtype.val '' A)) :
    IsBoolComb {D : Set (VF M) | IsValuativeDisc P D} A := by
  have hball : IsBoolComb {C : Set M | IsBall C} (Subtype.val '' A) :=
    DiamondIntegral.Section2.c_minimal_ground_base (P.S : Set M) (Subtype.val '' A)
      (Pillars.definableAt_vf_of_raw P hA)
  have hpre : Subtype.val ⁻¹' (Subtype.val '' A) = A :=
    Set.preimage_image_eq A Subtype.val_injective
  rw [← hpre]
  refine Pillars.isBoolComb_mono ?_ (Pillars.isBoolComb_preimage hball)
  rintro _ ⟨C, hC, rfl⟩
  exact Pillars.isValuativeDisc_preimage_of_isBall P hC

/-- **Remark 2.2 (C-minimality, explicit finite-family Boolean-combination form)**.

Equivalent form expressing `A ⊆ VF M` as a Boolean function of membership in finitely many
valuative discs `D i` (with centers and radii in the ambient model `M`). -/
theorem remark_2_2_cMinimal_fintype (P : PaperGround M) (A : Set (VF M))
    (hA : (P.S : Set M).Definable₁ LRV (Subtype.val '' A)) :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → Set (VF M)) (f : (ι → Bool) → Bool),
      (∀ i, IsValuativeDisc P (D i)) ∧
      ∀ x : VF M, x ∈ A ↔ f (fun i => decide (x ∈ D i)) = true :=
  Pillars.isBoolComb_iff_exists_fintype (remark_2_2_cMinimal P A hA)

/-- **Remark 2.2 (C-minimality, ambient `M` ball form)**.

Ambient-carrier form matching `DiamondIntegral.Section2.c_minimal_ground_base`. -/
theorem remark_2_2_cMinimal_raw (P : PaperGround M) (A : Set M)
    (hA : DefinableAt (P.S : Set M) .vf A) :
    IsBoolComb {C : Set M | IsBall C} A :=
  DiamondIntegral.Section2.c_minimal_ground_base (P.S : Set M) A hA

/-! ### Remark 2.2 · Part 3: Stable embeddedness of `RV`, `K`, and `Γ` -/

/-- **Remark 2.2 (stable embeddedness of `RV` over `S`)**.

Every `S`-definable subset `U ⊆ RV^q` (1) is defined by a quantifier-free formula in the pure
`RV`-language `RVBase` using parameters only from `RV(S)` (`SubRV P.S`), and (2) has `RawRVSet U`
definable in `LRV` using parameters only from `RV(S)` (`rvParameters P.S`). -/
theorem remark_2_2_stablyEmbedded_rv (P : PaperGround M) {q : ℕ}
    (U : Set (Fin q → RVInfinity M))
    (hU : (P.S : Set M).Definable LRV (RawRVSet U)) :
    (∃ φ : (RVBase[[SubRV (P.S : Set M)]]).Formula (Fin q), φ.IsQF ∧
      ∀ u, u ∈ U ↔ @Formula.Realize _ _ (ambientWithParameters P.S) _ φ u) ∧
    (rvParameters (P.S : Set M)).Definable LRV (RawRVSet U) := by
  have hqf := rvQFDefinitions_of_acvf P.S q U (Pillars.section4_rawDefinable_of_canonical P _ hU)
  exact ⟨hqf, Pillars.rawRVSet_definable_over_rvParameters P.S U hqf⟩

/-- **Remark 2.2 (stable embeddedness of nonzero `RV` over `S`)**:

Nonzero-`RV` variant of `remark_2_2_stablyEmbedded_rv` for subsets `U ⊆ (RV M)^q` (excluding `∞`):
every `S`-definable subset of `(RV M)^q` is `RV(S)`-definable in `LRV` and quantifier-free
definable in `RVBase` with parameters from `RV(S)`. -/
theorem remark_2_2_stablyEmbedded_rv_nonzero (P : PaperGround M) {q : ℕ}
    (U : Set (Fin q → RV M))
    (hU : (P.S : Set M).Definable LRV {z : Fin q → M | ∃ u ∈ U, (fun i => (u i).val.val) = z}) :
    (∃ φ : (RVBase[[SubRV (P.S : Set M)]]).Formula (Fin q), φ.IsQF ∧
      ∀ u : Fin q → RV M,
        u ∈ U ↔ @Formula.Realize _ _ (ambientWithParameters P.S) _ φ (fun i => (u i).val)) ∧
    (rvParameters (P.S : Set M)).Definable LRV
      {z : Fin q → M | ∃ u ∈ U, (fun i => (u i).val.val) = z} := by
  let U' : Set (Fin q → RVInfinity M) := {u | ∃ v ∈ U, (fun i => (v i).val) = u}
  have hraw : RawRVSet U' = {z : Fin q → M | ∃ u ∈ U, (fun i => (u i).val.val) = z} := by
    ext z
    constructor
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨fun i => (v i).val, ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨⟨φ, hq, hφ⟩, hdef⟩ := remark_2_2_stablyEmbedded_rv P U' (hraw.symm ▸ hU)
  refine ⟨⟨φ, hq, fun u => ?_⟩, hraw ▸ hdef⟩
  rw [← hφ (fun i => (u i).val)]
  constructor
  · intro hu; exact ⟨u, hu, rfl⟩
  · rintro ⟨v, hv, hvu⟩
    have heq : v = u := funext fun i => Subtype.ext (congrFun hvu i)
    exact heq ▸ hv

/-- **Remark 2.2 (stable embeddedness of `RV` over `U`)**:

General model-theoretic stable embeddedness of `RV`: any subset `U ⊆ RV^q` definable with arbitrary
parameters from `U = M` is quantifier-free definable in the pure `RV`-language `RVBase` using
parameters only from `RV(U)`, and is `RV(U)`-definable in `LRV`. -/
theorem remark_2_2_stablyEmbedded_rv_ambient (P : PaperGround M) {q : ℕ}
    (U : Set (Fin q → RVInfinity M))
    (hU : (Set.univ : Set M).Definable LRV (RawRVSet U)) :
    (∃ φ : (RVBase[[SubRV ((⊤ : LRV.Substructure M) : Set M)]]).Formula (Fin q), φ.IsQF ∧
      ∀ u, u ∈ U ↔
        @Formula.Realize _ _ (ambientWithParameters (⊤ : LRV.Substructure M)) _ φ u) ∧
    {x : M | iRV x}.Definable LRV (RawRVSet U) := by
  have hqf := rvQFDefinitions_of_acvf (⊤ : LRV.Substructure M) q U
    (Pillars.section4_rawDefinable_of_canonical P _ hU)
  refine ⟨hqf, ?_⟩
  have h := Pillars.rawRVSet_definable_over_rvParameters (⊤ : LRV.Substructure M) U hqf
  have heq : rvParameters ((⊤ : LRV.Substructure M) : Set M) = {x : M | iRV x} := by
    ext x; simp [rvParameters]
  rwa [heq] at h

/-- **Remark 2.2 (stable embeddedness of `K` over `S`)**.

Every `S`-definable subset `U ⊆ K^n` (1) is definable in the pure ring language `Language.ring`
with parameters only from `K(S) = residueParameterField P.S`, and (2) has `resCodeSet U` definable
in `LRV` with parameters only from `K(S)` (`kParameters P.S`). -/
theorem remark_2_2_stablyEmbedded_res (P : PaperGround M) {n : ℕ}
    (U : Set (Fin n → ModelResidue M))
    (hU : (P.S : Set M).Definable LRV (resCodeSet U)) :
    (letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
     (residueParameterField P.S : Set (ModelResidue M)).Definable Language.ring U) ∧
    (kParameters (P.S : Set M)).Definable LRV (resCodeSet U) := by
  have hring := Pillars.residue_definable_over_substructure P P.S U hU
  refine ⟨hring, ?_⟩
  have hlrv := Pillars.resCodeSet_definable_of_ring (residueParameterField P.S) U hring
  rwa [Pillars.residueParameterField_embedded_eq_kParameters P.S] at hlrv

/-- **Remark 2.2 (stable embeddedness of `K` over `U`)**:

General model-theoretic stable embeddedness of `K`: any subset `U ⊆ K^n` definable with arbitrary
parameters from `U = M` is definable in the pure ring language `Language.ring` with parameters from
`K(U)`, and has `resCodeSet U` definable in `LRV` with parameters only from `K(U)`. -/
theorem remark_2_2_stablyEmbedded_res_ambient (P : PaperGround M) {n : ℕ}
    (U : Set (Fin n → ModelResidue M))
    (hU : (Set.univ : Set M).Definable LRV (resCodeSet U)) :
    (letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
     (Set.univ : Set (ModelResidue M)).Definable Language.ring U) ∧
    {x : M | ∃ a : ModelResidue M, (residueRV a).val = x}.Definable LRV (resCodeSet U) := by
  have hring := Pillars.residue_definable_over_substructure P (⊤ : LRV.Substructure M) U hU
  have htop : (residueParameterField (⊤ : LRV.Substructure M) : Set (ModelResidue M)) = Set.univ := by
    ext a
    simp [residueParameterField]
  rw [htop] at hring
  refine ⟨hring, ?_⟩
  have hlrv := Pillars.resCodeSet_definable_of_ring (⊤ : Subfield (ModelResidue M)) U (by
    letI := FirstOrder.Ring.compatibleRingOfRing (ModelResidue M)
    simpa using hring)
  have heq : {x : M | ∃ a ∈ (⊤ : Subfield (ModelResidue M)), (residueRV a).val = x} =
      {x : M | ∃ a : ModelResidue M, (residueRV a).val = x} := by
    ext x; simp
  rwa [heq] at hlrv

/-- **Remark 2.2 (stable embeddedness of `Γ` over `S`)**.

Every `S`-definable subset `X ⊆ Γ^k` (1) is a finite Boolean combination of multiplicative
half-spaces `{z | ∏ z_i^{m_i} ≤ δ}` with constants `δ ∈ Γ(S)` (quantifier-free definable in the
pure ordered abelian group language over `Γ(S)`), (2) is definable over the pure `Γ(S)`-parameter
base `⟨∅, Γ(S)⟩` (with no real parameters at all), and (3) has `GammaStable.codeSet X` definable in
`LRV` over `RV(S)`. -/
theorem remark_2_2_stablyEmbedded_gamma (P : PaperGround M) {k : ℕ}
    (X : Set (Fin k → Gamma M))
    (hX : (P.S : Set M).Definable LRV (GammaStable.codeSet X)) :
    GammaStable.HalfspaceBoolean (P.gamma : Set (Gamma M)) X ∧
    GammaParameters.DefinableOverBase (gammaOnlyBase P) (fun _ : Fin k => .rv)
      (GammaStable.codeSet X) ∧
    (rvParameters (P.S : Set M)).Definable LRV (GammaStable.codeSet X) := by
  have hstab := GammaStable.gamma_stably_embedded P.canonical P.hκ P.hs P.homogeneous
    (P.S : Set M) P.hsmall X hX
  rw [Substructure.closure_eq, Pillars.substructureValues_S_eq_gamma P] at hstab
  refine ⟨hstab, Pillars.definableOverBase_gammaOnly_of_halfspaceBoolean P hstab, ?_⟩
  let U : Set (Fin k → RVInfinity M) :=
    {u | (fun i => (u i).val) ∈ GammaStable.codeSet X}
  have hraw : RawRVSet U = GammaStable.codeSet X := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hz; exact ⟨fun i => ⟨z i, (hz.1 i).1⟩, hz, rfl⟩
  rw [← hraw]
  exact (remark_2_2_stablyEmbedded_rv P U (hraw.symm ▸ hX)).2

/-- **Remark 2.2 (stable embeddedness of `Γ` over `U`)**:

General model-theoretic stable embeddedness of `Γ`: any subset `X ⊆ Γ^k` definable with arbitrary
parameters from `U = M` is a finite Boolean combination of multiplicative half-spaces with constants
from `Γ(U)`, and is definable over the pure `Γ`-parameter base `⟨∅, Set.univ⟩`. -/
theorem remark_2_2_stablyEmbedded_gamma_ambient (P : PaperGround M) {k : ℕ}
    (X : Set (Fin k → Gamma M))
    (hX : (Set.univ : Set M).Definable LRV (GammaStable.codeSet X)) :
    GammaStable.HalfspaceBoolean (Set.univ : Set (Gamma M)) X ∧
    GammaParameters.DefinableOverBase (⟨∅, Set.univ⟩ : ParameterBase M) (fun _ : Fin k => .rv)
      (GammaStable.codeSet X) := by
  obtain ⟨F, hF⟩ := Pillars.definable_univ_exists_finset hX
  have hFsmall : Cardinal.mk (F : Set M) < P.κ :=
    (Cardinal.lt_aleph0_of_finite (F : Set M)).trans P.hκ
  have hstab := GammaStable.gamma_stably_embedded P.canonical P.hκ P.hs P.homogeneous
    (F : Set M) hFsmall X hF
  have huniv : GammaStable.HalfspaceBoolean (Set.univ : Set (Gamma M)) X :=
    Pillars.halfspaceBoolean_mono (Set.subset_univ _) hstab
  exact ⟨huniv, Pillars.definableOverBase_gammaOnly_of_halfspaceBoolean P huniv⟩

/-! ### Remark 2.2 · Part 2: Orthogonality between `K` and `Γ` -/

/-- **Remark 2.2 (orthogonality between `K` and `Γ`, finite union of products)**.

For any `k ≤ n` and any `S`-definable subset `A ⊆ K^k × Γ^{n-k}`, `A` is a finite union of
products `A'_i ×ˢ A''_i ⊆ K^k × Γ^{n-k}` with `S`-definable (indeed `K(S)`-definable and
`Γ(S)`-definable) factors `A'_i`, `A''_i`, with the `A'_i` nonempty and pairwise disjoint. -/
theorem remark_2_2_orthogonality (P : PaperGround M) {n k : ℕ} (_hk : k ≤ n)
    (A : Set ((Fin k → ModelResidue M) × (Fin (n - k) → Gamma M)))
    (hA : (P.S : Set M).Definable LRV (resGammaCodeSet A)) :
    ∃ (I : Type) (_ : Fintype I)
      (A' : I → Set (Fin k → ModelResidue M))
      (A'' : I → Set (Fin (n - k) → Gamma M)),
      (∀ i, (A' i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (A' i) (A' j)) ∧
      (∀ i, (P.S : Set M).Definable LRV (resCodeSet (A' i))) ∧
      (∀ i, (P.S : Set M).Definable LRV (GammaStable.codeSet (A'' i))) ∧
      A = ⋃ i : I, A' i ×ˢ A'' i := by
  let l := n - k
  let R : (Fin k → M) → (Fin l → Gamma M) → Prop :=
    fun x γ => ∃ a : Fin k → ModelResidue M, (fun i => (residueRV (a i)).val) = x ∧ (a, γ) ∈ A
  have hR := Pillars.resGamma_mixedGammaTupleDefinable P hA
  have hsort : ∀ x γ, R x γ → ∀ i, iRV (x i) := by
    rintro x γ ⟨a, rfl, _⟩ i
    exact (residueRV (a i)).property
  let AK : Set (Fin k → M) := resCodeSet (Prod.fst '' A)
  have hAK := Pillars.resGamma_fst_definableOverBase P hA
  let D : Fin k → Set M := fun _ => {x : M | ∃ a : ModelResidue M, (residueRV a).val = x}
  have hD : ∀ i, GammaParameters.DefinableAtBase P.BT .rv (D i) :=
    fun _ => Pillars.resFieldSet_definableAtBase P
  have hvalues : ∀ i, (Values.vrv '' {t : CanonicalRV.RVSort M | t.val ∈ D i}).Finite :=
    fun _ => Pillars.resFieldSet_vrv_finite
  have hsub : ∀ x ∈ AK, ∀ i, x i ∈ D i := by
    rintro x ⟨a, _, rfl⟩ i
    exact ⟨a i, rfl⟩
  have hγsmall : Cardinal.mk P.BT.gamma < P.κ :=
    (Cardinal.lt_aleph0_of_finite (∅ : Set (Gamma M))).trans P.hκ
  obtain ⟨Q, hQ, hDisj, hCover⟩ :=
    DiamondIntegral.Section3.residue_gamma_tuple_finite_rectangles P.hκ.le P.hs P.h00
      P.BT P.hsmall hγsmall P.hΓ R hR hsort AK hAK D hD hvalues hsub
  let A' : Q → Set (Fin k → ModelResidue M) :=
    fun W => {a | (fun i => (residueRV (a i)).val) ∈ W.val}
  let A'' : Q → Set (Fin l → Gamma M) :=
    fun W => gammaTupleFamilyValues R W.val
  have hresCode : ∀ W : Q, resCodeSet (A' W) = W.val := by
    intro W
    ext x
    constructor
    · rintro ⟨a, haW, rfl⟩
      exact haW
    · intro hxW
      obtain ⟨a, _, rfl⟩ := (hQ W.val W.property).2.1 hxW
      exact ⟨a, hxW, rfl⟩
  refine ⟨Q, inferInstance, A', A'', ?_, ?_, ?_, ?_, ?_⟩
  · intro W
    obtain ⟨x, hxW⟩ := (hQ W.val W.property).1
    obtain ⟨a, _, rfl⟩ := (hQ W.val W.property).2.1 hxW
    exact ⟨a, hxW⟩
  · intro W₁ W₂ hne
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    have hdis := hDisj W₁.property W₂.property (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdis ha₁ ha₂
  · intro W
    rw [hresCode W]
    have hnorm := ((definableOver_iff_normalized_raw (P.S : Set M) (fun _ : Fin k => .rv) _).mp
      ((GammaParameters.base_empty_iff (P.S : Set M) (fun _ : Fin k => .rv) _).mp
        (hQ W.val W.property).2.2.1)).1
    change @Set.Definable M (P.S : Set M) LRV (CanonicalStructure.normalize (M := M)) (Fin k) _ at hnorm
    rwa [normalize_eq_of_isCanonical P.canonical] at hnorm
  · intro W
    exact Pillars.gammaCodeSet_definable_of_fullGammaSyntax P (hQ W.val W.property).2.2.2
  · ext ⟨a, γ⟩
    constructor
    · intro hmem
      have haAK : (fun i => (residueRV (a i)).val) ∈ AK := ⟨a, ⟨(a, γ), hmem, rfl⟩, rfl⟩
      have hRa : R (fun i => (residueRV (a i)).val) γ := ⟨a, rfl, hmem⟩
      obtain ⟨W, hWQ, haW, hγW⟩ := (hCover _ haAK γ).mp hRa
      exact Set.mem_iUnion.mpr ⟨⟨W, hWQ⟩, haW, hγW⟩
    · intro hmem
      obtain ⟨W, haW, hγW⟩ := Set.mem_iUnion.mp hmem
      have haAK : (fun i => (residueRV (a i)).val) ∈ AK := (hQ W.val W.property).2.1 haW
      obtain ⟨b, hb, hmemB⟩ := (hCover _ haAK γ).mpr ⟨W.val, W.property, haW, hγW⟩
      have hba : b = a := funext fun i => residueRV_injective (Subtype.ext (congrFun hb i))
      exact hba ▸ hmemB

/-- **Remark 2.2 (orthogonality, function from `K` to `Γ` has finite image)**.

If `A ⊆ K^k × Γ^{n-k}` is `S`-definable and functional on `pr_{≤k}(A)` (the graph of a definable
function `pr_{≤k}(A) → Γ^{n-k}`), then its image `pr_{>k}(A)` is finite. -/
theorem remark_2_2_orthogonality_fun_to_gamma (P : PaperGround M) {n k : ℕ} (hk : k ≤ n)
    (A : Set ((Fin k → ModelResidue M) × (Fin (n - k) → Gamma M)))
    (hA : (P.S : Set M).Definable LRV (resGammaCodeSet A))
    (hfun : ∀ a γ₁ γ₂, (a, γ₁) ∈ A → (a, γ₂) ∈ A → γ₁ = γ₂) :
    (Prod.snd '' A).Finite := by
  obtain ⟨I, _, A', A'', hne, _, _, _, hEq⟩ := remark_2_2_orthogonality P hk A hA
  have hsub : Prod.snd '' A ⊆ ⋃ i : I, A'' i := by
    rintro γ ⟨⟨a, γ'⟩, hmem, rfl⟩
    rw [hEq] at hmem
    obtain ⟨i, _, hγ⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨i, hγ⟩
  refine (Set.finite_iUnion fun i => ?_).subset hsub
  obtain ⟨a₀, ha₀⟩ := hne i
  refine Set.Subsingleton.finite fun γ₁ hγ₁ γ₂ hγ₂ => hfun a₀ γ₁ γ₂ ?_ ?_
  · rw [hEq]; exact Set.mem_iUnion.mpr ⟨i, ha₀, hγ₁⟩
  · rw [hEq]; exact Set.mem_iUnion.mpr ⟨i, ha₀, hγ₂⟩

/-- **Remark 2.2 (orthogonality, function from `Γ` to `K` has finite image)**.

If `A ⊆ K^k × Γ^{n-k}` is `S`-definable and functional on `pr_{>k}(A)` (the graph of a definable
function `pr_{>k}(A) → K^k`), then its image `pr_{≤k}(A)` is finite. -/
theorem remark_2_2_orthogonality_fun_to_res (P : PaperGround M) {n k : ℕ} (hk : k ≤ n)
    (A : Set ((Fin k → ModelResidue M) × (Fin (n - k) → Gamma M)))
    (hA : (P.S : Set M).Definable LRV (resGammaCodeSet A))
    (hfun : ∀ γ a₁ a₂, (a₁, γ) ∈ A → (a₂, γ) ∈ A → a₁ = a₂) :
    (Prod.fst '' A).Finite := by
  obtain ⟨I, _, A', A'', _, _, _, _, hEq⟩ := remark_2_2_orthogonality P hk A hA
  have hsub : Prod.fst '' A ⊆ ⋃ i : {i : I // (A'' i).Nonempty}, A' i.val := by
    rintro a ⟨⟨a', γ⟩, hmem, rfl⟩
    rw [hEq] at hmem
    obtain ⟨i, ha, hγ⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨⟨i, γ, hγ⟩, ha⟩
  refine (Set.finite_iUnion fun i => ?_).subset hsub
  obtain ⟨γ₀, hγ₀⟩ := i.property
  refine Set.Subsingleton.finite fun a₁ ha₁ a₂ ha₂ => hfun γ₀ a₁ a₂ ?_ ?_
  · rw [hEq]; exact Set.mem_iUnion.mpr ⟨i.val, ha₁, hγ₀⟩
  · rw [hEq]; exact Set.mem_iUnion.mpr ⟨i.val, ha₂, hγ₀⟩

end MotivicMilnor.Section2

