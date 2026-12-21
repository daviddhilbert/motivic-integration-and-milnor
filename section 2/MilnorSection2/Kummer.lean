import MilnorSection2.Setting
import MilnorSection2.ValueHull
import MilnorSection2.Tensor
import FubiniTheorems.Decomposition.EmptyGammaGround
import FubiniTheorems.Decomposition.FramedRVConstructibility
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxInducedRV
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxRVBase
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVFinitePartitions
import Section3.GammaFiniteOrder
import Section4.ResidueNormalization
import Section4.ResidueRelativeQF
import Section7.ResidueConstructibility

/-!
# Section 2 · Value lines, Example 2.12, and Definition 2.13 (Kummer coordinates)

Formalization of the paragraph preceding Example 2.12, Example 2.12, and Definition 2.13 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

## Conventions and encodings

* **Setting**: `KummerGround M` extends `PaperGround M` (`MilnorSection2/Setting.lean`) with a
  uniformizer `t ∈ VF(S)` satisfying `1 < v(t)` (paper additive order `v(t) > 0`, identifying
  `v(t) = 1`) and `Γ(S) = Subgroup.zpowers (v(t))` (`v(VF(S)) = ℤ`). No assumption is made on the
  residue field of `S`, so the framework applies uniformly to `ℂ((t))`, `ℝ((t))`, and any other
  discretely valued parameter field satisfying `PaperGround`.
* **Multiplicative value group**: the paper writes `Γ` additively (`0`, `γ + δ`, `Nγ = a`); the
  Lean libraries write `Values.Gamma (M := M)` multiplicatively (`1`, `γ * δ`, `γ ^ N = v(t) ^ a`),
  while preserving the paper's valuative order direction (`1 < v(t)` means `v(t) > 0`).
* **Residue lines `L_q = q^♯ ⊎ {0_q}`**: represented as the subtype
  `ValueLine K q = {u : CanonicalRV.RVSort M // u = 0 ∨ Values.vrv u = (rationalValue K q).val}`
  equipped with its canonical 1-dimensional `ModelResidue M`-vector space structure (independent of
  any choice of generator in `q^♯`). Its nonzero part is `q^♯` and its zero is `0_q`. Products
  `∏_{j=1}^n L_{a_j/N}` are represented as `ValueLineProduct K N a` and correspond bijectively to
  definable subsets `valueLineProductSet K N a` of `rawRVSpace n`.
* **Objects of `RES` and definability**: as in `MilnorSection2/Tensor.lean`, objects of `RES[k]`
  are `GammaGroundRESObject K.hc K.B_Γ k`. Over `PaperGround M`, `P.B_Γ`-definability coincides
  with plain `P.S`-definability (`Kummer.gammaGroundDefinable_B_Γ_iff_real`).
* **Constructibility**: as in `SpecialTransformations.Section7` and
  `FubiniTheorems.Decomposition.FramedRVConstructibility`, constructibility of a subset `D ⊆ K^n`
  over a subfield `E ≤ K = ModelResidue M` is encoded as existence of an `IsConstructible` set
  `C ⊆ PrimeSpectrum (MvPolynomial (Fin n) E)` whose preimage under the evaluation-kernel map
  `fieldTuplePrime E : (Fin n → K) → PrimeSpectrum (MvPolynomial (Fin n) E)` is `D`. We prove
  constructibility of `g_r(U)` both over the algebraically closed ambient residue field
  `⊤ : Subfield (ModelResidue M)` and over the base residue field `residueParameterField K.S`
  (e.g. `ℝ` when `S = ℝ((t))`, `ℂ` when `S = ℂ((t))`).
* **Example 2.12**: formalized for `ℂ((t))` in the concrete Puiseux model `PuiseuxSeries ℂ`
  (with `closedPuiseuxKummerGround` extending `closedPuiseuxPaperGround` in the saturated Puiseux
  ambient `DiamondIntegral.Section8.Closed.ambient`), using `CompatibleRoots ℂ` for `μ̂ = lim_N μ_N`
  and `DiamondIntegral.Section5.PuiseuxOriginal.inducedRVAutSubgroup` for
  `Aut(RV(ℂ⟨⟨t⟩⟩) / RV(ℂ((t))))`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language Topology CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.Section7
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open scoped BigOperators

namespace MotivicMilnor.Section2

/-! ### Standing setting with uniformizer `t` (`v(t) = 1`, `v(VF(S)) = ℤ`) -/

/-- Extension of the Section 2 standing setting `PaperGround M` by a distinguished uniformizer
`t ∈ VF(S)` with `v(t) = 1` (multiplicatively `1 < v(t)` in the paper's valuative order on `Γ`)
and `v(VF(S)) = ℤ` (multiplicatively `Γ(S) = Subgroup.zpowers (v(t))`).

Formalizes the standing hypothesis of the paragraph before Example 2.12. -/
structure KummerGround (M : Type) [LRV.Structure M] [M ⊨ Axioms.ACVF]
    extends PaperGround M where
  /-- The distinguished uniformizer `t ∈ VF(S)` with `v(t) = 1`. -/
  uniformizer : toPaperGround.field
  /-- The uniformizer `t` is nonzero. -/
  uniformizer_ne_zero : uniformizer ≠ 0
  /-- `v(t) > 0` in the paper's additive order (written multiplicatively as `1 < v(t)` in `Γ`). -/
  uniformizer_val_pos :
    (1 : Values.Gamma (M := M)) <
      vfFieldGammaMap toPaperGround.field (Units.mk0 uniformizer uniformizer_ne_zero)
  /-- `v(VF(S)) = ℤ`, written multiplicatively as `Γ(S) = Subgroup.zpowers (v(t))`. -/
  gamma_eq_zpowers :
    toPaperGround.gamma =
      Subgroup.zpowers
        (vfFieldGammaMap toPaperGround.field (Units.mk0 uniformizer uniformizer_ne_zero))

namespace KummerGround

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The value `v(t) ∈ Γ` of the distinguished uniformizer `t` (representing `1 ∈ ℤ ⊆ Γ`). -/
def tGamma (K : KummerGround M) : Values.Gamma (M := M) :=
  vfFieldGammaMap K.field (Units.mk0 K.uniformizer K.uniformizer_ne_zero)

/-- `v(t) > 0` in the paper's additive order (multiplicatively `1 < K.tGamma`). -/
theorem one_lt_tGamma (K : KummerGround M) : (1 : Values.Gamma (M := M)) < K.tGamma :=
  K.uniformizer_val_pos

/-- `v(t)` lies in `Γ(S)`. -/
theorem tGamma_mem_gamma (K : KummerGround M) : K.tGamma ∈ K.gamma := by
  rw [K.gamma_eq_zpowers]
  exact Subgroup.mem_zpowers K.tGamma

/-- The `RV`-image `rv(t) ∈ RV` of the distinguished uniformizer `t`. -/
def rvUniformizer (K : KummerGround M) : CanonicalRV.RVSort M :=
  CanonicalRV.encodedRv K.uniformizer.val

/-- `rv(t) ≠ 0` in `RV`. -/
theorem rvUniformizer_ne_zero (K : KummerGround M) : K.rvUniformizer ≠ 0 := by
  rw [rvUniformizer, RVOperations.rv_ne_zero]
  intro h
  exact K.uniformizer_ne_zero (Subtype.ext h)

/-- `vrv(rv(t)) = v(t)` in `Γ_∞`. -/
theorem vrv_rvUniformizer (K : KummerGround M) :
    Values.vrv K.rvUniformizer = K.tGamma.val := rfl

/-- `rv(t)` lies in the parameter substructure `S`. -/
theorem rvUniformizer_mem_S (K : KummerGround M) : K.rvUniformizer.val ∈ K.S := by
  have htS : K.uniformizer.val.val ∈ K.S := (K.B₀.mem_iff K.uniformizer.val).mp K.uniformizer.property
  exact K.S.fun_mem Fn.rvMap ![K.uniformizer.val.val] (by intro i; fin_cases i; exact htS)

end KummerGround

/-! ### Auxiliary lemmas and constructions (`MotivicMilnor.Section2.Kummer`) -/

namespace Kummer

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! #### Ordered-group torsion-freeness and roots in `Values.Gamma` -/

theorem gamma_pow_eq_one_iff {γ : Values.Gamma (M := M)} {n : ℕ} (hn : n ≠ 0) :
    γ ^ n = 1 ↔ γ = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy γ 1 with hlt | rfl | hgt
    · exact ((pow_lt_one_iff hn).mpr hlt).ne h |> False.elim
    · rfl
    · exact ((one_lt_pow_iff hn).mpr hgt).ne' h |> False.elim
  · rintro rfl
    exact one_pow n

theorem gamma_pow_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun γ : Values.Gamma (M := M) => γ ^ n) := by
  intro γ δ h
  dsimp only at h
  have hdiv : (γ / δ) ^ n = 1 := by
    rw [div_pow, h, div_self']
  exact div_eq_one.mp ((gamma_pow_eq_one_iff hn).mp hdiv)

theorem gamma_pow_le_iff {γ δ : Values.Gamma (M := M)} {n : ℕ} (hn : n ≠ 0) :
    γ ^ n ≤ δ ^ n ↔ γ ≤ δ := by
  constructor
  · intro h
    by_contra hlt
    have hgt : δ < γ := not_le.mp hlt
    have h1 : 1 < γ / δ := one_lt_div'.mpr hgt
    have hp : 1 < (γ / δ) ^ n := (one_lt_pow_iff hn).mpr h1
    rw [div_pow, one_lt_div'] at hp
    exact not_lt_of_ge h hp
  · intro h
    exact pow_le_pow_left' h n

theorem gamma_zpow_le_iff_of_one_lt {γ : Values.Gamma (M := M)} (hγ : 1 < γ) {a b : ℤ} :
    γ ^ a ≤ γ ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have hab : 0 < a - b := Int.sub_pos.mpr (not_le.mp hlt)
    have hnat : 0 < (a - b).toNat := Int.lt_toNat.mpr hab
    have hpos : 1 < γ ^ (a - b) := by
      have heq : ((a - b).toNat : ℤ) = a - b := Int.toNat_of_nonneg hab.le
      rw [← heq, zpow_natCast]
      exact (one_lt_pow_iff hnat.ne').mpr hγ
    rw [zpow_sub, ← div_eq_mul_inv, one_lt_div'] at hpos
    exact not_lt_of_ge h hpos
  · intro h
    have hab : 0 ≤ b - a := Int.sub_nonneg.mpr h
    have heq : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg hab
    have hpos : 1 ≤ γ ^ (b - a) := by
      rw [← heq, zpow_natCast]
      have hpow_le : ∀ n : ℕ, 1 ≤ γ ^ n := fun n => by
        induction n with
        | zero => rw [pow_zero]
        | succ n ih =>
          rw [pow_succ]
          simpa only [one_mul] using mul_le_mul' ih hγ.le
      exact hpow_le (b - a).toNat
    rw [zpow_sub, ← div_eq_mul_inv, one_le_div'] at hpos
    exact hpos

theorem gamma_zpow_injective_of_one_lt {γ : Values.Gamma (M := M)} (hγ : 1 < γ) :
    Function.Injective (fun z : ℤ => γ ^ z) := by
  intro a b h
  exact le_antisymm ((gamma_zpow_le_iff_of_one_lt hγ).mp h.le)
    ((gamma_zpow_le_iff_of_one_lt hγ).mp h.ge)

theorem existsUnique_gamma_pow (n : ℕ) (hn : n ≠ 0) (δ : Values.Gamma (M := M)) :
    ∃! γ : Values.Gamma (M := M), γ ^ n = δ := by
  obtain ⟨γ, hγ⟩ := Values.gamma_pow_surjective n hn δ
  exact ⟨γ, hγ, fun γ' hγ' => gamma_pow_injective hn (hγ'.trans hγ.symm)⟩

/-! #### Basic `RV` / `Values.vrv` arithmetic helpers -/

theorem vrv_eq_zero_iff (u : CanonicalRV.RVSort M) : Values.vrv u = 0 ↔ u = 0 := by
  rw [← Values.infinity_eq_zero, Values.vrv_eq_infinity_iff, Subtype.ext_iff, RVOperations.zero_val]

theorem vrv_ne_zero_iff (u : CanonicalRV.RVSort M) : Values.vrv u ≠ 0 ↔ u ≠ 0 :=
  not_congr (vrv_eq_zero_iff u)

theorem vrv_pow (u : CanonicalRV.RVSort M) (n : ℕ) : Values.vrv (u ^ n) = Values.vrv u ^ n :=
  map_pow RVOperations.vrvHom u n

theorem vrv_zpow (u : CanonicalRV.RVSort M) (a : ℤ) : Values.vrv (u ^ a) = Values.vrv u ^ a :=
  map_zpow₀ RVOperations.vrvHom u a

theorem vrv_div (u w : CanonicalRV.RVSort M) : Values.vrv (u / w) = Values.vrv u / Values.vrv w :=
  map_div₀ RVOperations.vrvHom u w

theorem gamma_val_pow (γ : Values.Gamma (M := M)) (n : ℕ) : (γ ^ n).val = γ.val ^ n :=
  map_pow Values.gammaValHom γ n

theorem gamma_val_zpow (γ : Values.Gamma (M := M)) (a : ℤ) : (γ ^ a).val = γ.val ^ a := by
  cases a with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast, gamma_val_pow]
  | negSucc n =>
    simp only [zpow_negSucc, Values.gamma_val_inv, gamma_val_pow]

theorem vrv_residueRV_of_ne_zero {c : ModelResidue M} (hc : c ≠ 0) :
    Values.vrv (residueRV c) = 1 := by
  have h1 : RVOperations.absoluteHom (residueRV c) = 1 :=
    ((RVOperations.inK_iff (residueRV c)).mp (residueRV_inK c)).resolve_left
      ((residueRV_ne_zero c).mpr hc)
  apply (Values.paperValueEquiv (M := M)).injective
  rw [Values.paperValue_one]
  exact h1

theorem vrv_eq_one_iff_inK_ne_zero (u : CanonicalRV.RVSort M) :
    Values.vrv u = 1 ↔ ValuedModelMap.inK u ∧ u ≠ 0 := by
  constructor
  · intro h
    have hu0 : u ≠ 0 := fun hz => by
      rw [hz, RVOperations.vrv_zero] at h
      exact zero_ne_one h
    have habs : RVOperations.absoluteHom u = 1 := by
      change Values.paperValueEquiv (Values.vrv u) = 1
      rw [h, Values.paperValue_one]
    exact ⟨(RVOperations.inK_iff u).mpr (Or.inr habs), hu0⟩
  · rintro ⟨hK, hu0⟩
    have habs : RVOperations.absoluteHom u = 1 :=
      ((RVOperations.inK_iff u).mp hK).resolve_left hu0
    apply (Values.paperValueEquiv (M := M)).injective
    rw [Values.paperValue_one]
    exact habs

theorem residueRV_pow (c : ModelResidue M) (n : ℕ) :
    residueRV (c ^ n) = residueRV c ^ n :=
  map_pow residueRVHom c n

theorem residueRV_zpow (c : ModelResidue M) (a : ℤ) :
    residueRV (c ^ a) = residueRV c ^ a :=
  map_zpow₀ residueRVHom c a

theorem rv_pow_mem_base (B : LRV.Substructure M) {c : CanonicalRV.RVSort M}
    (hc : c.val ∈ B) (n : ℕ) : (c ^ n).val ∈ B := by
  induction n with
  | zero =>
    rw [pow_zero, RVOperations.one_val]
    exact SubstructureRVGroup.rvOne_mem B
  | succ n ih =>
    rw [pow_succ]
    exact rv_mul_mem_base B ih hc

theorem rv_zpow_mem_base (B : LRV.Substructure M) {c : CanonicalRV.RVSort M}
    (hc : c.val ∈ B) (a : ℤ) : (c ^ a).val ∈ B := by
  cases a with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact rv_pow_mem_base B hc n
  | negSucc n =>
    rw [zpow_negSucc]
    exact rv_inv_mem_base B (rv_pow_mem_base B hc (n + 1))

theorem rvUnitValueHom_val (u : (CanonicalRV.RVSort M)ˣ) :
    (rvUnitValueHom u).val = Values.vrv (u : CanonicalRV.RVSort M) := rfl

/-! #### Equivalence of `P.B_Γ`-definability and plain `P.S`-definability over `PaperGround` -/

/-- Over `PaperGround M`, `P.B_Γ`-definability coincides with plain `(P.S : Set M)`-definability,
because every element of `Γ(S) = P.B_Γ.gamma` has a nonzero `RV`-representative in `P.S`. -/
theorem gammaGroundDefinable_B_Γ_iff_real (P : PaperGround M) (Q : Space LRV M)
    (A : Set Q.Carrier) :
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
    have hsub : Set.range raw ⊆ (P.S : Set M) := by
      rintro _ ⟨⟨i, _⟩, rfl⟩
      exact htS i
    have hunion : realCodeParameters P.B_Γ.real ⟨raw, hdom⟩ = (P.S : Set M) := by
      change (P.S : Set M) ∪ Set.range raw = (P.S : Set M)
      exact Set.union_eq_left.mpr hsub
    rwa [hunion] at hreal
  · intro hA
    exact GammaGroundDefinable.of_real (hc := P.hc) (B := P.B_Γ) hA

/-- Over `PaperGround M`, every `P.B_Γ`-definable set in `rawRVSpace n` is a `P.S`-definable
`DefSet`. -/
def toRealDefSet (P : PaperGround M) {n : ℕ}
    (A : GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := M) n)) :
    DefSet (rawRVSpace (M := M) n) (P.S : Set M) :=
  ⟨A.carrier, (gammaGroundDefinable_B_Γ_iff_real P (rawRVSpace n) A.carrier).mp A.definable⟩

/-! #### Definability of coordinate value sets and value-pattern slices -/

/-- For a `P.S`-definable set `A ⊆ RV^n`, the set of nonzero values appearing in coordinate `i`
is `P.BT`-definable in `Γ`. -/
theorem rvCoordinateGammaSet_definable (P : PaperGround M) {n : ℕ}
    (A : DefSet (rawRVSpace (M := M) n) (P.S : Set M)) (i : Fin n) :
    GammaDefinableOverBase P.BT
      {γ : Values.Gamma (M := M) | ∃ a ∈ A.carrier, Values.vrv (a i) = γ.val} := by
  let V : Set (Values.Gamma (M := M)) :=
    {γ | ∃ a ∈ A.carrier, Values.vrv (a i) = γ.val}
  have hrel : RawClosure.Tuple.RelationDefinable (P.S : Set M)
      (RawValueFibres.relation (rvCoordinateSet A i)) :=
    RawValueFibres.relation_definable (P.S : Set M) (rvCoordinateSet A i)
      (rvCoordinateSet_definable A i)
  have hproj := hrel.image_comp (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)
  have heq : {z : Fin 1 → M | z 0 ∈ Values.gammaPullback V} =
      (fun w : Fin 1 ⊕ Fin 1 → M => w ∘ Sum.inl) ''
        {w : Fin 1 ⊕ Fin 1 → M | (w ∘ Sum.inl, w (Sum.inr 0)) ∈
          RawValueFibres.relation (rvCoordinateSet A i)} := by
    ext z
    constructor
    · rintro ⟨hRV, h0, a, haA, hav⟩
      refine ⟨Sum.elim z (fun _ => (a i).val), ?_, ?_⟩
      · refine ⟨hRV, h0, ⟨⟨a, haA⟩, rfl⟩, ?_, ?_⟩
        · have hveq : Values.vrv (⟨z 0, hRV⟩ : CanonicalRV.RVSort M) = Values.vrv (a i) :=
            hav.symm
          exact (Values.vrv_le_iff ⟨z 0, hRV⟩ (a i)).mp hveq.le
        · have hveq : Values.vrv (a i) = Values.vrv (⟨z 0, hRV⟩ : CanonicalRV.RVSort M) :=
            hav
          exact (Values.vrv_le_iff (a i) ⟨z 0, hRV⟩).mp hveq.le
      · funext j; fin_cases j; rfl
    · rintro ⟨w, ⟨hRV, h0, ⟨a, hai⟩, hle, hge⟩, rfl⟩
      refine ⟨hRV, h0, a.val, a.property, ?_⟩
      have hai' : (a.val i).val = w (Sum.inr 0) := hai
      have hrv_w : iRV (w (Sum.inr 0)) := hai' ▸ (a.val i).property
      have h1 : Values.vrv (⟨w (Sum.inl 0), hRV⟩ : CanonicalRV.RVSort M) ≤
          Values.vrv (⟨w (Sum.inr 0), hrv_w⟩ : CanonicalRV.RVSort M) :=
        (Values.vrv_le_iff _ _).mpr hle
      have h2 : Values.vrv (⟨w (Sum.inr 0), hrv_w⟩ : CanonicalRV.RVSort M) ≤
          Values.vrv (⟨w (Sum.inl 0), hRV⟩ : CanonicalRV.RVSort M) :=
        (Values.vrv_le_iff _ _).mpr hge
      have hev : Values.vrv (⟨w (Sum.inr 0), hrv_w⟩ : CanonicalRV.RVSort M) =
          Values.vrv (⟨w (Sum.inl 0), hRV⟩ : CanonicalRV.RVSort M) := le_antisymm h2 h1
      have hsub : (⟨w (Sum.inr 0), hrv_w⟩ : CanonicalRV.RVSort M) = a.val i :=
        Subtype.ext hai'.symm
      rw [← hsub]
      exact hev
  have hraw : (P.S : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback V} := by
    rw [heq]
    exact hproj
  change DefinableAtBase ⟨(P.S : Set M), ∅⟩ .rv (Values.gammaPullback V)
  rw [GammaParameters.at_base_empty_iff, definableAt_iff_normalized_raw]
  refine ⟨?_, fun _ hx => hx.1⟩
  change @Set.Definable M (P.S : Set M) LRV (CanonicalStructure.normalize (M := M)) (Fin 1)
    {z : Fin 1 → M | z 0 ∈ Values.gammaPullback V}
  rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical P.canonical]
  exact hraw

/-- Single-coordinate `RV`-zero set `{u : Fin n → RVSort M | u i = 0}` is `S`-definable in
`rawRVSpace n`. -/
theorem rawRV_coord_zero_definable (S : Set M) {n : ℕ} (i : Fin n) :
    (rawRVSpace (M := M) n).Definable S
      {u : Fin n → CanonicalRV.RVSort M | u i = 0} := by
  have hzero : S.DefinableFun LRV (fun _ : Fin n → M => iRVZero) :=
    SpecialTransformations.DefinableConstants.constant
      (SpecialTransformations.DefinableConstants.function_symbol (L := LRV) Fn.rvZero Fin.elim0
        (fun j => j.elim0))
  have heq_def : S.Definable LRV {z : Fin n → M | z i = iRVZero} :=
    (Set.DefinableFun.proj (L := LRV) (A := S) (i := i)).ofPred_eq hzero
  have hdom : S.Definable LRV (rawRVSpace (M := M) n).domain :=
    (rawRVSpace (M := M) n).domain_definable.mono (Set.empty_subset S)
  change S.Definable LRV ((rawRVSpace (M := M) n).preimage {u | u i = 0})
  convert hdom.inter heq_def using 1
  ext z
  simp only [Space.preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hu⟩
    refine ⟨hz, ?_⟩
    have hd : ((rawRVSpace n).decode ⟨z, hz⟩ i).val = z i :=
      congrFun (rvValues_decode ⟨z, hz⟩) i
    change z i = iRVZero
    rw [← hd, hu, RVOperations.zero_val]
  · rintro ⟨hz, hzi⟩
    refine ⟨hz, ?_⟩
    apply Subtype.ext
    have hd : ((rawRVSpace n).decode ⟨z, hz⟩ i).val = z i :=
      congrFun (rvValues_decode ⟨z, hz⟩) i
    have hzi' : z i = iRVZero := hzi
    rw [hd, hzi', RVOperations.zero_val]

/-- Single-coordinate value fibre `{u : Fin n → RVSort M | Values.vrv (u i) = γ.val}` is
`P.S`-definable in `rawRVSpace n` whenever `γ` is `P.BT`-definable. -/
theorem rawRV_coord_gamma_definable (P : PaperGround M) {n : ℕ} (i : Fin n)
    (γ : Values.Gamma (M := M)) (hγ : GammaDefinableClosureAtBase P.BT γ) :
    (rawRVSpace (M := M) n).Definable (P.S : Set M)
      {u : Fin n → CanonicalRV.RVSort M | Values.vrv (u i) = γ.val} := by
  have hraw1 : (P.S : Set M).Definable LRV {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {γ}} :=
    (gammaDefinable_BT_iff_raw P γ).mp hγ
  have hraw : (P.S : Set M).Definable LRV {z : Fin n → M | z i ∈ Values.gammaPullback {γ}} :=
    hraw1.preimage_comp (fun _ : Fin 1 => i)
  have hdom : (P.S : Set M).Definable LRV (rawRVSpace (M := M) n).domain :=
    (rawRVSpace (M := M) n).domain_definable.mono (Set.empty_subset _)
  change (P.S : Set M).Definable LRV
    ((rawRVSpace (M := M) n).preimage {u | Values.vrv (u i) = γ.val})
  convert hdom.inter hraw using 1
  ext z
  simp only [Space.preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hv⟩
    refine ⟨hz, ?_⟩
    have hd : ((rawRVSpace n).decode ⟨z, hz⟩ i).val = z i :=
      congrFun (rvValues_decode ⟨z, hz⟩) i
    change z i ∈ Values.gammaPullback {γ}
    rw [← hd]
    have hne : ((rawRVSpace n).decode ⟨z, hz⟩ i).val ≠ iRVZero := by
      intro h0
      have hu0 : (rawRVSpace n).decode ⟨z, hz⟩ i = 0 := Subtype.ext (h0.trans RVOperations.zero_val.symm)
      rw [hu0, RVOperations.vrv_zero] at hv
      exact γ.property (hv.symm.trans Values.infinity_eq_zero.symm)
    refine ⟨((rawRVSpace n).decode ⟨z, hz⟩ i).property, hne, ?_⟩
    exact Set.mem_singleton_iff.mpr (Subtype.ext hv)
  · rintro ⟨hz, hmem⟩
    obtain ⟨hRV, h0, hsing⟩ : z i ∈ Values.gammaPullback {γ} := hmem
    refine ⟨hz, ?_⟩
    have hd : ((rawRVSpace n).decode ⟨z, hz⟩ i).val = z i :=
      congrFun (rvValues_decode ⟨z, hz⟩) i
    have hsub : (rawRVSpace n).decode ⟨z, hz⟩ i = ⟨z i, hRV⟩ := Subtype.ext hd
    rw [hsub]
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hsing)

omit [M ⊨ Axioms.ACVF] in
/-- Finite intersection of definable sets in a `Space LRV M` is definable. -/
theorem space_definable_iInter {P : Space LRV M} {S : Set M} {ι : Type} [Finite ι]
    {A : ι → Set P.Carrier} (hA : ∀ i, P.Definable S (A i)) :
    P.Definable S (⋂ i, A i) := by
  have hdom : S.Definable LRV P.domain := P.definable_domain S
  have hint : S.Definable LRV (⋂ i, P.preimage (A i)) := Set.definable_iInter_of_finite hA
  change S.Definable LRV (P.preimage (⋂ i, A i))
  convert hdom.inter hint using 1
  ext z
  simp only [Space.preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun i => ⟨hz, h i⟩⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun i => (h i).2⟩

/-- Helper: given a finite tuple of rationals `q : Fin n → ℚ`, there is a common positive
denominator `N : ℕ+` and integer numerators `a : Fin n → ℤ` with `q i = (a i : ℚ) / (N : ℕ)`. -/
theorem exists_common_denominator {n : ℕ} (q : Fin n → ℚ) :
    ∃ (N : ℕ+) (a : Fin n → ℤ), ∀ i : Fin n, q i = (a i : ℚ) / (N : ℕ) := by
  let Nnat : ℕ := ∏ i : Fin n, (q i).den
  have hNpos : 0 < Nnat := Finset.prod_pos (fun i _ => (q i).den_pos)
  let N : ℕ+ := ⟨Nnat, hNpos⟩
  let a : Fin n → ℤ := fun i => (q i).num * Int.ofNat (Nnat / (q i).den)
  refine ⟨N, a, fun i => ?_⟩
  have hdvd : (q i).den ∣ Nnat := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  have hmul : (Nnat / (q i).den) * (q i).den = Nnat := Nat.div_mul_cancel hdvd
  have hden0 : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
  have hN0 : (Nnat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  change q i = (((q i).num * Int.ofNat (Nnat / (q i).den) : ℤ) : ℚ) / (Nnat : ℚ)
  conv_lhs => rw [← Rat.num_div_den (q i)]
  simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
  rw [div_eq_div_iff hden0 hN0]
  have hmulQ : ((Nnat / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (Nnat : ℚ) := by
    exact_mod_cast hmul
  calc
    ((q i).num : ℚ) * (Nnat : ℚ) =
        ((q i).num : ℚ) * (((Nnat / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)) := by rw [hmulQ]
    _ = ((q i).num : ℚ) * ((Nnat / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) := by ring

/-- `K₊RES[k]` scissor sum for a finite disjoint definable partition of a `RES` object. -/
theorem gammaGroundRESClass_finite_partition {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {k : ℕ} {ι : Type} [Fintype ι]
    (U : GammaGroundRESObject hc B k)
    (A : ι → GammaGroundDefSet hc B (rawRVSpace (M := M) U.obj.arity))
    (hd : ∀ i j, i ≠ j → Disjoint (A i).carrier (A j).carrier)
    (hcov : ∀ x, x ∈ U.obj.domain.carrier ↔ ∃ i, x ∈ (A i).carrier) :
    gammaGroundRESClass U =
      ∑ i, gammaGroundRESClass (U.restrict (A i) (fun x hx => (hcov x).mpr ⟨i, hx⟩)) := by
  apply gammaGroundRESToRVKPlus_injective
  rw [gammaGroundRESToRVKPlus_class, map_sum]
  simp only [gammaGroundRESToRVKPlus_class]
  exact gammaGroundRVClass_finite_partition U.obj A hd hcov

end Kummer

/-! ### Part 1: Rational values `a/N ∈ ℚ`, residue lines `L_q`, and `RES` decompositions -/

section RationalValuesAndLines

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- The ordered group isomorphism `ℤ ≃ Γ(S)` (written multiplicatively as
`Multiplicative ℤ ≃*o K.gamma`) sending `z ↦ v(t)^z`, witnessing `v(VF(S)) = ℤ` in
`KummerGround M`. -/
def KummerGround.gammaOfIntEquiv (K : KummerGround M) :
    Multiplicative ℤ ≃*o K.gamma where
  toEquiv := Equiv.ofBijective
    (fun z : Multiplicative ℤ => (⟨K.tGamma ^ z.toAdd, by
      rw [K.gamma_eq_zpowers]
      exact ⟨z.toAdd, rfl⟩⟩ : K.gamma))
    ⟨fun x y h => by
        apply Multiplicative.toAdd.injective
        exact Kummer.gamma_zpow_injective_of_one_lt K.one_lt_tGamma (congrArg Subtype.val h),
     fun γ => by
        have hmem : γ.val ∈ Subgroup.zpowers K.tGamma := K.gamma_eq_zpowers ▸ γ.property
        obtain ⟨z, hz⟩ := hmem
        exact ⟨Multiplicative.ofAdd z, Subtype.ext hz⟩⟩
  map_mul' x y := by
    apply Subtype.ext
    exact zpow_add K.tGamma x.toAdd y.toAdd
  map_le_map_iff' {x y} := Kummer.gamma_zpow_le_iff_of_one_lt K.one_lt_tGamma

/-- The canonical rational value `q ∈ ℚ ↪ Γ` associated to `q : ℚ` in `K : KummerGround M`, defined
as the unique element `γ ∈ Γ` satisfying `γ ^ q.den = v(t) ^ q.num` (additively `q.den · γ = q.num`). -/
def rationalValue (K : KummerGround M) (q : ℚ) : Values.Gamma (M := M) :=
  Classical.choose (Kummer.existsUnique_gamma_pow q.den q.den_pos.ne' (K.tGamma ^ q.num))

/-- Defining equation of `rationalValue K q`: `(rationalValue K q) ^ q.den = v(t) ^ q.num`. -/
theorem rationalValue_pow_den (K : KummerGround M) (q : ℚ) :
    rationalValue K q ^ q.den = K.tGamma ^ q.num :=
  (Classical.choose_spec (Kummer.existsUnique_gamma_pow q.den q.den_pos.ne' (K.tGamma ^ q.num))).1

/-- Unique characterization of rational values in `Γ` (written multiplicatively): for any `a : ℤ`,
`N : ℕ+`, and `γ : Values.Gamma (M := M)`, one has `γ ^ N = K.tGamma ^ a` if and only if
`γ = rationalValue K (a / N)`. -/
theorem rationalValue_spec (K : KummerGround M) (a : ℤ) (N : ℕ+) (γ : Values.Gamma (M := M)) :
    γ ^ (N : ℕ) = K.tGamma ^ a ↔ γ = rationalValue K ((a : ℚ) / (N : ℕ)) := by
  let q : ℚ := (a : ℚ) / (N : ℕ)
  have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (N : ℕ) := Rat.num_div_den q
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hN0 : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hcross : q.num * (N : ℕ) = a * (q.den : ℕ) := by
    have h := (div_eq_div_iff hd0 hN0).mp hq
    exact_mod_cast h
  have hpow : rationalValue K q ^ (N : ℕ) = K.tGamma ^ a := by
    apply Kummer.gamma_pow_injective q.den_pos.ne'
    calc
      (rationalValue K q ^ (N : ℕ)) ^ q.den = (rationalValue K q ^ q.den) ^ (N : ℕ) := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (K.tGamma ^ q.num) ^ (N : ℕ) := by rw [rationalValue_pow_den]
      _ = K.tGamma ^ (q.num * (N : ℕ)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = K.tGamma ^ (a * (q.den : ℕ)) := by rw [hcross]
      _ = (K.tGamma ^ a) ^ q.den := by rw [zpow_mul, zpow_natCast]
  constructor
  · intro h
    exact Kummer.gamma_pow_injective N.ne_zero (h.trans hpow.symm)
  · rintro rfl
    exact hpow

/-- `(rationalValue K (a / N)) ^ N = v(t) ^ a`. -/
theorem rationalValue_fraction_pow (K : KummerGround M) (a : ℤ) (N : ℕ+) :
    rationalValue K ((a : ℚ) / (N : ℕ)) ^ (N : ℕ) = K.tGamma ^ a :=
  (rationalValue_spec K a N _).mpr rfl

@[simp] theorem rationalValue_zero (K : KummerGround M) : rationalValue K 0 = 1 := by
  have h := (rationalValue_spec K 0 1 1).mp (by simp)
  simpa using h.symm

@[simp] theorem rationalValue_one (K : KummerGround M) : rationalValue K 1 = K.tGamma := by
  have h := (rationalValue_spec K 1 1 K.tGamma).mp (by simp)
  simpa using h.symm

@[simp] theorem rationalValue_intCast (K : KummerGround M) (z : ℤ) :
    rationalValue K (z : ℚ) = K.tGamma ^ z := by
  have h := (rationalValue_spec K z 1 (K.tGamma ^ z)).mp (by simp)
  simpa using h.symm

theorem rationalValue_add (K : KummerGround M) (p q : ℚ) :
    rationalValue K (p + q) = rationalValue K p * rationalValue K q := by
  let N : ℕ+ := ⟨p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩
  have hsum : p + q = ((p.num * q.den + q.num * p.den : ℤ) : ℚ) / (N : ℕ) := by
    have hp0 : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_pos.ne'
    have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    calc
      p + q = (p.num : ℚ) / p.den + (q.num : ℚ) / q.den := by
        rw [Rat.num_div_den, Rat.num_div_den]
      _ = ((p.num * q.den + q.num * p.den : ℤ) : ℚ) / ((p.den * q.den : ℕ) : ℚ) := by
        push_cast; field_simp
  rw [hsum]
  symm
  refine (rationalValue_spec K (p.num * q.den + q.num * p.den) N _).mp ?_
  calc
    (rationalValue K p * rationalValue K q) ^ (N : ℕ)
        = (rationalValue K p * rationalValue K q) ^ (p.den * q.den) := rfl
    _ = (rationalValue K p ^ p.den) ^ q.den * (rationalValue K q ^ q.den) ^ p.den := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          congr 2
          exact mul_comm p.den q.den
    _ = (K.tGamma ^ p.num) ^ q.den * (K.tGamma ^ q.num) ^ p.den := by
          rw [rationalValue_pow_den, rationalValue_pow_den]
    _ = K.tGamma ^ (p.num * q.den) * K.tGamma ^ (q.num * p.den) := by
          simp only [← zpow_natCast, ← zpow_mul]
    _ = K.tGamma ^ (p.num * q.den + q.num * p.den) := (zpow_add K.tGamma _ _).symm

theorem rationalValue_neg (K : KummerGround M) (q : ℚ) :
    rationalValue K (-q) = (rationalValue K q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rationalValue_add, neg_add_cancel, rationalValue_zero]

theorem rationalValue_zsmul (K : KummerGround M) (a : ℤ) (q : ℚ) :
    rationalValue K ((a : ℚ) * q) = rationalValue K q ^ a := by
  let N : ℕ+ := ⟨q.den, q.den_pos⟩
  have hmul : (a : ℚ) * q = ((a * q.num : ℤ) : ℚ) / (N : ℕ) := by
    calc
      (a : ℚ) * q = (a : ℚ) * ((q.num : ℚ) / q.den) := by rw [Rat.num_div_den]
      _ = ((a * q.num : ℤ) : ℚ) / (q.den : ℕ) := by push_cast; ring
  rw [hmul]
  symm
  refine (rationalValue_spec K (a * q.num) N _).mp ?_
  calc
    (rationalValue K q ^ a) ^ (N : ℕ) = (rationalValue K q ^ q.den) ^ a := by
      change (rationalValue K q ^ a) ^ q.den = _
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    _ = (K.tGamma ^ q.num) ^ a := by rw [rationalValue_pow_den]
    _ = K.tGamma ^ (a * q.num) := by rw [← zpow_mul, mul_comm]

theorem rationalValue_le_iff (K : KummerGround M) (p q : ℚ) :
    rationalValue K p ≤ rationalValue K q ↔ p ≤ q := by
  let d : ℕ := p.den * q.den
  have hd : d ≠ 0 := (Nat.mul_pos p.den_pos q.den_pos).ne'
  rw [← Kummer.gamma_pow_le_iff hd]
  have hp : rationalValue K p ^ d = K.tGamma ^ (p.num * q.den) := by
    change rationalValue K p ^ (p.den * q.den) = _
    rw [pow_mul, rationalValue_pow_den, ← zpow_natCast, ← zpow_mul]
  have hq : rationalValue K q ^ d = K.tGamma ^ (q.num * p.den) := by
    change rationalValue K q ^ (p.den * q.den) = _
    rw [mul_comm, pow_mul, rationalValue_pow_den, ← zpow_natCast, ← zpow_mul]
  rw [hp, hq, Kummer.gamma_zpow_le_iff_of_one_lt K.one_lt_tGamma]
  have hpd : (0 : ℚ) < p.den := Nat.cast_pos.mpr p.den_pos
  have hqd : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  conv_rhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
  rw [div_le_div_iff₀ hpd hqd]
  exact_mod_cast Iff.rfl

theorem rationalValue_injective (K : KummerGround M) : Function.Injective (rationalValue K) := by
  intro p q h
  exact le_antisymm ((rationalValue_le_iff K p q).mp h.le) ((rationalValue_le_iff K q p).mp h.ge)

/-- The canonical order-preserving group embedding `ℚ ↪ Γ` (written multiplicatively as
`Multiplicative ℚ ↪*o Values.Gamma (M := M)`). -/
def rationalValueEmb (K : KummerGround M) :
    Multiplicative ℚ →*o Values.Gamma (M := M) where
  toFun q := rationalValue K q.toAdd
  map_one' := rationalValue_zero K
  map_mul' p q := rationalValue_add K p.toAdd q.toAdd
  monotone' p q h := (rationalValue_le_iff K p.toAdd q.toAdd).mpr h

/-- Definability of rational values in `K : KummerGround M`: for every `a : ℤ` and `N : ℕ+`,
`rationalValue K (a / N)` (the unique `γ` satisfying `γ ^ N = K.tGamma ^ a`) belongs to
`GammaDefinableClosureAtBase K.BT`, meaning it is `S`-definable over `K.BT = (S, ∅)`. -/
theorem rationalValue_definable (K : KummerGround M) (a : ℤ) (N : ℕ+) :
    GammaDefinableClosureAtBase K.BT (rationalValue K ((a : ℚ) / (N : ℕ))) := by
  refine (remark_2_1_divisibleHull K.toPaperGround _).mpr ⟨N, N.ne_zero, ?_⟩
  rw [rationalValue_fraction_pow, K.gamma_eq_zpowers]
  exact ⟨a, rfl⟩

/-- Every `q : ℚ` is `S`-definable in `Γ` (over `K.BT = (S, ∅)`). -/
theorem rationalValue_definable_rat (K : KummerGround M) (q : ℚ) :
    GammaDefinableClosureAtBase K.BT (rationalValue K q) := by
  refine (remark_2_1_divisibleHull K.toPaperGround _).mpr ⟨q.den, q.den_pos.ne', ?_⟩
  rw [rationalValue_pow_den, K.gamma_eq_zpowers]
  exact ⟨q.num, rfl⟩

/-- Raw `LRV`-definability form of `rationalValue_definable`: the `RV`-fibre `(a/N)^♯` is
`S`-definable in `LRV`. -/
theorem rationalValue_definable_raw (K : KummerGround M) (a : ℤ) (N : ℕ+) :
    (K.S : Set M).Definable LRV
      {z : Fin 1 → M | z 0 ∈ Values.gammaPullback {rationalValue K ((a : ℚ) / (N : ℕ))}} :=
  (gammaDefinable_BT_iff_raw K.toPaperGround _).mp (rationalValue_definable K a N)

/-- `K.B_Γ`-definability form of `rationalValue_definable`. -/
theorem rationalValue_definable_B_Γ (K : KummerGround M) (a : ℤ) (N : ℕ+) :
    GammaDefinableClosureAtBase K.B_Γ (rationalValue K ((a : ℚ) / (N : ℕ))) :=
  (gammaDefinable_B_Γ_iff_BT K.toPaperGround _).mpr (rationalValue_definable K a N)

/-- Exact characterization of `S`-definable elements of `Γ` in `KummerGround M`: an element
`γ ∈ Γ` is `S`-definable iff `γ = rationalValue K q` for a (unique) `q ∈ ℚ`. -/
theorem gammaDefinable_iff_exists_rat (K : KummerGround M) (γ : Values.Gamma (M := M)) :
    GammaDefinableClosureAtBase K.BT γ ↔ ∃ q : ℚ, γ = rationalValue K q := by
  rw [remark_2_1_divisibleHull K.toPaperGround γ]
  constructor
  · rintro ⟨n, hn, hmem⟩
    rw [K.gamma_eq_zpowers] at hmem
    obtain ⟨a, ha⟩ := hmem
    let N : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    exact ⟨(a : ℚ) / (N : ℕ), (rationalValue_spec K a N γ).mp ha.symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, q.den_pos.ne', ?_⟩
    rw [rationalValue_pow_den, K.gamma_eq_zpowers]
    exact ⟨q.num, rfl⟩

/-! #### Residue lines `L_q = q^♯ ⊎ {0_q}` as 1-dimensional residue vector spaces -/

/-- The subset `L_q = q^♯ ⊎ {0_q} ⊆ RV` of elements of `RV` that are either `0` or have value
`q ∈ ℚ`. -/
def valueLineSet (K : KummerGround M) (q : ℚ) : Set (CanonicalRV.RVSort M) :=
  {u | u = 0 ∨ Values.vrv u = (rationalValue K q).val}

/-- The residue line `L_q = q^♯ ⊎ {0_q}` as a type (subtype of `CanonicalRV.RVSort M`).

Defined as the subtype of elements `u : CanonicalRV.RVSort M` belonging to `valueLineSet K q`,
i.e., either `u = 0` or `Values.vrv u = (rationalValue K q).val`. -/
def ValueLine (K : KummerGround M) (q : ℚ) : Type :=
  {u : CanonicalRV.RVSort M // u ∈ valueLineSet K q}

/-- The distinguished zero element `0_q ∈ L_q`. -/
def ValueLine.zero (K : KummerGround M) (q : ℚ) : ValueLine K q :=
  ⟨0, Or.inl rfl⟩

instance (K : KummerGround M) (q : ℚ) : Zero (ValueLine K q) := ⟨ValueLine.zero K q⟩

/-- Every element of `L_q` is either `0_q` or lies in `q^♯` (and these two cases are disjoint). -/
theorem ValueLine.nonzero_iff (K : KummerGround M) (q : ℚ) (u : ValueLine K q) :
    u ≠ 0 ↔ Values.vrv u.val = (rationalValue K q).val := by
  constructor
  · intro hu
    exact u.property.resolve_left (fun h => hu (Subtype.ext h))
  · intro hv hu
    have h0 : u.val = 0 := congrArg Subtype.val hu
    rw [h0, RVOperations.vrv_zero] at hv
    exact (rationalValue K q).property (hv.symm.trans Values.infinity_eq_zero.symm)

/-- Explicit disjoint-union identification `L_q ≃ q^♯ ⊕ PUnit` (`L_q = q^♯ ⊎ {0_q}`). -/
def ValueLine.equivSumSharp (K : KummerGround M) (q : ℚ) :
    ValueLine K q ≃ {u : CanonicalRV.RVSort M // Values.vrv u = (rationalValue K q).val} ⊕ PUnit where
  toFun u :=
    if h : u = ValueLine.zero K q then Sum.inr PUnit.unit
    else Sum.inl ⟨u.val, (u.nonzero_iff K q).mp h⟩
  invFun
    | Sum.inl u => ⟨u.val, Or.inr u.property⟩
    | Sum.inr _ => ValueLine.zero K q
  left_inv u := by
    by_cases h : u = ValueLine.zero K q
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      rfl
  right_inv x := by
    cases x with
    | inl u =>
      have hne : (⟨u.val, Or.inr u.property⟩ : ValueLine K q) ≠ ValueLine.zero K q :=
        (ValueLine.nonzero_iff K q _).mpr u.property
      simp only [hne, ↓reduceDIte]
    | inr p =>
      cases p
      simp only [↓reduceDIte]

namespace Kummer

/-- Existence of a nonzero generator `s ∈ q^♯` for every `q : ℚ`. -/
theorem exists_valueLine_generator (K : KummerGround M) (q : ℚ) :
    ∃ s : CanonicalRV.RVSort M, Values.vrv s = (rationalValue K q).val := by
  obtain ⟨s, _, hs⟩ := Values.gamma_has_nonzero_representative (rationalValue K q)
  exact ⟨s, hs⟩

/-- Any nonzero generator `s ∈ q^♯` is nonzero in `CanonicalRV.RVSort M`. -/
theorem ne_zero_of_vrv_eq_gamma {s : CanonicalRV.RVSort M} {γ : Values.Gamma (M := M)}
    (hs : Values.vrv s = γ.val) : s ≠ 0 := by
  intro h0
  rw [h0, RVOperations.vrv_zero] at hs
  exact γ.property (hs.symm.trans Values.infinity_eq_zero.symm)

/-- Ratio `u / s` lies in the residue field `K` whenever `u ∈ L_q` and `s ∈ q^♯`. -/
theorem valueLine_ratio_inK (K : KummerGround M) (q : ℚ) (u : ValueLine K q)
    {s : CanonicalRV.RVSort M} (hs : Values.vrv s = (rationalValue K q).val) :
    ValuedModelMap.inK (u.val / s) := by
  rcases u.property with hu0 | huv
  · rw [hu0, zero_div]
    exact (RVOperations.inK_iff 0).mpr (Or.inl rfl)
  · exact residue_ratio_inK (huv.trans hs.symm)

/-- Coordinate extraction `u ↦ residuePart (u / s)` on `L_q` with respect to any generator
`s ∈ q^♯`. -/
def valueLineCoord (K : KummerGround M) (q : ℚ) (s : CanonicalRV.RVSort M)
    (u : ValueLine K q) : ModelResidue M :=
  residuePart (u.val / s)

/-- Scaling `c ↦ s * residueRV c` into `L_q` from any generator `s ∈ q^♯`. -/
def valueLineScale (K : KummerGround M) (q : ℚ) (s : CanonicalRV.RVSort M)
    (hs : Values.vrv s = (rationalValue K q).val) (c : ModelResidue M) : ValueLine K q :=
  ⟨s * residueRV c, by
    by_cases hc : c = 0
    · left; simp [hc]
    · right
      rw [RVOperations.vrv_mul, hs, vrv_residueRV_of_ne_zero hc, mul_one]⟩

theorem valueLineScale_coord (K : KummerGround M) (q : ℚ) (s : CanonicalRV.RVSort M)
    (hs : Values.vrv s = (rationalValue K q).val) (u : ValueLine K q) :
    valueLineScale K q s hs (valueLineCoord K q s u) = u := by
  apply Subtype.ext
  change s * residueRV (residuePart (u.val / s)) = u.val
  rw [residueRV_part (valueLine_ratio_inK K q u hs), mul_comm,
    div_mul_cancel₀ _ (ne_zero_of_vrv_eq_gamma hs)]

theorem valueLineCoord_scale (K : KummerGround M) (q : ℚ) (s : CanonicalRV.RVSort M)
    (hs : Values.vrv s = (rationalValue K q).val) (c : ModelResidue M) :
    valueLineCoord K q s (valueLineScale K q s hs c) = c := by
  change residuePart (s * residueRV c / s) = c
  rw [mul_div_cancel_left₀ _ (ne_zero_of_vrv_eq_gamma hs), residuePart_residueRV]

/-- Bijection `L_q ≃ K` determined by a nonzero generator `s ∈ q^♯`. -/
def valueLineEquivOfGen (K : KummerGround M) (q : ℚ) (s : CanonicalRV.RVSort M)
    (hs : Values.vrv s = (rationalValue K q).val) : ValueLine K q ≃ ModelResidue M where
  toFun := valueLineCoord K q s
  invFun := valueLineScale K q s hs
  left_inv := valueLineScale_coord K q s hs
  right_inv := valueLineCoord_scale K q s hs

/-- Independence of addition on `L_q` from the choice of generator `s ∈ q^♯`:
`s * residueRV (u/s + w/s)` does not depend on `s ∈ q^♯`. -/
theorem valueLine_add_indep (K : KummerGround M) (q : ℚ)
    {s₁ s₂ : CanonicalRV.RVSort M}
    (hs₁ : Values.vrv s₁ = (rationalValue K q).val)
    (hs₂ : Values.vrv s₂ = (rationalValue K q).val)
    (u w : ValueLine K q) :
    s₁ * residueRV (residuePart (u.val / s₁) + residuePart (w.val / s₁)) =
      s₂ * residueRV (residuePart (u.val / s₂) + residuePart (w.val / s₂)) := by
  have hs₁0 : s₁ ≠ 0 := ne_zero_of_vrv_eq_gamma hs₁
  have hs₂0 : s₂ ≠ 0 := ne_zero_of_vrv_eq_gamma hs₂
  have hratK : ValuedModelMap.inK (s₂ / s₁) := residue_ratio_inK (hs₂.trans hs₁.symm)
  set c : ModelResidue M := residuePart (s₂ / s₁)
  have hc : residueRV c = s₂ / s₁ := residueRV_part hratK
  have hs₂eq : s₂ = s₁ * residueRV c := by
    rw [hc, mul_comm, div_mul_cancel₀ _ hs₁0]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, residueRV_zero, mul_zero] at hs₂eq
    exact hs₂0 hs₂eq
  have hdiv : ∀ z : ValueLine K q, residuePart (z.val / s₁) = c * residuePart (z.val / s₂) := by
    intro z
    apply residueRV_injective
    rw [residueRV_mul, residueRV_part (valueLine_ratio_inK K q z hs₁),
      residueRV_part (valueLine_ratio_inK K q z hs₂), hc, mul_comm (s₂ / s₁),
      div_mul_div_cancel₀ hs₂0]
  rw [hdiv u, hdiv w, ← mul_add, residueRV_mul, ← mul_assoc, ← hs₂eq]

/-- Independence of negation on `L_q` from the choice of generator `s ∈ q^♯`. -/
theorem valueLine_neg_indep (K : KummerGround M) (q : ℚ)
    {s₁ s₂ : CanonicalRV.RVSort M}
    (hs₁ : Values.vrv s₁ = (rationalValue K q).val)
    (hs₂ : Values.vrv s₂ = (rationalValue K q).val)
    (u : ValueLine K q) :
    s₁ * residueRV (-(residuePart (u.val / s₁))) =
      s₂ * residueRV (-(residuePart (u.val / s₂))) := by
  have hs₁0 : s₁ ≠ 0 := ne_zero_of_vrv_eq_gamma hs₁
  have hs₂0 : s₂ ≠ 0 := ne_zero_of_vrv_eq_gamma hs₂
  calc
    s₁ * residueRV (-(residuePart (u.val / s₁)))
        = s₁ * residueRV ((-1 : ModelResidue M) * residuePart (u.val / s₁)) := by rw [neg_one_mul]
    _ = residueRV (-1 : ModelResidue M) * (s₁ * residueRV (residuePart (u.val / s₁))) := by
        rw [residueRV_mul]; ac_rfl
    _ = residueRV (-1 : ModelResidue M) * u.val := by
        rw [residueRV_part (valueLine_ratio_inK K q u hs₁), mul_comm s₁, div_mul_cancel₀ _ hs₁0]
    _ = residueRV (-1 : ModelResidue M) * (s₂ * residueRV (residuePart (u.val / s₂))) := by
        rw [residueRV_part (valueLine_ratio_inK K q u hs₂), mul_comm s₂, div_mul_cancel₀ _ hs₂0]
    _ = s₂ * residueRV ((-1 : ModelResidue M) * residuePart (u.val / s₂)) := by
        rw [residueRV_mul]; ac_rfl
    _ = s₂ * residueRV (-(residuePart (u.val / s₂))) := by rw [neg_one_mul]

/-- Chosen witness generator in `q^♯` used only to define the canonical vector-space operations
on `ValueLine K q` (which are proved independent of the witness above). -/
def chosenValueLineGen (K : KummerGround M) (q : ℚ) : CanonicalRV.RVSort M :=
  Classical.choose (exists_valueLine_generator K q)

theorem chosenValueLineGen_vrv (K : KummerGround M) (q : ℚ) :
    Values.vrv (chosenValueLineGen K q) = (rationalValue K q).val :=
  Classical.choose_spec (exists_valueLine_generator K q)

end Kummer

/-- Canonical addition on the residue line `L_q = q^♯ ⊎ {0_q}` (the `RV` partial addition on `q^♯`
extended by `0_q`, independent of any choice of generator in `q^♯`). -/
instance ValueLine.instAdd (K : KummerGround M) (q : ℚ) : Add (ValueLine K q) where
  add u w :=
    Kummer.valueLineScale K q (Kummer.chosenValueLineGen K q) (Kummer.chosenValueLineGen_vrv K q)
      (Kummer.valueLineCoord K q (Kummer.chosenValueLineGen K q) u +
        Kummer.valueLineCoord K q (Kummer.chosenValueLineGen K q) w)

/-- Canonical negation on `L_q`: multiplication by `residueRV (-1)`. -/
instance ValueLine.instNeg (K : KummerGround M) (q : ℚ) : Neg (ValueLine K q) where
  neg u :=
    Kummer.valueLineScale K q (Kummer.chosenValueLineGen K q) (Kummer.chosenValueLineGen_vrv K q)
      (-(Kummer.valueLineCoord K q (Kummer.chosenValueLineGen K q) u))

/-- Canonical scalar multiplication of `ModelResidue M` on `L_q`: `c • u = residueRV c * u`. -/
instance ValueLine.instSMul (K : KummerGround M) (q : ℚ) : SMul (ModelResidue M) (ValueLine K q) where
  smul c u := ⟨residueRV c * u.val, by
    by_cases hc : c = 0
    · left; simp [hc]
    · rcases u.property with hu0 | huv
      · left; simp [hu0]
      · right; rw [RVOperations.vrv_mul, Kummer.vrv_residueRV_of_ne_zero hc, one_mul, huv]⟩

theorem ValueLine.smul_val (K : KummerGround M) (q : ℚ) (c : ModelResidue M) (u : ValueLine K q) :
    (c • u).val = residueRV c * u.val := rfl

/-- For ANY generator `s ∈ q^♯`, `valueLineCoord` intertwines addition on `L_q` with addition in
the residue field `K`. -/
theorem ValueLine.add_val_of_gen (K : KummerGround M) (q : ℚ)
    {s : CanonicalRV.RVSort M} (hs : Values.vrv s = (rationalValue K q).val)
    (u w : ValueLine K q) :
    (u + w).val = s * residueRV (residuePart (u.val / s) + residuePart (w.val / s)) :=
  Kummer.valueLine_add_indep K q (Kummer.chosenValueLineGen_vrv K q) hs u w

theorem ValueLine.neg_val_of_gen (K : KummerGround M) (q : ℚ)
    {s : CanonicalRV.RVSort M} (hs : Values.vrv s = (rationalValue K q).val)
    (u : ValueLine K q) :
    (-u).val = s * residueRV (-(residuePart (u.val / s))) :=
  Kummer.valueLine_neg_indep K q (Kummer.chosenValueLineGen_vrv K q) hs u

theorem ValueLine.coord_add (K : KummerGround M) (q : ℚ)
    {s : CanonicalRV.RVSort M} (hs : Values.vrv s = (rationalValue K q).val)
    (u w : ValueLine K q) :
    residuePart ((u + w).val / s) = residuePart (u.val / s) + residuePart (w.val / s) := by
  rw [ValueLine.add_val_of_gen K q hs u w,
    mul_div_cancel_left₀ _ (Kummer.ne_zero_of_vrv_eq_gamma hs), residuePart_residueRV]

theorem ValueLine.coord_neg (K : KummerGround M) (q : ℚ)
    {s : CanonicalRV.RVSort M} (hs : Values.vrv s = (rationalValue K q).val)
    (u : ValueLine K q) :
    residuePart ((-u).val / s) = -(residuePart (u.val / s)) := by
  rw [ValueLine.neg_val_of_gen K q hs u,
    mul_div_cancel_left₀ _ (Kummer.ne_zero_of_vrv_eq_gamma hs), residuePart_residueRV]

theorem ValueLine.coord_zero (K : KummerGround M) (q : ℚ) (s : CanonicalRV.RVSort M) :
    residuePart ((0 : ValueLine K q).val / s) = 0 := by
  change residuePart ((0 : CanonicalRV.RVSort M) / s) = 0
  rw [zero_div, residuePart_zero]

theorem ValueLine.coord_smul (K : KummerGround M) (q : ℚ)
    {s : CanonicalRV.RVSort M} (hs : Values.vrv s = (rationalValue K q).val)
    (c : ModelResidue M) (u : ValueLine K q) :
    residuePart ((c • u).val / s) = c * residuePart (u.val / s) := by
  apply residueRV_injective
  have hK : ValuedModelMap.inK ((c • u).val / s) := Kummer.valueLine_ratio_inK K q (c • u) hs
  rw [residueRV_part hK, residueRV_mul, residueRV_part (Kummer.valueLine_ratio_inK K q u hs),
    ValueLine.smul_val, mul_div_assoc]

/-- Canonical abelian group structure on the residue line `L_q = q^♯ ⊎ {0_q}`. -/
instance ValueLine.instAddCommGroup (K : KummerGround M) (q : ℚ) :
    AddCommGroup (ValueLine K q) := by
  let s := Kummer.chosenValueLineGen K q
  let hs := Kummer.chosenValueLineGen_vrv K q
  let e := Kummer.valueLineEquivOfGen K q s hs
  have h_inj : Function.Injective e := e.injective
  have h_zero : e 0 = 0 := ValueLine.coord_zero K q s
  have h_add : ∀ u w, e (u + w) = e u + e w := ValueLine.coord_add K q hs
  have h_neg : ∀ u, e (-u) = -e u := ValueLine.coord_neg K q hs
  refine
    { add_assoc := fun a b c => h_inj (by simp only [h_add, add_assoc])
      zero_add := fun a => h_inj (by simp only [h_add, h_zero, zero_add])
      add_zero := fun a => h_inj (by simp only [h_add, h_zero, add_zero])
      add_comm := fun a b => h_inj (by simp only [h_add, add_comm])
      neg_add_cancel := fun a => h_inj (by simp only [h_add, h_neg, h_zero, neg_add_cancel])
      nsmul := nsmulRec
      zsmul := zsmulRec }

/-- Canonical `ModelResidue M`-vector space structure on the residue line `L_q = q^♯ ⊎ {0_q}`. -/
instance ValueLine.instModule (K : KummerGround M) (q : ℚ) :
    Module (ModelResidue M) (ValueLine K q) := by
  let s := Kummer.chosenValueLineGen K q
  let hs := Kummer.chosenValueLineGen_vrv K q
  let e := Kummer.valueLineEquivOfGen K q s hs
  have h_inj : Function.Injective e := e.injective
  have h_zero : e 0 = 0 := ValueLine.coord_zero K q s
  have h_add : ∀ u w, e (u + w) = e u + e w := ValueLine.coord_add K q hs
  have h_smul : ∀ c u, e (c • u) = c * e u := ValueLine.coord_smul K q hs
  refine
    { one_smul := fun u => h_inj (by simp only [h_smul, one_mul])
      mul_smul := fun c d u => h_inj (by simp only [h_smul, mul_assoc])
      smul_zero := fun c => h_inj (by simp only [h_smul, h_zero, mul_zero])
      smul_add := fun c u w => h_inj (by simp only [h_smul, h_add, mul_add])
      add_smul := fun c d u => h_inj (by simp only [h_smul, h_add, add_mul])
      zero_smul := fun u => h_inj (by simp only [h_smul, h_zero, zero_mul]) }

/-- Any nonzero generator `s ∈ q^♯` induces a `ModelResidue M`-linear equivalence `L_q ≃ₗ[K] K`. -/
def ValueLine.linearEquivOfGen (K : KummerGround M) (q : ℚ)
    (s : CanonicalRV.RVSort M) (hs : Values.vrv s = (rationalValue K q).val) :
    ValueLine K q ≃ₗ[ModelResidue M] ModelResidue M where
  toEquiv := Kummer.valueLineEquivOfGen K q s hs
  map_add' := ValueLine.coord_add K q hs
  map_smul' := ValueLine.coord_smul K q hs

/-- States that for every `q : ℚ`, the residue line `ValueLine K q` (`L_q = q^♯ ⊎ {0_q}`) has
dimension `1` as a vector space over the residue field `ModelResidue M`. -/
theorem ValueLine.finrank_eq_one (K : KummerGround M) (q : ℚ) :
    Module.finrank (ModelResidue M) (ValueLine K q) = 1 := by
  rw [(ValueLine.linearEquivOfGen K q (Kummer.chosenValueLineGen K q)
    (Kummer.chosenValueLineGen_vrv K q)).finrank_eq]
  exact Module.finrank_self (ModelResidue M)

/-- The product of residue lines `∏_{j=1}^n L_{a_j/N}` as a type (vector space over
`ModelResidue M`). -/
abbrev ValueLineProduct (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) : Type :=
  ∀ j : Fin n, ValueLine K ((a j : ℚ) / (N : ℕ))

/-- The product of residue lines `∏_{j=1}^n L_{a_j/N}` as a subset of `Fin n → RVSort M`. -/
def valueLineProductSet (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    Set (Fin n → CanonicalRV.RVSort M) :=
  {u | ∀ j : Fin n, u j ∈ valueLineSet K ((a j : ℚ) / (N : ℕ))}

/-- Canonical bijection between the product type `ValueLineProduct K N a` and its ambient carrier
`valueLineProductSet K N a ⊆ Fin n → RVSort M`. -/
def valueLineProductEquiv (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    ValueLineProduct K N a ≃ valueLineProductSet K N a where
  toFun u := ⟨fun j => (u j).val, fun j => (u j).property⟩
  invFun u j := ⟨u.val j, u.property j⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each residue line `L_q` (embedded in `rawRVSpace 1`) is `S`-definable. -/
theorem valueLineSet_definable (K : KummerGround M) (q : ℚ) :
    (rawRVSpace (M := M) 1).Definable (K.S : Set M)
      {u : Fin 1 → CanonicalRV.RVSort M | u 0 ∈ valueLineSet K q} := by
  have h0 := Kummer.rawRV_coord_zero_definable (K.S : Set M) (0 : Fin 1)
  have hq := Kummer.rawRV_coord_gamma_definable K.toPaperGround (0 : Fin 1)
    (rationalValue K q) (rationalValue_definable_rat K q)
  exact Space.Definable.union (rawRVSpace (M := M) 1) h0 hq

/-- Every finite product of residue lines `∏_{j=1}^n L_{a_j/N}` is `S`-definable in `rawRVSpace n`
(and hence `K.B_Γ`-definable). -/
theorem valueLineProductSet_definable (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) :
    (rawRVSpace (M := M) n).Definable (K.S : Set M) (valueLineProductSet K N a) := by
  have hi (j : Fin n) : (rawRVSpace (M := M) n).Definable (K.S : Set M)
      {u : Fin n → CanonicalRV.RVSort M | u j ∈ valueLineSet K ((a j : ℚ) / (N : ℕ))} :=
    Space.Definable.union (rawRVSpace (M := M) n)
      (Kummer.rawRV_coord_zero_definable (K.S : Set M) j)
      (Kummer.rawRV_coord_gamma_definable K.toPaperGround j
        (rationalValue K ((a j : ℚ) / (N : ℕ))) (rationalValue_definable K (a j) N))
  have h := Kummer.space_definable_iInter hi
  convert h using 1
  ext u
  simp [valueLineProductSet]

/-! #### Decomposition of `RES` objects into definable subsets of products `∏_{j=1}^n L_{a_j/N}` -/

/-- General definable-set decomposition in `K : KummerGround M`: every `K.B_Γ`-definable subset
`A ⊆ RV^n` whose coordinatewise valuation image is finite can be partitioned into finitely many
pairwise-disjoint `K.B_Γ`-definable (equivalently `S`-definable) pieces `pieces i`, each lying in
`valueLineProductSet K (N i) (a i)` for some `N i : ℕ+` and `a i : Fin n → ℤ`. -/
theorem finiteValueImage_disjoint_union_valueLineProducts (K : KummerGround M) {n : ℕ}
    (A : GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) n))
    (hfin : ((fun t : Fin n → CanonicalRV.RVSort M => fun i => Values.vrv (t i)) '' A.carrier).Finite) :
    ∃ (I : Type) (_ : Fintype I) (N : I → ℕ+) (a : I → Fin n → ℤ)
      (pieces : I → GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) n)),
      (∀ i, (pieces i).carrier ⊆ valueLineProductSet K (N i) (a i)) ∧
      Pairwise (fun i j => Disjoint (pieces i).carrier (pieces j).carrier) ∧
      A.carrier = ⋃ i, (pieces i).carrier := by
  let Areal : DefSet (rawRVSpace (M := M) n) (K.S : Set M) :=
    Kummer.toRealDefSet K.toPaperGround A
  let V : Set (Fin n → Values.GammaTop (M := M)) :=
    (fun t : Fin n → CanonicalRV.RVSort M => fun i => Values.vrv (t i)) '' A.carrier
  let _ : Fintype V := hfin.fintype
  -- Every nonzero coordinate value of any pattern `p ∈ V` is `S`-definable, hence rational.
  have hcoord_rat : ∀ (p : V) (j : Fin n),
      p.val j = 0 ∨ ∃ q : ℚ, p.val j = (rationalValue K q).val := by
    intro p j
    by_cases hp0 : p.val j = 0
    · exact Or.inl hp0
    · right
      let γ : Values.Gamma (M := M) := ⟨p.val j, fun h => hp0 (h.trans Values.infinity_eq_zero)⟩
      let Fj : Set (Values.Gamma (M := M)) :=
        {δ | ∃ a ∈ Areal.carrier, Values.vrv (a j) = δ.val}
      have hFj_fin : Fj.Finite := by
        have hsub : Subtype.val '' Fj ⊆ (fun f : Fin n → Values.GammaTop (M := M) => f j) '' V := by
          rintro _ ⟨δ, ⟨a, haA, hav⟩, rfl⟩
          exact ⟨fun i => Values.vrv (a i), ⟨a, haA, rfl⟩, hav⟩
        have himg_fin : (Subtype.val '' Fj).Finite := (hfin.image _).subset hsub
        exact himg_fin.of_finite_image Subtype.val_injective.injOn
      have hFj_def : GammaDefinableOverBase K.BT (hFj_fin.toFinset : Set (Values.Gamma (M := M))) := by
        rw [hFj_fin.coe_toFinset]
        exact Kummer.rvCoordinateGammaSet_definable K.toPaperGround Areal j
      have hγ_mem : γ ∈ hFj_fin.toFinset := by
        rw [hFj_fin.mem_toFinset]
        obtain ⟨a, haA, hap⟩ := p.property
        exact ⟨a, haA, congrFun hap j⟩
      have hγ_def : GammaDefinableClosureAtBase K.BT γ :=
        gamma_finset_element_definable_base K.BT hFj_fin.toFinset hFj_def γ hγ_mem
      obtain ⟨q, hq⟩ := (gammaDefinable_iff_exists_rat K γ).mp hγ_def
      exact ⟨q, congrArg Subtype.val hq⟩
  -- Choose rational tuple `q_p` for each pattern `p ∈ V` (with `0` at zero coordinates),
  -- then choose a common denominator `N p` and integer numerators `a p`.
  let qPat : V → Fin n → ℚ := fun p j =>
    if h : ∃ q : ℚ, p.val j = (rationalValue K q).val then Classical.choose h else 0
  have hqPat : ∀ (p : V) (j : Fin n),
      p.val j = 0 ∨ p.val j = (rationalValue K (qPat p j)).val := by
    intro p j
    rcases hcoord_rat p j with h0 | hex
    · exact Or.inl h0
    · right
      dsimp only [qPat]
      split_ifs
      exact Classical.choose_spec hex
  let N : V → ℕ+ := fun p => Classical.choose (Kummer.exists_common_denominator (qPat p))
  let a : V → Fin n → ℤ := fun p =>
    Classical.choose (Classical.choose_spec (Kummer.exists_common_denominator (qPat p)))
  have hNa : ∀ (p : V) (j : Fin n), qPat p j = (a p j : ℚ) / (N p : ℕ) := fun p =>
    Classical.choose_spec (Classical.choose_spec (Kummer.exists_common_denominator (qPat p)))
  -- Each pattern slice `{t ∈ A | ∀ j, vrv (t j) = p j}` is definable over `K.S` (hence `K.B_Γ`).
  have hslice_def : ∀ p : V,
      GammaGroundDefinable K.hc K.B_Γ (rawRVSpace (M := M) n)
        {t : Fin n → CanonicalRV.RVSort M | t ∈ A.carrier ∧ ∀ j, Values.vrv (t j) = p.val j} := by
    intro p
    rw [Kummer.gammaGroundDefinable_B_Γ_iff_real K.toPaperGround]
    have hcoord_def : ∀ j : Fin n,
        (rawRVSpace (M := M) n).Definable (K.S : Set M)
          {t : Fin n → CanonicalRV.RVSort M | Values.vrv (t j) = p.val j} := by
      intro j
      rcases hqPat p j with hp0 | hpq
      · convert Kummer.rawRV_coord_zero_definable (K.S : Set M) j using 1
        ext t
        simp only [hp0, Kummer.vrv_eq_zero_iff]
      · rw [hpq]
        exact Kummer.rawRV_coord_gamma_definable K.toPaperGround j
          (rationalValue K (qPat p j)) (rationalValue_definable_rat K (qPat p j))
    have hall := Kummer.space_definable_iInter hcoord_def
    convert Space.Definable.inter (rawRVSpace (M := M) n) Areal.definable hall using 1
    ext t
    simp only [Areal, Kummer.toRealDefSet, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  let pieces : V → GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) n) := fun p =>
    ⟨{t | t ∈ A.carrier ∧ ∀ j, Values.vrv (t j) = p.val j}, hslice_def p⟩
  refine ⟨V, inferInstance, N, a, pieces, ?_, ?_, ?_⟩
  · intro p t ht j
    rcases hqPat p j with hp0 | hpq
    · left
      exact (Kummer.vrv_eq_zero_iff (t j)).mp ((ht.2 j).trans hp0)
    · right
      rw [ht.2 j, hpq, hNa p j]
  · intro p₁ p₂ hne
    apply Set.disjoint_left.mpr
    intro t ht₁ ht₂
    apply hne
    apply Subtype.ext
    funext j
    exact (ht₁.2 j).symm.trans (ht₂.2 j)
  · ext t
    simp only [Set.mem_iUnion]
    constructor
    · intro htA
      refine ⟨⟨fun j => Values.vrv (t j), ⟨t, htA, rfl⟩⟩, htA, fun _ => rfl⟩
    · rintro ⟨p, htA, _⟩
      exact htA

/-- Decomposes any object `U : GammaGroundRESObject K.hc K.B_Γ k` of `RES[k]` in
`K : KummerGround M` into finitely many pairwise-disjoint `K.B_Γ`-definable subsets
`pieces i` contained in `valueLineProductSet K (N i) (a i)` (`∏_{j=1}^n L_{a_{i,j}/N_i}` with
`N i : ℕ+` and `a i : Fin U.obj.arity → ℤ`), so that the restricted `RES[k]` subobjects
`U.restrict (pieces i) _` sum to `gammaGroundRESClass U` in `K₊RES[k]`. -/
theorem res_finite_disjoint_union_valueLineProducts (K : KummerGround M) {k : ℕ}
    (U : GammaGroundRESObject K.hc K.B_Γ k) :
    ∃ (I : Type) (_ : Fintype I) (N : I → ℕ+) (a : I → Fin U.obj.arity → ℤ)
      (pieces : I → GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) U.obj.arity))
      (hdom : ∀ i, (pieces i).carrier ⊆ U.obj.domain.carrier),
      (∀ i, (pieces i).carrier ⊆ valueLineProductSet K (N i) (a i)) ∧
      Pairwise (fun i j => Disjoint (pieces i).carrier (pieces j).carrier) ∧
      U.obj.domain.carrier = ⋃ i, (pieces i).carrier ∧
      gammaGroundRESClass U =
        ∑ i : I, gammaGroundRESClass (U.restrict (pieces i) (hdom i)) := by
  obtain ⟨I, hfinI, N, a, pieces, hsub, hdisj, hcov⟩ :=
    finiteValueImage_disjoint_union_valueLineProducts K U.obj.domain U.property
  have hdom : ∀ i, (pieces i).carrier ⊆ U.obj.domain.carrier := fun i x hx => by
    rw [hcov]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  refine ⟨I, hfinI, N, a, pieces, hdom, hsub, hdisj, hcov, ?_⟩
  exact Kummer.gammaGroundRESClass_finite_partition U pieces (fun i j hij => hdisj hij)
    (fun x => by rw [hcov, Set.mem_iUnion])

/-- Strengthened common-level form of `res_finite_disjoint_union_valueLineProducts`: a single
common denominator `N : ℕ+` works simultaneously for all pieces in the finite disjoint union. -/
theorem res_finite_disjoint_union_valueLineProducts_commonLevel (K : KummerGround M) {k : ℕ}
    (U : GammaGroundRESObject K.hc K.B_Γ k) :
    ∃ (I : Type) (_ : Fintype I) (N : ℕ+) (a : I → Fin U.obj.arity → ℤ)
      (pieces : I → GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) U.obj.arity)),
      (∀ i, (pieces i).carrier ⊆ valueLineProductSet K N (a i)) ∧
      Pairwise (fun i j => Disjoint (pieces i).carrier (pieces j).carrier) ∧
      U.obj.domain.carrier = ⋃ i, (pieces i).carrier := by
  obtain ⟨I, hfinI, N_i, a_i, pieces, _, hsub, hdisj, hcov, _⟩ :=
    res_finite_disjoint_union_valueLineProducts K U
  let Nnat : ℕ := ∏ i : I, (N_i i : ℕ)
  have hNpos : 0 < Nnat := Finset.prod_pos (fun i _ => (N_i i).pos)
  let N : ℕ+ := ⟨Nnat, hNpos⟩
  let a : I → Fin U.obj.arity → ℤ := fun i j => a_i i j * Int.ofNat (Nnat / (N_i i : ℕ))
  refine ⟨I, hfinI, N, a, pieces, ?_, hdisj, hcov⟩
  intro i u hu j
  have hrat : ((a i j : ℚ) / (N : ℕ)) = ((a_i i j : ℚ) / (N_i i : ℕ)) := by
    have hdvd : (N_i i : ℕ) ∣ Nnat :=
      Finset.dvd_prod_of_mem (fun l => (N_i l : ℕ)) (Finset.mem_univ i)
    have hmul : ((Nnat / (N_i i : ℕ) : ℕ) : ℚ) * ((N_i i : ℕ) : ℚ) = (Nnat : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hNi0 : ((N_i i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (N_i i).ne_zero
    have hN0 : (Nnat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    change (((a_i i j * Int.ofNat (Nnat / (N_i i : ℕ)) : ℤ) : ℚ) / (Nnat : ℚ)) = _
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
    rw [div_eq_div_iff hN0 hNi0, mul_assoc, hmul]
  simpa only [hrat] using hsub i hu j

end RationalValuesAndLines

/-! ### Part 2: Definition 2.13 (Kummer coordinates at full `KummerGround` generality) -/

section Definition213

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- **Definition 2.13** (first sentence).

Defines the subtype of `N`-th roots of `K.rvUniformizer` in `CanonicalRV.RVSort M`, formalized in
`K : KummerGround M` for any `N : ℕ+`. -/
def KummerRootTorsor (K : KummerGround M) (N : ℕ+) : Type :=
  {r : CanonicalRV.RVSort M // r ^ (N : ℕ) = K.rvUniformizer}

/-- Every `r ∈ T_N` is nonzero in `RV`. -/
theorem kummerRootTorsor_ne_zero (K : KummerGround M) (N : ℕ+) (r : KummerRootTorsor K N) :
    r.val ≠ 0 := by
  intro h0
  have h := r.property
  rw [h0, zero_pow N.ne_zero] at h
  exact K.rvUniformizer_ne_zero h.symm

/-- Every `r ∈ T_N` has value `1/N` (i.e., `rationalValue K (1 / N)`). -/
theorem kummerRootTorsor_vrv (K : KummerGround M) (N : ℕ+) (r : KummerRootTorsor K N) :
    Values.vrv r.val = (rationalValue K ((1 : ℚ) / (N : ℕ))).val := by
  have hr0 : r.val ≠ 0 := kummerRootTorsor_ne_zero K N r
  have hrv0 : Values.vrv r.val ≠ Values.infinity := by
    rw [Values.infinity_eq_zero]
    exact (Kummer.vrv_ne_zero_iff r.val).mpr hr0
  let γ : Values.Gamma (M := M) := ⟨Values.vrv r.val, hrv0⟩
  have hpow : γ ^ (N : ℕ) = K.tGamma ^ (1 : ℤ) := by
    apply Subtype.ext
    rw [zpow_one, Kummer.gamma_val_pow]
    change Values.vrv r.val ^ (N : ℕ) = K.tGamma.val
    rw [← Kummer.vrv_pow, r.property, K.vrv_rvUniformizer]
  have heq : γ = rationalValue K (((1 : ℤ) : ℚ) / (N : ℕ)) :=
    (rationalValue_spec K 1 N γ).mp hpow
  simpa only [Int.cast_one] using congrArg Subtype.val heq

/-- For `r ∈ T_N` and `a : ℤ`, `r^a` is nonzero and has value `a / N`. -/
theorem kummerRootTorsor_zpow_ne_zero (K : KummerGround M) (N : ℕ+)
    (r : KummerRootTorsor K N) (a : ℤ) : r.val ^ a ≠ 0 :=
  zpow_ne_zero a (kummerRootTorsor_ne_zero K N r)

theorem kummerRootTorsor_zpow_vrv (K : KummerGround M) (N : ℕ+)
    (r : KummerRootTorsor K N) (a : ℤ) :
    Values.vrv (r.val ^ a) = (rationalValue K ((a : ℚ) / (N : ℕ))).val := by
  rw [Kummer.vrv_zpow, kummerRootTorsor_vrv K N r, ← Kummer.gamma_val_zpow,
    ← rationalValue_zsmul]
  congr 2
  ring

/-- `T_N` is nonempty (using algebraic closedness of the ambient valued field `VF M`). -/
theorem kummerRootTorsor_nonempty (K : KummerGround M) (N : ℕ+) :
    Nonempty (KummerRootTorsor K N) := by
  let _ : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq K.uniformizer.val N.pos
  refine ⟨⟨CanonicalRV.encodedRv τ, ?_⟩⟩
  change RVOperations.rvHom τ ^ (N : ℕ) = RVOperations.rvHom K.uniformizer.val
  rw [← map_pow, hτ]

/-- The multiplication action of `μ_N = rootsOfUnity N (ModelResidue M)` on `T_N`:
`ζ • r = residueRV ζ * r`. -/
instance kummerRootTorsorMulAction (K : KummerGround M) (N : ℕ+) :
    MulAction (rootsOfUnity (N : ℕ) (ModelResidue M)) (KummerRootTorsor K N) where
  smul ζ r :=
    ⟨residueRV (ζ.val : ModelResidue M) * r.val, by
      rw [mul_pow, ← Kummer.residueRV_pow]
      have h1 : (ζ.val : ModelResidue M) ^ (N : ℕ) = 1 :=
        (mem_rootsOfUnity' (N : ℕ) ζ.val).mp ζ.property
      rw [h1, residueRV_one, one_mul, r.property]⟩
  one_smul r := by
    apply Subtype.ext
    change residueRV (1 : ModelResidue M) * r.val = r.val
    rw [residueRV_one, one_mul]
  mul_smul ζ ξ r := by
    apply Subtype.ext
    change residueRV ((ζ.val : ModelResidue M) * (ξ.val : ModelResidue M)) * r.val =
      residueRV (ζ.val : ModelResidue M) * (residueRV (ξ.val : ModelResidue M) * r.val)
    rw [residueRV_mul, mul_assoc]

@[simp] theorem kummerRootTorsor_smul_val (K : KummerGround M) (N : ℕ+)
    (ζ : rootsOfUnity (N : ℕ) (ModelResidue M)) (r : KummerRootTorsor K N) :
    (ζ • r).val = residueRV (ζ.val : ModelResidue M) * r.val := rfl

/-- **Definition 2.13** (first sentence).

`T_N` is nonempty and for any `r, s ∈ T_N` there exists a unique `ζ ∈ μ_N(K)` with `ζ • r = s`. -/
theorem kummerRootTorsor_simply_transitive (K : KummerGround M) (N : ℕ+) :
    Nonempty (KummerRootTorsor K N) ∧
      ∀ r s : KummerRootTorsor K N,
        ∃! ζ : rootsOfUnity (N : ℕ) (ModelResidue M), ζ • r = s := by
  refine ⟨kummerRootTorsor_nonempty K N, fun r s => ?_⟩
  have hr0 : r.val ≠ 0 := kummerRootTorsor_ne_zero K N r
  have hs0 : s.val ≠ 0 := kummerRootTorsor_ne_zero K N s
  have hK : ValuedModelMap.inK (s.val / r.val) :=
    residue_ratio_inK ((kummerRootTorsor_vrv K N s).trans (kummerRootTorsor_vrv K N r).symm)
  let c : ModelResidue M := residuePart (s.val / r.val)
  have hc : residueRV c = s.val / r.val := residueRV_part hK
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, residueRV_zero] at hc
    exact div_ne_zero hs0 hr0 hc.symm
  let u : (ModelResidue M)ˣ := Units.mk0 c hc0
  have huN : (u : ModelResidue M) ^ (N : ℕ) = 1 := by
    apply residueRV_injective
    rw [Kummer.residueRV_pow, residueRV_one]
    change (residueRV c) ^ (N : ℕ) = 1
    rw [hc, div_pow, s.property, r.property, div_self K.rvUniformizer_ne_zero]
  let ζ : rootsOfUnity (N : ℕ) (ModelResidue M) :=
    ⟨u, (mem_rootsOfUnity' (N : ℕ) u).mpr huN⟩
  refine ⟨ζ, ?_, ?_⟩
  · apply Subtype.ext
    change residueRV c * r.val = s.val
    rw [hc, div_mul_cancel₀ _ hr0]
  · intro ξ hξ
    have hval : residueRV (ξ.val : ModelResidue M) * r.val = s.val := congrArg Subtype.val hξ
    have hrv : residueRV (ξ.val : ModelResidue M) = residueRV c := by
      rw [hc]
      exact eq_div_of_mul_eq hr0 hval
    apply Subtype.ext
    apply Units.ext
    exact residueRV_injective hrv

/-! #### Kummer coordinates `g_r : ∏_{j=1}^n L_{a_j/N} ≃ₗ[K] K^n` -/

/-- **Definition 2.13** (second sentence).

Constructed in `K : KummerGround M` as a `ModelResidue M`-linear equivalence (and hence a
bijection) `ValueLineProduct K N a ≃ₗ[ModelResidue M] (Fin n → ModelResidue M)`. -/
def kummerCoord (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) :
    ValueLineProduct K N a ≃ₗ[ModelResidue M] (Fin n → ModelResidue M) :=
  LinearEquiv.piCongrRight (fun j =>
    ValueLine.linearEquivOfGen K ((a j : ℚ) / (N : ℕ)) (r.val ^ (a j))
      (kummerRootTorsor_zpow_vrv K N r (a j)))

/-- Coordinate formula for `g_r`: `(g_r u) j = residuePart (u_j / r^{a_j})`. -/
@[simp] theorem kummerCoord_apply (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (u : ValueLineProduct K N a) (j : Fin n) :
    kummerCoord K N a r u j = residuePart ((u j).val / r.val ^ (a j)) := rfl

/-- `g_r` sends `0_q` to `0` in each coordinate. -/
theorem kummerCoord_apply_zero (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (u : ValueLineProduct K N a) (j : Fin n)
    (hz : u j = 0) : kummerCoord K N a r u j = 0 := by
  rw [kummerCoord_apply, hz]
  exact ValueLine.coord_zero K ((a j : ℚ) / (N : ℕ)) (r.val ^ (a j))

/-- In `RV`, `residueRV ((g_r u) j) = (u j).val / r^{a_j}` for every `u ∈ ∏_j L_{a_j/N}`. -/
theorem residueRV_kummerCoord_apply (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (u : ValueLineProduct K N a) (j : Fin n) :
    residueRV (kummerCoord K N a r u j) = (u j).val / r.val ^ (a j) :=
  residueRV_part (Kummer.valueLine_ratio_inK K ((a j : ℚ) / (N : ℕ)) (u j)
    (kummerRootTorsor_zpow_vrv K N r (a j)))

/-- Inverse coordinate formula for `g_r⁻¹`: `(g_r⁻¹ x)_j = r^{a_j} * residueRV (x_j)`. -/
@[simp] theorem kummerCoord_symm_apply_val (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (x : Fin n → ModelResidue M) (j : Fin n) :
    ((kummerCoord K N a r).symm x j).val = r.val ^ (a j) * residueRV (x j) := rfl

/-- `g_r : ∏_{j=1}^n L_{a_j/N} → K^n` is a bijection. -/
theorem kummerCoord_bijective (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) : Function.Bijective (kummerCoord K N a r) :=
  (kummerCoord K N a r).bijective

/-- Image `g_r(U) ⊆ K^n` of a subset `U ⊆ Fin n → RVSort M` (intended for `U ⊆ ∏_j L_{a_j/N}`)
under the Kummer coordinate bijection `g_r`. -/
def kummerCoordImage (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (U : Set (Fin n → CanonicalRV.RVSort M)) :
    Set (Fin n → ModelResidue M) :=
  {x | (fun j => r.val ^ (a j) * residueRV (x j)) ∈ U}

/-- For `U ⊆ valueLineProductSet K N a`, `kummerCoordImage K N a r U` is literally the set-theoretic
image `g_r '' U` under the bijection `kummerCoord K N a r`. -/
theorem kummerCoordImage_eq_image (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (U : Set (Fin n → CanonicalRV.RVSort M)) :
    kummerCoordImage K N a r U =
      kummerCoord K N a r '' {u : ValueLineProduct K N a | (fun j => (u j).val) ∈ U} := by
  ext x
  constructor
  · intro hx
    refine ⟨(kummerCoord K N a r).symm x, hx, (kummerCoord K N a r).apply_symm_apply x⟩
  · rintro ⟨u, hu, rfl⟩
    change (fun j => r.val ^ (a j) * residueRV (kummerCoord K N a r u j)) ∈ U
    have he : (fun j => r.val ^ (a j) * residueRV (kummerCoord K N a r u j)) =
        fun j => (u j).val := by
      funext j
      rw [residueRV_kummerCoord_apply, mul_comm,
        div_mul_cancel₀ _ (kummerRootTorsor_zpow_ne_zero K N r (a j))]
    rw [he]
    exact hu

/-! #### Constructibility of `g_r(U)` (both over `k(S)` and over `K = ModelResidue M`) -/

namespace Kummer

/-- Coefficient context obtained by adjoining integer powers of a Kummer root `r ∈ T_N` to `K.S`.
Its residue subfield is still `residueParameterField K.S`, because `r^k` has value in `Γ(S)` iff
`N ∣ k`, in which case `r^k = rv(t)^{k/N} ∈ K.S`. -/
def kummerCoefficientContext (K : KummerGround M) (N : ℕ+) (r : KummerRootTorsor K N) :
    CoefficientContext M where
  field := residueParameterField K.S
  coefficients := {c | ∃ b : CanonicalRV.RVSort M, b.val ∈ K.S ∧ ∃ k : ℤ, c = b * r.val ^ k}
  zero_mem := ⟨0, by rw [RVOperations.zero_val]; exact SubstructureRVGroup.rvZero_mem K.S,
    0, by simp⟩
  one_mem := ⟨1, by rw [RVOperations.one_val]; exact SubstructureRVGroup.rvOne_mem K.S,
    0, by simp⟩
  mul_mem := by
    rintro c₁ c₂ ⟨b₁, hb₁, k₁, rfl⟩ ⟨b₂, hb₂, k₂, rfl⟩
    refine ⟨b₁ * b₂, rv_mul_mem_base K.S hb₁ hb₂, k₁ + k₂, ?_⟩
    rw [zpow_add₀ (kummerRootTorsor_ne_zero K N r)]
    ac_rfl
  inv_mem := by
    rintro c ⟨b, hb, k, rfl⟩
    refine ⟨b⁻¹, rv_inv_mem_base K.S hb, -k, ?_⟩
    rw [mul_inv, zpow_neg]
  residuePart_mem := by
    rintro c ⟨b, hb, k, rfl⟩
    by_cases hK : ValuedModelMap.inK (b * r.val ^ k)
    · by_cases hc0 : b * r.val ^ k = 0
      · rw [hc0, residuePart_zero]
        exact (residueParameterField K.S).zero_mem
      · have hb0 : b ≠ 0 := left_ne_zero_of_mul hc0
        have hv1 : Values.vrv (b * r.val ^ k) = 1 :=
          (vrv_eq_one_iff_inK_ne_zero _).mpr ⟨hK, hc0⟩
        have hbRV0 : b.val ≠ iRVZero := fun h => hb0 (Subtype.ext (h.trans RVOperations.zero_val.symm))
        let γb : Values.Gamma (M := M) := Values.gammaOf b hbRV0
        have hγb_mem : γb ∈ K.gamma := by
          let u : RV M := ⟨b, fun h => hbRV0 (congrArg Subtype.val h)⟩
          exact (remark_2_1_point_in_S_rv K.toPaperGround γb).mp ⟨u, rfl, hb⟩
        rw [K.gamma_eq_zpowers] at hγb_mem
        obtain ⟨m, hm⟩ := hγb_mem
        have hvb : Values.vrv b = (rationalValue K (m : ℚ)).val := by
          rw [rationalValue_intCast]
          exact (congrArg Subtype.val hm).symm
        have hsum_val : (rationalValue K ((m : ℚ) + (k : ℚ) / (N : ℕ))).val =
            (rationalValue K 0).val := by
          rw [rationalValue_add, rationalValue_zero, Values.gamma_val_mul, ← hvb,
            ← kummerRootTorsor_zpow_vrv K N r k, ← RVOperations.vrv_mul, hv1, Values.gamma_val_one]
        have hsum0 : (m : ℚ) + (k : ℚ) / (N : ℕ) = 0 :=
          rationalValue_injective K (Subtype.ext hsum_val)
        have hk_eq : k = (-m) * (N : ℕ) := by
          have hN0 : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
          have hq : (k : ℚ) = (-(m : ℚ)) * ((N : ℕ) : ℚ) := by
            have h1 : (k : ℚ) / (N : ℕ) = -(m : ℚ) := eq_neg_of_add_eq_zero_right hsum0
            exact (div_eq_iff hN0).mp h1
          exact_mod_cast hq
        have hrk : r.val ^ k = K.rvUniformizer ^ (-m) := by
          rw [hk_eq, mul_comm, zpow_mul, zpow_natCast, r.property]
        have hcS : (b * r.val ^ k).val ∈ K.S := by
          rw [hrk]
          exact rv_mul_mem_base K.S hb (rv_zpow_mem_base K.S K.rvUniformizer_mem_S (-m))
        exact residuePart_mem K.S (b * r.val ^ k) hcS
    · dsimp only [residuePart]
      split_ifs
      exact (residueParameterField K.S).zero_mem

/-- Term context over `K.S` with Kummer scaling coefficients `s_j = r^{a_j}`. -/
def kummerTermContext (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (p : Parameters (K.S : Set M)) :
    Scoped.TermContext p (fun j => r.val ^ (a j)) where
  vfBase := K.S
  coefficients := kummerCoefficientContext K N r
  vf_parameters i _ := p.mem_base i
  rv_parameters i hi := ⟨⟨p.values i, hi⟩, p.mem_base i, 0, by simp⟩
  rv_of_vf x hx :=
    ⟨CanonicalRV.encodedRv x,
      K.S.fun_mem Fn.rvMap ![x.val] (by intro i; fin_cases i; exact hx),
      0, by simp⟩
  scales j := ⟨1, by rw [RVOperations.one_val]; exact SubstructureRVGroup.rvOne_mem K.S,
    a j, by simp⟩

/-- Pure-ring definability of `g_r(U)` over the base residue field `k(S) = residueParameterField K.S`
for any `S`-definable `U ⊆ RV^n`. -/
theorem kummerCoordImage_pure_definable_base (K : KummerGround M) {n : ℕ} (N : ℕ+)
    (a : Fin n → ℤ) (r : KummerRootTorsor K N)
    (U : DefSet (rawRVSpace (M := M) n) (K.S : Set M)) :
    Relative.Def (residueParameterField K.S) (kummerCoordImage K N a r U.carrier) := by
  let s : Fin n → CanonicalRV.RVSort M := fun j => r.val ^ (a j)
  have hraw : (K.S : Set M).Definable LRV ((rawRVSpace (M := M) n).preimage U.carrier) :=
    U.definable
  have hsorted : ∀ z ∈ (rawRVSpace (M := M) n).preimage U.carrier, ∀ i, iRV (z i) := by
    rintro z ⟨⟨t, rfl⟩, _⟩ i
    exact (t i).property
  obtain ⟨p, φ, hw, he⟩ := raw_definableOver_sorted K.hc (K.S : Set M)
    (fun _ : Fin n => .rv) _ hraw hsorted
  let Q := kummerTermContext K N a r p
  have h := Scoped.formula_definable Q φ hw
  change Relative.Def (residueParameterField K.S) _ at h
  convert h using 1
  ext x
  let t : Fin n → CanonicalRV.RVSort M := fun j => s j * residueRV (x j)
  have hc : residueInputs s x ∈ (rawRVSpace (M := M) n).preimage U.carrier ↔ t ∈ U.carrier := by
    change rvValues t ∈ (rawRVSpace (M := M) n).preimage U.carrier ↔ _
    exact ⟨fun ⟨_, hb⟩ => by simpa only [decode_rvValues] using hb,
      fun hb => ⟨⟨t, rfl⟩, by simpa only [decode_rvValues] using hb⟩⟩
  have hs := Set.ext_iff.mp he (residueInputs s x)
  change (_ ↔ (∀ i, iRV (residueInputs s x i)) ∧ φ.Realize _ _) at hs
  have hproper : ∀ i, iRV (residueInputs s x i) := fun i => (t i).property
  exact hc.symm.trans (hs.trans (and_iff_right hproper))

end Kummer

/-- **Definition 2.13** (third sentence, over the base residue field `k(S)`).

Formalized in full `KummerGround M` generality (applying to both `ℂ((t))` and `ℝ((t))`): for any
`K.B_Γ`-definable (equivalently `S`-definable) `U ⊆ ∏_{j=1}^n L_{a_j/N}`, its Kummer coordinate
image `g_r(U)` is the pullback of a constructible subset of
`PrimeSpectrum (MvPolynomial (Fin n) (residueParameterField K.S))` (over the base residue field
`k(S)`). -/
theorem kummerCoordImage_constructible_over_baseResidue (K : KummerGround M) {n : ℕ}
    (N : ℕ+) (a : Fin n → ℤ) (r : KummerRootTorsor K N)
    (U : GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) n))
    (_hU : U.carrier ⊆ valueLineProductSet K N a) :
    ∃ C : Set (PrimeSpectrum (MvPolynomial (Fin n) (residueParameterField K.S))),
      IsConstructible C ∧ ∀ x : Fin n → ModelResidue M,
        x ∈ kummerCoordImage K N a r U.carrier ↔
          fieldTuplePrime (residueParameterField K.S) x ∈ C := by
  let _ : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  let _ : IsAlgClosed (ModelResidue M) :=
    ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation
  exact field_definable_constructible (residueParameterField K.S) _
    (Kummer.kummerCoordImage_pure_definable_base K N a r
      (Kummer.toRealDefSet K.toPaperGround U))

/-- **Definition 2.13** (third sentence, over the algebraically closed residue field `K`).

Formalized in full `KummerGround M` generality (applying to both `ℂ((t))` and `ℝ((t))`): for any
`K.B_Γ`-definable (equivalently `S`-definable) `U ⊆ ∏_{j=1}^n L_{a_j/N}`, its Kummer coordinate
image `g_r(U)` is constructible in the algebraically closed residue field `K = ModelResidue M`,
i.e., the pullback along `fieldTuplePrime ⊤` of an `IsConstructible` subset of
`PrimeSpectrum (MvPolynomial (Fin n) (⊤ : Subfield (ModelResidue M)))`. -/
theorem kummerCoordImage_constructible (K : KummerGround M) {n : ℕ}
    (N : ℕ+) (a : Fin n → ℤ) (r : KummerRootTorsor K N)
    (U : GammaGroundDefSet K.hc K.B_Γ (rawRVSpace (M := M) n))
    (_hU : U.carrier ⊆ valueLineProductSet K N a) :
    ∃ C : Set (PrimeSpectrum (MvPolynomial (Fin n) (⊤ : Subfield (ModelResidue M)))),
      IsConstructible C ∧ ∀ x : Fin n → ModelResidue M,
        x ∈ kummerCoordImage K N a r U.carrier ↔
          fieldTuplePrime (⊤ : Subfield (ModelResidue M)) x ∈ C := by
  let B : LRV.Substructure M := ⊤
  let Ureal : DefSet (rawRVSpace (M := M) n) (K.S : Set M) :=
    Kummer.toRealDefSet K.toPaperGround U
  let U' : DefSet (rawRVSpace (M := M) n) (residueExtendedBase B ⊤) :=
    ⟨Ureal.carrier, Set.Definable.mono Ureal.definable (fun _ _ => Or.inl trivial)⟩
  let s : Fin n → CanonicalRV.RVSort M := fun j => r.val ^ (a j)
  have hs : ∀ j : Fin n, s j ∈ extendedCoefficients B ⊤ := fun _ =>
    extendedCoefficients_base B ⊤ trivial
  obtain ⟨C, hC, hmem⟩ := normalized_residue_constructible K.hc B ⊤ le_top U' s hs
  refine ⟨C, hC, fun x => ?_⟩
  have hzero : residueZeroPattern s x := fun j hj =>
    (kummerRootTorsor_zpow_ne_zero K N r (a j) hj).elim
  have hx := hmem x
  change (residueScale s x ∈ U.carrier ∧ residueZeroPattern s x) ↔ _ at hx
  rw [and_iff_left hzero] at hx
  exact hx

/-! #### Change of root `r ↦ ζ r` and change of level `N ∣ M` -/

/-- The diagonal linear automorphism `(x_j)_j ↦ (ζ^{-a_j} x_j)_j` on `K^n` appearing in
Definition 2.13. -/
def kummerWeightAuto {n : ℕ} (a : Fin n → ℤ) (ζ : (ModelResidue M)ˣ) :
    (Fin n → ModelResidue M) ≃ₗ[ModelResidue M] (Fin n → ModelResidue M) where
  toFun x j := ((ζ : ModelResidue M) ^ (-a j)) * x j
  invFun x j := ((ζ : ModelResidue M) ^ (a j)) * x j
  left_inv x := by
    funext j
    dsimp only
    rw [← mul_assoc, ← zpow_add₀ ζ.ne_zero, add_neg_cancel, zpow_zero, one_mul]
  right_inv x := by
    funext j
    dsimp only
    rw [← mul_assoc, ← zpow_add₀ ζ.ne_zero, neg_add_cancel, zpow_zero, one_mul]
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem kummerWeightAuto_apply {n : ℕ} (a : Fin n → ℤ) (ζ : (ModelResidue M)ˣ)
    (x : Fin n → ModelResidue M) (j : Fin n) :
    kummerWeightAuto a ζ x j = ((ζ : ModelResidue M) ^ (-a j)) * x j := rfl

/-- **Definition 2.13** (fourth sentence, coordinate form).

States that for any `u : ValueLineProduct K N a`, replacing `r` by `ζ • r` applies
`kummerWeightAuto a ζ.val` to `kummerCoord K N a r u`. -/
theorem kummerCoord_smul (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (ζ : rootsOfUnity (N : ℕ) (ModelResidue M))
    (u : ValueLineProduct K N a) :
    kummerCoord K N a (ζ • r) u = kummerWeightAuto a ζ.val (kummerCoord K N a r u) := by
  funext j
  apply residueRV_injective
  rw [residueRV_kummerCoord_apply, kummerWeightAuto_apply, residueRV_mul,
    residueRV_kummerCoord_apply, Kummer.residueRV_zpow, kummerRootTorsor_smul_val,
    mul_zpow, zpow_neg]
  generalize (u j).val = x
  rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ac_rfl

/-- **Definition 2.13** (fourth sentence, set-image form).

States that replacing `r` by `ζ • r` transforms `kummerCoordImage K N a r U` under the diagonal
linear automorphism `kummerWeightAuto a ζ.val`. -/
theorem kummerCoordImage_smul (K : KummerGround M) {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (ζ : rootsOfUnity (N : ℕ) (ModelResidue M))
    (U : Set (Fin n → CanonicalRV.RVSort M)) :
    kummerCoordImage K N a (ζ • r) U =
      kummerWeightAuto a ζ.val '' kummerCoordImage K N a r U := by
  ext y
  constructor
  · intro hy
    refine ⟨(kummerWeightAuto a ζ.val).symm y, ?_, (kummerWeightAuto a ζ.val).apply_symm_apply y⟩
    change (fun j => r.val ^ (a j) * residueRV ((ζ.val : ModelResidue M) ^ (a j) * y j)) ∈ U
    have he : (fun j => r.val ^ (a j) * residueRV ((ζ.val : ModelResidue M) ^ (a j) * y j)) =
        fun j => (ζ • r).val ^ (a j) * residueRV (y j) := by
      funext j
      rw [kummerRootTorsor_smul_val, mul_zpow, residueRV_mul, Kummer.residueRV_zpow]
      ac_rfl
    rw [he]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    change (fun j => (ζ • r).val ^ (a j) *
      residueRV ((ζ.val : ModelResidue M) ^ (-a j) * x j)) ∈ U
    have he : (fun j => (ζ • r).val ^ (a j) *
        residueRV ((ζ.val : ModelResidue M) ^ (-a j) * x j)) =
        fun j => r.val ^ (a j) * residueRV (x j) := by
      funext j
      rw [kummerRootTorsor_smul_val, mul_zpow, residueRV_mul, Kummer.residueRV_zpow]
      have hcancel : residueRV (ζ.val : ModelResidue M) ^ (a j) *
          residueRV (ζ.val : ModelResidue M) ^ (-a j) = 1 := by
        rw [← zpow_add₀ ((residueRV_ne_zero _).mpr ζ.val.ne_zero), add_neg_cancel, zpow_zero]
      calc
        residueRV (ζ.val : ModelResidue M) ^ (a j) * r.val ^ (a j) *
            (residueRV (ζ.val : ModelResidue M) ^ (-a j) * residueRV (x j))
            = (residueRV (ζ.val : ModelResidue M) ^ (a j) *
                residueRV (ζ.val : ModelResidue M) ^ (-a j)) *
              (r.val ^ (a j) * residueRV (x j)) := by ac_rfl
        _ = r.val ^ (a j) * residueRV (x j) := by rw [hcancel, one_mul]
    rw [he]
    exact hx

/-- When `N ∣ M'`, replacing `(N, a_j)` by `(M', a_j * (M' / N))` leaves every rational value
`a_j / N` unchanged, hence preserves the product of residue lines `∏_{j=1}^n L_{a_j/N}`. -/
theorem valueLineProductSet_change_level (K : KummerGround M) {n : ℕ}
    (N M' : ℕ+) (hdiv : (N : ℕ) ∣ (M' : ℕ)) (a : Fin n → ℤ) :
    valueLineProductSet K M' (fun j => a j * Int.ofNat ((M' : ℕ) / (N : ℕ))) =
      valueLineProductSet K N a := by
  have hrat : ∀ j : Fin n,
      (((a j * Int.ofNat ((M' : ℕ) / (N : ℕ)) : ℤ) : ℚ) / (M' : ℕ)) =
        ((a j : ℚ) / (N : ℕ)) := by
    intro j
    have hmul : (((M' : ℕ) / (N : ℕ) : ℕ) : ℚ) * ((N : ℕ) : ℚ) = ((M' : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    have hN0 : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have hM0 : ((M' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M'.ne_zero
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
    rw [div_eq_div_iff hM0 hN0, mul_assoc, hmul]
  ext u
  simp only [valueLineProductSet, Set.mem_ofPred_eq, hrat]

/-- Canonical identification `ValueLineProduct K N a ≃ ValueLineProduct K M' (a * (M' / N))`
when `N ∣ M'`. -/
def valueLineProductCast (K : KummerGround M) {n : ℕ}
    (N M' : ℕ+) (hdiv : (N : ℕ) ∣ (M' : ℕ)) (a : Fin n → ℤ)
    (u : ValueLineProduct K N a) :
    ValueLineProduct K M' (fun j => a j * Int.ofNat ((M' : ℕ) / (N : ℕ))) :=
  fun j => ⟨(u j).val, by
    have h := Set.ext_iff.mp (valueLineProductSet_change_level K N M' hdiv a)
      (fun i => (u i).val)
    exact (h.mpr (fun i => (u i).property)) j⟩

/-- **Definition 2.13** (fifth sentence).

For `N ∣ M'`, `r ∈ T_N`, and `s ∈ T_{M'}`: `s^{M'/N}` lies in `T_N`, so there exists a unique
`ζ ∈ μ_N(K)` with `ζ • r = s^{M'/N}`, and changing `(N, a, r)` to `(M', a · M'/N, s)` acts on
Kummer coordinates and on every `g_r(U)` by the diagonal linear automorphism
`(x_j)_j ↦ (ζ^{-a_j} x_j)_j` (`kummerWeightAuto a ζ.val`). -/
theorem kummerCoord_change_level (K : KummerGround M) {n : ℕ}
    (N M' : ℕ+) (hdiv : (N : ℕ) ∣ (M' : ℕ)) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (s : KummerRootTorsor K M') :
    let a' : Fin n → ℤ := fun j => a j * Int.ofNat ((M' : ℕ) / (N : ℕ))
    ∃ ζ : rootsOfUnity (N : ℕ) (ModelResidue M),
      (ζ • r).val = s.val ^ ((M' : ℕ) / (N : ℕ)) ∧
      (∀ u : ValueLineProduct K N a,
        kummerCoord K M' a' s (valueLineProductCast K N M' hdiv a u) =
          kummerWeightAuto a ζ.val (kummerCoord K N a r u)) ∧
      (∀ U : Set (Fin n → CanonicalRV.RVSort M),
        kummerCoordImage K M' a' s U =
          kummerWeightAuto a ζ.val '' kummerCoordImage K N a r U) := by
  intro a'
  let d : ℕ := (M' : ℕ) / (N : ℕ)
  have hmul : d * (N : ℕ) = (M' : ℕ) := Nat.div_mul_cancel hdiv
  let sN : KummerRootTorsor K N := ⟨s.val ^ d, by
    rw [← pow_mul, hmul, s.property]⟩
  obtain ⟨ζ, hζ, _⟩ := (kummerRootTorsor_simply_transitive K N).2 r sN
  have hpow : ∀ j : Fin n, s.val ^ (a' j) = (ζ • r).val ^ (a j) := by
    intro j
    have hζv : (ζ • r).val = s.val ^ d := congrArg Subtype.val hζ
    rw [hζv, ← zpow_natCast, ← zpow_mul, mul_comm]
    rfl
  refine ⟨ζ, congrArg Subtype.val hζ, ?_, ?_⟩
  · intro u
    have hcoord : kummerCoord K M' a' s (valueLineProductCast K N M' hdiv a u) =
        kummerCoord K N a (ζ • r) u := by
      funext j
      change residuePart ((u j).val / s.val ^ (a' j)) =
        residuePart ((u j).val / (ζ • r).val ^ (a j))
      rw [hpow j]
    rw [hcoord, kummerCoord_smul]
  · intro U
    have himg : kummerCoordImage K M' a' s U = kummerCoordImage K N a (ζ • r) U := by
      ext x
      change (fun j => s.val ^ (a' j) * residueRV (x j)) ∈ U ↔
        (fun j => (ζ • r).val ^ (a j) * residueRV (x j)) ∈ U
      simp only [hpow]
    rw [himg, kummerCoordImage_smul]

/-- Upper-level form of `kummerCoord_change_level`: because the ambient residue field
`ModelResidue M` is algebraically closed, the diagonal automorphism `(x_j)_j ↦ (ζ^{-a_j} x_j)_j`
with `ζ ∈ μ_N(K)` also has the form `(x_j)_j ↦ (ξ^{-a'_j} x_j)_j` for `ξ ∈ μ_{M'}(K)` and
`a'_j = a_j (M' / N)`. -/
theorem kummerCoord_change_level_upper (K : KummerGround M) {n : ℕ}
    (N M' : ℕ+) (hdiv : (N : ℕ) ∣ (M' : ℕ)) (a : Fin n → ℤ)
    (r : KummerRootTorsor K N) (s : KummerRootTorsor K M') :
    let a' : Fin n → ℤ := fun j => a j * Int.ofNat ((M' : ℕ) / (N : ℕ))
    ∃ ξ : rootsOfUnity (M' : ℕ) (ModelResidue M),
      (∀ u : ValueLineProduct K N a,
        kummerCoord K M' a' s (valueLineProductCast K N M' hdiv a u) =
          kummerWeightAuto a' ξ.val (kummerCoord K N a r u)) ∧
      (∀ U : Set (Fin n → CanonicalRV.RVSort M),
        kummerCoordImage K M' a' s U =
          kummerWeightAuto a' ξ.val '' kummerCoordImage K N a r U) := by
  intro a'
  let d : ℕ := (M' : ℕ) / (N : ℕ)
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd M'.pos hdiv) N.pos
  have hmul : d * (N : ℕ) = (M' : ℕ) := Nat.div_mul_cancel hdiv
  obtain ⟨ζ, _, hcoord, himg⟩ := kummerCoord_change_level K N M' hdiv a r s
  let _ : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  let _ : IsAlgClosed (ModelResidue M) :=
    ValOneEC.Johnson.isAlgClosed_residueField Values.presentationValuation
  obtain ⟨ξ0, hξ0⟩ := IsAlgClosed.exists_pow_nat_eq (ζ.val : ModelResidue M) hd_pos
  have hξ0_ne : ξ0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow hd_pos.ne'] at hξ0
    exact ζ.val.ne_zero hξ0.symm
  let uξ : (ModelResidue M)ˣ := Units.mk0 ξ0 hξ0_ne
  have hξ_pow : uξ ^ d = ζ.val := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, uξ, Units.val_mk0] using hξ0
  have hξ_mem : uξ ∈ rootsOfUnity (M' : ℕ) (ModelResidue M) := by
    rw [mem_rootsOfUnity, ← hmul, pow_mul, hξ_pow]
    exact (mem_rootsOfUnity (N : ℕ) ζ.val).mp ζ.property
  let ξ : rootsOfUnity (M' : ℕ) (ModelResidue M) := ⟨uξ, hξ_mem⟩
  have hauto : kummerWeightAuto a' ξ.val = kummerWeightAuto a ζ.val := by
    ext x j
    simp only [kummerWeightAuto_apply]
    congr 1
    change (uξ : ModelResidue M) ^ (-(a j * Int.ofNat d)) = (ζ.val : ModelResidue M) ^ (-a j)
    rw [← hξ_pow, Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 1
    simp only [Int.ofNat_eq_natCast]
    ring
  refine ⟨ξ, ?_, ?_⟩
  · intro u
    rw [hauto]
    exact hcoord u
  · intro U
    rw [hauto]
    exact himg U

end Definition213

/-! ### Part 3: Concrete Puiseux ambient (`S = ℂ((t))`) and Example 2.12 -/

section Example212

open HahnSeries DiamondIntegral.Section5.PuiseuxOriginal

namespace Kummer

/-- The embedded uniformizer `t ∈ ℂ((t)) ⊆ VF(P.N)` in any Puiseux ambient `P`. -/
def ambientUniformizer (P : PuiseuxAmbient) : ambientLaurentSubfield P.e :=
  ⟨ambientLaurentHom P (single (1 : ℤ) (1 : ℂ)), ambientLaurentHom_mem P _⟩

theorem ambientUniformizer_ne_zero (P : PuiseuxAmbient) : ambientUniformizer P ≠ 0 := by
  intro h
  have hv : ambientLaurentHom P (single (1 : ℤ) (1 : ℂ)) = 0 := congrArg Subtype.val h
  exact (single_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0)) ((map_eq_zero (ambientLaurentHom P)).mp hv)

theorem ambientUniformizer_val_pos (P : PuiseuxAmbient) :
    (1 : Values.Gamma (M := P.N)) <
      vfFieldGammaMap (ambientLaurentSubfield P.e)
        (Units.mk0 (ambientUniformizer P) (ambientUniformizer_ne_zero P)) := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  let tC : DiamondIntegral.Section5.PuiseuxSeries ℂ :=
    laurentToPuiseux (k := ℂ) (n := 1) (by omega) (single 1 1)
  have htC_coe : (tC : HahnSeries ℚ ℂ) = single (1 : ℚ) 1 := by
    change (puiseuxRoot (k := ℂ) 1 : HahnSeries ℚ ℂ) = single (1 : ℚ) 1
    norm_num [puiseuxRoot_coe]
  have hle_val : puiseuxValuation ℂ tC ≤ puiseuxValuation ℂ 1 := by
    rw [map_one]
    change (0 : WithTop ℚ) ≤ (tC : HahnSeries ℚ ℂ).orderTop
    rw [htC_coe, orderTop_single one_ne_zero]
    exact WithTop.coe_le_coe.mpr (by norm_num)
  have hnotge_val : ¬ (puiseuxValuation ℂ 1 ≤ puiseuxValuation ℂ tC) := by
    rw [map_one]
    change ¬ ((tC : HahnSeries ℚ ℂ).orderTop ≤ (0 : WithTop ℚ))
    rw [htC_coe, orderTop_single one_ne_zero]
    exact not_le.mpr (WithTop.coe_lt_coe.mpr (by norm_num))
  have hle_pred : VFValued.predV (ambientUniformizer P).val (1 : VFType (M := P.N)) := by
    have h1 : (1 : VFType (M := P.N)) = elementaryVFFieldHom P.e (1 : VFType (M := Carrier)) :=
      (map_one _).symm
    rw [h1]
    exact (elementaryVFFieldHom_predV P.e (taggedFieldEquiv.symm tC) 1).mpr
      ((taggedFieldEquiv_valuation _ _).mpr (by simpa only [RingEquiv.apply_symm_apply, map_one] using hle_val))
  have hnotge_pred : ¬ VFValued.predV (1 : VFType (M := P.N)) (ambientUniformizer P).val := by
    have h1 : (1 : VFType (M := P.N)) = elementaryVFFieldHom P.e (1 : VFType (M := Carrier)) :=
      (map_one _).symm
    rw [h1]
    intro h
    have h' := (elementaryVFFieldHom_predV P.e 1 (taggedFieldEquiv.symm tC)).mp h
    have hv := (taggedFieldEquiv_valuation _ _).mp h'
    simp only [RingEquiv.apply_symm_apply] at hv
    exact hnotge_val hv
  have hle_g : (1 : Values.GammaTop (M := P.N)) ≤
      Values.vfValueHom (ambientUniformizer P).val := by
    rw [← Values.vf_value_one]
    exact (Values.vf_pred_iff_gamma_le _ _).mp hle_pred
  have hnotge_g : ¬ (Values.vfValueHom (ambientUniformizer P).val ≤
      (1 : Values.GammaTop (M := P.N))) := by
    rw [← Values.vf_value_one]
    intro h
    exact hnotge_pred ((Values.vf_pred_iff_gamma_le _ _).mpr h)
  exact lt_of_le_not_ge hle_g hnotge_g

theorem vfValueHom_inv {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VFType (M := M)) :
    Values.vfValueHom x⁻¹ = (Values.vfValueHom x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, map_zero, inv_zero]
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel₀ hx, map_one]

theorem vfValueHom_zpow {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (x : VFType (M := M)) (z : ℤ) :
    Values.vfValueHom (x ^ z) = Values.vfValueHom x ^ z := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact map_pow Values.vfValueHom x n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [vfValueHom_inv, map_pow Values.vfValueHom]

theorem ambientLaurent_gamma_eq_zpowers (P : PuiseuxAmbient) :
    (puiseuxPaperGround P).gamma =
      Subgroup.zpowers
        (vfFieldGammaMap (ambientLaurentSubfield P.e)
          (Units.mk0 (ambientUniformizer P) (ambientUniformizer_ne_zero P))) := by
  let _ : LRV.Structure Carrier := canonicalInterpret
  let _ : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  apply le_antisymm
  · intro γ hγ
    obtain ⟨c, hc0, hγc⟩ := (mem_gamma_iff_exists_field (puiseuxPaperGround P) γ).mp hγ
    obtain ⟨g, ⟨f, rfl⟩, hc_eq⟩ :=
      (Subfield.mem_map (f := ambientPuiseuxFieldHom P.e)).mp c.property
    have hf0 : f ≠ 0 := by
      intro h0
      apply hc0
      apply Subtype.ext
      rw [← hc_eq, h0, map_zero, map_zero]
      rfl
    let z : ℤ := f.order
    have hpow_single : (single (1 : ℤ) (1 : ℂ)) ^ z = single z (1 : ℂ) := by
      cases z with
      | ofNat n => simp [single_pow]
      | negSucc n =>
        rw [zpow_negSucc, single_pow, one_pow, nsmul_eq_mul, mul_one]
        apply inv_eq_of_mul_eq_one_right
        rw [single_mul_single, one_mul, Int.negSucc_eq]
        have : (-(n + 1 : ℤ)) + ((n + 1 : ℕ) : ℤ) = 0 := by omega
        rw [add_comm, this]
        rfl
    let p_f : DiamondIntegral.Section5.PuiseuxSeries ℂ :=
      laurentToPuiseux (k := ℂ) (n := 1) (by omega) f
    let p_z : DiamondIntegral.Section5.PuiseuxSeries ℂ :=
      laurentToPuiseux (k := ℂ) (n := 1) (by omega) (single z 1)
    have hval_eq : puiseuxValuation ℂ p_f = puiseuxValuation ℂ p_z := by
      change Multiplicative.ofAdd (OrderDual.toDual (p_f : HahnSeries ℚ ℂ).orderTop) =
        Multiplicative.ofAdd (OrderDual.toDual (p_z : HahnSeries ℚ ℂ).orderTop)
      congr 2
      have hpf0 : (p_f : HahnSeries ℚ ℂ) ≠ 0 := by
        intro h
        exact hf0 ((map_eq_zero (laurentToPuiseux (k := ℂ) (n := 1) (by omega))).mp (Subtype.ext h))
      have hpz0 : (p_z : HahnSeries ℚ ℂ) ≠ 0 := by
        change embDomain _ (single z (1 : ℂ)) ≠ 0
        rw [embDomain_single]
        exact single_ne_zero one_ne_zero
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hpf0,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hpz0]
      congr 1
      change (embDomain _ f).order = (embDomain _ (single z (1 : ℂ))).order
      rw [hahnEmbDomain_order _ f hf0, hahnEmbDomain_order _ (single z 1) (single_ne_zero one_ne_zero),
        order_single one_ne_zero]
    have hvf_eq : Values.vfValueHom c.val = Values.vfValueHom (ambientLaurentHom P (single z 1)) := by
      have hle1 : VFValued.predV c.val (ambientLaurentHom P (single z 1)) := by
        rw [← hc_eq]
        exact (elementaryVFFieldHom_predV P.e (taggedFieldEquiv.symm p_f) (taggedFieldEquiv.symm p_z)).mpr
          ((taggedFieldEquiv_valuation _ _).mpr (by simpa only [RingEquiv.apply_symm_apply] using hval_eq.le))
      have hle2 : VFValued.predV (ambientLaurentHom P (single z 1)) c.val := by
        rw [← hc_eq]
        exact (elementaryVFFieldHom_predV P.e (taggedFieldEquiv.symm p_z) (taggedFieldEquiv.symm p_f)).mpr
          ((taggedFieldEquiv_valuation _ _).mpr (by simpa only [RingEquiv.apply_symm_apply] using hval_eq.ge))
      exact le_antisymm ((Values.vf_pred_iff_gamma_le _ _).mp hle2)
        ((Values.vf_pred_iff_gamma_le _ _).mp hle1)
    refine ⟨z, ?_⟩
    apply Subtype.ext
    rw [gamma_val_zpow, hγc]
    change (Values.vfValueHom (ambientLaurentHom P (single (1 : ℤ) (1 : ℂ)))) ^ z =
      Values.vfValueHom c.val
    rw [hvf_eq, ← vfValueHom_zpow, ← map_zpow₀ (ambientLaurentHom P), hpow_single]
  · rw [Subgroup.zpowers_le]
    exact ⟨Units.mk0 (ambientUniformizer P) (ambientUniformizer_ne_zero P), rfl⟩

/-- Any `N`-th root `τ` of `t` in `DiamondIntegral.Section5.PuiseuxSeries ℂ` is nonzero. -/
theorem puiseux_root_ne_zero {N : ℕ+} {τ : DiamondIntegral.Section5.PuiseuxSeries ℂ}
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val) : τ ≠ 0 := by
  intro h0
  rw [h0, zero_pow N.ne_zero] at hτ
  exact puiseuxRoot_ne_zero 1 hτ.symm

/-- Every `N`-th root `τ` of `t` in `DiamondIntegral.Section5.PuiseuxSeries ℂ` differs from the
canonical root `puiseuxRoot N` by a constant `N`-th root of unity `ξ ∈ μ_N(ℂ)`. -/
theorem puiseux_root_eq_const_mul_canonical {N : ℕ+} {τ : DiamondIntegral.Section5.PuiseuxSeries ℂ}
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val) :
    ∃ ξ : rootsOfUnity (N : ℕ) ℂ,
      τ = puiseuxConstant (ξ.val : ℂ) * puiseuxRoot N := by
  have hτ0 : τ ≠ 0 := puiseux_root_ne_zero hτ
  have hr0 : puiseuxRoot (k := ℂ) N ≠ 0 := puiseuxRoot_ne_zero N
  have hpow : (τ / puiseuxRoot N) ^ (N : ℕ) = 1 := by
    rw [div_pow, hτ, puiseuxRoot_pow N]
    exact div_self (puiseuxRoot_ne_zero 1)
  let u : (DiamondIntegral.Section5.PuiseuxSeries ℂ)ˣ :=
    Units.mk0 (τ / puiseuxRoot N) (div_ne_zero hτ0 hr0)
  let η : rootsOfUnity (N : ℕ) (DiamondIntegral.Section5.PuiseuxSeries ℂ) :=
    ⟨u, (mem_rootsOfUnity' (N : ℕ) u).mpr hpow⟩
  let ξ : rootsOfUnity (N : ℕ) ℂ := (puiseuxRootUnityEquiv N).symm η
  refine ⟨ξ, ?_⟩
  have hξ : puiseuxConstant (ξ.val : ℂ) = τ / puiseuxRoot N := by
    have h := congrArg
      (fun z : rootsOfUnity (N : ℕ) (DiamondIntegral.Section5.PuiseuxSeries ℂ) =>
        (z.val : DiamondIntegral.Section5.PuiseuxSeries ℂ))
      ((puiseuxRootUnityEquiv N).apply_symm_apply η)
    simpa only [puiseuxRootUnityEquiv_val, η, u, Units.val_mk0] using h
  rw [hξ, div_mul_cancel₀ _ hr0]

end Kummer

/-- Instantiation of `KummerGround` in any saturated Puiseux ambient `P` over `ℂ((t))`,
extending `puiseuxPaperGround P` with the uniformizer `t`. -/
def puiseuxKummerGround (P : PuiseuxAmbient) : KummerGround P.N where
  toPaperGround := puiseuxPaperGround P
  uniformizer := Kummer.ambientUniformizer P
  uniformizer_ne_zero := Kummer.ambientUniformizer_ne_zero P
  uniformizer_val_pos := Kummer.ambientUniformizer_val_pos P
  gamma_eq_zpowers := Kummer.ambientLaurent_gamma_eq_zpowers P

/-- Instantiation of `KummerGround` in the concrete Puiseux ambient
`DiamondIntegral.Section8.Closed.ambient` over `ℂ((t))`, extending `closedPuiseuxPaperGround`. -/
def closedPuiseuxKummerGround : KummerGround DiamondIntegral.Section8.Closed.ambient.N :=
  puiseuxKummerGround DiamondIntegral.Section8.Closed.ambient

theorem closedPuiseuxKummerGround_toPaperGround :
    closedPuiseuxKummerGround.toPaperGround = closedPuiseuxPaperGround := rfl

instance : Nonempty (KummerGround DiamondIntegral.Section8.Closed.ambient.N) :=
  ⟨closedPuiseuxKummerGround⟩

/-! #### Example 2.12: `μ̂ = lim_N μ_N ≅ Gal(ℂ⟨⟨t⟩⟩ / ℂ((t))) ≅ Aut(RV(ℂ⟨⟨t⟩⟩) / RV(ℂ((t))))` -/

/-- **Example 2.12** (procyclic group `μ̂ = lim_N μ_N`).

Represented by `CompatibleRoots ℂ`, the subgroup of `ℕ+ → ℂˣ` consisting of sequences `(σ_N)_N`
with `σ_N ^ N = 1` and `σ_{Nd} ^ d = σ_N` for all `N, d : ℕ+`. -/
abbrev muHat : Type := CompatibleRoots ℂ

/-- Transition homomorphism `μ_M →* μ_N`, `ζ ↦ ζ^{M/N}` for `N ∣ M`. -/
def muHatTransition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    rootsOfUnity (M : ℕ) ℂ →* rootsOfUnity (N : ℕ) ℂ where
  toFun ζ := ⟨ζ.val ^ ((M : ℕ) / (N : ℕ)), by
    rw [mem_rootsOfUnity', Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel h]
    exact (mem_rootsOfUnity' (M : ℕ) ζ.val).mp ζ.property⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' ζ ξ := by
    apply Subtype.ext
    change (ζ.val * ξ.val) ^ ((M : ℕ) / (N : ℕ)) =
      ζ.val ^ ((M : ℕ) / (N : ℕ)) * ξ.val ^ ((M : ℕ) / (N : ℕ))
    exact mul_pow _ _ _

/-- Projection homomorphism `μ̂ →* μ_N`, `σ = (σ_n)_n ↦ σ_N`. -/
def muHatProj (N : ℕ+) : muHat →* rootsOfUnity (N : ℕ) ℂ where
  toFun σ := ⟨σ.val N, (mem_rootsOfUnity (N : ℕ) (σ.val N)).mpr (σ.property.1 N)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Compatibility of `muHat` with the transition maps `ζ ↦ ζ^{M/N}` for `N ∣ M`. -/
theorem muHat_compatible (σ : muHat) {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) :
    muHatTransition h (muHatProj M σ) = muHatProj N σ := by
  apply Subtype.ext
  have hd_pos : 0 < (M : ℕ) / (N : ℕ) := Nat.div_pos (Nat.le_of_dvd M.pos h) N.pos
  let d : ℕ+ := ⟨(M : ℕ) / (N : ℕ), hd_pos⟩
  have hM : N * d = M := by
    apply Subtype.ext
    change (N : ℕ) * ((M : ℕ) / (N : ℕ)) = (M : ℕ)
    exact Nat.mul_div_cancel' h
  have hcompat := σ.property.2 N d
  rw [hM] at hcompat
  exact hcompat

/-- Universal property of `μ̂ = lim_N μ_N`: any compatible family of homomorphisms
`f_N : G →* μ_N` (with `muHatTransition h ∘ f_M = f_N` for `N ∣ M`) factors uniquely through
`muHat`. -/
theorem muHat_universal {G : Type*} [Group G]
    (f : ∀ N : ℕ+, G →* rootsOfUnity (N : ℕ) ℂ)
    (hf : ∀ (N M : ℕ+) (h : (N : ℕ) ∣ (M : ℕ)) (g : G),
      muHatTransition h (f M g) = f N g) :
    ∃! F : G →* muHat, ∀ (N : ℕ+) (g : G), muHatProj N (F g) = f N g := by
  let F : G →* muHat :=
    { toFun := fun g =>
        ⟨fun N => (f N g).val,
          fun N => (mem_rootsOfUnity (N : ℕ) (f N g).val).mp (f N g).property,
          fun N d => by
            have hdvd : (N : ℕ) ∣ ((N * d : ℕ+) : ℕ) := ⟨(d : ℕ), rfl⟩
            have hdiv : ((N * d : ℕ+) : ℕ) / (N : ℕ) = (d : ℕ) := Nat.mul_div_right (d : ℕ) N.pos
            have hc := congrArg Subtype.val (hf N (N * d) hdvd g)
            simpa only [muHatTransition, MonoidHom.coe_mk, OneHom.coe_mk, hdiv] using hc⟩
      map_one' := by
        apply Subtype.ext; funext N
        change (f N 1).val = 1
        rw [map_one]; rfl
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext; funext N
        change (f N (g₁ * g₂)).val = (f N g₁).val * (f N g₂).val
        rw [map_mul]; rfl }
  refine ⟨F, fun N g => Subtype.ext rfl, ?_⟩
  intro F' hF'
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  funext N
  exact congrArg Subtype.val (hF' N g)

/-- **Example 2.12** (`μ̂ ≅ Gal(ℂ⟨⟨t⟩⟩ / ℂ((t)))`).

Defines the multiplicative group isomorphism between `muHat` and the Galois group of
`DiamondIntegral.Section5.PuiseuxSeries ℂ` over `puiseuxBaseSubfield ℂ`. -/
def example_2_12_muHatEquivGalois :
    muHat ≃*
      (DiamondIntegral.Section5.PuiseuxSeries ℂ ≃ₐ[puiseuxBaseSubfield ℂ]
        DiamondIntegral.Section5.PuiseuxSeries ℂ) :=
  complexPuiseuxGaloisEquiv.symm

/-- **Example 2.12** (Kummer ratio `σ(τ_N) / τ_N ∈ μ_N` independent of `τ_N`).

For every `σ ∈ Gal(ℂ⟨⟨t⟩⟩ / ℂ((t)))`, every `N : ℕ+`, and every `N`-th root `τ_N` of `t` in
`DiamondIntegral.Section5.PuiseuxSeries ℂ`, the ratio `σ(τ_N) / τ_N` equals the constant root of
unity `muHatProj N (example_2_12_muHatEquivGalois.symm σ) ∈ μ_N(ℂ)` (hence is independent of `τ_N`
and forms a compatible system in `μ̂`). -/
theorem example_2_12_galois_ratio_eq
    (σ : DiamondIntegral.Section5.PuiseuxSeries ℂ ≃ₐ[puiseuxBaseSubfield ℂ]
      DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (N : ℕ+) (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val) :
    σ τ / τ =
      puiseuxConstant ((muHatProj N (example_2_12_muHatEquivGalois.symm σ)).val : ℂ) := by
  obtain ⟨ξ, rfl⟩ := Kummer.puiseux_root_eq_const_mul_canonical hτ
  have hξ0 : puiseuxConstant (ξ.val : ℂ) ≠ 0 :=
    (map_ne_zero (puiseuxConstant (k := ℂ))).mpr ξ.val.ne_zero
  rw [map_mul, puiseuxAutomorphism_constant σ (ξ.val : ℂ),
    mul_div_mul_left _ _ hξ0]
  have hratio : puiseuxConstant (puiseuxAutomorphismRoot σ N : ℂ) =
      kummerRatio σ (puiseuxRoot N) := puiseuxAutomorphismRoot_ratio σ N
  have hproj : (muHatProj N (example_2_12_muHatEquivGalois.symm σ)).val =
      puiseuxAutomorphismRoot σ N := by
    have hinv : example_2_12_muHatEquivGalois.symm σ = puiseuxAutomorphismSystem σ := by
      apply example_2_12_muHatEquivGalois.injective
      rw [MulEquiv.apply_symm_apply]
      exact (puiseuxRootSystemAction_system σ).symm
    rw [hinv]
    rfl
  rw [hproj, hratio]
  rfl

/-- Explicit independence of `σ(τ_N) / τ_N` from the choice of `N`-th root `τ_N` of `t`. -/
theorem example_2_12_galois_ratio_indep
    (σ : DiamondIntegral.Section5.PuiseuxSeries ℂ ≃ₐ[puiseuxBaseSubfield ℂ]
      DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (N : ℕ+) (τ₁ τ₂ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hτ₁ : τ₁ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val)
    (hτ₂ : τ₂ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val) :
    σ τ₁ / τ₁ = σ τ₂ / τ₂ :=
  (example_2_12_galois_ratio_eq σ N τ₁ hτ₁).trans
    (example_2_12_galois_ratio_eq σ N τ₂ hτ₂).symm

/-- **Example 2.12** (`μ̂ ≅ Aut(RV(ℂ⟨⟨t⟩⟩) / RV(ℂ((t))))`).

Here `inducedRVAutSubgroup` is the group of automorphisms of `ActualRVUnits = RV(ℂ⟨⟨t⟩⟩)^×`
preserving the full induced `LRV`-structure with parameters in `ℂ((t))` and fixing `RV(ℂ((t)))`. -/
def example_2_12_muHatEquivRVAut : muHat ≃* inducedRVAutSubgroup :=
  kummerOriginalRVEquiv

/-- **Example 2.12** (`Gal(ℂ⟨⟨t⟩⟩ / ℂ((t))) ≅ Aut(RV(ℂ⟨⟨t⟩⟩) / RV(ℂ((t))))`):
the identification between the Galois group of `ℂ⟨⟨t⟩⟩ / ℂ((t))` and `Aut(RV(ℂ⟨⟨t⟩⟩) / RV(ℂ((t))))`. -/
def example_2_12_galoisEquivRVAut :
    (DiamondIntegral.Section5.PuiseuxSeries ℂ ≃ₐ[puiseuxBaseSubfield ℂ]
      DiamondIntegral.Section5.PuiseuxSeries ℂ) ≃* inducedRVAutSubgroup :=
  puiseuxOriginalRVGaloisEquiv

/-- Compatibility of the two identifications in Example 2.12:
`example_2_12_muHatEquivGalois.trans example_2_12_galoisEquivRVAut = example_2_12_muHatEquivRVAut`. -/
theorem example_2_12_identifications_compat :
    example_2_12_muHatEquivGalois.trans example_2_12_galoisEquivRVAut =
      example_2_12_muHatEquivRVAut := rfl

/-- Characterization of `inducedRVAutSubgroup`: every element fixes `RV(ℂ((t)))` pointwise
(`puiseuxBaseRVMap`), and conversely every multiplicative automorphism of `RV(ℂ⟨⟨t⟩⟩)` fixing
`RV(ℂ((t)))` lies in `inducedRVAutSubgroup` (i.e., preserves the full induced `LRV`-structure). -/
theorem example_2_12_rvAut_fixes_base_iff
    (ψ : ActualRVUnits ≃* ActualRVUnits) :
    ψ ∈ inducedRVAutSubgroup ↔
      ∀ u : (puiseuxBaseSubfield ℂ)ˣ, ψ (puiseuxBaseRVMap u) = puiseuxBaseRVMap u := by
  have hmem : ψ ∈ inducedRVAutSubgroup ↔ ψ ∈ puiseuxRVBaseAutomorphisms ℂ := by
    change ψ ∈ (inducedRVAutSubgroup : Set _) ↔ _
    rw [inducedRVAutSubgroup, Subgroup.coe_copy]
    exact ⟨And.left, fun h => ⟨h, preservesRVFormulas_of_base ψ h⟩⟩
  exact hmem.trans (puiseuxRV_fixes_base_iff ψ).symm

/-- Canonical inclusion `ℂˣ →* RV(ℂ⟨⟨t⟩⟩)` sending a nonzero constant `c ∈ ℂˣ` to `rv(c)`. -/
def puiseuxConstRV : ℂˣ →* ActualRVUnits :=
  (QuotientGroup.mk' (RVCalc.principalUnits (puiseuxValuation ℂ))).comp
    (Units.map (puiseuxConstant (k := ℂ)).toMonoidHom)

theorem puiseuxRVUnitEquiv_constRV (c : ℂˣ) :
    puiseuxRVUnitEquiv (puiseuxConstRV c) = (1, c) := by
  change puiseuxUnitLeadingTerm (Units.map (puiseuxConstant (k := ℂ)).toMonoidHom c) = (1, c)
  apply Prod.ext
  · change Multiplicative.ofAdd (puiseuxConstant (c : ℂ) : HahnSeries ℚ ℂ).order = 1
    rw [puiseuxConstant_coe]
    simp [HahnSeries.C, order_single c.ne_zero]
  · apply Units.ext
    change (puiseuxConstant (c : ℂ) : HahnSeries ℚ ℂ).leadingCoeff = (c : ℂ)
    rw [puiseuxConstant_coe]
    exact leadingCoeff_of_single

/-- The `RV`-image `r = rv(τ_N) ∈ RV(ℂ⟨⟨t⟩⟩)` of any `N`-th root `τ_N` of `t` in
`DiamondIntegral.Section5.PuiseuxSeries ℂ`. -/
def puiseuxRVOfRoot {N : ℕ+} (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val) : ActualRVUnits :=
  QuotientGroup.mk' (RVCalc.principalUnits (puiseuxValuation ℂ))
    (Units.mk0 τ (Kummer.puiseux_root_ne_zero hτ))

theorem puiseuxRVUnitEquiv_ofRoot_fst {N : ℕ+} (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val) :
    (puiseuxRVUnitEquiv (puiseuxRVOfRoot τ hτ)).1 =
      Multiplicative.ofAdd ((1 : ℚ) / (N : ℕ)) := by
  obtain ⟨ξ, rfl⟩ := Kummer.puiseux_root_eq_const_mul_canonical hτ
  have hmul : puiseuxRVOfRoot (puiseuxConstant (ξ.val : ℂ) * puiseuxRoot N) hτ =
      puiseuxConstRV ξ.val * puiseuxRVOfRoot (puiseuxRoot N) (puiseuxRoot_pow N) := by
    rw [puiseuxRVOfRoot, puiseuxConstRV, puiseuxRVOfRoot]
    change QuotientGroup.mk' (RVCalc.principalUnits (puiseuxValuation ℂ)) _ =
      QuotientGroup.mk' (RVCalc.principalUnits (puiseuxValuation ℂ)) _ *
        QuotientGroup.mk' (RVCalc.principalUnits (puiseuxValuation ℂ)) _
    rw [← map_mul]
    congr 1
    apply Units.ext
    rfl
  rw [hmul, map_mul, puiseuxRVUnitEquiv_constRV, Prod.fst_mul, one_mul,
    puiseuxRVOfRoot, puiseuxRVUnitEquiv_mk]
  change Multiplicative.ofAdd (puiseuxRoot (k := ℂ) N : HahnSeries ℚ ℂ).order = _
  rw [puiseuxRoot_coe, order_single one_ne_zero]

/-- Bridge between the first coordinate of `puiseuxRVUnitEquiv u` and the valuation map
`RVCalc.vrv (puiseuxValuation ℂ) (some u)`: `u ∈ RV(ℂ⟨⟨t⟩⟩)^×` has rational value `q` iff
`(puiseuxRVUnitEquiv u).1 = Multiplicative.ofAdd q`. -/
theorem puiseuxRV_value_iff (u : ActualRVUnits) (q : ℚ) :
    (puiseuxRVUnitEquiv u).1 = Multiplicative.ofAdd q ↔
      RVCalc.vrv (puiseuxValuation ℂ) (some u) =
        Multiplicative.ofAdd (OrderDual.toDual (q : WithTop ℚ)) := by
  induction u using Quotient.inductionOn' with
  | h w =>
    change Multiplicative.ofAdd ((w : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ).order =
        Multiplicative.ofAdd q ↔
      Multiplicative.ofAdd (OrderDual.toDual
        ((w : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ).orderTop) =
        Multiplicative.ofAdd (OrderDual.toDual (q : WithTop ℚ))
    rw [← order_eq_orderTop_of_ne_zero (puiseuxUnit_coe_ne_zero w)]
    constructor
    · intro h
      have hq : ((w : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ).order = q :=
        Multiplicative.ofAdd.injective h
      rw [hq]
    · intro h
      have hq : (((w : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ).order : WithTop ℚ) =
          (q : WithTop ℚ) :=
        OrderDual.toDual.injective (Multiplicative.ofAdd.injective h)
      exact congrArg Multiplicative.ofAdd (WithTop.coe_injective hq)

/-- **Example 2.12** (unique representation `u = c r^a`).

Here `u : ActualRVUnits` having value `a/N` is expressed by
`(puiseuxRVUnitEquiv u).1 = Multiplicative.ofAdd ((a : ℚ) / (N : ℕ))` (equivalent to
`RVCalc.vrv (puiseuxValuation ℂ) (some u) = Multiplicative.ofAdd (OrderDual.toDual ((a / N : ℚ) : WithTop ℚ))`
by `puiseuxRV_value_iff`). -/
theorem example_2_12_unique_representation {N : ℕ+} (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val)
    (a : ℤ) (u : ActualRVUnits)
    (hu : (puiseuxRVUnitEquiv u).1 = Multiplicative.ofAdd ((a : ℚ) / (N : ℕ))) :
    ∃! c : ℂˣ, u = puiseuxConstRV c * puiseuxRVOfRoot τ hτ ^ a := by
  let r := puiseuxRVOfRoot τ hτ
  let lam : ℂˣ := (puiseuxRVUnitEquiv r).2
  let μ : ℂˣ := (puiseuxRVUnitEquiv u).2
  have hrpow : puiseuxRVUnitEquiv (r ^ a) =
      (Multiplicative.ofAdd ((a : ℚ) / (N : ℕ)), lam ^ a) := by
    rw [map_zpow]
    apply Prod.ext
    · change (puiseuxRVUnitEquiv r).1 ^ a = Multiplicative.ofAdd ((a : ℚ) / (N : ℕ))
      rw [puiseuxRVUnitEquiv_ofRoot_fst τ hτ]
      change Multiplicative.ofAdd (a • ((1 : ℚ) / (N : ℕ))) = _
      congr 1
      rw [zsmul_eq_mul, mul_one_div]
    · rfl
  refine ⟨μ * (lam ^ a)⁻¹, ?_, ?_⟩
  · apply puiseuxRVUnitEquiv.injective
    rw [map_mul, puiseuxRVUnitEquiv_constRV, hrpow]
    apply Prod.ext
    · simpa only [Prod.fst_mul, one_mul] using hu
    · change μ = μ * (lam ^ a)⁻¹ * lam ^ a
      rw [inv_mul_cancel_right]
  · intro c hc
    have h2 := congrArg (fun x : ActualRVUnits => (puiseuxRVUnitEquiv x).2) hc
    rw [map_mul, Prod.snd_mul, puiseuxRVUnitEquiv_constRV, hrpow] at h2
    exact eq_mul_inv_of_mul_eq h2.symm

/-- **Example 2.12** (monodromy action `c r^a ↦ c σ_N^a r^a`).

Holds for every `σ ∈ μ̂`, every `N : ℕ+`, every `N`-th root `τ_N` of `t` with `r = rv(τ_N)`,
every `a : ℤ`, and every `c ∈ ℂˣ`. -/
theorem example_2_12_rvAction_formula (σ : muHat) {N : ℕ+}
    (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val)
    (a : ℤ) (c : ℂˣ) :
    (example_2_12_muHatEquivRVAut σ).val (puiseuxConstRV c * puiseuxRVOfRoot τ hτ ^ a) =
      puiseuxConstRV (c * (muHatProj N σ).val ^ a) * puiseuxRVOfRoot τ hτ ^ a := by
  let r := puiseuxRVOfRoot τ hτ
  have hact_eq : (example_2_12_muHatEquivRVAut σ).val =
      puiseuxRVAction (puiseuxRootSystemAction σ) := rfl
  rw [hact_eq]
  apply puiseuxRVUnitEquiv.injective
  rw [puiseuxRVAction_coordinates, map_mul, map_mul, puiseuxRVUnitEquiv_constRV,
    puiseuxRVUnitEquiv_constRV, map_zpow]
  have hval : ((1, c) * puiseuxRVUnitEquiv r ^ a).1 =
      Multiplicative.ofAdd ((a : ℚ) / (N : ℕ)) := by
    simp only [Prod.fst_mul, one_mul]
    change (puiseuxRVUnitEquiv r).1 ^ a = _
    rw [puiseuxRVUnitEquiv_ofRoot_fst τ hτ]
    change Multiplicative.ofAdd (a • ((1 : ℚ) / (N : ℕ))) = _
    congr 1
    rw [zsmul_eq_mul, mul_one_div]
  rw [hval, compatibleRootCharacter_fraction]
  apply Prod.ext
  · simp only [Prod.fst_mul, one_mul] at hval ⊢
    exact hval.symm
  · simp only [Prod.snd_mul]
    change σ.val N ^ a * (c * (puiseuxRVUnitEquiv r).2 ^ a) =
      c * σ.val N ^ a * (puiseuxRVUnitEquiv r).2 ^ a
    ac_rfl

/-- Bridge from Example 2.12 into the saturated Puiseux ambient `closedPuiseuxKummerGround`:
the image in `closedPuiseuxKummerGround` of any `N`-th root `τ` of `t` in
`DiamondIntegral.Section5.PuiseuxSeries ℂ` yields an element of the Kummer torsor
`KummerRootTorsor closedPuiseuxKummerGround N`. -/
def closedPuiseuxKummerRoot {N : ℕ+} (τ : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hτ : τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℂ)).val) :
    KummerRootTorsor closedPuiseuxKummerGround N :=
  ⟨CanonicalRV.encodedRv (ambientPuiseuxFieldHom DiamondIntegral.Section8.Closed.ambient.e τ), by
    change RVOperations.rvHom (ambientPuiseuxFieldHom DiamondIntegral.Section8.Closed.ambient.e τ) ^ (N : ℕ) =
      RVOperations.rvHom (ambientPuiseuxFieldHom DiamondIntegral.Section8.Closed.ambient.e
        (puiseuxBaseUniformizer (k := ℂ)).val)
    rw [← map_pow, ← map_pow, hτ]⟩

end Example212

end MotivicMilnor.Section2
