import MilnorSection2.Setting
import MilnorSection2.ValueHull
import MilnorSection2.Tensor
import FubiniTheorems.Decomposition.MonomialMatrixForm
import FubiniTheorems.Decomposition.EmptyGammaGround
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVUnitRES
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVFinitePartitions
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundGammaSinglePiece
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVProductMorphisms
import FubiniTheorems.Prerequisites.Grothendieck.RVUnitRectangularMonomials

/-!
# Section 2 · Monomial decompositions of definable subsets of `RV^n`

Formalization of the paragraph after Definition 2.13 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin) in the standing setting `PaperGround M`.

## Conventions and encoding

- **Base of definability (`P.B_Γ` vs `P.BT`)**: Every definable set, bijection, `RES`/`RV` object,
  and Grothendieck semiring class is stated over `P.B_Γ = P.context.base = ⟨P.S, Γ(S)⟩`, matching
  `MilnorSection2/Tensor.lean` (`psi`, `GammaGroundRVPositiveSemiring P.hc P.B_Γ`,
  `GammaGroundRESObject P.hc P.B_Γ`) and invoking `DiamondIntegral.Section5.monomial_decomposition_5_12`
  directly. Because `P.gamma_eq` identifies `Γ(S)` with the value group of `VF(S)`, every element
  of `Γ(S)` already has an `RV`-representative in `P.S`, and `Monomial.gammaGroundDefinable_B_Γ_iff_real`
  / `Monomial.gammaGroundDefinable_B_Γ_iff_BT` prove that `P.B_Γ`-definability coincides with
  `P.BT = ⟨P.S, ∅⟩`-definability and with plain `P.S`-definability.
- **Nonzero `RV`-tuples (`RV^n`)**: As in `diamond_integral` and `fubini_theorems`, the nonzero
  part of the `RV`-sort is `(CanonicalRV.RVSort M)ˣ`, and definable subsets of `RV^n` are encoded
  as `GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)`.
- **Multiplicative value group `Γ`**: The paper writes `Γ` additively (`0`, `γ + δ`, `nγ`, and
  `(M γ)_a = ∑_b m_{ab} γ_b`); the Lean libraries write `Values.Gamma (M := M)` multiplicatively
  (`1`, `γ * δ`, `γ ^ n`). Accordingly, `gammaMatrixAction P A γ` evaluates at coordinate `a` to
  `∏ b, γ b ^ A.val a b`.
- **Product `V_i × I_i^♯` inside `RV^n`**: Under the canonical coordinate split
  `Monomial.tupleSplitEquiv hm : (Fin n → G) ≃ (Fin m → G) × (Fin (n - m) → G)` (splitting an
  `n`-tuple into its first `m` and last `n - m` coordinates), `h_{M_i}(U_i) = V_i × I_i^♯` is
  recorded both as preimage equality in `RV^n` (`MonomialPiece.image_eq`) and as image equality
  under the split (`MonomialPiece.image_split_eq`).
- **Objects of `RV` and `RES` and classes in `K₊RV[*]`**: Any definable subset
  `W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) k)` canonically yields the object
  `Monomial.rvUnitObject P W : GammaGroundRVObject P.hc P.B_Γ k` (literally `(W, id)` embedded into
  `rawRVSpace k`). Because `vrv(V_i) = {β_i}` is a singleton (hence finite), `Monomial.rvUnitObject P V_i`
  satisfies `gammaGroundResProperty`, giving `MonomialPiece.residueRESObject : GammaGroundRESObject P.hc P.B_Γ m_i`.
  The class identity `[U_i] = [V_i × I_i^♯]` is proved in `GammaGroundRVPositiveSemiring P.hc P.B_Γ`
  both for the categorical product `V_i × I_i^♯` (`rvClass_eq_product`), as a semiring product
  `[V_i] * [I_i^♯]` (`rvClass_eq_mul`), via `psi P` (`rvClass_eq_psi`), and in fixed degree `n`
  (`rvKPlusClass_eq`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open scoped BigOperators TensorProduct

namespace MotivicMilnor.Section2

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-! ### Auxiliary constructions and bridges (`MotivicMilnor.Section2.Monomial`) -/

namespace Monomial

/-- Over `PaperGround M`, `P.B_Γ`-definability coincides with plain `(P.S : Set M)`-definability,
because every element of `Γ(S) = P.B_Γ.gamma` has a nonzero `RV`-representative in `P.S`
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
    have hsub : Set.range raw ⊆ (P.S : Set M) := by
      rintro _ ⟨⟨i, _⟩, rfl⟩
      exact htS i
    have hunion : realCodeParameters P.B_Γ.real ⟨raw, hdom⟩ = (P.S : Set M) := by
      change (P.S : Set M) ∪ Set.range raw = (P.S : Set M)
      exact Set.union_eq_left.mpr hsub
    rwa [hunion] at hreal
  · intro hA
    exact GammaGroundDefinable.of_real (hc := P.hc) (B := P.B_Γ) hA

/-- Over `PaperGround M`, `P.B_Γ`-definability coincides with `P.BT`-definability. -/
theorem gammaGroundDefinable_B_Γ_iff_BT (P : PaperGround M) (Q : Space LRV M) (A : Set Q.Carrier) :
    GammaGroundDefinable P.hc P.B_Γ Q A ↔ GammaGroundDefinable P.hc P.BT Q A := by
  rw [gammaGroundDefinable_B_Γ_iff_real P Q A]
  exact (EmptyGammaGround.definable_iff P.hc (P.S : Set M) Q A).symm

/-- Canonical coordinate equivalence splitting a `Fin n`-tuple into its first `m` coordinates and
its last `n - m` coordinates (for `m ≤ n`). -/
def tupleSplitEquiv {α : Type*} {n m : ℕ} (hm : m ≤ n) :
    (Fin n → α) ≃ (Fin m → α) × (Fin (n - m) → α) where
  toFun z :=
    (fun i => z ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩,
     fun j => z ⟨m + j.1, by omega⟩)
  invFun p k :=
    if hk : k.1 < m then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m, by omega⟩
  left_inv z := by
    funext k
    by_cases hk : k.1 < m
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      exact congrArg z (Fin.ext (by dsimp only; omega))
  right_inv p := by
    apply Prod.ext
    · funext i
      have hi : i.1 < m := i.2
      simp [hi]
    · funext j
      have hj : ¬ (m + j.1 < m) := by omega
      simp only [hj, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

@[simp] theorem tupleSplitEquiv_fst {α : Type*} {n m : ℕ} (hm : m ≤ n)
    (z : Fin n → α) (i : Fin m) :
    (tupleSplitEquiv hm z).1 i = z ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := rfl

@[simp] theorem tupleSplitEquiv_snd {α : Type*} {n m : ℕ} (hm : m ≤ n)
    (z : Fin n → α) (j : Fin (n - m)) :
    (tupleSplitEquiv hm z).2 j = z ⟨m + j.1, by omega⟩ := rfl

/-- The coordinate split `tupleSplitEquiv` as a parameter-free definable map on `rawRVUnitSpace n`. -/
def rvUnitSplitRealMap (S : Set M) {n m : ℕ} (hm : m ≤ n) :
    Map (DefSet.univ (rawRVUnitSpace (M := M) n) S)
      (DefSet.univ ((rawRVUnitSpace (M := M) m).prod (rawRVUnitSpace (M := M) (n - m))) S) := by
  let f := tupleSplitEquiv (α := (CanonicalRV.RVSort M)ˣ) hm
  let F (z : Fin n → M) : Fin m ⊕ Fin (n - m) → M :=
    Sum.elim (fun i => z ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) (fun j => z ⟨m + j.1, by omega⟩)
  have hCode (c : (rawRVUnitSpace (M := M) n).domain) :
      F c.val = Sum.elim (rvUnitValues (f ((rawRVUnitSpace n).decode c)).1)
        (rvUnitValues (f ((rawRVUnitSpace n).decode c)).2) := by
    funext idx
    cases idx with
    | inl i =>
      change c.val ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ =
        rvUnitValues ((rawRVUnitSpace n).decode c) ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
      rw [rvUnitValues_decode]
    | inr j =>
      change c.val ⟨m + j.1, by omega⟩ =
        rvUnitValues ((rawRVUnitSpace n).decode c) ⟨m + j.1, by omega⟩
      rw [rvUnitValues_decode]
  have hdom (c : (rawRVUnitSpace (M := M) n).domain) :
      F c.val ∈ ((rawRVUnitSpace (M := M) m).prod (rawRVUnitSpace (M := M) (n - m))).domain := by
    change (F c.val ∘ Sum.inl ∈ (rawRVUnitSpace m).domain) ∧
      (F c.val ∘ Sum.inr ∈ (rawRVUnitSpace (n - m)).domain)
    rw [hCode c]
    exact ⟨Set.mem_range_self _, Set.mem_range_self _⟩
  have hdef : ∀ idx : Fin m ⊕ Fin (n - m), S.DefinableFun LRV (fun z : Fin n → M => F z idx) := by
    intro idx
    cases idx with
    | inl i => exact Set.DefinableFun.proj LRV
    | inr j => exact Set.DefinableFun.proj LRV
  refine Map.ofCodes _ f F hdef hdom ?_
  intro c
  apply Prod.ext
  · apply rvUnitValues_injective
    exact (rvUnitValues_decode _).trans
      (congrArg (fun z : Fin m ⊕ Fin (n - m) → M => z ∘ Sum.inl) (hCode c))
  · apply rvUnitValues_injective
    exact (rvUnitValues_decode _).trans
      (congrArg (fun z : Fin m ⊕ Fin (n - m) → M => z ∘ Sum.inr) (hCode c))

/-- The coordinate split `tupleSplitEquiv` as a `P.B_Γ`-definable bijection from `RV^n` to
`RV^m × RV^(n - m)`. -/
def rvUnitSplitBijection (P : PaperGround M) {n m : ℕ} (hm : m ≤ n) :
    GammaGroundBijection
      (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVUnitSpace (M := M) n))
      (GammaGroundDefSet.univ P.hc P.B_Γ
        ((rawRVUnitSpace (M := M) m).prod (rawRVUnitSpace (M := M) (n - m)))) where
  map := GammaGroundMap.ofGlobal _ _ (rvUnitSplitRealMap P.B_Γ.real hm) (fun _ => Set.mem_univ _)
  bijective := by
    constructor
    · intro x y hxy
      exact Subtype.ext ((tupleSplitEquiv hm).injective (congrArg Subtype.val hxy))
    · intro y
      exact ⟨⟨(tupleSplitEquiv hm).symm y.val, Set.mem_univ _⟩,
        Subtype.ext ((tupleSplitEquiv hm).apply_symm_apply y.val)⟩

/-- Given definable subsets `V ⊆ RV^m` and `W ⊆ RV^(n - m)` (for `m ≤ n`), their Cartesian product
`V × W` realized as a definable subset of `RV^n` via `tupleSplitEquiv hm`. -/
def rvUnitProduct (P : PaperGround M) {n m : ℕ} (hm : m ≤ n)
    (V : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) m))
    (W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) (n - m))) :
    GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n) :=
  ⟨(tupleSplitEquiv hm) ⁻¹' (V.prod W).carrier,
    (V.prod W).definable.preimage (rvUnitSplitRealMap P.B_Γ.real hm)⟩

@[simp] theorem mem_rvUnitProduct_iff (P : PaperGround M) {n m : ℕ} (hm : m ≤ n)
    (V : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) m))
    (W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) (n - m)))
    (z : Fin n → (CanonicalRV.RVSort M)ˣ) :
    z ∈ (rvUnitProduct P hm V W).carrier ↔
      (tupleSplitEquiv hm z).1 ∈ V.carrier ∧ (tupleSplitEquiv hm z).2 ∈ W.carrier :=
  Iff.rfl

/-- Definable bijection identifying the embedded product `rvUnitProduct P hm V W ⊆ RV^n` with the
space product `V.prod W`. -/
def rvUnitProductBijection (P : PaperGround M) {n m : ℕ} (hm : m ≤ n)
    (V : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) m))
    (W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) (n - m))) :
    GammaGroundBijection (rvUnitProduct P hm V W) (V.prod W) where
  map := GammaGroundMap.ofGlobal (rvUnitProduct P hm V W) (V.prod W)
    (rvUnitSplitRealMap P.B_Γ.real hm) (fun z => z.property)
  bijective := by
    constructor
    · intro x y hxy
      exact Subtype.ext ((tupleSplitEquiv hm).injective (congrArg Subtype.val hxy))
    · intro y
      have hmem : (tupleSplitEquiv hm).symm y.val ∈ (rvUnitProduct P hm V W).carrier := by
        change tupleSplitEquiv hm ((tupleSplitEquiv hm).symm y.val) ∈ (V.prod W).carrier
        rw [(tupleSplitEquiv hm).apply_symm_apply]
        exact y.property
      exact ⟨⟨(tupleSplitEquiv hm).symm y.val, hmem⟩,
        Subtype.ext ((tupleSplitEquiv hm).apply_symm_apply y.val)⟩

/-- Canonical `GammaGroundRVObject P.hc P.B_Γ k` associated to any definable subset `W ⊆ RV^k`
(`rawRVUnitSpace k`): its domain is `W` embedded in `rawRVSpace k` and its structural map is the
identity inclusion `W ↪ RV^k`. -/
def rvUnitObject (P : PaperGround M) {k : ℕ}
    (W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) k)) :
    GammaGroundRVObject P.hc P.B_Γ k where
  arity := k
  domain := (gammaGroundRVUnitToRVMap W).image
  volume := GammaGroundMap.inclusion (fun _ _ => Set.mem_univ _)
  finite := GammaGroundMap.finiteFibres_of_injective (by
    intro a b hab
    exact Subtype.ext (congrArg (fun z : GammaGroundDefSet.univ P.hc P.B_Γ (rawRVSpace k) => z.val) hab))
  nonzero a i := by
    obtain ⟨u, hu⟩ := a.property
    change (a.val i).val ≠ iRVZero
    rw [← hu]
    intro h0
    exact Units.ne_zero (u.val i) (Subtype.ext (h0.trans RVOperations.zero_val.symm))

/-- Definable bijection between a definable subset `W ⊆ RV^k` and the `rawRVSpace`-domain of its
canonical `RV[k]` object `rvUnitObject P W`. -/
def rvUnitObjectBijection (P : PaperGround M) {k : ℕ}
    (W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) k)) :
    GammaGroundBijection W (rvUnitObject P W).domain :=
  gammaGroundRVUnitPresentationBijection W

@[simp] theorem mem_rvUnitObject_domain_iff (P : PaperGround M) {k : ℕ}
    (W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) k))
    (t : Fin k → CanonicalRV.RVSort M) :
    t ∈ (rvUnitObject P W).domain.carrier ↔
      ∃ u ∈ W.carrier, (fun i => (u i : CanonicalRV.RVSort M)) = t := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u.val, u.property, hu⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- Definable bijection between the domain of `rvUnitObject P (rvUnitProduct P hm V W)` and the
domain of the categorical product `(rvUnitObject P V).product (rvUnitObject P W)`. -/
def rvUnitObjectProductBijection (P : PaperGround M) {n m : ℕ} (hm : m ≤ n)
    (V : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) m))
    (W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) (n - m))) :
    GammaGroundBijection
      (rvUnitObject P (rvUnitProduct P hm V W)).domain
      ((rvUnitObject P V).product (rvUnitObject P W)).domain :=
  (gammaGroundRVPackBijection (rvUnitObject P V).domain (rvUnitObject P W).domain).comp
    (((rvUnitObjectBijection P V).prodMap (rvUnitObjectBijection P W)).comp
      ((rvUnitProductBijection P hm V W).comp
        (rvUnitObjectBijection P (rvUnitProduct P hm V W)).symm))

/-- The domain of `rvUnitObject P (gammaGroundRVUnitGammaPreimage I)` has the exact same carrier as
the code lift `gammaGroundGammaRVCodeLift I`. -/
theorem gammaPreimage_rvObject_carrier_eq (P : PaperGround M) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ) :
    (rvUnitObject P (gammaGroundRVUnitGammaPreimage I)).domain.carrier =
      (gammaGroundGammaRVCodeLift I).domain.carrier := by
  ext t
  constructor
  · rintro ⟨u, hu⟩
    let raw : ((volumeGammaSpace P.hc).power (Fin ℓ)).Index → M := fun ij => (u.val ij.1).val.val
    have hdom : raw ∈ ((volumeGammaSpace P.hc).power (Fin ℓ)).domain := fun i =>
      ⟨(u.val i).val.property, fun h0 =>
        Units.ne_zero (u.val i) (Subtype.ext (h0.trans RVOperations.zero_val.symm))⟩
    have hmem : (⟨raw, hdom⟩ : (codeSpace ((volumeGammaSpace P.hc).power (Fin ℓ))).Carrier) ∈
        (gammaGroundCodePreimage I).carrier := by
      change ((volumeGammaSpace P.hc).power (Fin ℓ)).decode ⟨raw, hdom⟩ ∈ I.carrier
      have hdec : ((volumeGammaSpace P.hc).power (Fin ℓ)).decode ⟨raw, hdom⟩ =
          rvUnitTupleValues u.val := by
        funext i
        apply Subtype.ext
        rfl
      rw [hdec]
      exact u.property
    refine ⟨⟨⟨raw, hdom⟩, hmem⟩, ?_⟩
    rw [← hu]
    funext i
    apply Subtype.ext
    rfl
  · rintro ⟨c, hc⟩
    let u : Fin ℓ → (CanonicalRV.RVSort M)ˣ := fun i =>
      Units.mk0 ⟨c.val.val (i, (0 : Fin 1)), (c.val.property i).1⟩
        (fun h0 => (c.val.property i).2 ((congrArg Subtype.val h0).trans RVOperations.zero_val))
    have huI : u ∈ (gammaGroundRVUnitGammaPreimage I).carrier := by
      change rvUnitTupleValues u ∈ I.carrier
      have hdec : rvUnitTupleValues u =
          ((volumeGammaSpace P.hc).power (Fin ℓ)).decode c.val := by
        funext i
        apply Subtype.ext
        rfl
      rw [hdec]
      exact c.property
    refine ⟨⟨u, huI⟩, ?_⟩
    rw [← hc]
    funext i
    apply Subtype.ext
    rfl

/-- Definable bijection identifying `rvUnitObject P (gammaGroundRVUnitGammaPreimage I)` with the
tagged Gamma-object RV lift `(GammaGroundGammaObject.single I).rvLift`. -/
def gammaPreimageSingleLiftBijection (P : PaperGround M) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ) :
    GammaGroundBijection
      (rvUnitObject P (gammaGroundRVUnitGammaPreimage I)).domain
      (GammaGroundGammaObject.single I).rvLift.domain :=
  (gammaGroundGammaSingleLiftBijection I).comp
    (GammaGroundBijection.ofCarrierEq (gammaPreimage_rvObject_carrier_eq P I))

/-- In `K₊RV[*]`, the canonical `RV`-object of `I^♯` agrees with `(GammaGroundGammaObject.single I).rvLift`. -/
theorem gammaPreimage_rvClass_eq_single_rvLift (P : PaperGround M) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ) :
    gammaGroundRVSemiringClass (rvUnitObject P (gammaGroundRVUnitGammaPreimage I)) =
      gammaGroundRVSemiringClass (GammaGroundGammaObject.single I).rvLift :=
  gammaGroundRVSemiringClass_iso
    (asIso (show rvUnitObject P (gammaGroundRVUnitGammaPreimage I) ⟶
        (GammaGroundGammaObject.single I).rvLift from
      gammaPreimageSingleLiftBijection P I))

/-- Helper: given a `GroundMonomialPiece` with split arities `m + l = n`, transport `l` along
`l = n - m` cleanly without `cast`s to build the corresponding coordinate-split image equality. -/
theorem blockSplit_eq_tupleSplitEquiv {α : Type*} {n m : ℕ} (hml : m + (n - m) = n) (hm : m ≤ n) :
    (fun z : Fin n → α =>
      (fun i : Fin m => z (Fin.cast hml (Fin.castAdd (n - m) i)),
       fun j : Fin (n - m) => z (Fin.cast hml (Fin.natAdd m j)))) =
      tupleSplitEquiv hm := by
  funext z
  apply Prod.ext
  · funext i
    rfl
  · funext j
    rfl

end Monomial

/-! ### Monomial maps `h_M : RV^n → RV^n` and their properties -/

/-- Monomial map `h_M : RV^n → RV^n` associated to a matrix `M = (m_{ab}) ∈ GL_n(ℤ)`, given
coordinatewise by `(h_M(u))_a = ∏_b u_b^{m_{ab}}`.

Encoded in `P : PaperGround M` on nonzero `RV`-tuples `Fin n → (CanonicalRV.RVSort M)ˣ` via
`DiamondIntegral.Section3.integerMonomialMap`. -/
def monomialMap (_P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) : Fin n → (CanonicalRV.RVSort M)ˣ :=
  integerMonomialMap A.val u

/-- Coordinate formula for `h_M`: `(h_M(u))_a = ∏_b u_b^{m_{ab}}`. -/
@[simp] theorem monomialMap_apply (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) (a : Fin n) :
    monomialMap P A u a = ∏ b : Fin n, u b ^ A.val a b := rfl

/-- Functoriality of `h_M` under matrix multiplication: `h_A (h_B u) = h_{AB}(u)`. -/
theorem monomialMap_comp (P : PaperGround M) {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) :
    monomialMap P A (monomialMap P B u) = monomialMap P (A * B) u :=
  integerMonomialMap_comp A.val B.val u

/-- Identity matrix acts as the identity: `h_1(u) = u`. -/
@[simp] theorem monomialMap_one (P : PaperGround M) {n : ℕ}
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) :
    monomialMap P 1 u = u :=
  integerMonomialMap_one u

/-- Left inverse identity `h_{M⁻¹}(h_M(u)) = u` for `M ∈ GL_n(ℤ)`. -/
@[simp] theorem monomialMap_inv_left (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) :
    monomialMap P A⁻¹ (monomialMap P A u) = u := by
  rw [monomialMap_comp, inv_mul_cancel, monomialMap_one]

/-- Right inverse identity `h_M(h_{M⁻¹}(u)) = u` for `M ∈ GL_n(ℤ)`. -/
@[simp] theorem monomialMap_inv_right (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) :
    monomialMap P A (monomialMap P A⁻¹ u) = u := by
  rw [monomialMap_comp, mul_inv_cancel, monomialMap_one]

/-- The monomial map `h_M : RV^n ≃* RV^n` as a group automorphism of `(RV^×)^n`, with inverse
`h_{M⁻¹}`. -/
def monomialEquiv (_P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (Fin n → (CanonicalRV.RVSort M)ˣ) ≃* (Fin n → (CanonicalRV.RVSort M)ˣ) :=
  integerMonomialEquiv A.val A⁻¹.val A.mul_inv A.inv_mul

@[simp] theorem monomialEquiv_apply (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) :
    monomialEquiv P A u = monomialMap P A u := rfl

/-- Inverse equality `(monomialEquiv P A).symm = monomialEquiv P A⁻¹` as group automorphisms of
`RV^n`. -/
@[simp] theorem monomialEquiv_symm (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (monomialEquiv P A).symm = monomialEquiv P A⁻¹ := by
  ext u a
  rfl

/-- Every unimodular matrix `M ∈ GL_n(ℤ)` defines a `P.B_Γ`-definable (in fact parameter-free)
bijection `h_M : RV^n → RV^n` on `rawRVUnitSpace n`. -/
def monomialDefinableBijection (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    GammaGroundBijection
      (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVUnitSpace (M := M) n))
      (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVUnitSpace (M := M) n)) where
  map := gammaGroundRVUnitRectangularMonomialMap
    (GammaGroundDefSet.univ P.hc P.B_Γ (rawRVUnitSpace (M := M) n)) A.val
  bijective := by
    constructor
    · intro x y hxy
      exact Subtype.ext ((monomialEquiv P A).injective (congrArg Subtype.val hxy))
    · intro y
      exact ⟨⟨monomialMap P A⁻¹ y.val, Set.mem_univ _⟩,
        Subtype.ext (monomialMap_inv_right P A y.val)⟩

@[simp] theorem monomialDefinableBijection_apply (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : GammaGroundDefSet.univ P.hc P.B_Γ (rawRVUnitSpace (M := M) n)) :
    ((monomialDefinableBijection P A).map u).val = monomialMap P A u.val := rfl

/-- Inverse equality `h_M⁻¹ = h_{M⁻¹}` at the level of `P.B_Γ`-definable bijections of `RV^n`. -/
@[simp] theorem monomialDefinableBijection_symm (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (monomialDefinableBijection P A).symm = monomialDefinableBijection P A⁻¹ := by
  apply GammaGroundBijection.ext
  apply GammaGroundMap.ext
  intro y
  apply (monomialDefinableBijection P A).bijective.injective
  have h1 : (monomialDefinableBijection P A).map ((monomialDefinableBijection P A).symm.map y) = y :=
    (monomialDefinableBijection P A).map.apply_inverse (monomialDefinableBijection P A).bijective y
  rw [h1]
  apply Subtype.ext
  exact (monomialMap_inv_right P A y.val).symm

/-- Matrix action `M γ` of `M ∈ GL_n(ℤ)` on `Γ^n`.

In the paper, `Γ` is written additively so `(M γ)_a = ∑_b m_{ab} γ_b`; in Lean, `Values.Gamma` is
written multiplicatively, so `(M γ)_a = ∏_b γ_b^{m_{ab}} = integerMonomialMap M.val γ a`. -/
def gammaMatrixAction (_P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (γ : Fin n → Values.Gamma (M := M)) : Fin n → Values.Gamma (M := M) :=
  integerMonomialMap A.val γ

@[simp] theorem gammaMatrixAction_apply (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (γ : Fin n → Values.Gamma (M := M)) (a : Fin n) :
    gammaMatrixAction P A γ a = ∏ b : Fin n, γ b ^ A.val a b := rfl

/-- Compatibility of `h_M` with the valuation map `vrv`: in multiplicative notation for `Γ`,
`rvUnitTupleValues (monomialMap P A u) = gammaMatrixAction P A (rvUnitTupleValues u)`. -/
theorem vrv_monomialMap (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) :
    rvUnitTupleValues (monomialMap P A u) = gammaMatrixAction P A (rvUnitTupleValues u) :=
  monomial_map_value (rvUnitValueHom (M := M)) A.val u

/-- Coordinate form of `vrv(h_M(u)) = M vrv(u)` in multiplicative notation:
`vrv((h_M(u))_a) = ∏_b vrv(u_b)^{m_{ab}}`. -/
theorem vrv_monomialMap_apply (P : PaperGround M) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort M)ˣ) (a : Fin n) :
    rvUnitValueHom (monomialMap P A u a) = ∏ b : Fin n, rvUnitValueHom (u b) ^ A.val a b :=
  congrFun (vrv_monomialMap P A u) a

/-! ### Full preimage `I^♯` under `vrv` -/

/-- For any subset `I ⊆ Γ^ℓ`, the preimage `I^♯ = rvUnitTupleValues ⁻¹' I` inside
`(Fin ℓ → (CanonicalRV.RVSort M)ˣ)`. -/
def gammaPreimageSet (_P : PaperGround M) {ℓ : ℕ}
    (I : Set (Fin ℓ → Values.Gamma (M := M))) :
    Set (Fin ℓ → (CanonicalRV.RVSort M)ˣ) :=
  rvUnitTupleValues ⁻¹' I

@[simp] theorem mem_gammaPreimageSet_iff (P : PaperGround M) {ℓ : ℕ}
    (I : Set (Fin ℓ → Values.Gamma (M := M)))
    (u : Fin ℓ → (CanonicalRV.RVSort M)ˣ) :
    u ∈ gammaPreimageSet P I ↔ rvUnitTupleValues u ∈ I :=
  Iff.rfl

/-- `P.B_Γ`-definable version of `I^♯`: for a `P.B_Γ`-definable set `I ⊆ Γ^ℓ`
(`GammaGroundGammaPiece P.hc P.B_Γ ℓ`), `gammaPreimage P I` is its preimage under `vrv` in
`rawRVUnitSpace ℓ` (`gammaGroundRVUnitGammaPreimage I`). -/
def gammaPreimage (P : PaperGround M) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ) :
    GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) ℓ) :=
  gammaGroundRVUnitGammaPreimage I

@[simp] theorem gammaPreimage_carrier (P : PaperGround M) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ) :
    (gammaPreimage P I).carrier = gammaPreimageSet P I.carrier :=
  rfl

@[simp] theorem mem_gammaPreimage_iff (P : PaperGround M) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ)
    (u : Fin ℓ → (CanonicalRV.RVSort M)ˣ) :
    u ∈ (gammaPreimage P I).carrier ↔ rvUnitTupleValues u ∈ I.carrier :=
  Iff.rfl

/-- Surjectivity of `vrv : RV^ℓ → Γ^ℓ` implies `vrv(I^♯) = I`. -/
theorem vrv_image_gammaPreimage (P : PaperGround M) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ) :
    rvUnitTupleValues '' (gammaPreimage P I).carrier = I.carrier :=
  Set.image_preimage_eq I.carrier (rvUnitTupleValues_surjective ℓ)

/-! ### Monomial pieces and monomial decompositions -/

/-- A single monomial piece `U_i` of a definable set `U ⊆ RV^n` over `P.B_Γ`.

Here `U`, `piece` (`U_i`), `values` (`D_i`), `residue` (`V_i`), and `gamma` (`I_i`) are all
`P.B_Γ`-definable (equivalently `P.BT`-definable and plain `P.S`-definable by
`Monomial.gammaGroundDefinable_B_Γ_iff_real`); `m : ℕ` satisfies `0 ≤ m ≤ n` (`m_le`); `ℓ_i` is
`n - m`; and `h_{M_i}(U_i) = V_i × I_i^♯` is expressed via the canonical coordinate split
`Monomial.tupleSplitEquiv m_le : RV^n ≃ RV^{m_i} × RV^{n - m_i}`. -/
structure MonomialPiece (P : PaperGround M) {n : ℕ}
    (U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)) where
  /-- The monomial piece `U_i ⊆ U ⊆ RV^n` (definable over `P.B_Γ`). -/
  piece : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)
  /-- The piece `D_i ⊆ Γ^n` of the partition of `vrv(U)` inducing `U_i` (definable over `P.B_Γ`). -/
  values : GammaGroundGammaPiece P.hc P.B_Γ n
  /-- `U_i` is cut out from `U` by `D_i`: `U_i = U ∩ vrv⁻¹(D_i)`. -/
  piece_eq_cut : piece.carrier = U.carrier ∩ rvUnitTupleValues ⁻¹' values.carrier
  /-- The monomial piece `U_i` is nonempty. -/
  piece_nonempty : piece.carrier.Nonempty
  /-- The unimodular integer matrix `M_i ∈ GL_n(ℤ)`. -/
  matrix : Matrix.GeneralLinearGroup (Fin n) ℤ
  /-- The residue block dimension `m_i` (a natural number, so `0 ≤ m_i`). -/
  m : ℕ
  /-- Upper bound `m_i ≤ n` (so `0 ≤ m_i ≤ n` and `ℓ_i = n - m_i` satisfies `m_i + ℓ_i = n`). -/
  m_le : m ≤ n
  /-- The definable residue factor `V_i ⊆ RV^{m_i}`. -/
  residue : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) m)
  /-- The definable value-group factor `I_i ⊆ Γ^{ℓ_i}`, where `ℓ_i = n - m_i`. -/
  gamma : GammaGroundGammaPiece P.hc P.B_Γ (n - m)
  /-- `V_i` is nonempty. -/
  residue_nonempty : residue.carrier.Nonempty
  /-- `I_i` is nonempty. -/
  gamma_nonempty : gamma.carrier.Nonempty
  /-- The constant value tuple `β_i ∈ Γ^{m_i}` on `V_i`. -/
  beta : Fin m → Values.Gamma (M := M)
  /-- Every coordinate of `β_i` is definable over `P.B_Γ`. -/
  beta_definable : ∀ a : Fin m, GammaDefinableClosureAtBase P.B_Γ (beta a)
  /-- `vrv(V_i) = {β_i}`. -/
  residue_vrv_eq : rvUnitTupleValues '' residue.carrier = {beta}
  /-- `h_{M_i}(U_i) = V_i × I_i^♯` inside `RV^n`, identified with `RV^{m_i} × RV^{n - m_i}` via
  `Monomial.tupleSplitEquiv m_le`. -/
  image_eq :
    monomialMap P matrix '' piece.carrier =
      (Monomial.tupleSplitEquiv m_le) ⁻¹' (residue.carrier ×ˢ (gammaPreimage P gamma).carrier)

/-- A finite monomial decomposition of a `P.B_Γ`-definable set `U ⊆ RV^n`: a family of `size`
`MonomialPiece`s whose value-group projections `values` are pairwise disjoint and partition
`vrv(U)`. -/
structure MonomialDecomposition (P : PaperGround M) {n : ℕ}
    (U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)) where
  /-- Number of monomial pieces in the finite decomposition. -/
  size : ℕ
  /-- The finite indexed family of monomial pieces `(U_i)_{i : Fin size}`. -/
  pieces : Fin size → MonomialPiece P U
  /-- The value-group pieces `(D_i)_i` are pairwise disjoint. -/
  values_pairwise_disjoint :
    ∀ i j : Fin size, i ≠ j → Disjoint (pieces i).values.carrier (pieces j).values.carrier
  /-- The value-group pieces `(D_i)_i` partition `vrv(U)`: `γ ∈ vrv(U) ↔ ∃ i, γ ∈ D_i`. -/
  values_cover :
    ∀ γ : Fin n → Values.Gamma (M := M),
      γ ∈ rvUnitTupleValues '' U.carrier ↔ ∃ i : Fin size, γ ∈ (pieces i).values.carrier

namespace MonomialPiece

variable {P : PaperGround M} {n : ℕ}
variable {U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)}

/-- The free `Γ`-dimension `ℓ_i = n - m_i` of a monomial piece. -/
abbrev freeDim (piece : MonomialPiece P U) : ℕ := n - piece.m

/-- Arithmetic identity `m_i + ℓ_i = n`. -/
theorem m_add_freeDim (piece : MonomialPiece P U) : piece.m + piece.freeDim = n :=
  Nat.add_sub_of_le piece.m_le

/-- Equivalent form of `h_{M_i}(U_i) = V_i × I_i^♯` as an equality in `RV^{m_i} × RV^{ℓ_i}` after
applying the canonical coordinate split `Monomial.tupleSplitEquiv piece.m_le`. -/
theorem image_split_eq (piece : MonomialPiece P U) :
    Monomial.tupleSplitEquiv piece.m_le '' (monomialMap P piece.matrix '' piece.piece.carrier) =
      piece.residue.carrier ×ˢ (gammaPreimage P piece.gamma).carrier := by
  rw [piece.image_eq]
  exact Set.image_preimage_eq _ (Monomial.tupleSplitEquiv piece.m_le).surjective

/-- Equivalent form of `h_{M_i}(U_i) = V_i × I_i^♯` using the embedded `GammaGroundDefSet`
product `Monomial.rvUnitProduct`. -/
theorem image_eq_rvUnitProduct (piece : MonomialPiece P U) :
    monomialMap P piece.matrix '' piece.piece.carrier =
      (Monomial.rvUnitProduct P piece.m_le piece.residue (gammaPreimage P piece.gamma)).carrier :=
  piece.image_eq

/-- Restricting `h_{M_i}` to `U_i` gives a `P.B_Γ`-definable bijection from `U_i` onto the
embedded product `V_i × I_i^♯ ⊆ RV^n`. -/
def unitProductBijection (piece : MonomialPiece P U) :
    GammaGroundBijection piece.piece
      (Monomial.rvUnitProduct P piece.m_le piece.residue (gammaPreimage P piece.gamma)) where
  map :=
    (gammaGroundRVUnitRectangularMonomialMap piece.piece piece.matrix.val).corestrict fun u => by
      change monomialMap P piece.matrix u.val ∈
        (Monomial.rvUnitProduct P piece.m_le piece.residue (gammaPreimage P piece.gamma)).carrier
      rw [← piece.image_eq_rvUnitProduct]
      exact ⟨u.val, u.property, rfl⟩
  bijective := by
    constructor
    · intro x y hxy
      exact Subtype.ext ((monomialEquiv P piece.matrix).injective (congrArg Subtype.val hxy))
    · intro z
      have hz : z.val ∈ monomialMap P piece.matrix '' piece.piece.carrier := by
        rw [piece.image_eq_rvUnitProduct]
        exact z.property
      obtain ⟨x, hx, hxz⟩ := hz
      exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩

@[simp] theorem unitProductBijection_apply (piece : MonomialPiece P U) (u : piece.piece) :
    (piece.unitProductBijection.map u).val = monomialMap P piece.matrix u.val := rfl

/-- Composing the definable bijection induced by `h_{M_i}` with the coordinate split
`RV^n ≃ RV^{m_i} × RV^{ℓ_i}` yields a `P.B_Γ`-definable bijection `U_i ≃ V_i × I_i^♯`. -/
def definableBijection (piece : MonomialPiece P U) :
    GammaGroundBijection piece.piece (piece.residue.prod (gammaPreimage P piece.gamma)) :=
  (Monomial.rvUnitProductBijection P piece.m_le piece.residue (gammaPreimage P piece.gamma)).comp
    piece.unitProductBijection

@[simp] theorem definableBijection_apply (piece : MonomialPiece P U) (u : piece.piece) :
    (piece.definableBijection.map u).val =
      Monomial.tupleSplitEquiv piece.m_le (monomialMap P piece.matrix u.val) := rfl

/-- Because `vrv(V_i) = {β_i}` is a singleton and therefore finite, the `RV[m_i]` object
`Monomial.rvUnitObject P piece.residue` satisfies `gammaGroundResProperty` and belongs to `RES`. -/
theorem residue_isRES (piece : MonomialPiece P U) :
    gammaGroundResProperty (Monomial.rvUnitObject P piece.residue) := by
  let βval := fun a : Fin piece.m => (piece.beta a).val
  apply (Set.finite_singleton βval).subset
  rintro _ ⟨t, ⟨u, rfl⟩, rfl⟩
  have hu : rvUnitTupleValues u.val = piece.beta := by
    have hmem : rvUnitTupleValues u.val ∈ rvUnitTupleValues '' piece.residue.carrier :=
      ⟨u.val, u.property, rfl⟩
    rw [piece.residue_vrv_eq] at hmem
    exact Set.mem_singleton_iff.mp hmem
  change (fun i => Values.vrv ((u.val i : CanonicalRV.RVSort M))) = βval
  funext i
  have hi := congrFun hu i
  exact congrArg Subtype.val hi

/-- Packages the residue factor `V_i` as an object of `RES[m_i]`
(`GammaGroundRESObject P.hc P.B_Γ m_i`) with underlying `RV[m_i]` object
`Monomial.rvUnitObject P piece.residue`. -/
def residueRESObject (piece : MonomialPiece P U) :
    GammaGroundRESObject P.hc P.B_Γ piece.m :=
  ⟨Monomial.rvUnitObject P piece.residue, piece.residue_isRES⟩

@[simp] theorem residueRESObject_obj (piece : MonomialPiece P U) :
    piece.residueRESObject.obj = Monomial.rvUnitObject P piece.residue := rfl

/-- Because `h_{M_i}` gives a definable bijection `U_i ≃ V_i × I_i^♯` and `V_i` lies in
`RES[m_i]`, we obtain `[U_i] = [V_i × I_i^♯]` in `K₊RV[*]`
(`GammaGroundRVPositiveSemiring P.hc P.B_Γ`), where `V_i` is `piece.residueRESObject` and
`I_i^♯` is `Monomial.rvUnitObject P (gammaPreimage P piece.gamma)`. -/
theorem rvClass_eq_product (piece : MonomialPiece P U) :
    gammaGroundRVSemiringClass (Monomial.rvUnitObject P piece.piece) =
      gammaGroundRVSemiringClass
        (piece.residueRESObject.obj.product
          (Monomial.rvUnitObject P (gammaPreimage P piece.gamma))) := by
  let e : GammaGroundBijection
      (Monomial.rvUnitObject P piece.piece).domain
      (piece.residueRESObject.obj.product
        (Monomial.rvUnitObject P (gammaPreimage P piece.gamma))).domain :=
    (Monomial.rvUnitObjectProductBijection P piece.m_le piece.residue (gammaPreimage P piece.gamma)).comp
      ((Monomial.rvUnitObjectBijection P
        (Monomial.rvUnitProduct P piece.m_le piece.residue (gammaPreimage P piece.gamma))).comp
        (piece.unitProductBijection.comp (Monomial.rvUnitObjectBijection P piece.piece).symm))
  exact PositiveGrothendieck.of_iso (gammaGroundRVSemiringPresentation P.hc P.B_Γ)
    ⟨piece.m_add_freeDim.symm, ⟨e⟩⟩

/-- Semiring-product form of `[U_i] = [V_i × I_i^♯]` in `K₊RV[*]`: `[U_i] = [V_i] * [I_i^♯]`. -/
theorem rvClass_eq_mul (piece : MonomialPiece P U) :
    gammaGroundRVSemiringClass (Monomial.rvUnitObject P piece.piece) =
      gammaGroundRVSemiringClass piece.residueRESObject.obj *
        gammaGroundRVSemiringClass (Monomial.rvUnitObject P (gammaPreimage P piece.gamma)) :=
  piece.rvClass_eq_product.trans (gammaGroundRVSemiringClass_product _ _)

/-- Compatibility with the tensor map `Ψ` of (2.1)–(2.2) (`MilnorSection2/Tensor.lean`):
`[U_i] = Ψ([V_i] ⊗ [I_i])` in `K₊RV[*]`. -/
theorem rvClass_eq_psi (piece : MonomialPiece P U) :
    gammaGroundRVSemiringClass (Monomial.rvUnitObject P piece.piece) =
      psi P
        (gammaGroundRESDirectSumClass piece.residueRESObject ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
          gammaGroundGammaSemiringClass (GammaGroundGammaObject.single piece.gamma)) := by
  rw [psi_apply_generators, piece.rvClass_eq_product]
  exact gammaGroundRVSemiringClass_iso
    (gammaGroundRVProductIso (Iso.refl piece.residueRESObject.obj)
      (asIso (show Monomial.rvUnitObject P (gammaPreimage P piece.gamma) ⟶
          (GammaGroundGammaObject.single piece.gamma).rvLift from
        Monomial.gammaPreimageSingleLiftBijection P piece.gamma)))

/-- Fixed-degree form of `[U_i] = [V_i × I_i^♯]` in `K₊RV[n]` (`GammaGroundRVKPlus P.hc P.B_Γ n`),
realizing `V_i × I_i^♯` inside `RV^n` via `Monomial.rvUnitProduct`. -/
theorem rvKPlusClass_eq (piece : MonomialPiece P U) :
    gammaGroundRVClass (Monomial.rvUnitObject P piece.piece) =
      gammaGroundRVClass
        (Monomial.rvUnitObject P
          (Monomial.rvUnitProduct P piece.m_le piece.residue (gammaPreimage P piece.gamma))) := by
  let e : GammaGroundBijection
      (Monomial.rvUnitObject P piece.piece).domain
      (Monomial.rvUnitObject P
        (Monomial.rvUnitProduct P piece.m_le piece.residue (gammaPreimage P piece.gamma))).domain :=
    (Monomial.rvUnitObjectBijection P _).comp
      (piece.unitProductBijection.comp (Monomial.rvUnitObjectBijection P piece.piece).symm)
  exact gammaGroundRVClass_iso (asIso (show _ ⟶ _ from e))

end MonomialPiece

namespace MonomialDecomposition

variable {P : PaperGround M} {n : ℕ}
variable {U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)}

/-- Every piece `D_i` of the value-group partition of `vrv(U)` is nonempty. -/
theorem values_nonempty (D : MonomialDecomposition P U) (i : Fin D.size) :
    (D.pieces i).values.carrier.Nonempty := by
  obtain ⟨u, hu⟩ := (D.pieces i).piece_nonempty
  rw [(D.pieces i).piece_eq_cut] at hu
  exact ⟨rvUnitTupleValues u, hu.2⟩

/-- Each value-group piece `D_i` is precisely `vrv(U_i)`. -/
theorem piece_vrv_eq (D : MonomialDecomposition P U) (i : Fin D.size) :
    rvUnitTupleValues '' (D.pieces i).piece.carrier = (D.pieces i).values.carrier := by
  ext γ
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [(D.pieces i).piece_eq_cut] at hu
    exact hu.2
  · intro hγ
    have hγU : γ ∈ rvUnitTupleValues '' U.carrier := (D.values_cover γ).mpr ⟨i, hγ⟩
    obtain ⟨u, huU, rfl⟩ := hγU
    refine ⟨u, ?_, rfl⟩
    rw [(D.pieces i).piece_eq_cut]
    exact ⟨huU, hγ⟩

/-- Union form of the value-group partition: `⋃ i, D_i = vrv(U)`. -/
theorem values_iUnion_eq (D : MonomialDecomposition P U) :
    (⋃ i : Fin D.size, (D.pieces i).values.carrier) = rvUnitTupleValues '' U.carrier := by
  ext γ
  simp only [Set.mem_iUnion, D.values_cover]

/-- The monomial pieces `(U_i)_i` are pairwise disjoint. -/
theorem pieces_pairwise_disjoint (D : MonomialDecomposition P U) :
    ∀ i j : Fin D.size, i ≠ j → Disjoint (D.pieces i).piece.carrier (D.pieces j).piece.carrier := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hui huj
  rw [(D.pieces i).piece_eq_cut] at hui
  rw [(D.pieces j).piece_eq_cut] at huj
  exact Set.disjoint_left.mp (D.values_pairwise_disjoint i j hij) hui.2 huj.2

/-- The monomial pieces `(U_i)_i` cover `U` (and each lies inside `U`): `u ∈ U ↔ ∃ i, u ∈ U_i`. -/
theorem pieces_cover (D : MonomialDecomposition P U) (u : Fin n → (CanonicalRV.RVSort M)ˣ) :
    u ∈ U.carrier ↔ ∃ i : Fin D.size, u ∈ (D.pieces i).piece.carrier := by
  constructor
  · intro hu
    obtain ⟨i, hi⟩ := (D.values_cover (rvUnitTupleValues u)).mp ⟨u, hu, rfl⟩
    refine ⟨i, ?_⟩
    rw [(D.pieces i).piece_eq_cut]
    exact ⟨hu, hi⟩
  · rintro ⟨i, hi⟩
    rw [(D.pieces i).piece_eq_cut] at hi
    exact hi.1

/-- Union form of the partition of `U`: `⋃ i, U_i = U`. -/
theorem pieces_iUnion_eq (D : MonomialDecomposition P U) :
    (⋃ i : Fin D.size, (D.pieces i).piece.carrier) = U.carrier := by
  ext u
  simp only [Set.mem_iUnion, D.pieces_cover]

/-- Additivity of classes in `K₊RV[*]` over the monomial partition: `[U] = ∑_i [U_i]`. -/
theorem rvClass_eq_sum_pieces (D : MonomialDecomposition P U) :
    gammaGroundRVSemiringClass (Monomial.rvUnitObject P U) =
      ∑ i : Fin D.size, gammaGroundRVSemiringClass (Monomial.rvUnitObject P (D.pieces i).piece) := by
  let A : Fin D.size → GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := M) n) :=
    fun i => (Monomial.rvUnitObject P (D.pieces i).piece).domain
  have hdis : ∀ i j : Fin D.size, i ≠ j → Disjoint (A i).carrier (A j).carrier := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro t ⟨u, rfl⟩ ⟨v, hvu⟩
    have huv : u.val = v.val := by
      funext a
      apply Units.ext
      exact (congrFun hvu a).symm
    exact Set.disjoint_left.mp (D.pieces_pairwise_disjoint i j hij) u.property (huv ▸ v.property)
  have hcov : ∀ t, t ∈ (Monomial.rvUnitObject P U).domain.carrier ↔ ∃ i, t ∈ (A i).carrier := by
    intro t
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨i, hi⟩ := (D.pieces_cover u.val).mp u.property
      exact ⟨i, ⟨u.val, hi⟩, rfl⟩
    · rintro ⟨i, u, rfl⟩
      exact ⟨⟨u.val, (D.pieces_cover u.val).mpr ⟨i, u.property⟩⟩, rfl⟩
  have hpart := gammaGroundRVSemiringClass_finite_partition (Monomial.rvUnitObject P U) A hdis hcov
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact gammaGroundRVSemiringClass_iso
    (asIso (show (Monomial.rvUnitObject P U).restrict (A i) _ ⟶
        Monomial.rvUnitObject P (D.pieces i).piece from
      GammaGroundBijection.id (A i)))

/-- Global class decomposition in `K₊RV[*]`: `[U] = ∑_i [V_i × I_i^♯]`. -/
theorem rvClass_eq_sum (D : MonomialDecomposition P U) :
    gammaGroundRVSemiringClass (Monomial.rvUnitObject P U) =
      ∑ i : Fin D.size,
        gammaGroundRVSemiringClass
          ((D.pieces i).residueRESObject.obj.product
            (Monomial.rvUnitObject P (gammaPreimage P (D.pieces i).gamma))) := by
  rw [D.rvClass_eq_sum_pieces]
  exact Finset.sum_congr rfl fun i _ => (D.pieces i).rvClass_eq_product

end MonomialDecomposition

namespace Monomial

/-- Auxiliary transport building a `MonomialPiece P U` from a `GroundMonomialPiece U` by
identifying `freeArity = n - zeroArity`. -/
def mkPieceOfSplit (P : PaperGround M) {n m l : ℕ} (hml : m + l = n)
    (U piece : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n))
    (values : GammaGroundGammaPiece P.hc P.B_Γ n)
    (hcut : piece.carrier = U.carrier ∩ rvUnitTupleValues ⁻¹' values.carrier)
    (hpiece_ne : piece.carrier.Nonempty)
    (mat : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (residue : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) m))
    (gamma : GammaGroundGammaPiece P.hc P.B_Γ l)
    (hres_ne : residue.carrier.Nonempty)
    (hgam_ne : gamma.carrier.Nonempty)
    (beta : Fin m → Values.Gamma (M := M))
    (hbeta_def : ∀ a : Fin m, GammaDefinableClosureAtBase P.B_Γ (beta a))
    (hres_val : rvUnitTupleValues '' residue.carrier = {beta})
    (himg : integerMonomialMap mat.val '' piece.carrier =
      (fun z : Fin n → (CanonicalRV.RVSort M)ˣ =>
        (fun i : Fin m => z (Fin.cast hml (Fin.castAdd l i)),
         fun j : Fin l => z (Fin.cast hml (Fin.natAdd m j)))) ⁻¹'
        (residue.prod (gammaGroundRVUnitGammaPreimage gamma)).carrier) :
    MonomialPiece P U := by
  have hl : l = n - m := by omega
  subst hl
  have hm : m ≤ n := by omega
  refine
    { piece := piece
      values := values
      piece_eq_cut := hcut
      piece_nonempty := hpiece_ne
      matrix := mat
      m := m
      m_le := hm
      residue := residue
      gamma := gamma
      residue_nonempty := hres_ne
      gamma_nonempty := hgam_ne
      beta := beta
      beta_definable := hbeta_def
      residue_vrv_eq := hres_val
      image_eq := ?_ }
  rw [blockSplit_eq_tupleSplitEquiv hml hm] at himg
  exact himg

theorem mkPieceOfSplit_values (P : PaperGround M) {n m l : ℕ} (hml : m + l = n)
    (U piece : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n))
    (values : GammaGroundGammaPiece P.hc P.B_Γ n)
    (hcut : piece.carrier = U.carrier ∩ rvUnitTupleValues ⁻¹' values.carrier)
    (hpiece_ne : piece.carrier.Nonempty)
    (mat : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (residue : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) m))
    (gamma : GammaGroundGammaPiece P.hc P.B_Γ l)
    (hres_ne : residue.carrier.Nonempty)
    (hgam_ne : gamma.carrier.Nonempty)
    (beta : Fin m → Values.Gamma (M := M))
    (hbeta_def : ∀ a : Fin m, GammaDefinableClosureAtBase P.B_Γ (beta a))
    (hres_val : rvUnitTupleValues '' residue.carrier = {beta})
    (himg : integerMonomialMap mat.val '' piece.carrier =
      (fun z : Fin n → (CanonicalRV.RVSort M)ˣ =>
        (fun i : Fin m => z (Fin.cast hml (Fin.castAdd l i)),
         fun j : Fin l => z (Fin.cast hml (Fin.natAdd m j)))) ⁻¹'
        (residue.prod (gammaGroundRVUnitGammaPreimage gamma)).carrier) :
    (mkPieceOfSplit P hml U piece values hcut hpiece_ne mat residue gamma hres_ne hgam_ne
      beta hbeta_def hres_val himg).values = values := by
  have hl : l = n - m := by omega
  subst hl
  rfl

/-- Auxiliary conversion of a `DiamondIntegral.Section5.GroundMonomialPiece U` into a
`MonomialPiece P U`. -/
def pieceOfGroundMonomialPiece (P : PaperGround M) {n : ℕ}
    {U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)}
    (C : GroundMonomialPiece U) : MonomialPiece P U :=
  mkPieceOfSplit P C.arity_eq U C.source C.values C.source_cut C.source_nonempty
    C.matrix C.residue C.gamma C.residue_nonempty C.gamma_nonempty
    C.beta C.beta_definable C.residue_values C.matrix_image

@[simp] theorem pieceOfGroundMonomialPiece_values (P : PaperGround M) {n : ℕ}
    {U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)}
    (C : GroundMonomialPiece U) :
    (pieceOfGroundMonomialPiece P C).values = C.values :=
  mkPieceOfSplit_values P C.arity_eq U C.source C.values C.source_cut C.source_nonempty
    C.matrix C.residue C.gamma C.residue_nonempty C.gamma_nonempty
    C.beta C.beta_definable C.residue_values C.matrix_image

end Monomial

/-- **Existence of monomial decompositions** (after Definition 2.13, citing [Forey–Yin, Lemma 5.1]).

Proved in the standing setting `P : PaperGround M` over `P.B_Γ` (which defines the exact same sets
as `P.BT = (S, ∅)` and plain `S`-definability, `Monomial.gammaGroundDefinable_B_Γ_iff_real`) from
`DiamondIntegral.Section5.monomial_decomposition_5_12`. Each piece `D.pieces i` carries all clauses
above together with `residueRESObject` (`V_i ∈ RES[m_i]`) and `rvClass_eq_product`
(`[U_i] = [V_i × I_i^♯]` in `K₊RV[*]`). -/
theorem monomialDecomposition_exists (P : PaperGround M) {n : ℕ}
    (U : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := M) n)) :
    Nonempty (MonomialDecomposition P U) := by
  obtain ⟨N, C, hdis, hcov, _⟩ :=
    DiamondIntegral.Section5.monomial_decomposition_5_12
      P.context.uncountable.le P.hs P.h00 P.hsmall P.context.small_gamma
      P.context.nontrivial_definable_gamma U
  refine ⟨{
    size := N
    pieces := fun i => Monomial.pieceOfGroundMonomialPiece P (C i)
    values_pairwise_disjoint := fun i j hij => by
      simpa only [Monomial.pieceOfGroundMonomialPiece_values] using hdis i j hij
    values_cover := fun γ => by
      simpa only [Monomial.pieceOfGroundMonomialPiece_values] using hcov γ
  }⟩

end MotivicMilnor.Section2
