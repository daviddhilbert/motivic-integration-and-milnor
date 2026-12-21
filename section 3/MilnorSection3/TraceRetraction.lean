import MilnorSection2.Tensor
import MilnorSection2.Retraction
import MilnorSection2.Monomial
import MilnorSection2.DiamondEuler
import MilnorSection3.Trace
import FubiniTheorems.Prerequisites.Euler.GammaFunctionProvenance
import FubiniTheorems.Prerequisites.Euler.GammaNamesSubgroup
import FubiniTheorems.Prerequisites.Euler.EulerConstantRegions
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundFiniteGammaSemiringSquare
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundUnmeasuredTensorMap
import FubiniTheorems.Prerequisites.Grothendieck.TensorObjectNormalForm

/-!
# Section 3.1 · `Ψ_M`, the descent of `E_b` and `E_g`, and diagram (3.1)

Formalization of the end of Section 3.1 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin), from the tensor map `Ψ_M` through the descent of `E_b`, `E_g`
under the assumption that `Γ(M)` is divisible, and both versions of the full diagram (3.1).

## Conventions

* Following `MilnorSection2` and `Trace.lean`, the paper's additive value group `Γ` is written
  multiplicatively (`Values.Gamma`), with `1` for additive `0` and `γ ^ n` for additive `n · γ`.
* Auxiliary lemmas live in `MotivicMilnor.Section3.TraceRetraction`; paper definitions and
  statements live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section4.GammaDefinableEuler
open Algebra.GrothendieckAddGroup
open MotivicMilnor.Section2
open scoped BigOperators TensorProduct

namespace MotivicMilnor.Section3

attribute [local instance] gammaGroundUnmeasuredTensorGammaRing
  gammaGroundUnmeasuredTensorFiniteGammaRing gammaGroundUnmeasuredTensorRVRing

local instance traceRetraction_posGammaCommSemiring
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (P : PaperGround U) :
    CommSemiring (GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :=
  inferInstance

local instance traceRetraction_posFiniteGammaCommSemiring
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (P : PaperGround U) :
    CommSemiring (GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ) :=
  inferInstance

local instance traceRetraction_unmeasuredPosTensorCommSemiring
    {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] (P : PaperGround U) :
    CommSemiring (GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) :=
  Algebra.TensorProduct.instCommSemiring

/-! ### Part 1 · `Γ^fin_M`, `R_M ⊗ G_M`, canonical isomorphism, and `Ψ_M` -/

/-! #### Auxiliary lemmas for `Γ^fin_M`, lifting traces, and tensor congruences -/

namespace TraceRetraction

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- If `t ∈ RV(M)` is nonzero, then its valuation `vrv(t)` belongs to `Γ(M)`. -/
theorem vrv_mem_gamma_of_mem_sub (M : TraceSubstructure P) (t : CanonicalRV.RVSort U)
    (htM : t.val ∈ M.sub) (ht0 : t.val ≠ iRVZero) :
    ∃ γ ∈ M.gamma, γ.val = Values.vrv t := by
  obtain ⟨a, ha⟩ := M.rv_surjective_field t htM
  have ha0 : a ≠ 0 := by
    intro h0
    apply ht0
    have h1 : rv U a.val = rvZero U := by rw [h0]; exact rv_zero
    rw [ha] at h1
    exact congrArg Subtype.val h1
  let u : (M.field)ˣ := Units.mk0 a ha0
  refine ⟨vfFieldGammaMap M.field u, ⟨u, rfl⟩, ?_⟩
  rw [vfFieldGammaMap_val]
  change Values.vfValueHom a.val = Values.vrv t
  rw [← ha]
  rfl

/-- For a nonzero `RV`-tuple `t ∈ M.rvPoints k`, decoding it as a `Γ`-tuple lands in
`M.gammaPoints k`. -/
theorem codeDecode_mem_gammaPoints (M : TraceSubstructure P) {k : ℕ}
    (c : (codeSpace ((volumeGammaSpace P.hc).power (Fin k))).Carrier)
    (hcM : ∀ j : Fin k, (gammaCodeTuple c j).val ∈ M.sub) :
    ((volumeGammaSpace P.hc).power (Fin k)).decode c ∈ M.gammaPoints k := by
  intro j
  have ht0 : (gammaCodeTuple c j).val ≠ iRVZero := (c.property j).2
  obtain ⟨γ, hγM, hγval⟩ := vrv_mem_gamma_of_mem_sub M (gammaCodeTuple c j) (hcM j) ht0
  have heq : ((volumeGammaSpace P.hc).power (Fin k)).decode c j = γ := by
    apply Subtype.ext
    exact hγval.symm
  rwa [heq]

/-- Restricting `A ∈ Γ[k]` to a definable family `X ⊆ A` with `A(M) ⊆ X` does not change the
`M`-trace of `A.rvLift`. -/
theorem rvTraceObj_rvLift_restrict_eq (M : HenselianSubstructure P) {k : ℕ}
    (A : GammaGroundGammaObject P.hc P.B_Γ k)
    (X : Fin A.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
    (hX_sub : ∀ i, (X i).carrier ⊆ (A.piece i).carrier)
    (hX_tr : ∀ i, M.gammaTrace (A.piece i).carrier ⊆ (X i).carrier) :
    M.rvTraceObj (A.restrict X).rvLift = M.rvTraceObj A.rvLift := by
  refine Trace.traceRVObj_mk_eq ?_ (fun _ _ => rfl)
  ext w
  constructor
  · rintro ⟨⟨i, ⟨t, ⟨c, hct⟩⟩, htw⟩, hwM⟩
    refine ⟨⟨i, ⟨t, ⟨⟨c.val, hX_sub i c.property⟩, hct⟩⟩, htw⟩, hwM⟩
  · rintro ⟨⟨i, ⟨t, ⟨c, hct⟩⟩, htw⟩, hwM⟩
    have htM : ∀ j : Fin k, (gammaCodeTuple c.val j).val ∈ M.sub := by
      intro j
      have hwj : w (Fin.natAdd A.tags j) = t j := by
        have h := congrArg (fun x : Fin (A.rvPieces.tags + k) → CanonicalRV.RVSort U =>
          x (Fin.natAdd A.rvPieces.tags j)) htw
        let t' : Fin k → CanonicalRV.RVSort U := t
        change Fin.append (rvFamilyTag i) t' (Fin.natAdd A.rvPieces.tags j) =
          w (Fin.natAdd A.rvPieces.tags j) at h
        rw [Fin.append_right] at h
        exact h.symm
      have hctj : gammaCodeTuple c.val j = t j :=
        congrArg (fun x : Fin k → CanonicalRV.RVSort U => x j) hct
      rw [hctj, ← hwj]
      exact hwM (Fin.natAdd A.tags j)
    have hdecM : ((volumeGammaSpace P.hc).power (Fin k)).decode c.val ∈ M.gammaPoints k :=
      codeDecode_mem_gammaPoints M.toTraceSubstructure c.val htM
    have hmemX : ((volumeGammaSpace P.hc).power (Fin k)).decode c.val ∈ (X i).carrier :=
      hX_tr i ⟨c.property, hdecM⟩
    refine ⟨⟨i, ⟨t, ⟨⟨c.val, hmemX⟩, hct⟩⟩, htw⟩, hwM⟩

/-- If `A(M) ≅ B(M)` in `Γ_M[k]`, then `A.rvLift(M) ≅ B.rvLift(M)` in `RV_M[k]`. -/
theorem rvTraceObj_rvLift_iso_of_gammaTrace_iso (M : HenselianSubstructure P) {k : ℕ}
    {A B : GammaGroundGammaObject P.hc P.B_Γ k}
    (h : Nonempty (M.gammaTraceObj A ≅ M.gammaTraceObj B)) :
    Nonempty (M.rvTraceObj A.rvLift ≅ M.rvTraceObj B.rvLift) := by
  obtain ⟨e⟩ := h
  obtain ⟨X, Y, hX_sub, hY_sub, hX_tr, hY_tr, F, _⟩ :=
    (traceGammaHom_iff_exists_restriction M A B e.hom.toEquiv).mp ⟨e.hom, rfl⟩
  obtain ⟨eRV⟩ := gammaGroundGammaHom_lift_iso F
  have hL := rvTraceObj_rvLift_restrict_eq M A X hX_sub hX_tr
  have hR := rvTraceObj_rvLift_restrict_eq M B Y hY_sub hY_tr
  exact ⟨(eqToIso hL.symm).trans ((M.rvTraceFunctor.mapIso eRV).trans (eqToIso hR))⟩

/-- `rvTraceObj` of `(A.product B).rvLift` is isomorphic in `RV_M[k + l]` to the product of
`rvTraceObj A.rvLift` and `rvTraceObj B.rvLift`. -/
theorem rvTraceObj_rvLift_product_iso (M : HenselianSubstructure P) {k l : ℕ}
    (A : GammaGroundGammaObject P.hc P.B_Γ k) (B : GammaGroundGammaObject P.hc P.B_Γ l) :
    Nonempty (M.rvTraceObj (A.product B).rvLift ≅
      (M.rvTraceObj A.rvLift).product (M.rvTraceObj B.rvLift)) := by
  have he : (A.product B).rvLift ≅ A.rvLift.product B.rvLift :=
    asIso (show (A.product B).rvLift ⟶ A.rvLift.product B.rvLift from
      gammaGroundGammaRVProductBijection A B)
  exact ⟨(M.rvTraceFunctor.mapIso he).trans (eqToIso (rvTraceObj_product M A.rvLift B.rvLift))⟩

/-- Invariant defining `gammaTraceToRV M : K₊Γ_M[*] →+* K₊RV_M[*]`. -/
def gammaTraceToRVInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (traceGammaSemiringPresentation M)
      (R := TraceRVPositiveSemiring M) where
  toFun := fun A =>
    traceRVSemiringClass (M.rvTraceObj (Classical.choose A.2.exists_lift).rvLift)
  iso := by
    rintro _ _ ⟨k, T₁, T₂, ⟨e⟩, rfl, rfl⟩
    let A₁ := Classical.choose T₁.exists_lift
    let A₂ := Classical.choose T₂.exists_lift
    have h₁ : M.gammaTraceObj A₁ = T₁ := Classical.choose_spec T₁.exists_lift
    have h₂ : M.gammaTraceObj A₂ = T₂ := Classical.choose_spec T₂.exists_lift
    obtain ⟨eRV⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M
      ⟨(eqToIso h₁).trans (e.trans (eqToIso h₂).symm)⟩
    exact traceRVSemiringClass_iso eRV
  empty := by
    let A₀ := Classical.choose (TraceGammaObj.empty M 0).exists_lift
    have h₀ : M.gammaTraceObj A₀ = M.gammaTraceObj (GammaGroundGammaObject.empty P.hc P.B_Γ 0) :=
      Classical.choose_spec (TraceGammaObj.empty M 0).exists_lift
    obtain ⟨eRV⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M ⟨eqToIso h₀⟩
    rw [traceRVSemiringClass_iso eRV, ← rvTraceHom_class,
      gammaGroundGammaRVSemiringClass_empty, RingHom.map_zero]
  unit := by
    let A₀ := Classical.choose (TraceGammaObj.unit M).exists_lift
    have h₀ : M.gammaTraceObj A₀ = M.gammaTraceObj (GammaGroundGammaObject.unit P.hc P.B_Γ) :=
      Classical.choose_spec (TraceGammaObj.unit M).exists_lift
    obtain ⟨eRV⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M ⟨eqToIso h₀⟩
    rw [traceRVSemiringClass_iso eRV, ← rvTraceHom_class,
      gammaGroundGammaRVSemiringClass_unit, RingHom.map_one]
  product := fun A B => by
    let A₁ := Classical.choose A.2.exists_lift
    let A₂ := Classical.choose B.2.exists_lift
    let A₁₂ := Classical.choose (A.2.product B.2).exists_lift
    have h₁ : M.gammaTraceObj A₁ = A.2 := Classical.choose_spec A.2.exists_lift
    have h₂ : M.gammaTraceObj A₂ = B.2 := Classical.choose_spec B.2.exists_lift
    have h₁₂ : M.gammaTraceObj A₁₂ = A.2.product B.2 :=
      Classical.choose_spec (A.2.product B.2).exists_lift
    have hprod : M.gammaTraceObj A₁₂ = M.gammaTraceObj (A₁.product A₂) := by
      rw [gammaTraceObj_product, h₁, h₂, h₁₂]
    obtain ⟨e1⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M ⟨eqToIso hprod⟩
    obtain ⟨e2⟩ := rvTraceObj_rvLift_product_iso M A₁ A₂
    exact (traceRVSemiringClass_iso (e1.trans e2)).trans (traceRVSemiringClass_product _ _)
  scissor := fun {A B D E} h => by
    have hval {k : ℕ} (T : TraceGammaObj M k) (V : GammaGroundGammaObject P.hc P.B_Γ k)
        (hTV : T = M.gammaTraceObj V) :
        traceRVSemiringClass (M.rvTraceObj (Classical.choose T.exists_lift).rvLift) =
          rvTraceHom M (gammaGroundRVSemiringClass V.rvLift) := by
      obtain ⟨eRV⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M
        ⟨eqToIso ((Classical.choose_spec T.exists_lift).trans hTV)⟩
      rw [traceRVSemiringClass_iso eRV, rvTraceHom_class]
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE]
      change traceRVSemiringClass (M.rvTraceObj (Classical.choose a.exists_lift).rvLift) +
          traceRVSemiringClass (M.rvTraceObj (Classical.choose b.exists_lift).rvLift) =
        traceRVSemiringClass (M.rvTraceObj (Classical.choose d.exists_lift).rvLift) +
          traceRVSemiringClass (M.rvTraceObj (Classical.choose e.exists_lift).rvLift)
      rw [hval a _ ha, hval b _ hb, hval d _ hd, hval e _ he,
        ← RingHom.map_add, ← RingHom.map_add]
      congr 1
      exact gammaGroundGammaRVSemiringClass_scissor ⟨V, X, hX, rfl, rfl, rfl, rfl⟩
    · rw [hA, hB, hD, hE]
      change traceRVSemiringClass (M.rvTraceObj (Classical.choose (TraceGammaObj.empty M k).exists_lift).rvLift) +
          traceRVSemiringClass (M.rvTraceObj (Classical.choose (TraceGammaObj.empty M 0).exists_lift).rvLift) =
        traceRVSemiringClass (M.rvTraceObj (Classical.choose (TraceGammaObj.empty M 0).exists_lift).rvLift) +
          traceRVSemiringClass (M.rvTraceObj (Classical.choose (TraceGammaObj.empty M 0).exists_lift).rvLift)
      rw [hval (TraceGammaObj.empty M k) _ rfl, hval (TraceGammaObj.empty M 0) _ rfl]
      simp only [gammaGroundGammaRVSemiringClass_empty, RingHom.map_zero, add_zero]

/-- Transport ring equivalence along an equality of `RingCon`s. -/
def ringConCongr {R : Type*} [CommSemiring R] {c₁ c₂ : RingCon R} (h : c₁ = c₂) :
    c₁.Quotient ≃+* c₂.Quotient := by
  subst h
  exact RingEquiv.refl _

@[simp] theorem ringConCongr_mk {R : Type*} [CommSemiring R] {c₁ c₂ : RingCon R}
    (h : c₁ = c₂) (a : R) :
    ringConCongr h (c₁.mk' a) = c₂.mk' a := by
  subst h
  rfl

/-- Helper: `RingHom.ker (ringCompletionMap f)` equals `relationIdeal (RingCon.ker f)` for any
surjective semiring homomorphism `f`. -/
theorem ker_ringCompletionMap_of_surjective {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Surjective f) :
    RingHom.ker (ringCompletionMap f) = relationIdeal (fun x y => RingCon.ker f x y) := by
  let c : RingCon R := RingCon.ker f
  have hgen : c = ringConGen (fun x y => c x y) :=
    le_antisymm (fun _ _ h => RingCon.le_ringConGen _ _ h)
      (RingCon.ringConGen_le.mpr fun _ _ h => h)
  let e1 : RingCompletion S ≃+* RingCompletion c.Quotient :=
    ringCompletionCongr (RingCon.quotientKerEquivOfSurjective f hf).symm
  let e2 : RingCompletion c.Quotient ≃+* RingCompletion (ringConGen (fun x y => c x y)).Quotient :=
    ringCompletionCongr (ringConCongr hgen)
  let e : RingCompletion S ≃+* RingCompletion R ⧸ relationIdeal (fun x y => c x y) :=
    (e1.trans e2).trans (completedCongruenceEquiv (fun x y => c x y))
  have hcomp : e.toRingHom.comp (ringCompletionMap f) =
      Ideal.Quotient.mk (relationIdeal (fun x y => c x y)) := by
    apply Algebra.GrothendieckAddGroup.ringHom_ext
    intro a
    change e (ringCompletionMap f (of a)) = Ideal.Quotient.mk _ (of a)
    rw [ringCompletionMap_of]
    have hq : (RingCon.quotientKerEquivOfSurjective f hf).symm (f a) = c.mk' a :=
      (RingCon.quotientKerEquivOfSurjective f hf).symm_apply_eq.mpr rfl
    change completedCongruenceEquiv (fun x y => c x y)
      (ringCompletionCongr (ringConCongr hgen)
        (ringCompletionCongr (RingCon.quotientKerEquivOfSurjective f hf).symm (of (f a)))) = _
    rw [ringCompletionCongr_of, hq, ringCompletionCongr_of, ringConCongr_mk,
      completedCongruenceEquiv_generator]
  ext z
  rw [RingHom.mem_ker, ← e.injective.eq_iff, map_zero]
  have hz := RingHom.congr_fun hcomp z
  change e (ringCompletionMap f z) = Ideal.Quotient.mk (relationIdeal (fun x y => c x y)) z at hz
  rw [hz, Ideal.Quotient.eq_zero_iff_mem]

/-- Helper turning a ring hom from a `CommSemiring` into a commutative `RingCon.Quotient` into an
`Algebra` instance matching `c.instSemiringQuotient` (avoiding the `CommSemiring.toSemiring` vs
`instSemiringQuotient` diamond). -/
@[instance_reducible]
def quotientAlgebraOfRingHom {R S : Type*} [CommSemiring R] [CommSemiring S]
    (c : RingCon S) (f : R →+* c.Quotient) : Algebra R c.Quotient :=
  @RingHom.toAlgebra' R c.Quotient _ c.instSemiringQuotient f (fun r x => mul_comm (f r) x)

end TraceRetraction

section FiniteGammaTraceAndPsiM

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-! #### The category `Γ^fin_M[k]` and its positive Grothendieck semiring `K₊Γ^fin_M[*]` -/

/-- The finite-trace property cutting out `Γ^fin_M[k]` as a full subcategory of `Γ_M[k]`. -/
def traceFiniteGammaProperty (M : HenselianSubstructure P) (k : ℕ) :
    ObjectProperty (TraceGammaObj M k) :=
  fun T => ∃ A : GammaGroundFiniteGammaObject P.hc P.B_Γ k, M.gammaTraceObj A.obj = T

/-- **The category `Γ^fin_M[k]` (Definition 3.1)**.

Full subcategory of `TraceGammaObj M k` consisting of the objects `M.gammaTraceObj A.obj` for
`A ∈ Γ^fin[k]`. -/
abbrev TraceFiniteGammaObj (M : HenselianSubstructure P) (k : ℕ) :=
  (traceFiniteGammaProperty M k).FullSubcategory

/-- The trace object `A(M)` in `Γ^fin_M[k]` associated with `A ∈ Γ^fin[k]`. -/
def HenselianSubstructure.finiteGammaTraceObj (M : HenselianSubstructure P) {k : ℕ}
    (A : GammaGroundFiniteGammaObject P.hc P.B_Γ k) : TraceFiniteGammaObj M k :=
  ⟨M.gammaTraceObj A.obj, ⟨A, rfl⟩⟩

/-- The trace functor `Γ^fin[k] ⥤ Γ^fin_M[k]`. -/
def HenselianSubstructure.finiteGammaTraceFunctor (M : HenselianSubstructure P) {k : ℕ} :
    GammaGroundFiniteGammaObject P.hc P.B_Γ k ⥤ TraceFiniteGammaObj M k where
  obj := M.finiteGammaTraceObj
  map F := ObjectProperty.homMk (M.gammaTraceHomOfHom F.hom)
  map_id _ := by
    apply InducedCategory.hom_ext
    exact TraceGammaHom.ext (Equiv.ext fun _ => rfl)
  map_comp _ _ := by
    apply InducedCategory.hom_ext
    exact TraceGammaHom.ext (Equiv.ext fun _ => rfl)

/-- Graded objects of `Γ^fin_M[*] = ⨆_k Γ^fin_M[k]`. -/
abbrev GradedTraceFiniteGammaObj (M : HenselianSubstructure P) :=
  Σ k : ℕ, TraceFiniteGammaObj M k

/-- Empty object in `Γ^fin_M[k]`. -/
def TraceFiniteGammaObj.empty (M : HenselianSubstructure P) (k : ℕ) : TraceFiniteGammaObj M k :=
  M.finiteGammaTraceObj (GammaGroundFiniteGammaObject.empty P.hc P.B_Γ k)

/-- Unit object in `Γ^fin_M[0]`. -/
def TraceFiniteGammaObj.unit (M : HenselianSubstructure P) : TraceFiniteGammaObj M 0 :=
  M.finiteGammaTraceObj (GammaGroundFiniteGammaObject.unit P.hc P.B_Γ)

/-- Cartesian product in `Γ^fin_M[*]`. -/
def TraceFiniteGammaObj.product {M : HenselianSubstructure P} {k l : ℕ}
    (T₁ : TraceFiniteGammaObj M k) (T₂ : TraceFiniteGammaObj M l) :
    TraceFiniteGammaObj M (k + l) :=
  ⟨T₁.obj.product T₂.obj, by
    obtain ⟨A₁, hA₁⟩ := T₁.property
    obtain ⟨A₂, hA₂⟩ := T₂.property
    exact ⟨A₁.product A₂, by rw [← hA₁, ← hA₂]; exact gammaTraceObj_product M A₁.obj A₂.obj⟩⟩

/-- Fixed-degree scissor relation in `Γ^fin_M[k]`. -/
def traceFiniteGammaScissor {M : HenselianSubstructure P} {k : ℕ}
    (A B D E : TraceFiniteGammaObj M k) : Prop :=
  ∃ (V : GammaGroundFiniteGammaObject P.hc P.B_Γ k)
    (X : Fin V.obj.tags → GammaGroundDefSet P.hc P.B_Γ ((volumeGammaSpace P.hc).power (Fin k)))
    (hX : ∀ i, (X i).carrier ⊆ (V.obj.piece i).carrier),
    A = M.finiteGammaTraceObj (V.restrict X hX) ∧
    B = M.finiteGammaTraceObj (V.restrict (V.obj.difference X) (fun _ _ h => h.1)) ∧
    D = M.finiteGammaTraceObj V ∧ E = TraceFiniteGammaObj.empty M k

/-- Graded scissor relation on `GradedTraceFiniteGammaObj M`. -/
def gradedTraceFiniteGammaScissor {M : HenselianSubstructure P}
    (A B D E : GradedTraceFiniteGammaObj M) : Prop :=
  (∃ k, ∃ a b d e : TraceFiniteGammaObj M k,
    traceFiniteGammaScissor a b d e ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩ ∧ D = ⟨k, d⟩ ∧ E = ⟨k, e⟩) ∨
  (∃ k, A = ⟨k, TraceFiniteGammaObj.empty M k⟩ ∧ B = ⟨0, TraceFiniteGammaObj.empty M 0⟩ ∧
    D = ⟨0, TraceFiniteGammaObj.empty M 0⟩ ∧ E = ⟨0, TraceFiniteGammaObj.empty M 0⟩)

/-- Positive Grothendieck semiring presentation of `Γ^fin_M[*]`. -/
def traceFiniteGammaSemiringPresentation (M : HenselianSubstructure P) :
    PositiveGrothendieck.Presentation (GradedTraceFiniteGammaObj M) where
  iso A B := ∃ k, ∃ a b : TraceFiniteGammaObj M k, Nonempty (a ≅ b) ∧ A = ⟨k, a⟩ ∧ B = ⟨k, b⟩
  empty := ⟨0, TraceFiniteGammaObj.empty M 0⟩
  unit := ⟨0, TraceFiniteGammaObj.unit M⟩
  product A B := ⟨A.1 + B.1, A.2.product B.2⟩
  scissor := gradedTraceFiniteGammaScissor

/-- **The `M`-constructible finite-`Γ` Grothendieck semiring `K₊Γ^fin_M[*]`**.

Defined as `PositiveGrothendieck.KPlus (traceFiniteGammaSemiringPresentation M)`. -/
abbrev TraceFiniteGammaPositiveSemiring (M : HenselianSubstructure P) :=
  PositiveGrothendieck.KPlus (traceFiniteGammaSemiringPresentation M)

/-- The `M`-constructible finite-`Γ` Grothendieck ring `K Γ^fin_M[*]`. -/
abbrev TraceFiniteGammaGrothendieckRing (M : HenselianSubstructure P) :=
  Algebra.GrothendieckAddGroup (TraceFiniteGammaPositiveSemiring M)

/-- Class `[T]` of `T ∈ Γ^fin_M[k]` in `K₊Γ^fin_M[*]`. -/
def traceFiniteGammaSemiringClass {M : HenselianSubstructure P} {k : ℕ}
    (T : TraceFiniteGammaObj M k) : TraceFiniteGammaPositiveSemiring M :=
  PositiveGrothendieck.of (traceFiniteGammaSemiringPresentation M) ⟨k, T⟩

theorem traceFiniteGammaSemiringClass_iso {M : HenselianSubstructure P} {k : ℕ}
    {T₁ T₂ : TraceFiniteGammaObj M k} (e : T₁ ≅ T₂) :
    traceFiniteGammaSemiringClass T₁ = traceFiniteGammaSemiringClass T₂ :=
  PositiveGrothendieck.of_iso (traceFiniteGammaSemiringPresentation M) ⟨k, T₁, T₂, ⟨e⟩, rfl, rfl⟩

@[simp] theorem traceFiniteGammaSemiringClass_empty (M : HenselianSubstructure P) (k : ℕ) :
    traceFiniteGammaSemiringClass (TraceFiniteGammaObj.empty M k) = 0 := by
  have h := PositiveGrothendieck.of_scissor (traceFiniteGammaSemiringPresentation M)
    (Or.inr ⟨k, rfl, rfl, rfl, rfl⟩)
  have he : PositiveGrothendieck.of (traceFiniteGammaSemiringPresentation M)
      ⟨0, TraceFiniteGammaObj.empty M 0⟩ = 0 := PositiveGrothendieck.of_empty _
  rw [he, add_zero, add_zero] at h
  exact h

@[simp] theorem traceFiniteGammaSemiringClass_unit (M : HenselianSubstructure P) :
    traceFiniteGammaSemiringClass (TraceFiniteGammaObj.unit M) = 1 :=
  PositiveGrothendieck.of_unit (traceFiniteGammaSemiringPresentation M)

theorem traceFiniteGammaSemiringClass_product {M : HenselianSubstructure P} {k l : ℕ}
    (T₁ : TraceFiniteGammaObj M k) (T₂ : TraceFiniteGammaObj M l) :
    traceFiniteGammaSemiringClass (T₁.product T₂) =
      traceFiniteGammaSemiringClass T₁ * traceFiniteGammaSemiringClass T₂ :=
  PositiveGrothendieck.of_product (traceFiniteGammaSemiringPresentation M) ⟨k, T₁⟩ ⟨l, T₂⟩

theorem traceFiniteGammaSemiringClass_scissor {M : HenselianSubstructure P} {k : ℕ}
    {A B D E : TraceFiniteGammaObj M k} (h : traceFiniteGammaScissor A B D E) :
    traceFiniteGammaSemiringClass A + traceFiniteGammaSemiringClass B =
      traceFiniteGammaSemiringClass D + traceFiniteGammaSemiringClass E :=
  PositiveGrothendieck.of_scissor (traceFiniteGammaSemiringPresentation M)
    (Or.inl ⟨k, A, B, D, E, h, rfl, rfl, rfl, rfl⟩)

/-- Invariant lifting `Γ^fin[*]` objects to `K₊Γ^fin_M[*]`. -/
def TraceRetraction.finiteGammaTraceHomInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (gammaGroundFiniteGammaSemiringPresentation P.hc P.B_Γ)
      (R := TraceFiniteGammaPositiveSemiring M) where
  toFun := fun A => traceFiniteGammaSemiringClass (M.finiteGammaTraceObj A.2)
  iso := by
    rintro _ _ ⟨k, a, b, ⟨e⟩, rfl, rfl⟩
    exact traceFiniteGammaSemiringClass_iso (M.finiteGammaTraceFunctor.mapIso e)
  empty := traceFiniteGammaSemiringClass_empty M 0
  unit := traceFiniteGammaSemiringClass_unit M
  product := fun A B => by
    change traceFiniteGammaSemiringClass (M.finiteGammaTraceObj (A.2.product B.2)) = _
    have hp : M.finiteGammaTraceObj (A.2.product B.2) =
        (M.finiteGammaTraceObj A.2).product (M.finiteGammaTraceObj B.2) :=
      ObjectProperty.FullSubcategory.ext (gammaTraceObj_product M A.2.obj B.2.obj)
    rw [hp, traceFiniteGammaSemiringClass_product]
  scissor := fun {A B D E} h => by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE]
      cases d with | mk dobj dprop =>
      dsimp only at hd
      subst hd
      let d' : GammaGroundFiniteGammaObject P.hc P.B_Γ k := ⟨dobj, dprop⟩
      have h1 : a = d'.restrict X hX := ObjectProperty.FullSubcategory.ext ha
      have h2 : b = d'.restrict (dobj.difference X) (fun _ _ hx => hx.1) :=
        ObjectProperty.FullSubcategory.ext hb
      have h4 : e = GammaGroundFiniteGammaObject.empty P.hc P.B_Γ k :=
        ObjectProperty.FullSubcategory.ext he
      rw [h1, h2, h4]
      exact traceFiniteGammaSemiringClass_scissor (M := M) ⟨d', X, hX, rfl, rfl, rfl, rfl⟩
    · rw [hA, hB, hD, hE]
      change traceFiniteGammaSemiringClass (TraceFiniteGammaObj.empty M k) +
          traceFiniteGammaSemiringClass (TraceFiniteGammaObj.empty M 0) =
        traceFiniteGammaSemiringClass (TraceFiniteGammaObj.empty M 0) +
          traceFiniteGammaSemiringClass (TraceFiniteGammaObj.empty M 0)
      simp only [traceFiniteGammaSemiringClass_empty, add_zero]

/-- Trace semiring homomorphism `K₊Γ^fin[*] →+* K₊Γ^fin_M[*]` sending `[A] ↦ [A(M)]`. -/
def finiteGammaTraceHom (M : HenselianSubstructure P) :
    GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ →+* TraceFiniteGammaPositiveSemiring M :=
  PositiveGrothendieck.lift (gammaGroundFiniteGammaSemiringPresentation P.hc P.B_Γ)
    (TraceRetraction.finiteGammaTraceHomInvariant M)

@[simp] theorem finiteGammaTraceHom_class (M : HenselianSubstructure P) {k : ℕ}
    (A : GammaGroundFiniteGammaObject P.hc P.B_Γ k) :
    finiteGammaTraceHom M (gammaGroundFiniteGammaSemiringClass A) =
      traceFiniteGammaSemiringClass (M.finiteGammaTraceObj A) :=
  PositiveGrothendieck.lift_of (gammaGroundFiniteGammaSemiringPresentation P.hc P.B_Γ)
    (TraceRetraction.finiteGammaTraceHomInvariant M) ⟨k, A⟩

theorem finiteGammaTraceHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (finiteGammaTraceHom M) := by
  apply positivePresentation_surjective_of_generators (traceFiniteGammaSemiringPresentation M)
  rintro ⟨k, T⟩
  obtain ⟨A, hA⟩ := T.property
  have hT : M.finiteGammaTraceObj A = T := ObjectProperty.FullSubcategory.ext hA
  exact ⟨gammaGroundFiniteGammaSemiringClass A,
    (finiteGammaTraceHom_class M A).trans (congrArg traceFiniteGammaSemiringClass hT)⟩

/-- Groupified trace ring homomorphism `K Γ^fin[*] →+* K Γ^fin_M[*]`. -/
def finiteGammaTraceRingHom (M : HenselianSubstructure P) :
    GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ →+* TraceFiniteGammaGrothendieckRing M :=
  ringCompletionMap (finiteGammaTraceHom M)

/-- Groupified trace ring homomorphism `K RES[*] →+* K RES_M[*]`. -/
def resTraceRingHom (M : HenselianSubstructure P) :
    RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ) →+* TraceRESGrothendieckRing M :=
  ringCompletionMap (resTraceHom M)

@[simp] theorem resTraceRingHom_of (M : HenselianSubstructure P)
    (x : GammaGroundRESDirectSum P.hc P.B_Γ) :
    resTraceRingHom M (of x) = of (resTraceHom M x) :=
  ringCompletionMap_of (resTraceHom M) x

theorem resTraceRingHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (resTraceRingHom M) :=
  ringCompletionMap_surjective (resTraceHom M) (resTraceHom_surjective M)

@[simp] theorem gammaTraceRingHom_of (M : HenselianSubstructure P)
    (x : GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :
    gammaTraceRingHom M (of x) = of (gammaTraceHom M x) :=
  Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ _

theorem gammaTraceRingHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (gammaTraceRingHom M) := by
  intro z
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  obtain ⟨a₀, rfl⟩ := gammaTraceHom_surjective M a
  obtain ⟨b₀, rfl⟩ := gammaTraceHom_surjective M b
  refine ⟨of a₀ - of b₀, ?_⟩
  rw [map_sub, gammaTraceRingHom_of, gammaTraceRingHom_of]

theorem finiteGammaTraceRingHom_surjective (M : HenselianSubstructure P) :
    Function.Surjective (finiteGammaTraceRingHom M) :=
  ringCompletionMap_surjective (finiteGammaTraceHom M) (finiteGammaTraceHom_surjective M)

/-! #### The `M`-constructible coefficient square `K₊Γ^fin_M[*] → K₊RES_M[*], K₊Γ_M[*] → K₊RV_M[*]` -/

/-- Canonical semiring homomorphism `K₊Γ_M[*] →+* K₊RV_M[*]` sending `[I(M)] ↦ [I^♯(M)]`. -/
def gammaTraceToRV (M : HenselianSubstructure P) :
    TraceGammaPositiveSemiring M →+* TraceRVPositiveSemiring M :=
  PositiveGrothendieck.lift (traceGammaSemiringPresentation M)
    (TraceRetraction.gammaTraceToRVInvariant M)

@[simp] theorem gammaTraceToRV_class (M : HenselianSubstructure P) {k : ℕ}
    (A : GammaGroundGammaObject P.hc P.B_Γ k) :
    gammaTraceToRV M (traceGammaSemiringClass (M.gammaTraceObj A)) =
      traceRVSemiringClass (M.rvTraceObj A.rvLift) := by
  have h1 := PositiveGrothendieck.lift_of (traceGammaSemiringPresentation M)
    (TraceRetraction.gammaTraceToRVInvariant M) ⟨k, M.gammaTraceObj A⟩
  change gammaTraceToRV M (traceGammaSemiringClass (M.gammaTraceObj A)) =
    traceRVSemiringClass (M.rvTraceObj (Classical.choose (M.gammaTraceObj A).exists_lift).rvLift) at h1
  obtain ⟨eRV⟩ := TraceRetraction.rvTraceObj_rvLift_iso_of_gammaTrace_iso M
    ⟨eqToIso (Classical.choose_spec (M.gammaTraceObj A).exists_lift)⟩
  exact h1.trans (traceRVSemiringClass_iso eRV)

theorem gammaTraceToRV_comp_gammaTraceHom (M : HenselianSubstructure P) :
    (gammaTraceToRV M).comp (gammaTraceHom M) =
      (rvTraceHom M).comp (gammaGroundGammaToRVSemiring (hc := P.hc) (ground := P.B_Γ)) := by
  apply positivePresentationHom_ext (gammaGroundGammaSemiringPresentation P.hc P.B_Γ)
  rintro ⟨k, A⟩
  change gammaTraceToRV M (gammaTraceHom M (gammaGroundGammaSemiringClass A)) =
    rvTraceHom M (gammaGroundGammaToRVSemiring (gammaGroundGammaSemiringClass A))
  rw [gammaTraceHom_class, gammaTraceToRV_class, gammaGroundGammaToRVSemiring_class, rvTraceHom_class]

/-- Invariant defining `finiteGammaTraceToGamma M : K₊Γ^fin_M[*] →+* K₊Γ_M[*]`. -/
def TraceRetraction.finiteGammaTraceToGammaInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (traceFiniteGammaSemiringPresentation M)
      (R := TraceGammaPositiveSemiring M) where
  toFun := fun A => traceGammaSemiringClass A.2.obj
  iso := by
    rintro _ _ ⟨k, a, b, ⟨e⟩, rfl, rfl⟩
    exact traceGammaSemiringClass_iso ((traceFiniteGammaProperty M k).ι.mapIso e)
  empty := traceGammaSemiringClass_empty M 0
  unit := traceGammaSemiringClass_unit M
  product := fun A B => traceGammaSemiringClass_product A.2.obj B.2.obj
  scissor := fun {A B D E} h => by
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE, ha, hb, hd, he]
      exact traceGammaSemiringClass_scissor ⟨V.obj, X, hX, rfl, rfl, rfl, rfl⟩
    · rw [hA, hB, hD, hE]
      change traceGammaSemiringClass (TraceGammaObj.empty M k) +
          traceGammaSemiringClass (TraceGammaObj.empty M 0) =
        traceGammaSemiringClass (TraceGammaObj.empty M 0) +
          traceGammaSemiringClass (TraceGammaObj.empty M 0)
      simp only [traceGammaSemiringClass_empty, add_zero]

/-- Canonical semiring homomorphism `K₊Γ^fin_M[*] →+* K₊Γ_M[*]`. -/
def finiteGammaTraceToGamma (M : HenselianSubstructure P) :
    TraceFiniteGammaPositiveSemiring M →+* TraceGammaPositiveSemiring M :=
  PositiveGrothendieck.lift (traceFiniteGammaSemiringPresentation M)
    (TraceRetraction.finiteGammaTraceToGammaInvariant M)

@[simp] theorem finiteGammaTraceToGamma_class (M : HenselianSubstructure P) {k : ℕ}
    (T : TraceFiniteGammaObj M k) :
    finiteGammaTraceToGamma M (traceFiniteGammaSemiringClass T) =
      traceGammaSemiringClass T.obj :=
  PositiveGrothendieck.lift_of (traceFiniteGammaSemiringPresentation M)
    (TraceRetraction.finiteGammaTraceToGammaInvariant M) ⟨k, T⟩

theorem finiteGammaTraceToGamma_comp_finiteGammaTraceHom (M : HenselianSubstructure P) :
    (finiteGammaTraceToGamma M).comp (finiteGammaTraceHom M) =
      (gammaTraceHom M).comp
        (gammaGroundFiniteGammaToGammaSemiring (hc := P.hc) (ground := P.B_Γ)) := by
  apply positivePresentationHom_ext (gammaGroundFiniteGammaSemiringPresentation P.hc P.B_Γ)
  rintro ⟨k, A⟩
  change finiteGammaTraceToGamma M (finiteGammaTraceHom M (gammaGroundFiniteGammaSemiringClass A)) =
    gammaTraceHom M (gammaGroundFiniteGammaToGammaSemiring (gammaGroundFiniteGammaSemiringClass A))
  rw [finiteGammaTraceHom_class, finiteGammaTraceToGamma_class,
    gammaGroundFiniteGammaToGammaSemiring_class, gammaTraceHom_class]
  rfl

/-- Invariant defining `finiteGammaTraceToRES M : K₊Γ^fin_M[*] →+* K₊RES_M[*]`. -/
def TraceRetraction.finiteGammaTraceToRESInvariant (M : HenselianSubstructure P) :
    PositiveGrothendieck.Invariant (traceFiniteGammaSemiringPresentation M)
      (R := TraceRESPositiveSemiring M) where
  toFun := fun A =>
    traceRESSemiringClass (M.resTraceObj (Classical.choose A.2.property).resLift)
  iso := by
    rintro _ _ ⟨k, T₁, T₂, ⟨e⟩, rfl, rfl⟩
    let A₁ := Classical.choose T₁.property
    let A₂ := Classical.choose T₂.property
    have h₁ : M.gammaTraceObj A₁.obj = T₁.obj := Classical.choose_spec T₁.property
    have h₂ : M.gammaTraceObj A₂.obj = T₂.obj := Classical.choose_spec T₂.property
    obtain ⟨eRV⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M
      ⟨(eqToIso h₁).trans (((traceFiniteGammaProperty M k).ι.mapIso e).trans (eqToIso h₂).symm)⟩
    exact traceRESSemiringClass_iso ((traceResProperty M k).isoMk eRV)
  empty := by
    apply resTraceToRV_injective M
    rw [RingHom.map_zero, resTraceToRV_class]
    let A₀ := Classical.choose (TraceFiniteGammaObj.empty M 0).property
    have h₀ : M.gammaTraceObj A₀.obj = M.gammaTraceObj (GammaGroundGammaObject.empty P.hc P.B_Γ 0) :=
      Classical.choose_spec (TraceFiniteGammaObj.empty M 0).property
    obtain ⟨eRV⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M ⟨eqToIso h₀⟩
    exact (traceRVSemiringClass_iso eRV).trans (by
      rw [← rvTraceHom_class, gammaGroundGammaRVSemiringClass_empty, RingHom.map_zero])
  unit := by
    apply resTraceToRV_injective M
    rw [RingHom.map_one, resTraceToRV_class]
    let A₀ := Classical.choose (TraceFiniteGammaObj.unit M).property
    have h₀ : M.gammaTraceObj A₀.obj = M.gammaTraceObj (GammaGroundGammaObject.unit P.hc P.B_Γ) :=
      Classical.choose_spec (TraceFiniteGammaObj.unit M).property
    obtain ⟨eRV⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M ⟨eqToIso h₀⟩
    exact (traceRVSemiringClass_iso eRV).trans (by
      rw [← rvTraceHom_class, gammaGroundGammaRVSemiringClass_unit, RingHom.map_one])
  product := fun A B => by
    apply resTraceToRV_injective M
    rw [RingHom.map_mul, resTraceToRV_class, resTraceToRV_class, resTraceToRV_class]
    let A₁ := Classical.choose A.2.property
    let A₂ := Classical.choose B.2.property
    let A₁₂ := Classical.choose (A.2.product B.2).property
    have h₁ : M.gammaTraceObj A₁.obj = A.2.obj := Classical.choose_spec A.2.property
    have h₂ : M.gammaTraceObj A₂.obj = B.2.obj := Classical.choose_spec B.2.property
    have h₁₂ : M.gammaTraceObj A₁₂.obj = A.2.obj.product B.2.obj :=
      Classical.choose_spec (A.2.product B.2).property
    have hprod : M.gammaTraceObj A₁₂.obj = M.gammaTraceObj (A₁.obj.product A₂.obj) := by
      rw [gammaTraceObj_product, h₁, h₂, h₁₂]
    obtain ⟨e1⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M ⟨eqToIso hprod⟩
    obtain ⟨e2⟩ := rvTraceObj_rvLift_product_iso M A₁.obj A₂.obj
    exact (traceRVSemiringClass_iso (e1.trans e2)).trans (traceRVSemiringClass_product _ _)
  scissor := fun {A B D E} h => by
    apply resTraceToRV_injective M
    rw [RingHom.map_add, RingHom.map_add]
    have hval {k : ℕ} (T : TraceFiniteGammaObj M k)
        (V : GammaGroundFiniteGammaObject P.hc P.B_Γ k) (hTV : T = M.finiteGammaTraceObj V) :
        resTraceToRV M
            (traceRESSemiringClass (M.resTraceObj (Classical.choose T.property).resLift)) =
          rvTraceHom M (gammaGroundRVSemiringClass V.obj.rvLift) := by
      rw [resTraceToRV_class]
      have hTobj : M.gammaTraceObj (Classical.choose T.property).obj = M.gammaTraceObj V.obj :=
        (Classical.choose_spec T.property).trans (congrArg ObjectProperty.FullSubcategory.obj hTV)
      obtain ⟨eRV⟩ := rvTraceObj_rvLift_iso_of_gammaTrace_iso M ⟨eqToIso hTobj⟩
      exact (traceRVSemiringClass_iso eRV).trans (rvTraceHom_class M _).symm
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE]
      change resTraceToRV M (traceRESSemiringClass (M.resTraceObj (Classical.choose a.property).resLift)) +
          resTraceToRV M (traceRESSemiringClass (M.resTraceObj (Classical.choose b.property).resLift)) =
        resTraceToRV M (traceRESSemiringClass (M.resTraceObj (Classical.choose d.property).resLift)) +
          resTraceToRV M (traceRESSemiringClass (M.resTraceObj (Classical.choose e.property).resLift))
      rw [hval a _ ha, hval b _ hb, hval d _ hd, hval e _ he,
        ← RingHom.map_add, ← RingHom.map_add]
      congr 1
      exact gammaGroundGammaRVSemiringClass_scissor ⟨V.obj, X, hX, rfl, rfl, rfl, rfl⟩
    · rw [hA, hB, hD, hE]
      change resTraceToRV M (traceRESSemiringClass (M.resTraceObj (Classical.choose (TraceFiniteGammaObj.empty M k).property).resLift)) +
          resTraceToRV M (traceRESSemiringClass (M.resTraceObj (Classical.choose (TraceFiniteGammaObj.empty M 0).property).resLift)) =
        resTraceToRV M (traceRESSemiringClass (M.resTraceObj (Classical.choose (TraceFiniteGammaObj.empty M 0).property).resLift)) +
          resTraceToRV M (traceRESSemiringClass (M.resTraceObj (Classical.choose (TraceFiniteGammaObj.empty M 0).property).resLift))
      rw [hval (TraceFiniteGammaObj.empty M k) _ rfl, hval (TraceFiniteGammaObj.empty M 0) _ rfl]
      simp only [GammaGroundFiniteGammaObject.empty, gammaGroundGammaRVSemiringClass_empty,
        RingHom.map_zero, add_zero]

/-- Canonical semiring homomorphism `K₊Γ^fin_M[*] →+* K₊RES_M[*]` sending `[A(M)] ↦ [A^♯(M)]`. -/
def finiteGammaTraceToRES (M : HenselianSubstructure P) :
    TraceFiniteGammaPositiveSemiring M →+* TraceRESPositiveSemiring M :=
  PositiveGrothendieck.lift (traceFiniteGammaSemiringPresentation M)
    (TraceRetraction.finiteGammaTraceToRESInvariant M)

@[simp] theorem finiteGammaTraceToRES_class (M : HenselianSubstructure P) {k : ℕ}
    (A : GammaGroundFiniteGammaObject P.hc P.B_Γ k) :
    finiteGammaTraceToRES M (traceFiniteGammaSemiringClass (M.finiteGammaTraceObj A)) =
      traceRESSemiringClass (M.resTraceObj A.resLift) := by
  have h1 := PositiveGrothendieck.lift_of (traceFiniteGammaSemiringPresentation M)
    (TraceRetraction.finiteGammaTraceToRESInvariant M) ⟨k, M.finiteGammaTraceObj A⟩
  change finiteGammaTraceToRES M (traceFiniteGammaSemiringClass (M.finiteGammaTraceObj A)) =
    traceRESSemiringClass (M.resTraceObj (Classical.choose (M.finiteGammaTraceObj A).property).resLift) at h1
  obtain ⟨eRV⟩ := TraceRetraction.rvTraceObj_rvLift_iso_of_gammaTrace_iso M
    ⟨eqToIso (Classical.choose_spec (M.finiteGammaTraceObj A).property)⟩
  exact h1.trans (traceRESSemiringClass_iso ((traceResProperty M k).isoMk eRV))

theorem finiteGammaTraceToRES_comp_finiteGammaTraceHom (M : HenselianSubstructure P) :
    (finiteGammaTraceToRES M).comp (finiteGammaTraceHom M) =
      (resTraceHom M).comp
        (gammaGroundFiniteGammaToRESSemiring (hc := P.hc) (ground := P.B_Γ)) := by
  apply positivePresentationHom_ext (gammaGroundFiniteGammaSemiringPresentation P.hc P.B_Γ)
  rintro ⟨k, A⟩
  change finiteGammaTraceToRES M (finiteGammaTraceHom M (gammaGroundFiniteGammaSemiringClass A)) =
    resTraceHom M (gammaGroundFiniteGammaToRESSemiring (gammaGroundFiniteGammaSemiringClass A))
  rw [finiteGammaTraceHom_class, finiteGammaTraceToRES_class,
    gammaGroundFiniteGammaToRESSemiring_class, resTraceHom_class]

/-- Commutativity of the `M`-constructible coefficient square:
`K₊Γ^fin_M[*] → K₊RES_M[*] → K₊RV_M[*]` equals `K₊Γ^fin_M[*] → K₊Γ_M[*] → K₊RV_M[*]`. -/
theorem traceFiniteGamma_semiring_square (M : HenselianSubstructure P) :
    (resTraceToRV M).comp (finiteGammaTraceToRES M) =
      (gammaTraceToRV M).comp (finiteGammaTraceToGamma M) := by
  apply positivePresentationHom_ext (traceFiniteGammaSemiringPresentation M)
  rintro ⟨k, T⟩
  obtain ⟨A, hA⟩ := T.property
  have hT : M.finiteGammaTraceObj A = T := ObjectProperty.FullSubcategory.ext hA
  subst hT
  change resTraceToRV M (finiteGammaTraceToRES M (traceFiniteGammaSemiringClass (M.finiteGammaTraceObj A))) =
    gammaTraceToRV M (finiteGammaTraceToGamma M (traceFiniteGammaSemiringClass (M.finiteGammaTraceObj A)))
  rw [finiteGammaTraceToRES_class, resTraceToRV_class, finiteGammaTraceToGamma_class]
  change traceRVSemiringClass (M.rvTraceObj A.obj.rvLift) =
    gammaTraceToRV M (traceGammaSemiringClass (M.gammaTraceObj A.obj))
  rw [gammaTraceToRV_class]

/-- `K₊Γ^fin_M[*]`-algebra structure on `K₊RES_M[*]`. -/
instance traceFiniteGammaRESAlgebra (M : HenselianSubstructure P) :
    Algebra (TraceFiniteGammaPositiveSemiring M) (TraceRESPositiveSemiring M) :=
  (finiteGammaTraceToRES M).toAlgebra

/-- `K₊Γ^fin_M[*]`-algebra structure on `K₊Γ_M[*]`. -/
instance traceFiniteGammaGammaAlgebra (M : HenselianSubstructure P) :
    Algebra (TraceFiniteGammaPositiveSemiring M) (TraceGammaPositiveSemiring M) :=
  (finiteGammaTraceToGamma M).toAlgebra

/-- `K₊Γ^fin_M[*]`-algebra structure on `K₊RV_M[*]`. -/
instance traceFiniteGammaRVAlgebra (M : HenselianSubstructure P) :
    Algebra (TraceFiniteGammaPositiveSemiring M) (TraceRVPositiveSemiring M) :=
  ((resTraceToRV M).comp (finiteGammaTraceToRES M)).toAlgebra

/-- `K₊Γ^fin_M[*]`-algebra structure on `K₊RV[*] / R_M`, transported along
`rvTraceQuotientEquiv M : K₊RV_M[*] ≃+* K₊RV[*] / R_M`. -/
instance traceFiniteGammaRVQuotientAlgebra (M : HenselianSubstructure P) :
    Algebra (TraceFiniteGammaPositiveSemiring M) (rvTraceCongruence M).Quotient :=
  TraceRetraction.quotientAlgebraOfRingHom (rvTraceCongruence M)
    ((rvTraceQuotientEquiv M).toRingHom.comp
      ((resTraceToRV M).comp (finiteGammaTraceToRES M)))

/-- The `M`-constructible balanced positive tensor semiring
`K₊RES_M[*] ⊗_{K₊Γ^fin_M[*]} K₊Γ_M[*]`. -/
abbrev TraceUnmeasuredPositiveTensor (M : HenselianSubstructure P) :=
  TraceRESPositiveSemiring M ⊗[TraceFiniteGammaPositiveSemiring M] TraceGammaPositiveSemiring M

instance traceUnmeasuredPositiveTensorCommSemiring (M : HenselianSubstructure P) :
    CommSemiring (TraceUnmeasuredPositiveTensor M) :=
  Algebra.TensorProduct.instCommSemiring

/-- The `M`-constructible balanced Grothendieck tensor ring
`K RES_M[*] ⊗_{K Γ^fin_M[*]} K Γ_M[*]`. -/
abbrev TraceUnmeasuredGroupTensor (M : HenselianSubstructure P) :=
  TraceRESGrothendieckRing M ⊗[TraceFiniteGammaGrothendieckRing M] TraceGammaGrothendieckRing M

local instance traceFiniteGammaGroupCommRing (M : HenselianSubstructure P) :
    CommRing (TraceFiniteGammaGrothendieckRing M) := inferInstance

local instance traceRESGroupCommRing (M : HenselianSubstructure P) :
    CommRing (TraceRESGrothendieckRing M) := inferInstance

local instance traceGammaGroupCommRing (M : HenselianSubstructure P) :
    CommRing (TraceGammaGrothendieckRing M) := inferInstance

local instance traceRVGroupCommRing (M : HenselianSubstructure P) :
    CommRing (TraceRVGrothendieckRing M) := inferInstance

instance traceUnmeasuredGroupTensorCommRing (M : HenselianSubstructure P) :
    CommRing (TraceUnmeasuredGroupTensor M) := inferInstance

/-! #### The semiring congruence `R_M ⊗ G_M` and the canonical tensor isomorphism -/

/-- **The semiring congruence `R_M ⊗ G_M` on `K₊RES[*] ⊗_{K₊Γ^fin[*]} K₊Γ[*]`**.

In Lean this is a `RingCon` on `GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ` generated by
`(a₁ ⊗ₜ 1, a₂ ⊗ₜ 1)` for `(a₁, a₂) ∈ resTraceCongruence M` and `(1 ⊗ₜ b₁, 1 ⊗ₜ b₂)` for
`(b₁, b₂) ∈ gammaTraceCongruence M` (shown equal to the congruence generated by all
`(a₁ ⊗ₜ b₁, a₂ ⊗ₜ b₂)` in `tensorTraceCongruence_eq_gen_tmul`). -/
def tensorTraceCongruence (M : HenselianSubstructure P) :
    RingCon (GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) :=
  ringConGen fun x y =>
    (∃ a₁ a₂ : GammaGroundRESDirectSum P.hc P.B_Γ,
      resTraceCongruence M a₁ a₂ ∧
      x = a₁ ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] 1 ∧
      y = a₂ ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] 1) ∨
    (∃ b₁ b₂ : GammaGroundGammaPositiveSemiring P.hc P.B_Γ,
      gammaTraceCongruence M b₁ b₂ ∧
      x = 1 ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b₁ ∧
      y = 1 ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b₂)

theorem tensorTraceCongruence_tmul_left (M : HenselianSubstructure P)
    {a₁ a₂ : GammaGroundRESDirectSum P.hc P.B_Γ} (h : resTraceCongruence M a₁ a₂) :
    tensorTraceCongruence M
      (a₁ ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] 1)
      (a₂ ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] 1) :=
  RingCon.le_ringConGen _ _ (Or.inl ⟨a₁, a₂, h, rfl, rfl⟩)

theorem tensorTraceCongruence_tmul_right (M : HenselianSubstructure P)
    {b₁ b₂ : GammaGroundGammaPositiveSemiring P.hc P.B_Γ} (h : gammaTraceCongruence M b₁ b₂) :
    tensorTraceCongruence M
      (1 ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b₁)
      (1 ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b₂) :=
  RingCon.le_ringConGen _ _ (Or.inr ⟨b₁, b₂, h, rfl, rfl⟩)

theorem tensorTraceCongruence_tmul (M : HenselianSubstructure P)
    {a₁ a₂ : GammaGroundRESDirectSum P.hc P.B_Γ}
    {b₁ b₂ : GammaGroundGammaPositiveSemiring P.hc P.B_Γ}
    (ha : resTraceCongruence M a₁ a₂) (hb : gammaTraceCongruence M b₁ b₂) :
    tensorTraceCongruence M
      (a₁ ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b₁)
      (a₂ ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b₂) := by
  have hmul := (tensorTraceCongruence M).mul
    (tensorTraceCongruence_tmul_left M ha) (tensorTraceCongruence_tmul_right M hb)
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using hmul

/-- Equivalent characterization of `R_M ⊗ G_M` as the semiring congruence generated by pairs
`(a₁ ⊗ b₁, a₂ ⊗ b₂)` with `(a₁, a₂) ∈ R_M` and `(b₁, b₂) ∈ G_M`. -/
theorem tensorTraceCongruence_eq_gen_tmul (M : HenselianSubstructure P) :
    tensorTraceCongruence M =
      ringConGen (fun x y =>
        ∃ (a₁ a₂ : GammaGroundRESDirectSum P.hc P.B_Γ)
          (b₁ b₂ : GammaGroundGammaPositiveSemiring P.hc P.B_Γ),
          resTraceCongruence M a₁ a₂ ∧ gammaTraceCongruence M b₁ b₂ ∧
          x = a₁ ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b₁ ∧
          y = a₂ ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b₂) := by
  apply le_antisymm
  · refine RingCon.ringConGen_le.mpr ?_
    rintro x y (⟨a₁, a₂, ha, rfl, rfl⟩ | ⟨b₁, b₂, hb, rfl, rfl⟩)
    · exact RingCon.le_ringConGen _ _ ⟨a₁, a₂, 1, 1, ha, (gammaTraceCongruence M).refl 1, rfl, rfl⟩
    · exact RingCon.le_ringConGen _ _ ⟨1, 1, b₁, b₂, (resTraceCongruence M).refl 1, hb, rfl, rfl⟩
  · refine RingCon.ringConGen_le.mpr ?_
    rintro x y ⟨a₁, a₂, b₁, b₂, ha, hb, rfl, rfl⟩
    exact tensorTraceCongruence_tmul M ha hb

namespace TraceRetraction

/-- Forward semiring homomorphism
`K₊RES[*] ⊗_{K₊Γ^fin[*]} K₊Γ[*] →+* K₊RES_M[*] ⊗_{K₊Γ^fin_M[*]} K₊Γ_M[*]`. -/
def tensorTraceMapRaw (M : HenselianSubstructure P) :
    GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ →+* TraceUnmeasuredPositiveTensor M :=
  balancedSquareMap
    (R := GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ)
    (A := GammaGroundRESDirectSum P.hc P.B_Γ)
    (B := GammaGroundGammaPositiveSemiring P.hc P.B_Γ)
    ((Algebra.TensorProduct.includeLeftRingHom
      (R := TraceFiniteGammaPositiveSemiring M)
      (A := TraceRESPositiveSemiring M)
      (B := TraceGammaPositiveSemiring M)).comp (resTraceHom M))
    ((Algebra.TensorProduct.includeRight
      (R := TraceFiniteGammaPositiveSemiring M)
      (A := TraceRESPositiveSemiring M)
      (B := TraceGammaPositiveSemiring M)).toRingHom.comp (gammaTraceHom M))
    (by
      apply RingHom.ext
      intro r
      simp only [RingHom.comp_apply]
      have hL := RingHom.congr_fun (finiteGammaTraceToRES_comp_finiteGammaTraceHom M) r
      have hR := RingHom.congr_fun (finiteGammaTraceToGamma_comp_finiteGammaTraceHom M) r
      change finiteGammaTraceToRES M (finiteGammaTraceHom M r) =
        resTraceHom M (algebraMap (GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ)
          (GammaGroundRESDirectSum P.hc P.B_Γ) r) at hL
      change finiteGammaTraceToGamma M (finiteGammaTraceHom M r) =
        gammaTraceHom M (algebraMap (GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ)
          (GammaGroundGammaPositiveSemiring P.hc P.B_Γ) r) at hR
      rw [← hL, ← hR]
      exact congrArg (fun f : TraceFiniteGammaPositiveSemiring M →+* TraceUnmeasuredPositiveTensor M =>
          f (finiteGammaTraceHom M r))
        (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
          (R := TraceFiniteGammaPositiveSemiring M)
          (A := TraceRESPositiveSemiring M)
          (B := TraceGammaPositiveSemiring M)))

@[simp] theorem tensorTraceMapRaw_tmul (M : HenselianSubstructure P)
    (a : GammaGroundRESDirectSum P.hc P.B_Γ) (b : GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :
    tensorTraceMapRaw M (a ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b) =
      (resTraceHom M a) ⊗ₜ[TraceFiniteGammaPositiveSemiring M] (gammaTraceHom M b) := by
  rw [tensorTraceMapRaw, balancedSquareMap_tmul]
  change ((resTraceHom M a) ⊗ₜ[TraceFiniteGammaPositiveSemiring M] (1 : TraceGammaPositiveSemiring M)) *
    ((1 : TraceRESPositiveSemiring M) ⊗ₜ[TraceFiniteGammaPositiveSemiring M] (gammaTraceHom M b)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem tensorTraceCongruence_le_ker_raw (M : HenselianSubstructure P) :
    tensorTraceCongruence M ≤ RingCon.ker (tensorTraceMapRaw M) := by
  refine RingCon.ringConGen_le.mpr ?_
  rintro x y (⟨a₁, a₂, ha, rfl, rfl⟩ | ⟨b₁, b₂, hb, rfl, rfl⟩)
  · change tensorTraceMapRaw M (a₁ ⊗ₜ 1) = tensorTraceMapRaw M (a₂ ⊗ₜ 1)
    rw [tensorTraceMapRaw_tmul, tensorTraceMapRaw_tmul]
    change resTraceHom M a₁ = resTraceHom M a₂ at ha
    rw [ha]
  · change tensorTraceMapRaw M (1 ⊗ₜ b₁) = tensorTraceMapRaw M (1 ⊗ₜ b₂)
    rw [tensorTraceMapRaw_tmul, tensorTraceMapRaw_tmul]
    change gammaTraceHom M b₁ = gammaTraceHom M b₂ at hb
    rw [hb]

/-- Left component `K₊RES_M[*] →+* (K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M)`. -/
def traceRESToTensorQuotient (M : HenselianSubstructure P) :
    TraceRESPositiveSemiring M →+* (tensorTraceCongruence M).Quotient :=
  ((resTraceCongruence M).lift
    ((tensorTraceCongruence M).mk'.comp
      (Algebra.TensorProduct.includeLeftRingHom
        (R := GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ)
        (A := GammaGroundRESDirectSum P.hc P.B_Γ)
        (B := GammaGroundGammaPositiveSemiring P.hc P.B_Γ)))
    (fun _ _ h => (tensorTraceCongruence M).eq.mpr (tensorTraceCongruence_tmul_left M h))).comp
    (resTraceQuotientEquiv M).toRingHom

@[simp] theorem traceRESToTensorQuotient_resTraceHom (M : HenselianSubstructure P)
    (a : GammaGroundRESDirectSum P.hc P.B_Γ) :
    traceRESToTensorQuotient M (resTraceHom M a) =
      (tensorTraceCongruence M).mk' (a ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] 1) := by
  have hq : resTraceQuotientEquiv M (resTraceHom M a) = (resTraceCongruence M).mk' a :=
    (RingCon.quotientKerEquivOfSurjective (resTraceHom M) (resTraceHom_surjective M)).symm_apply_eq.mpr rfl
  exact congrArg ((resTraceCongruence M).lift
    ((tensorTraceCongruence M).mk'.comp
      (Algebra.TensorProduct.includeLeftRingHom
        (R := GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ)
        (A := GammaGroundRESDirectSum P.hc P.B_Γ)
        (B := GammaGroundGammaPositiveSemiring P.hc P.B_Γ)))
    (fun _ _ h => (tensorTraceCongruence M).eq.mpr (tensorTraceCongruence_tmul_left M h))) hq

/-- Right component `K₊Γ_M[*] →+* (K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M)`. -/
def traceGammaToTensorQuotient (M : HenselianSubstructure P) :
    TraceGammaPositiveSemiring M →+* (tensorTraceCongruence M).Quotient :=
  ((gammaTraceCongruence M).lift
    ((tensorTraceCongruence M).mk'.comp
      (Algebra.TensorProduct.includeRight
        (R := GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ)
        (A := GammaGroundRESDirectSum P.hc P.B_Γ)
        (B := GammaGroundGammaPositiveSemiring P.hc P.B_Γ)).toRingHom)
    (fun _ _ h => (tensorTraceCongruence M).eq.mpr (tensorTraceCongruence_tmul_right M h))).comp
    (gammaTraceQuotientEquiv M).toRingHom

@[simp] theorem traceGammaToTensorQuotient_gammaTraceHom (M : HenselianSubstructure P)
    (b : GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :
    traceGammaToTensorQuotient M (gammaTraceHom M b) =
      (tensorTraceCongruence M).mk' (1 ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b) := by
  have hq : gammaTraceQuotientEquiv M (gammaTraceHom M b) = (gammaTraceCongruence M).mk' b :=
    (RingCon.quotientKerEquivOfSurjective (gammaTraceHom M) (gammaTraceHom_surjective M)).symm_apply_eq.mpr rfl
  exact congrArg ((gammaTraceCongruence M).lift
    ((tensorTraceCongruence M).mk'.comp
      (Algebra.TensorProduct.includeRight
        (R := GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ)
        (A := GammaGroundRESDirectSum P.hc P.B_Γ)
        (B := GammaGroundGammaPositiveSemiring P.hc P.B_Γ)).toRingHom)
    (fun _ _ h => (tensorTraceCongruence M).eq.mpr (tensorTraceCongruence_tmul_right M h))) hq

theorem traceTensorQuotient_square (M : HenselianSubstructure P) :
    (traceRESToTensorQuotient M).comp (finiteGammaTraceToRES M) =
      (traceGammaToTensorQuotient M).comp (finiteGammaTraceToGamma M) := by
  apply RingHom.ext
  intro r
  obtain ⟨r₀, rfl⟩ := finiteGammaTraceHom_surjective M r
  have hL := RingHom.congr_fun (finiteGammaTraceToRES_comp_finiteGammaTraceHom M) r₀
  have hR := RingHom.congr_fun (finiteGammaTraceToGamma_comp_finiteGammaTraceHom M) r₀
  change finiteGammaTraceToRES M (finiteGammaTraceHom M r₀) =
    resTraceHom M (gammaGroundFiniteGammaToRESSemiring r₀) at hL
  change finiteGammaTraceToGamma M (finiteGammaTraceHom M r₀) =
    gammaTraceHom M (gammaGroundFiniteGammaToGammaSemiring r₀) at hR
  change traceRESToTensorQuotient M (finiteGammaTraceToRES M (finiteGammaTraceHom M r₀)) =
    traceGammaToTensorQuotient M (finiteGammaTraceToGamma M (finiteGammaTraceHom M r₀))
  rw [hL, hR, traceRESToTensorQuotient_resTraceHom, traceGammaToTensorQuotient_gammaTraceHom]
  exact congrArg (tensorTraceCongruence M).mk'
    (congrArg (fun f : GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ →+*
        GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ => f r₀)
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ)
        (A := GammaGroundRESDirectSum P.hc P.B_Γ)
        (B := GammaGroundGammaPositiveSemiring P.hc P.B_Γ)))

/-- Forward semiring homomorphism
`(K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M) →+* K₊RES_M[*] ⊗_{K₊Γ^fin_M[*]} K₊Γ_M[*]`. -/
def tensorQuotientToTraceTensorHom (M : HenselianSubstructure P) :
    (tensorTraceCongruence M).Quotient →+* TraceUnmeasuredPositiveTensor M :=
  (tensorTraceCongruence M).lift (tensorTraceMapRaw M) (tensorTraceCongruence_le_ker_raw M)

@[simp] theorem tensorQuotientToTraceTensorHom_mk (M : HenselianSubstructure P)
    (t : GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) :
    tensorQuotientToTraceTensorHom M ((tensorTraceCongruence M).mk' t) =
      tensorTraceMapRaw M t := rfl

end TraceRetraction

/-- `K₊Γ^fin_M[*]`-algebra structure on `(K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M)`. -/
instance traceFiniteGammaTensorQuotientAlgebra (M : HenselianSubstructure P) :
    Algebra (TraceFiniteGammaPositiveSemiring M) (tensorTraceCongruence M).Quotient :=
  TraceRetraction.quotientAlgebraOfRingHom (tensorTraceCongruence M)
    ((TraceRetraction.traceRESToTensorQuotient M).comp (finiteGammaTraceToRES M))

namespace TraceRetraction

/-- Backward semiring homomorphism
`K₊RES_M[*] ⊗_{K₊Γ^fin_M[*]} K₊Γ_M[*] →+* (K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M)`. -/
def traceTensorToQuotientHom (M : HenselianSubstructure P) :
    TraceUnmeasuredPositiveTensor M →+* (tensorTraceCongruence M).Quotient :=
  balancedSquareMap
    (R := TraceFiniteGammaPositiveSemiring M)
    (A := TraceRESPositiveSemiring M)
    (B := TraceGammaPositiveSemiring M)
    (traceRESToTensorQuotient M) (traceGammaToTensorQuotient M)
    (traceTensorQuotient_square M)

@[simp] theorem traceTensorToQuotientHom_tmul (M : HenselianSubstructure P)
    (a : GammaGroundRESDirectSum P.hc P.B_Γ) (b : GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :
    traceTensorToQuotientHom M
        ((resTraceHom M a) ⊗ₜ[TraceFiniteGammaPositiveSemiring M] (gammaTraceHom M b)) =
      (tensorTraceCongruence M).mk' (a ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b) := by
  rw [traceTensorToQuotientHom, balancedSquareMap_tmul,
    traceRESToTensorQuotient_resTraceHom, traceGammaToTensorQuotient_gammaTraceHom,
    ← RingHom.map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end TraceRetraction

/-- **Canonical `K₊Γ^fin_M[*]`-algebra isomorphism**.

Packaged in Lean as an `AlgEquiv` over `TraceFiniteGammaPositiveSemiring M`
(`K₊Γ^fin_M[*]`) sending `mk'(a ⊗ₜ b)` to `resTraceHom M a ⊗ₜ gammaTraceHom M b`. -/
def tensorTraceQuotientEquiv (M : HenselianSubstructure P) :
    (tensorTraceCongruence M).Quotient ≃ₐ[TraceFiniteGammaPositiveSemiring M]
      TraceUnmeasuredPositiveTensor M := by
  let F := TraceRetraction.tensorQuotientToTraceTensorHom M
  let G := TraceRetraction.traceTensorToQuotientHom M
  have hGF : G.comp F = RingHom.id _ := by
    apply RingHom.ext
    intro q
    obtain ⟨t, rfl⟩ := (tensorTraceCongruence M).mk'_surjective q
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      change G (F ((tensorTraceCongruence M).mk' (a ⊗ₜ b))) = (tensorTraceCongruence M).mk' (a ⊗ₜ b)
      rw [TraceRetraction.tensorQuotientToTraceTensorHom_mk,
        TraceRetraction.tensorTraceMapRaw_tmul,
        TraceRetraction.traceTensorToQuotientHom_tmul]
    | add t₁ t₂ ht₁ ht₂ =>
      change G (F ((tensorTraceCongruence M).mk' (t₁ + t₂))) = (tensorTraceCongruence M).mk' (t₁ + t₂)
      rw [RingHom.map_add, RingHom.map_add, RingHom.map_add]
      exact congrArg₂ (· + ·) ht₁ ht₂
  have hFG : F.comp G = RingHom.id _ := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨a, rfl⟩ := resTraceHom_surjective M x
      obtain ⟨b, rfl⟩ := gammaTraceHom_surjective M y
      change F (G (resTraceHom M a ⊗ₜ gammaTraceHom M b)) =
        resTraceHom M a ⊗ₜ gammaTraceHom M b
      rw [TraceRetraction.traceTensorToQuotientHom_tmul,
        TraceRetraction.tensorQuotientToTraceTensorHom_mk,
        TraceRetraction.tensorTraceMapRaw_tmul]
    | add z₁ z₂ hz₁ hz₂ =>
      change F (G (z₁ + z₂)) = z₁ + z₂
      rw [RingHom.map_add, RingHom.map_add]
      exact congrArg₂ (· + ·) hz₁ hz₂
  have hcomm : ∀ r : TraceFiniteGammaPositiveSemiring M,
      F (algebraMap (TraceFiniteGammaPositiveSemiring M) (tensorTraceCongruence M).Quotient r) =
        algebraMap (TraceFiniteGammaPositiveSemiring M) (TraceUnmeasuredPositiveTensor M) r := by
    intro r
    obtain ⟨r₀, rfl⟩ := finiteGammaTraceHom_surjective M r
    have hL := RingHom.congr_fun (finiteGammaTraceToRES_comp_finiteGammaTraceHom M) r₀
    change finiteGammaTraceToRES M (finiteGammaTraceHom M r₀) =
      resTraceHom M (gammaGroundFiniteGammaToRESSemiring r₀) at hL
    change F (TraceRetraction.traceRESToTensorQuotient M
        (finiteGammaTraceToRES M (finiteGammaTraceHom M r₀))) =
      (finiteGammaTraceToRES M (finiteGammaTraceHom M r₀)) ⊗ₜ[TraceFiniteGammaPositiveSemiring M] 1
    rw [hL, TraceRetraction.traceRESToTensorQuotient_resTraceHom,
      TraceRetraction.tensorQuotientToTraceTensorHom_mk,
      TraceRetraction.tensorTraceMapRaw_tmul, RingHom.map_one]
  exact AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom F G hFG hGF) hcomm

@[simp] theorem tensorTraceQuotientEquiv_mk_tmul (M : HenselianSubstructure P)
    (a : GammaGroundRESDirectSum P.hc P.B_Γ) (b : GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :
    tensorTraceQuotientEquiv M
        ((tensorTraceCongruence M).mk' (a ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b)) =
      (resTraceHom M a) ⊗ₜ[TraceFiniteGammaPositiveSemiring M] (gammaTraceHom M b) :=
  TraceRetraction.tensorTraceMapRaw_tmul M a b

@[simp] theorem tensorTraceQuotientEquiv_symm_tmul (M : HenselianSubstructure P)
    (a : GammaGroundRESDirectSum P.hc P.B_Γ) (b : GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :
    (tensorTraceQuotientEquiv M).symm
        ((resTraceHom M a) ⊗ₜ[TraceFiniteGammaPositiveSemiring M] (gammaTraceHom M b)) =
      (tensorTraceCongruence M).mk' (a ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b) :=
  TraceRetraction.traceTensorToQuotientHom_tmul M a b

/-! #### The `K₊Γ^fin_M[*]`-linear map `Ψ_M`, its surjectivity, and groupification -/

/-- The `K₊Γ^fin_M[*]`-linear semiring homomorphism
`K₊RES_M[*] ⊗_{K₊Γ^fin_M[*]} K₊Γ_M[*] →ₐ[K₊Γ^fin_M[*]] K₊RV_M[*]` sending `[U(M)] ⊗ [I(M)]` to
`[(U × I^♯)(M)]`. -/
def psiMTensor (M : HenselianSubstructure P) :
    TraceUnmeasuredPositiveTensor M →ₐ[TraceFiniteGammaPositiveSemiring M]
      TraceRVPositiveSemiring M where
  __ := balancedSquareMap (resTraceToRV M) (gammaTraceToRV M) (traceFiniteGamma_semiring_square M)
  commutes' r := by
    change resTraceToRV M (finiteGammaTraceToRES M r) * gammaTraceToRV M 1 =
      resTraceToRV M (finiteGammaTraceToRES M r)
    rw [RingHom.map_one, mul_one]

@[simp] theorem psiMTensor_tmul (M : HenselianSubstructure P)
    (x : TraceRESPositiveSemiring M) (y : TraceGammaPositiveSemiring M) :
    psiMTensor M (x ⊗ₜ[TraceFiniteGammaPositiveSemiring M] y) =
      resTraceToRV M x * gammaTraceToRV M y := rfl

theorem psiMTensor_objects (M : HenselianSubstructure P) {k l : ℕ}
    (A : GammaGroundRESObject P.hc P.B_Γ k) (I : GammaGroundGammaObject P.hc P.B_Γ l) :
    psiMTensor M
        (traceRESSemiringClass (M.resTraceObj A) ⊗ₜ[TraceFiniteGammaPositiveSemiring M]
          traceGammaSemiringClass (M.gammaTraceObj I)) =
      traceRVSemiringClass (M.rvTraceObj (A.obj.product I.rvLift)) := by
  rw [psiMTensor_tmul, resTraceToRV_class, gammaTraceToRV_class, ← traceRVSemiringClass_product]
  change traceRVSemiringClass ((M.rvTraceObj A.obj).product (M.rvTraceObj I.rvLift)) = _
  rw [← rvTraceObj_product]

/-- **The `K₊Γ^fin_M[*]`-linear map `Ψ_M : (K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M) → K₊RV_M[*]`**.

Here `psiM M` is an `AlgHom` over `K₊Γ^fin_M[*]` (hence both a semiring homomorphism and
`K₊Γ^fin_M[*]`-linear) landing in `K₊RV_M[*]`, and `psiMQuotient M` is the equivalent map landing in
`K₊RV[*] / R_M` via `rvTraceQuotientEquiv M`. -/
def psiM (M : HenselianSubstructure P) :
    (tensorTraceCongruence M).Quotient →ₐ[TraceFiniteGammaPositiveSemiring M]
      TraceRVPositiveSemiring M :=
  (psiMTensor M).comp (tensorTraceQuotientEquiv M).toAlgHom

/-- Compatibility of `Ψ_M` with `Ψ`: `Ψ_M ∘ mk = trace_{RV} ∘ Ψ`. -/
@[simp] theorem psiM_mk (M : HenselianSubstructure P)
    (t : GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) :
    psiM M ((tensorTraceCongruence M).mk' t) = rvTraceHom M (psi P t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    change psiMTensor M (tensorTraceQuotientEquiv M ((tensorTraceCongruence M).mk' (a ⊗ₜ b))) =
      rvTraceHom M (psi P (a ⊗ₜ b))
    rw [tensorTraceQuotientEquiv_mk_tmul, psiMTensor_tmul]
    change resTraceToRV M (resTraceHom M a) * gammaTraceToRV M (gammaTraceHom M b) =
      rvTraceHom M (gammaGroundRESToRVSemiring a * gammaGroundGammaToRVSemiring b)
    rw [RingHom.map_mul]
    have hL := RingHom.congr_fun (resTraceToRV_comp_resTraceHom M) a
    have hR := RingHom.congr_fun (gammaTraceToRV_comp_gammaTraceHom M) b
    change resTraceToRV M (resTraceHom M a) = rvTraceHom M (resToRVSemiring P a) at hL
    change gammaTraceToRV M (gammaTraceHom M b) = rvTraceHom M (gammaGroundGammaToRVSemiring b) at hR
    rw [hL, hR]
    rfl
  | add t₁ t₂ ht₁ ht₂ =>
    change (psiM M).toRingHom ((tensorTraceCongruence M).mk' (t₁ + t₂)) =
      rvTraceHom M (psi P (t₁ + t₂))
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add]
    exact congrArg₂ (· + ·) ht₁ ht₂

/-- Quotient-codomain form of `Ψ_M`:
`(K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M) →ₐ[K₊Γ^fin_M[*]] K₊RV[*] / R_M`. -/
def psiMQuotient (M : HenselianSubstructure P) :
    (tensorTraceCongruence M).Quotient →ₐ[TraceFiniteGammaPositiveSemiring M]
      (rvTraceCongruence M).Quotient where
  __ := (rvTraceQuotientEquiv M).toRingHom.comp (psiM M).toRingHom
  commutes' r := by
    change rvTraceQuotientEquiv M (psiM M (algebraMap _ _ r)) =
      rvTraceQuotientEquiv M (algebraMap _ _ r)
    exact congrArg (rvTraceQuotientEquiv M) ((psiM M).commutes r)

@[simp] theorem psiMQuotient_mk (M : HenselianSubstructure P)
    (t : GammaGroundUnmeasuredPositiveTensor P.hc P.B_Γ) :
    psiMQuotient M ((tensorTraceCongruence M).mk' t) = (rvTraceCongruence M).mk' (psi P t) := by
  change rvTraceQuotientEquiv M (psiM M ((tensorTraceCongruence M).mk' t)) = _
  rw [psiM_mk]
  exact (RingCon.quotientKerEquivOfSurjective (rvTraceHom M) (rvTraceHom_surjective M)).symm_apply_eq.mpr rfl

/-- Identification of `psiMQuotient M` with `psiM M` via `K₊RV[*] / R_M ≃+* K₊RV_M[*]`. -/
theorem rvTraceQuotientEquiv_symm_comp_psiMQuotient (M : HenselianSubstructure P) :
    (rvTraceQuotientEquiv M).symm.toRingHom.comp (psiMQuotient M).toRingHom =
      (psiM M).toRingHom := by
  apply RingHom.ext
  intro q
  exact (rvTraceQuotientEquiv M).symm_apply_apply (psiM M q)

/-- **Surjectivity of `Ψ_M` onto `K₊RV_M[*]`**.

Every element of `TraceRVPositiveSemiring M` lies in the image of `psiM M`, proved from the
surjectivity of `rvTraceHom M` and `psi P`. -/
theorem psiM_surjective (M : HenselianSubstructure P) : Function.Surjective (psiM M) := by
  intro y
  obtain ⟨v, rfl⟩ := rvTraceHom_surjective M y
  obtain ⟨t, rfl⟩ := psi_surjective P v
  exact ⟨(tensorTraceCongruence M).mk' t, psiM_mk M t⟩

/-- Surjectivity of `Ψ_M` into `K₊RV[*] / R_M`. -/
theorem psiMQuotient_surjective (M : HenselianSubstructure P) :
    Function.Surjective (psiMQuotient M) :=
  (rvTraceQuotientEquiv M).surjective.comp (psiM_surjective M)

/-- Surjectivity of `Ψ_M` on the tensor form `K₊RES_M[*] ⊗_{K₊Γ^fin_M[*]} K₊Γ_M[*] → K₊RV_M[*]`. -/
theorem psiMTensor_surjective (M : HenselianSubstructure P) :
    Function.Surjective (psiMTensor M) := by
  intro y
  obtain ⟨q, rfl⟩ := psiM_surjective M y
  exact ⟨tensorTraceQuotientEquiv M q, rfl⟩

/-- **Groupified `Ψ_M` on `K((K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M)) →+* K RV_M[*]`**.

This applies `ringCompletionMap` directly to `psiM M`; via `tensorTraceGroupEquiv M`, it
identifies with `psiMTensorGroup M` on `K RES_M[*] ⊗_{K Γ^fin_M[*]} K Γ_M[*]`. -/
def psiMGroup (M : HenselianSubstructure P) :
    RingCompletion (tensorTraceCongruence M).Quotient →+* TraceRVGrothendieckRing M :=
  ringCompletionMap (psiM M).toRingHom

/-- Surjectivity of the groupified `Ψ_M` onto `K RV_M[*]`: the ring homomorphism `psiMGroup M`
is surjective, deduced from `psiM_surjective M` via `ringCompletionMap_surjective`. -/
theorem psiMGroup_surjective (M : HenselianSubstructure P) :
    Function.Surjective (psiMGroup M) :=
  ringCompletionMap_surjective (psiM M).toRingHom (psiM_surjective M)

/-- Canonical ring isomorphism between the groupification of `(K₊RES[*] ⊗ K₊Γ[*]) / (R_M ⊗ G_M)`
and `K RES_M[*] ⊗_{K Γ^fin_M[*]} K Γ_M[*]`. -/
def tensorTraceGroupEquiv (M : HenselianSubstructure P) :
    RingCompletion (tensorTraceCongruence M).Quotient ≃+* TraceUnmeasuredGroupTensor M :=
  (ringCompletionCongr (tensorTraceQuotientEquiv M).toRingEquiv).trans
    (ringCompletionTensorEquiv
      (R := TraceFiniteGammaPositiveSemiring M)
      (A := TraceRESPositiveSemiring M)
      (B := TraceGammaPositiveSemiring M))

/-- Groupified tensor form of `Ψ_M`:
`K RES_M[*] ⊗_{K Γ^fin_M[*]} K Γ_M[*] →+* K RV_M[*]`, obtained by transporting `psiMGroup M`
across `tensorTraceGroupEquiv M` (matching `psiGroup` in `MilnorSection2.Tensor`). -/
def psiMTensorGroup (M : HenselianSubstructure P) :
    TraceUnmeasuredGroupTensor M →+* TraceRVGrothendieckRing M :=
  (ringCompletionMap (psiMTensor M).toRingHom).comp
    (ringCompletionTensorEquiv
      (R := TraceFiniteGammaPositiveSemiring M)
      (A := TraceRESPositiveSemiring M)
      (B := TraceGammaPositiveSemiring M)).symm.toRingHom

/-- Identification `psiMTensorGroup M ∘ tensorTraceGroupEquiv M = psiMGroup M`. -/
theorem psiMTensorGroup_comp_tensorTraceGroupEquiv (M : HenselianSubstructure P) :
    (psiMTensorGroup M).comp (tensorTraceGroupEquiv M).toRingHom = psiMGroup M := by
  apply RingHom.ext
  intro z
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  have hof (q : (tensorTraceCongruence M).Quotient) :
      psiMTensorGroup M (tensorTraceGroupEquiv M (of q)) = psiMGroup M (of q) := by
    change ringCompletionMap (psiMTensor M).toRingHom
        ((ringCompletionTensorEquiv
          (R := TraceFiniteGammaPositiveSemiring M)
          (A := TraceRESPositiveSemiring M)
          (B := TraceGammaPositiveSemiring M)).symm
          (ringCompletionTensorEquiv
            (R := TraceFiniteGammaPositiveSemiring M)
            (A := TraceRESPositiveSemiring M)
            (B := TraceGammaPositiveSemiring M)
            (ringCompletionCongr (tensorTraceQuotientEquiv M).toRingEquiv (of q)))) =
      ringCompletionMap (psiM M).toRingHom (of q)
    rw [RingEquiv.symm_apply_apply, ringCompletionCongr_of, ringCompletionMap_of,
      ringCompletionMap_of]
    rfl
  rw [map_sub, map_sub]
  exact congrArg₂ (· - ·) (hof a) (hof b)

@[simp] theorem psiMTensorGroup_tmul_of (M : HenselianSubstructure P)
    (x : TraceRESPositiveSemiring M) (y : TraceGammaPositiveSemiring M) :
    psiMTensorGroup M
        ((of x) ⊗ₜ[TraceFiniteGammaGrothendieckRing M] (of y)) =
      of (psiMTensor M (x ⊗ₜ[TraceFiniteGammaPositiveSemiring M] y)) := by
  let e := ringCompletionTensorEquiv
    (R := TraceFiniteGammaPositiveSemiring M)
    (A := TraceRESPositiveSemiring M)
    (B := TraceGammaPositiveSemiring M)
  have hinv : e.symm ((of x) ⊗ₜ[TraceFiniteGammaGrothendieckRing M] (of y)) =
      of (x ⊗ₜ[TraceFiniteGammaPositiveSemiring M] y) :=
    e.symm_apply_eq.mpr (ringCompletionTensorEquiv_tmul x y).symm
  change ringCompletionMap (psiMTensor M).toRingHom
    (e.symm ((of x) ⊗ₜ[TraceFiniteGammaGrothendieckRing M] (of y))) = _
  rw [hinv, ringCompletionMap_of]
  rfl

/-- Surjectivity of the groupified tensor map `Ψ_M : K RES_M[*] ⊗_{K Γ^fin_M[*]} K Γ_M[*] → K RV_M[*]`. -/
theorem psiMTensorGroup_surjective (M : HenselianSubstructure P) :
    Function.Surjective (psiMTensorGroup M) :=
  (ringCompletionMap_surjective (psiMTensor M).toRingHom (psiMTensor_surjective M)).comp
    (ringCompletionTensorEquiv
      (R := TraceFiniteGammaPositiveSemiring M)
      (A := TraceRESPositiveSemiring M)
      (B := TraceGammaPositiveSemiring M)).symm.surjective

/-- Compatibility of groupified `Ψ_M` with groupified `Ψ` on pure tensors:
`Ψ_M(trace_{RES}(x) ⊗ trace_{Γ}(y)) = trace_{RV}(Ψ(x ⊗ y))`. -/
theorem psiMTensorGroup_commutes_psiGroup_tmul (M : HenselianSubstructure P)
    (x : RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ))
    (y : GammaGroundGammaGrothendieckRing P.hc P.B_Γ) :
    psiMTensorGroup M
        ((resTraceRingHom M x) ⊗ₜ[TraceFiniteGammaGrothendieckRing M] (gammaTraceRingHom M y)) =
      rvTraceRingHom M
        (psiGroup P (x ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ] y)) := by
  obtain ⟨a₁, a₂, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  obtain ⟨b₁, b₂, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of y
  have hpure (a : GammaGroundRESDirectSum P.hc P.B_Γ)
      (b : GammaGroundGammaPositiveSemiring P.hc P.B_Γ) :
      psiMTensorGroup M
          ((resTraceRingHom M (of a)) ⊗ₜ[TraceFiniteGammaGrothendieckRing M]
            (gammaTraceRingHom M (of b))) =
        rvTraceRingHom M
          (psiGroup P ((of a) ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ] (of b))) := by
    rw [resTraceRingHom_of, gammaTraceRingHom_of, psiMTensorGroup_tmul_of]
    have hinv :
        (gammaGroundUnmeasuredTensorCompletionEquiv (hc := P.hc) (B := P.B_Γ)).symm
          ((of a) ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ] (of b)) =
        of (a ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b) :=
      (gammaGroundUnmeasuredTensorCompletionEquiv (hc := P.hc) (B := P.B_Γ)).symm_apply_eq.mpr
        (gammaGroundUnmeasuredTensorCompletionEquiv_tmul a b).symm
    have hpsi :
        psiGroup P ((of a) ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ] (of b)) =
          of (psi P (a ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ] b)) := by
      change ringCompletionMap (psi P)
        ((gammaGroundUnmeasuredTensorCompletionEquiv (hc := P.hc) (B := P.B_Γ)).symm _) = _
      rw [hinv, ringCompletionMap_of]
    rw [hpsi, rvTraceRingHom_of, ← psiM_mk M (a ⊗ₜ b)]
    change of (psiMTensor M (resTraceHom M a ⊗ₜ gammaTraceHom M b)) =
      of (psiMTensor M (tensorTraceQuotientEquiv M ((tensorTraceCongruence M).mk' (a ⊗ₜ b))))
    rw [tensorTraceQuotientEquiv_mk_tmul]
  have hsubL : ∀ (u₁ u₂ : TraceRESGrothendieckRing M) (v : TraceGammaGrothendieckRing M),
      (u₁ - u₂) ⊗ₜ[TraceFiniteGammaGrothendieckRing M] v =
        u₁ ⊗ₜ[TraceFiniteGammaGrothendieckRing M] v - u₂ ⊗ₜ[TraceFiniteGammaGrothendieckRing M] v :=
    TensorProduct.sub_tmul
  have hsubR : ∀ (u : TraceRESGrothendieckRing M) (v₁ v₂ : TraceGammaGrothendieckRing M),
      u ⊗ₜ[TraceFiniteGammaGrothendieckRing M] (v₁ - v₂) =
        u ⊗ₜ[TraceFiniteGammaGrothendieckRing M] v₁ - u ⊗ₜ[TraceFiniteGammaGrothendieckRing M] v₂ :=
    TensorProduct.tmul_sub
  rw [RingHom.map_sub, RingHom.map_sub, hsubL, hsubR, hsubR,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub]
  simp only [RingHom.map_sub, hpure]

end FiniteGammaTraceAndPsiM

/-! ### Part 2 · Divisible `Γ(M)`, `χ_{b,M}`, `χ_{g,M}`, and `E_{b,M}`, `E_{g,M}` -/

/-! #### Divisibility of `Γ(M)` and instantiation for `M = puR` -/

section DivisibleGamma

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- **Divisibility of the value group `Γ(M)`**.

In multiplicative notation for `Values.Gamma`, divisibility means that for every `γ ∈ Γ(M)` and
every nonzero natural number `n`, there exists `η ∈ Γ(M)` with `η ^ n = γ` (additively `n · η = γ`). -/
def TraceSubstructure.HasDivisibleGamma (M : TraceSubstructure P) : Prop :=
  ∀ γ ∈ M.gamma, ∀ n : ℕ, n ≠ 0 → ∃ η ∈ M.gamma, η ^ n = γ

/-- Divisibility of `Γ(M)` for a `HenselianSubstructure`. -/
abbrev HenselianSubstructure.HasDivisibleGamma (M : HenselianSubstructure P) : Prop :=
  M.toTraceSubstructure.HasDivisibleGamma

/-- When `Γ(M)` is divisible, its divisible hull `ℚ ⊗ Γ(M)` inside `Γ(U)` equals `Γ(M)`. -/
theorem TraceSubstructure.HasDivisibleGamma.divisibleHull_eq {M : TraceSubstructure P}
    (hdiv : M.HasDivisibleGamma) : M.divisibleHull = M.gamma := by
  apply le_antisymm
  · rintro γ ⟨d, hd, hpow⟩
    obtain ⟨η, hη, hηpow⟩ := hdiv (γ ^ d) hpow d hd
    have heq : η = γ := Trace.eq_of_pow_eq_pow hd hηpow
    rwa [← heq]
  · exact M.gamma_le_divisibleHull

/-- When `Γ(M)` is divisible, every `P.B_Γ`-definable element of `Γ` (i.e., every element of
`ℚ ⊗ Γ(S)`) lies in `Γ(M)`. -/
theorem TraceSubstructure.HasDivisibleGamma.gammaDefinable_mem_gamma {M : TraceSubstructure P}
    (hdiv : M.HasDivisibleGamma) {γ : Values.Gamma (M := U)}
    (hγ : GammaDefinableClosureAtBase P.B_Γ γ) : γ ∈ M.gamma := by
  have hBT : GammaDefinableClosureAtBase P.BT γ := (gammaDefinable_B_Γ_iff_BT P γ).mp hγ
  obtain ⟨n, hn, hpow⟩ := (remark_2_1_divisibleHull P γ).mp hBT
  have hmem : γ ∈ M.divisibleHull := ⟨n, hn, M.gamma_ge hpow⟩
  rwa [hdiv.divisibleHull_eq] at hmem

/-- **Divisibility of `Γ(puR)` in any Puiseux ambient `A`**.

Every element of `Γ(puR)` in `realPuiseuxHenselianSubstructure A` has an `n`-th root in
`Γ(puR)` for every `n > 0`. -/
theorem realPuiseuxHenselianSubstructure_hasDivisibleGamma (A : PuiseuxAmbient) :
    (realPuiseuxHenselianSubstructure A).HasDivisibleGamma := by
  let _ : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  let _ : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := PuiseuxOriginal.canonical_model_ACVF
  intro γ hγ n hn
  change γ ∈ vfFieldGamma (ambientRealPuiseuxSubfield A) at hγ
  obtain ⟨u, rfl⟩ := hγ
  obtain ⟨r, hr⟩ := (u : ambientRealPuiseuxSubfield A).property
  have hr0 : r ≠ 0 := by
    intro h0
    apply u.ne_zero
    apply Subtype.ext
    rw [← hr, h0, map_zero]
    rfl
  let q : ℚ := (r : HahnSeries ℚ ℝ).order
  have hgam_eq : vfFieldGammaMap (ambientRealPuiseuxSubfield A) u =
      Trace.ambientPuiseuxGamma A q := by
    have hval_eq : Values.presentationValuation (ambientRealPuiseuxHom A r) =
        Values.presentationValuation (ambientComplexPuiseuxHom A (puiseuxMonomial (k := ℂ) q 1)) := by
      have hpred : ∀ x y : ComplexPuiseux,
          Values.presentationValuation (ambientComplexPuiseuxHom A x) ≤
            Values.presentationValuation (ambientComplexPuiseuxHom A y) ↔
          puiseuxValuation ℂ x ≤ puiseuxValuation ℂ y := by
        intro x y
        rw [← Values.presentation_compatible]
        have h1 : VFValued.predV (ambientComplexPuiseuxHom A x) (ambientComplexPuiseuxHom A y) ↔
            VFValued.predV (PuiseuxOriginal.taggedFieldEquiv.symm x)
              (PuiseuxOriginal.taggedFieldEquiv.symm y) :=
          elementaryVFFieldHom_predV A.e _ _
        rw [h1]
        simpa only [RingEquiv.apply_symm_apply] using
          PuiseuxOriginal.taggedFieldEquiv_valuation (PuiseuxOriginal.taggedFieldEquiv.symm x)
            (PuiseuxOriginal.taggedFieldEquiv.symm y)
      have hord_p : ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
          (q : WithTop ℚ) := by
        have hr_ne : (r : HahnSeries ℚ ℝ) ≠ 0 := fun h => hr0 (Subtype.ext h)
        have hp_ne : ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ) ≠ 0 := by
          intro h
          apply hr_ne
          ext t
          have hc := congrArg (fun s : HahnSeries ℚ ℂ => s.coeff t) h
          exact Complex.ofReal_eq_zero.mp hc
        apply le_antisymm
        · apply HahnSeries.orderTop_le_of_coeff_ne_zero
          change ((r : HahnSeries ℚ ℝ).coeff q : ℂ) ≠ 0
          rw [Complex.ofReal_ne_zero]
          exact (HahnSeries.leadingCoeff_eq (x := (r : HahnSeries ℚ ℝ))).symm ▸
            HahnSeries.leadingCoeff_ne_zero.mpr hr_ne
        · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hp_ne, WithTop.coe_le_coe]
          by_contra hlt
          have hlt' : ((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).order < q :=
            not_le.mp hlt
          have hc0 : (r : HahnSeries ℚ ℝ).coeff
              (((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).order) = 0 := by
            apply HahnSeries.coeff_eq_zero_of_lt_orderTop
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr_ne]
            exact WithTop.coe_lt_coe.mpr hlt'
          have hne0 := HahnSeries.leadingCoeff_ne_zero.mpr hp_ne
          rw [HahnSeries.leadingCoeff_eq] at hne0
          exact hne0 (by change ((r : HahnSeries ℚ ℝ).coeff _ : ℂ) = 0; rw [hc0, Complex.ofReal_zero])
      have hord_m : ((puiseuxMonomial (k := ℂ) q 1 : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop =
          (q : WithTop ℚ) := by
        change (HahnSeries.single q (1 : ℂ)).orderTop = (q : WithTop ℚ)
        exact HahnSeries.orderTop_single one_ne_zero
      have hval_c : puiseuxValuation ℂ (realPuiseuxToComplexPuiseux r) =
          puiseuxValuation ℂ (puiseuxMonomial (k := ℂ) q 1) := by
        change Multiplicative.ofAdd (OrderDual.toDual
            (((realPuiseuxToComplexPuiseux r : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop)) =
          Multiplicative.ofAdd (OrderDual.toDual
            (((puiseuxMonomial (k := ℂ) q 1 : ComplexPuiseux) : HahnSeries ℚ ℂ).orderTop))
        rw [hord_p, hord_m]
      apply le_antisymm
      · exact (hpred (realPuiseuxToComplexPuiseux r) (puiseuxMonomial q 1)).mpr hval_c.le
      · exact (hpred (puiseuxMonomial q 1) (realPuiseuxToComplexPuiseux r)).mpr hval_c.ge
    apply Subtype.ext
    rw [vfFieldGammaMap_val]
    change Values.vfValueHom (u : VF A.N) =
      Values.vfValueHom (ambientComplexPuiseuxHom A (puiseuxMonomial (k := ℂ) q 1))
    have hu_eq : (u : VF A.N) = ambientRealPuiseuxHom A r := hr.symm
    rw [hu_eq]
    exact (vfValue_eq_iff Values.presentationValuation Values.presentation_compatible _ _).mpr hval_eq
  let q' : ℚ := q / (n : ℚ)
  refine ⟨Trace.ambientPuiseuxGamma A q', ?_, ?_⟩
  · let r' : RealPuiseux := puiseuxMonomial (k := ℝ) q' 1
    have hr'0 : r' ≠ 0 := by
      intro h0
      have hc := congrArg (fun s : RealPuiseux => (s : HahnSeries ℚ ℝ).coeff q') h0
      simp [r', puiseuxMonomial_coe, HahnSeries.coeff_single_same] at hc
    have hr'_c : realPuiseuxToComplexPuiseux r' = puiseuxMonomial (k := ℂ) q' 1 := by
      apply Subtype.ext
      ext t
      change ((HahnSeries.single q' (1 : ℝ)).coeff t : ℂ) = (HahnSeries.single q' (1 : ℂ)).coeff t
      by_cases ht : t = q'
      · subst ht; simp [HahnSeries.coeff_single_same]
      · simp [HahnSeries.coeff_single_of_ne ht]
    let x' : ambientRealPuiseuxSubfield A := ⟨ambientRealPuiseuxHom A r', ⟨r', rfl⟩⟩
    have hx'0 : x' ≠ 0 := by
      intro h0
      apply hr'0
      apply (ambientRealPuiseuxHom A).injective
      rw [map_zero]
      exact congrArg Subtype.val h0
    refine ⟨Units.mk0 x' hx'0, ?_⟩
    apply Subtype.ext
    rw [vfFieldGammaMap_val]
    change Values.vfValueHom (ambientRealPuiseuxHom A r') =
      Values.vfValueHom (ambientComplexPuiseuxHom A (puiseuxMonomial (k := ℂ) q' 1))
    rw [ambientRealPuiseuxHom_eq_comp_complexPuiseux, RingHom.comp_apply, hr'_c]
  · rw [hgam_eq, ← Trace.ambientPuiseuxGamma_nsmul]
    congr 1
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    dsimp only [q']
    field_simp

/-- Divisibility of `Γ(puR)` in the concrete closed Puiseux ambient (`closedRealPuiseuxHenselianSubstructure`). -/
theorem closedRealPuiseuxHenselianSubstructure_hasDivisibleGamma :
    closedRealPuiseuxHenselianSubstructure.HasDivisibleGamma :=
  realPuiseuxHenselianSubstructure_hasDivisibleGamma DiamondIntegral.Section8.Closed.ambient

end DivisibleGamma

/-! #### Elementary substructure / definable-point theorem in `Γ` (o-minimal induction on dimension) -/

namespace TraceRetraction

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- Every `P.B_Γ`-definable element of `Γ` has an `n`-th root which is also `P.B_Γ`-definable. -/
theorem gammaDefinable_divisible (P : PaperGround U) {γ : Values.Gamma (M := U)}
    (hγ : GammaDefinableClosureAtBase P.B_Γ γ) {n : ℕ} (hn : n ≠ 0) :
    ∃ η : Values.Gamma (M := U), GammaDefinableClosureAtBase P.B_Γ η ∧ η ^ n = γ := by
  obtain ⟨η, hη⟩ := Values.gamma_pow_surjective n hn γ
  dsimp only at hη
  obtain ⟨k, hk, hpow⟩ := (remark_2_1_divisibleHull P γ).mp ((gammaDefinable_B_Γ_iff_BT P γ).mp hγ)
  have hηBT : GammaDefinableClosureAtBase P.BT η :=
    (remark_2_1_divisibleHull P η).mpr ⟨n * k, mul_ne_zero hn hk, by rw [pow_mul, hη]; exact hpow⟩
  exact ⟨η, (gammaDefinable_B_Γ_iff_BT P η).mpr hηBT, hη⟩

/-- Existence of a `P.B_Γ`-definable element `δ > 1` in `Γ`. -/
theorem exists_gammaDefinable_gt_one (P : PaperGround U) :
    ∃ δ : Values.Gamma (M := U), GammaDefinableClosureAtBase P.B_Γ δ ∧ 1 < δ := by
  obtain ⟨γ, hγ, hne⟩ := P.gamma_nontrivial
  have hγP : γ ∈ P.gamma := by
    change γ ∈ P.context.gamma
    rw [P.gamma_eq]
    exact hγ
  have hγdef : GammaDefinableClosureAtBase P.B_Γ γ :=
    (gammaDefinable_B_Γ_iff_BT P γ).mpr
      ((remark_2_1_divisibleHull P γ).mpr ⟨1, one_ne_zero, by simpa using hγP⟩)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨γ⁻¹, GammaNamesSubgroup.inverse_definable_base P.B_Γ γ hγdef, one_lt_inv'.mpr hlt⟩
  · exact ⟨γ, hγdef, hgt⟩

/-- Dimension-1 base case: every nonempty unary `P.B_Γ`-definable subset `F ⊆ Γ` contains a
`P.B_Γ`-definable point (via its o-minimal finite breakpoint decomposition). -/
theorem nonempty_unary_gammaDefinable_has_definable_point (P : PaperGround U)
    (F : Set (Values.Gamma (M := U))) (hF : GammaDefinableOverBase P.B_Γ F) (hne : F.Nonempty) :
    ∃ a ∈ F, GammaDefinableClosureAtBase P.B_Γ a := by
  let f : PaperGamma (M := U) → ℤ := fun γ => if toPaperGamma.symm γ ∈ F then 1 else 0
  have hind := GammaDefinableFunctions.integerDefinable_indicator P.B_Γ F hF
  have hf_fin : (Set.range f).Finite := by
    apply hind.1.subset
    rintro m ⟨x, rfl⟩
    exact ⟨toPaperGamma.symm x, rfl⟩
  have hf_def : ∀ m : ℤ, GammaDefinableOverBase P.B_Γ {γ | f (toPaperGamma γ) = m} := by
    intro m
    simpa only [f, Equiv.symm_apply_apply] using hind.2 m
  obtain ⟨g, hg⟩ := GammaDefinableEuler.exists_eulerFunction_of_definable P.h00 P.B_Γ
    EulerKind.geometric f hf_fin hf_def
  have hgd : ∀ m : ℤ, GammaDefinableOverBase P.B_Γ {γ | g (toPaperGamma γ) = m} := by
    intro m
    have heq : {γ : Values.Gamma (M := U) | g (toPaperGamma γ) = m} =
        {γ | f (toPaperGamma γ) = m} := by
      ext γ; simp only [Set.mem_ofPred_eq, hg]
    rw [heq]
    exact hf_def m
  have hbp : ∀ b ∈ EulerFunction.breakpoints EulerKind.geometric g,
      GammaDefinableClosureAtBase P.B_Γ (toPaperGamma.symm b) :=
    fun b hb => GammaFunctionProvenance.breakpoint_definable_base P.B_Γ EulerKind.geometric g hgd b hb
  have hmem_iff (a : Values.Gamma (M := U)) : a ∈ F ↔ g (toPaperGamma a) = 1 := by
    rw [hg]
    change a ∈ F ↔ (if toPaperGamma.symm (toPaperGamma a) ∈ F then (1 : ℤ) else 0) = 1
    rw [Equiv.symm_apply_apply]
    by_cases ha : a ∈ F <;> simp [ha]
  obtain ⟨x₀, hx₀⟩ := hne
  let y₀ : PaperGamma (M := U) := toPaperGamma x₀
  have hgy₀ : g y₀ = 1 := (hmem_iff x₀).mp hx₀
  let S : Finset (PaperGamma (M := U)) := EulerFunction.breakpoints EulerKind.geometric g
  by_cases hy₀S : y₀ ∈ S
  · refine ⟨x₀, hx₀, ?_⟩
    simpa only [y₀, Equiv.symm_apply_apply] using hbp y₀ hy₀S
  · obtain ⟨δ, hδdef, hδ1⟩ := exists_gammaDefinable_gt_one P
    let S_lo : Finset (PaperGamma (M := U)) := S.filter (· < y₀)
    let S_hi : Finset (PaperGamma (M := U)) := S.filter (y₀ < ·)
    by_cases hlo : S_lo.Nonempty
    · by_cases hhi : S_hi.Nonempty
      · -- Bounded open interval `(l, u)` around `y₀` with no breakpoints
        let l := S_lo.max' hlo
        let u := S_hi.min' hhi
        have hlS : l ∈ S := (Finset.mem_filter.mp (Finset.max'_mem S_lo hlo)).1
        have hly₀ : l < y₀ := (Finset.mem_filter.mp (Finset.max'_mem S_lo hlo)).2
        have huS : u ∈ S := (Finset.mem_filter.mp (Finset.min'_mem S_hi hhi)).1
        have hy₀u : y₀ < u := (Finset.mem_filter.mp (Finset.min'_mem S_hi hhi)).2
        have hldef : GammaDefinableClosureAtBase P.B_Γ (toPaperGamma.symm l) := hbp l hlS
        have hudef : GammaDefinableClosureAtBase P.B_Γ (toPaperGamma.symm u) := hbp u huS
        have hmuldef : GammaDefinableClosureAtBase P.B_Γ
            (toPaperGamma.symm l * toPaperGamma.symm u) :=
          GammaGroupNames.mul_definable_base P.B_Γ _ _ hldef hudef
        obtain ⟨a, hadef, ha2⟩ := gammaDefinable_divisible P hmuldef (n := 2) (by omega)
        have hlu : toPaperGamma.symm l < toPaperGamma.symm u := hly₀.trans hy₀u
        have hla : toPaperGamma.symm l < a := by
          by_contra h
          have hle : a ≤ toPaperGamma.symm l := not_lt.mp h
          have h2 : a ^ 2 ≤ (toPaperGamma.symm l) ^ 2 := pow_le_pow_left' hle 2
          rw [ha2, sq] at h2
          have h3 : toPaperGamma.symm u ≤ toPaperGamma.symm l :=
            (mul_le_mul_iff_right (toPaperGamma.symm l)).mp (by rwa [mul_comm])
          exact not_lt_of_ge h3 hlu
        have hau : a < toPaperGamma.symm u := by
          by_contra h
          have hle : toPaperGamma.symm u ≤ a := not_lt.mp h
          have h2 : (toPaperGamma.symm u) ^ 2 ≤ a ^ 2 := pow_le_pow_left' hle 2
          rw [ha2, sq] at h2
          have h3 : toPaperGamma.symm u ≤ toPaperGamma.symm l :=
            (mul_le_mul_iff_right (toPaperGamma.symm u)).mp h2
          exact not_lt_of_ge h3 hlu
        have hno : ∀ z : PaperGamma (M := U), l < z → z < u → z ∉ S := by
          intro z hlz hzu hzS
          rcases lt_trichotomy z y₀ with hlt | rfl | hgt
          · exact not_lt_of_ge (Finset.le_max' S_lo z (Finset.mem_filter.mpr ⟨hzS, hlt⟩)) hlz
          · exact hy₀S hzS
          · exact not_lt_of_ge (Finset.min'_le S_hi z (Finset.mem_filter.mpr ⟨hzS, hgt⟩)) hzu
        have hga : g (toPaperGamma a) = g y₀ :=
          EulerFunction.eq_on_openInterval_without_breakpoints EulerKind.geometric g l u hno
            (toPaperGamma a) y₀ ⟨hla, hau⟩ ⟨hly₀, hy₀u⟩
        exact ⟨a, (hmem_iff a).mpr (hga.trans hgy₀), hadef⟩
      · -- Unbounded above: `(l, +∞)` contains no breakpoints
        have hhi_emp : S_hi = ∅ := Finset.not_nonempty_iff_eq_empty.mp hhi
        let l := S_lo.max' hlo
        have hlS : l ∈ S := (Finset.mem_filter.mp (Finset.max'_mem S_lo hlo)).1
        have hly₀ : l < y₀ := (Finset.mem_filter.mp (Finset.max'_mem S_lo hlo)).2
        have hldef : GammaDefinableClosureAtBase P.B_Γ (toPaperGamma.symm l) := hbp l hlS
        let a : Values.Gamma (M := U) := toPaperGamma.symm l * δ
        have hadef : GammaDefinableClosureAtBase P.B_Γ a :=
          GammaGroupNames.mul_definable_base P.B_Γ _ _ hldef hδdef
        have hla : l < toPaperGamma a := by
          change toPaperGamma.symm l < toPaperGamma.symm l * δ
          exact lt_mul_of_one_lt_right' (toPaperGamma.symm l) hδ1
        have hno : ∀ z : PaperGamma (M := U), l < z → z ∉ S := by
          intro z hlz hzS
          rcases lt_trichotomy z y₀ with hlt | rfl | hgt
          · exact not_lt_of_ge (Finset.le_max' S_lo z (Finset.mem_filter.mpr ⟨hzS, hlt⟩)) hlz
          · exact hy₀S hzS
          · have hmem : z ∈ S_hi := Finset.mem_filter.mpr ⟨hzS, hgt⟩
            rw [hhi_emp] at hmem
            exact Finset.notMem_empty z hmem
        have hga : g (toPaperGamma a) = g y₀ := by
          rcases le_total (toPaperGamma a) y₀ with hle | hle
          · exact EulerFunction.eq_of_no_breakpoints_between EulerKind.geometric g _ _ hle
              (fun z h1 _ => hno z (hla.trans_le h1))
          · exact (EulerFunction.eq_of_no_breakpoints_between EulerKind.geometric g _ _ hle
              (fun z h1 _ => hno z (hly₀.trans_le h1))).symm
        exact ⟨a, (hmem_iff a).mpr (hga.trans hgy₀), hadef⟩
    · have hlo_emp : S_lo = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlo
      by_cases hhi : S_hi.Nonempty
      · -- Unbounded below: `(-∞, u)` contains no breakpoints
        let u := S_hi.min' hhi
        have huS : u ∈ S := (Finset.mem_filter.mp (Finset.min'_mem S_hi hhi)).1
        have hy₀u : y₀ < u := (Finset.mem_filter.mp (Finset.min'_mem S_hi hhi)).2
        have hudef : GammaDefinableClosureAtBase P.B_Γ (toPaperGamma.symm u) := hbp u huS
        have hδinv : GammaDefinableClosureAtBase P.B_Γ δ⁻¹ :=
          GammaNamesSubgroup.inverse_definable_base P.B_Γ δ hδdef
        let a : Values.Gamma (M := U) := toPaperGamma.symm u * δ⁻¹
        have hadef : GammaDefinableClosureAtBase P.B_Γ a :=
          GammaGroupNames.mul_definable_base P.B_Γ _ _ hudef hδinv
        have hau : toPaperGamma a < u := by
          change toPaperGamma.symm u * δ⁻¹ < toPaperGamma.symm u
          exact mul_lt_of_lt_one_right' (toPaperGamma.symm u) (inv_lt_one'.mpr hδ1)
        have hno : ∀ z : PaperGamma (M := U), z < u → z ∉ S := by
          intro z hzu hzS
          rcases lt_trichotomy z y₀ with hlt | rfl | hgt
          · have hmem : z ∈ S_lo := Finset.mem_filter.mpr ⟨hzS, hlt⟩
            rw [hlo_emp] at hmem
            exact Finset.notMem_empty z hmem
          · exact hy₀S hzS
          · exact not_lt_of_ge (Finset.min'_le S_hi z (Finset.mem_filter.mpr ⟨hzS, hgt⟩)) hzu
        have hga : g (toPaperGamma a) = g y₀ := by
          rcases le_total (toPaperGamma a) y₀ with hle | hle
          · exact EulerFunction.eq_of_no_breakpoints_between EulerKind.geometric g _ _ hle
              (fun z _ h2 => hno z (h2.trans_lt hy₀u))
          · exact (EulerFunction.eq_of_no_breakpoints_between EulerKind.geometric g _ _ hle
              (fun z _ h2 => hno z (h2.trans_lt hau))).symm
        exact ⟨a, (hmem_iff a).mpr (hga.trans hgy₀), hadef⟩
      · -- No breakpoints at all: `g` is constant, so `1 ∈ F`
        have hhi_emp : S_hi = ∅ := Finset.not_nonempty_iff_eq_empty.mp hhi
        have hno : ∀ z : PaperGamma (M := U), z ∉ S := by
          intro z hzS
          rcases lt_trichotomy z y₀ with hlt | rfl | hgt
          · have hmem : z ∈ S_lo := Finset.mem_filter.mpr ⟨hzS, hlt⟩
            rw [hlo_emp] at hmem
            exact Finset.notMem_empty z hmem
          · exact hy₀S hzS
          · have hmem : z ∈ S_hi := Finset.mem_filter.mpr ⟨hzS, hgt⟩
            rw [hhi_emp] at hmem
            exact Finset.notMem_empty z hmem
        have hga : g (toPaperGamma (1 : Values.Gamma (M := U))) = g y₀ := by
          rcases le_total (toPaperGamma (1 : Values.Gamma (M := U))) y₀ with hle | hle
          · exact EulerFunction.eq_of_no_breakpoints_between EulerKind.geometric g _ _ hle
              (fun z _ _ => hno z)
          · exact (EulerFunction.eq_of_no_breakpoints_between EulerKind.geometric g _ _ hle
              (fun z _ _ => hno z)).symm
        exact ⟨1, (hmem_iff 1).mpr (hga.trans hgy₀), GammaGroupNames.one_definable_base P.B_Γ⟩

/-- Specializing the last coordinate of a `GammaDefinable` relation to a definable constant
preserves `GammaDefinable`. -/
theorem gammaDefinable_spec_last (B : Base (M := U)) {n : ℕ}
    (X : Set (Fin (n + 1) → Values.Gamma (M := U))) (hX : GammaOrderLogic.GammaDefinable B X)
    (c : Values.Gamma (M := U)) (hc : GammaDefinableClosureAtBase B c) :
    GammaOrderLogic.GammaDefinable B {z : Fin n → Values.Gamma (M := U) | Fin.snoc z c ∈ X} := by
  let π : Fin (n + 1) → Fin (n + 1) := Fin.lastCases (0 : Fin (n + 1)) Fin.succ
  have hX' : GammaOrderLogic.GammaDefinable B {w : Fin (n + 1) → Values.Gamma (M := U) | w ∘ π ∈ X} :=
    GammaRelationLogic.preimage_definable_base B X hX π
  have hc1 : GammaOrderLogic.GammaDefinable B {z : Fin 1 → Values.Gamma (M := U) | z 0 = c} :=
    (GammaOrderLogic.unary_definable_iff B {c}).mpr hc
  have hc_rel : GammaOrderLogic.GammaDefinable B
      {w : Fin (n + 1) → Values.Gamma (M := U) | w 0 = c} := by
    have h := GammaRelationLogic.preimage_definable_base B _ hc1 (fun _ : Fin 1 => (0 : Fin (n + 1)))
    exact h
  have hinter : GammaOrderLogic.GammaDefinable B
      ({w : Fin (n + 1) → Values.Gamma (M := U) | w ∘ π ∈ X} ∩ {w | w 0 = c}) :=
    GammaRelationLogic.inter_definable_base B _ _ hX' hc_rel
  have hex := GammaRelationLogic.exists_definable_base B _ hinter
  convert hex using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  have hcomp (a : Values.Gamma (M := U)) : (Fin.cons a z) ∘ π = Fin.snoc z a := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [π]
    · intro j
      simp [π]
  constructor
  · intro hz
    exact ⟨c, by rw [hcomp]; exact hz, rfl⟩
  · rintro ⟨a, haX, rfl⟩
    rwa [hcomp] at haX

/-- Taking the 1-dimensional fiber of a `GammaDefinable` subset of `Γ^{n+1}` above a definable
tuple `y ∈ (ℚ ⊗ Γ(S))^n` yields a `GammaDefinableOverBase` unary subset of `Γ`. -/
theorem gammaDefinable_fiber_of_definable_tuple (B : Base (M := U)) {n : ℕ}
    (X : Set (Fin (n + 1) → Values.Gamma (M := U))) (hX : GammaOrderLogic.GammaDefinable B X)
    (y : Fin n → Values.Gamma (M := U)) (hy : ∀ i, GammaDefinableClosureAtBase B (y i)) :
    GammaDefinableOverBase B {a : Values.Gamma (M := U) | Fin.cons a y ∈ X} := by
  induction n with
  | zero =>
    apply (GammaOrderLogic.unary_definable_iff B _).mp
    convert hX using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    have hzeq : Fin.cons (z 0) y = z := by
      funext i
      fin_cases i
      rfl
    rw [hzeq]
  | succ n ih =>
    let X' : Set (Fin (n + 1) → Values.Gamma (M := U)) :=
      {w | Fin.snoc w (y (Fin.last n)) ∈ X}
    have hX' : GammaOrderLogic.GammaDefinable B X' :=
      gammaDefinable_spec_last B X hX (y (Fin.last n)) (hy (Fin.last n))
    have hih := ih X' hX' (Fin.init y) (fun i => hy i.castSucc)
    convert hih using 1
    ext a
    simp only [Set.mem_ofPred_eq, X']
    have heq : (Fin.snoc (Fin.cons a (Fin.init y)) (y (Fin.last n)) :
        Fin (n + 2) → Values.Gamma (M := U)) =
        (Fin.cons a y : Fin (n + 2) → Values.Gamma (M := U)) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [Fin.snoc]
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc]
        · intro k
          have hcs : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
          rw [Fin.cons_succ, hcs, Fin.snoc_castSucc, Fin.cons_succ]
          rfl
    rw [heq]

/-- **Elementary substructure property `ℚ ⊗ Γ(S) ≼ Γ` (by induction on dimension)**:
every nonempty `P.B_Γ`-definable subset `X ⊆ Γ^n` contains a point whose coordinates are all
`P.B_Γ`-definable (i.e., in `ℚ ⊗ Γ(S)`). -/
theorem nonempty_gammaDefinable_has_definable_point (P : PaperGround U) {n : ℕ}
    (X : Set (Fin n → Values.Gamma (M := U))) (hX : GammaOrderLogic.GammaDefinable P.B_Γ X)
    (hne : X.Nonempty) :
    ∃ x ∈ X, ∀ i : Fin n, GammaDefinableClosureAtBase P.B_Γ (x i) := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun i => i.elim0⟩
  | succ n ih =>
    let Y : Set (Fin n → Values.Gamma (M := U)) := {y | ∃ a, Fin.cons a y ∈ X}
    have hY : GammaOrderLogic.GammaDefinable P.B_Γ Y :=
      GammaRelationLogic.exists_definable_base P.B_Γ X hX
    have hYne : Y.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨Fin.tail x, x 0, by simpa only [Fin.cons_self_tail] using hx⟩
    obtain ⟨y, ⟨a₀, ha₀⟩, hydef⟩ := ih Y hY hYne
    let F : Set (Values.Gamma (M := U)) := {a | Fin.cons a y ∈ X}
    have hF : GammaDefinableOverBase P.B_Γ F :=
      gammaDefinable_fiber_of_definable_tuple P.B_Γ X hX y hydef
    obtain ⟨a, haF, hadef⟩ := nonempty_unary_gammaDefinable_has_definable_point P F hF ⟨a₀, ha₀⟩
    exact ⟨Fin.cons a y, haF, fun i => Fin.cases hadef hydef i⟩

/-- Lifting a point of `Γ(M)^ℓ` to a nonzero `RV(M)^ℓ`-tuple with the same valuation tuple. -/
theorem exists_rvUnitTuple_in_sub_of_gammaPoints (M : TraceSubstructure P) {ℓ : ℕ}
    (g : Fin ℓ → Values.Gamma (M := U)) (hg : g ∈ M.gammaPoints ℓ) :
    ∃ u : Fin ℓ → (CanonicalRV.RVSort U)ˣ,
      rvUnitTupleValues u = g ∧ ∀ j : Fin ℓ, (u j : CanonicalRV.RVSort U).val ∈ M.sub := by
  have hex : ∀ j : Fin ℓ, ∃ u : (CanonicalRV.RVSort U)ˣ,
      rvUnitValueHom u = g j ∧ (u : CanonicalRV.RVSort U).val ∈ M.sub := by
    intro j
    obtain ⟨a, ha⟩ := hg j
    have haM : a.val.val.val ∈ M.sub := (M.fieldBase.mem_iff a.val.val).mp a.val.property
    have hrvM : iRv a.val.val.val ∈ M.sub :=
      M.sub.fun_mem Fn.rvMap ![a.val.val.val] (fun i => by fin_cases i; exact haM)
    let r : CanonicalRV.RVSort U := rv U a.val.val
    have hr0 : r ≠ 0 := by
      intro h0
      have ha0 : a.val.val = 0 := (rv_eq_zero_iff a.val.val).mp (by
        apply Subtype.ext
        exact (congrArg Subtype.val h0).trans RVOperations.zero_val)
      exact a.ne_zero (Subtype.ext ha0)
    let u : (CanonicalRV.RVSort U)ˣ := Units.mk0 r hr0
    refine ⟨u, ?_, hrvM⟩
    apply Subtype.ext
    rw [← ha, vfFieldGammaMap_val]
    rfl
  refine ⟨fun j => Classical.choose (hex j), ?_, fun j => (Classical.choose_spec (hex j)).2⟩
  funext j
  exact (Classical.choose_spec (hex j)).1

end TraceRetraction

section GammaEulerDescent

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- **Nonempty `P.B_Γ`-definable `Γ`-sets have points in `Γ(M)` when `Γ(M)` is divisible**. -/
theorem nonempty_gammaPiece_has_trace_point (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ) (hne : I.carrier.Nonempty) :
    (M.gammaTrace I.carrier).Nonempty := by
  have hdef : GammaOrderLogic.GammaDefinable P.B_Γ I.carrier :=
    (Section3GammaCodeBridge.native_iff I.carrier).mp I.definable
  obtain ⟨x, hxI, hxdef⟩ :=
    TraceRetraction.nonempty_gammaDefinable_has_definable_point P I.carrier hdef hne
  exact ⟨x, hxI, fun j => hdiv.gammaDefinable_mem_gamma (hxdef j)⟩

/-- **Nonempty `I ⊆ Γ^ℓ` has `I^♯(M) ≠ ∅` when `Γ(M)` is divisible**.

For any nonempty `P.B_Γ`-definable `I ⊆ Γ^ℓ`, there exists `u ∈ (gammaPreimage P I).carrier`
whose coordinates all lie in `M.sub`. -/
theorem nonempty_gammaPiece_preimage_has_trace_point (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {ℓ : ℕ}
    (I : GammaGroundGammaPiece P.hc P.B_Γ ℓ) (hne : I.carrier.Nonempty) :
    ∃ u ∈ (gammaPreimage P I).carrier,
      ∀ j : Fin ℓ, (u j : CanonicalRV.RVSort U).val ∈ M.sub := by
  obtain ⟨g, hgI, hgM⟩ := nonempty_gammaPiece_has_trace_point M hdiv I hne
  obtain ⟨u, huv, huM⟩ :=
    TraceRetraction.exists_rvUnitTuple_in_sub_of_gammaPoints M.toTraceSubstructure g hgM
  exact ⟨u, by rw [mem_gammaPreimage_iff, huv]; exact hgI, huM⟩

/-- When `Γ(M)` is divisible, two `P.B_Γ`-definable `Γ`-pieces with the same `M`-trace are equal. -/
theorem gammaPiece_eq_of_gammaTrace_eq (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {ℓ : ℕ}
    {I J : GammaGroundGammaPiece P.hc P.B_Γ ℓ}
    (h : M.gammaTrace I.carrier = M.gammaTrace J.carrier) : I = J := by
  apply gammaGroundDefSet_eq_of_carrier_eq
  ext x
  constructor
  · intro hxI
    by_contra hxJ
    have hne : (I.sdiff J).carrier.Nonempty := ⟨x, hxI, hxJ⟩
    obtain ⟨g, ⟨hgI, hgJ⟩, hgM⟩ := nonempty_gammaPiece_has_trace_point M hdiv (I.sdiff J) hne
    have hmem : g ∈ M.gammaTrace I.carrier := ⟨hgI, hgM⟩
    rw [h] at hmem
    exact hgJ hmem.1
  · intro hxJ
    by_contra hxI
    have hne : (J.sdiff I).carrier.Nonempty := ⟨x, hxJ, hxI⟩
    obtain ⟨g, ⟨hgJ, hgI⟩, hgM⟩ := nonempty_gammaPiece_has_trace_point M hdiv (J.sdiff I) hne
    have hmem : g ∈ M.gammaTrace J.carrier := ⟨hgJ, hgM⟩
    rw [← h] at hmem
    exact hgI hmem.1

/-- When `Γ(M)` is divisible, two objects `I, J ∈ Γ[ℓ]` with `I(M) = J(M)` are equal. -/
theorem gammaObj_eq_of_gammaTraceObj_eq (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {ℓ : ℕ}
    {I J : GammaGroundGammaObject P.hc P.B_Γ ℓ}
    (h : M.gammaTraceObj I = M.gammaTraceObj J) : I = J := by
  cases I with | mk t₁ p₁ =>
  cases J with | mk t₂ p₂ =>
  have ht : t₁ = t₂ := congrArg TraceGammaObj.tags h
  subst ht
  have hp : (fun i => M.gammaTrace (p₁ i).carrier) = (fun i => M.gammaTrace (p₂ i).carrier) := by
    injection h
  congr 1
  funext i
  exact gammaPiece_eq_of_gammaTrace_eq M hdiv (congrFun hp i)

/-- **Invariance of `χ_b` under `I(M) = J(M)` (for single pieces `I, J ⊆ Γ^ℓ`)**.

Here `I, J` are single definable subsets of `Γ^ℓ` embedded in `K Γ[*]` via
`GammaGroundGammaObject.single`; the tagged-object form for general `I, J ∈ Γ[ℓ]` is
`chiB_and_chiG_eq_of_gammaTraceObj_eq`. -/
theorem chiB_eq_of_gammaTrace_eq (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {ℓ : ℕ}
    {I J : GammaGroundGammaPiece P.hc P.B_Γ ℓ}
    (h : M.gammaTrace I.carrier = M.gammaTrace J.carrier) :
    chiB P (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single I))) =
      chiB P (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single J))) := by
  rw [gammaPiece_eq_of_gammaTrace_eq M hdiv h]

/-- **Invariance of `χ_g` under `I(M) = J(M)` (for single pieces `I, J ⊆ Γ^ℓ`)**.

See `chiB_and_chiG_eq_of_gammaTraceObj_eq` for general tagged objects `I, J ∈ Γ[ℓ]`. -/
theorem chiG_eq_of_gammaTrace_eq (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {ℓ : ℕ}
    {I J : GammaGroundGammaPiece P.hc P.B_Γ ℓ}
    (h : M.gammaTrace I.carrier = M.gammaTrace J.carrier) :
    chiG P (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single I))) =
      chiG P (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single J))) := by
  rw [gammaPiece_eq_of_gammaTrace_eq M hdiv h]

/-- Object-level invariance of `χ_b` and `χ_g` under `I(M) = J(M)` for tagged `Γ[ℓ]`-objects. -/
theorem chiB_and_chiG_eq_of_gammaTraceObj_eq (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {ℓ : ℕ}
    {I J : GammaGroundGammaObject P.hc P.B_Γ ℓ}
    (h : M.gammaTraceObj I = M.gammaTraceObj J) :
    chiB P (of (gammaGroundGammaSemiringClass I)) =
        chiB P (of (gammaGroundGammaSemiringClass J)) ∧
      chiG P (of (gammaGroundGammaSemiringClass I)) =
        chiG P (of (gammaGroundGammaSemiringClass J)) := by
  rw [gammaObj_eq_of_gammaTraceObj_eq M hdiv h]
  exact ⟨rfl, rfl⟩

/-- When `Γ(M)` is divisible, any isomorphism `I(M) ≅ J(M)` in `Γ_M[k]` lifts to an isomorphism
`I ≅ J` in `Γ[k]`. -/
theorem gammaIso_of_traceGammaIso (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {k : ℕ}
    {I J : GammaGroundGammaObject P.hc P.B_Γ k}
    (h : Nonempty (M.gammaTraceObj I ≅ M.gammaTraceObj J)) :
    Nonempty (I ≅ J) := by
  obtain ⟨e⟩ := h
  obtain ⟨X, Y, hX_sub, hY_sub, hX_tr, hY_tr, F, _⟩ :=
    (traceGammaHom_iff_exists_restriction M I J e.hom.toEquiv).mp ⟨e.hom, rfl⟩
  have hXI : I.restrict X = I := by
    cases I with | mk t p =>
    congr 1
    funext i
    apply gammaPiece_eq_of_gammaTrace_eq M hdiv
    exact Set.Subset.antisymm (fun _ hx => ⟨hX_sub i hx.1, hx.2⟩) (fun _ hx => ⟨hX_tr i hx, hx.2⟩)
  have hYJ : J.restrict Y = J := by
    cases J with | mk t p =>
    congr 1
    funext j
    apply gammaPiece_eq_of_gammaTrace_eq M hdiv
    exact Set.Subset.antisymm (fun _ hx => ⟨hY_sub j hx.1, hx.2⟩) (fun _ hx => ⟨hY_tr j hx, hx.2⟩)
  exact ⟨(eqToIso hXI.symm).trans ((asIso F).trans (eqToIso hYJ))⟩

/-- Inverse invariant `K₊Γ_M[*] →+* K₊Γ[*]` when `Γ(M)` is divisible. -/
def TraceRetraction.gammaTraceInvInvariant (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    PositiveGrothendieck.Invariant (traceGammaSemiringPresentation M)
      (R := GammaGroundGammaPositiveSemiring P.hc P.B_Γ) where
  toFun := fun A => gammaGroundGammaSemiringClass (Classical.choose A.2.exists_lift)
  iso := by
    rintro _ _ ⟨k, T₁, T₂, ⟨e⟩, rfl, rfl⟩
    let A₁ := Classical.choose T₁.exists_lift
    let A₂ := Classical.choose T₂.exists_lift
    have h₁ : M.gammaTraceObj A₁ = T₁ := Classical.choose_spec T₁.exists_lift
    have h₂ : M.gammaTraceObj A₂ = T₂ := Classical.choose_spec T₂.exists_lift
    obtain ⟨eG⟩ := gammaIso_of_traceGammaIso M hdiv
      ⟨(eqToIso h₁).trans (e.trans (eqToIso h₂).symm)⟩
    exact gammaGroundGammaSemiringClass_iso eG
  empty := by
    have h₀ : Classical.choose (TraceGammaObj.empty M 0).exists_lift =
        GammaGroundGammaObject.empty P.hc P.B_Γ 0 :=
      gammaObj_eq_of_gammaTraceObj_eq M hdiv (Classical.choose_spec (TraceGammaObj.empty M 0).exists_lift)
    change gammaGroundGammaSemiringClass (Classical.choose (TraceGammaObj.empty M 0).exists_lift) = 0
    rw [h₀, gammaGroundGammaSemiringClass_empty]
  unit := by
    have h₀ : Classical.choose (TraceGammaObj.unit M).exists_lift =
        GammaGroundGammaObject.unit P.hc P.B_Γ :=
      gammaObj_eq_of_gammaTraceObj_eq M hdiv (Classical.choose_spec (TraceGammaObj.unit M).exists_lift)
    change gammaGroundGammaSemiringClass (Classical.choose (TraceGammaObj.unit M).exists_lift) = 1
    rw [h₀, gammaGroundGammaSemiringClass_unit]
  product := fun A B => by
    let A₁ := Classical.choose A.2.exists_lift
    let A₂ := Classical.choose B.2.exists_lift
    let A₁₂ := Classical.choose (A.2.product B.2).exists_lift
    have h₁ : M.gammaTraceObj A₁ = A.2 := Classical.choose_spec A.2.exists_lift
    have h₂ : M.gammaTraceObj A₂ = B.2 := Classical.choose_spec B.2.exists_lift
    have h₁₂ : M.gammaTraceObj A₁₂ = A.2.product B.2 :=
      Classical.choose_spec (A.2.product B.2).exists_lift
    have hprod : A₁₂ = A₁.product A₂ :=
      gammaObj_eq_of_gammaTraceObj_eq M hdiv (by rw [gammaTraceObj_product, h₁, h₂, h₁₂])
    change gammaGroundGammaSemiringClass A₁₂ = _
    rw [hprod, gammaGroundGammaSemiringClass_product]
  scissor := fun {A B D E} h => by
    have hval {k : ℕ} (T : TraceGammaObj M k) (V : GammaGroundGammaObject P.hc P.B_Γ k)
        (hTV : T = M.gammaTraceObj V) :
        Classical.choose T.exists_lift = V :=
      gammaObj_eq_of_gammaTraceObj_eq M hdiv ((Classical.choose_spec T.exists_lift).trans hTV)
    rcases h with ⟨k, a, b, d, e, ⟨V, X, hX, ha, hb, hd, he⟩, hA, hB, hD, hE⟩ |
      ⟨k, hA, hB, hD, hE⟩
    · rw [hA, hB, hD, hE]
      change gammaGroundGammaSemiringClass (Classical.choose a.exists_lift) +
          gammaGroundGammaSemiringClass (Classical.choose b.exists_lift) =
        gammaGroundGammaSemiringClass (Classical.choose d.exists_lift) +
          gammaGroundGammaSemiringClass (Classical.choose e.exists_lift)
      rw [hval a _ ha, hval b _ hb, hval d _ hd, hval e _ he]
      exact gammaGroundGammaSemiringClass_scissor ⟨V, X, hX, rfl, rfl, rfl, rfl⟩
    · rw [hA, hB, hD, hE]
      change gammaGroundGammaSemiringClass (Classical.choose (TraceGammaObj.empty M k).exists_lift) +
          gammaGroundGammaSemiringClass (Classical.choose (TraceGammaObj.empty M 0).exists_lift) =
        gammaGroundGammaSemiringClass (Classical.choose (TraceGammaObj.empty M 0).exists_lift) +
          gammaGroundGammaSemiringClass (Classical.choose (TraceGammaObj.empty M 0).exists_lift)
      rw [hval (TraceGammaObj.empty M k) _ rfl, hval (TraceGammaObj.empty M 0) _ rfl]
      simp only [gammaGroundGammaSemiringClass_empty, add_zero]

/-- When `Γ(M)` is divisible, `gammaTraceHom M : K₊Γ[*] →+* K₊Γ_M[*]` is a semiring isomorphism. -/
def gammaTraceEquivOfDivisible (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    GammaGroundGammaPositiveSemiring P.hc P.B_Γ ≃+* TraceGammaPositiveSemiring M := by
  let G : TraceGammaPositiveSemiring M →+* GammaGroundGammaPositiveSemiring P.hc P.B_Γ :=
    PositiveGrothendieck.lift (traceGammaSemiringPresentation M)
      (TraceRetraction.gammaTraceInvInvariant M hdiv)
  have hGF : G.comp (gammaTraceHom M) = RingHom.id _ := by
    apply positivePresentationHom_ext (gammaGroundGammaSemiringPresentation P.hc P.B_Γ)
    rintro ⟨k, A⟩
    change G (gammaTraceHom M (gammaGroundGammaSemiringClass A)) = gammaGroundGammaSemiringClass A
    rw [gammaTraceHom_class]
    have h1 := PositiveGrothendieck.lift_of (traceGammaSemiringPresentation M)
      (TraceRetraction.gammaTraceInvInvariant M hdiv) ⟨k, M.gammaTraceObj A⟩
    change G (traceGammaSemiringClass (M.gammaTraceObj A)) =
      gammaGroundGammaSemiringClass (Classical.choose (M.gammaTraceObj A).exists_lift) at h1
    rw [h1, gammaObj_eq_of_gammaTraceObj_eq M hdiv (Classical.choose_spec (M.gammaTraceObj A).exists_lift)]
  have hFG : (gammaTraceHom M).comp G = RingHom.id _ := by
    apply positivePresentationHom_ext (traceGammaSemiringPresentation M)
    rintro ⟨k, T⟩
    obtain ⟨A, rfl⟩ := T.exists_lift
    change gammaTraceHom M (G (traceGammaSemiringClass (M.gammaTraceObj A))) =
      traceGammaSemiringClass (M.gammaTraceObj A)
    have h1 := PositiveGrothendieck.lift_of (traceGammaSemiringPresentation M)
      (TraceRetraction.gammaTraceInvInvariant M hdiv) ⟨k, M.gammaTraceObj A⟩
    change G (traceGammaSemiringClass (M.gammaTraceObj A)) =
      gammaGroundGammaSemiringClass (Classical.choose (M.gammaTraceObj A).exists_lift) at h1
    rw [h1, gammaObj_eq_of_gammaTraceObj_eq M hdiv (Classical.choose_spec (M.gammaTraceObj A).exists_lift),
      gammaTraceHom_class]
  exact RingEquiv.ofRingHom (gammaTraceHom M) G hFG hGF

/-- When `Γ(M)` is divisible, `([I], [J]) ∈ G_M` implies `[I] = [J]` in `K₊Γ[*]`. -/
theorem eq_of_gammaTraceCongruence (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    {x y : GammaGroundGammaPositiveSemiring P.hc P.B_Γ} (h : gammaTraceCongruence M x y) :
    x = y :=
  (gammaTraceEquivOfDivisible M hdiv).injective h

/-- **Invariance of `χ_b` on `G_M`**.

When `Γ(M)` is divisible, if `x, y ∈ K₊Γ[*]` satisfy `gammaTraceCongruence M x y`, then
`chiB P (of x) = chiB P (of y)`. -/
theorem chiB_eq_of_gammaTraceCongruence (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    {x y : GammaGroundGammaPositiveSemiring P.hc P.B_Γ} (h : gammaTraceCongruence M x y) :
    chiB P (of x) = chiB P (of y) := by
  rw [eq_of_gammaTraceCongruence M hdiv h]

/-- **Invariance of `χ_g` on `G_M`**.

When `Γ(M)` is divisible, if `x, y ∈ K₊Γ[*]` satisfy `gammaTraceCongruence M x y`, then
`chiG P (of x) = chiG P (of y)`. -/
theorem chiG_eq_of_gammaTraceCongruence (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    {x y : GammaGroundGammaPositiveSemiring P.hc P.B_Γ} (h : gammaTraceCongruence M x y) :
    chiG P (of x) = chiG P (of y) := by
  rw [eq_of_gammaTraceCongruence M hdiv h]

/-- When `Γ(M)` is divisible, `gammaTraceRingHom M : K Γ[*] →+* K Γ_M[*]` is a ring isomorphism. -/
def gammaTraceRingEquivOfDivisible (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    GammaGroundGammaGrothendieckRing P.hc P.B_Γ ≃+* TraceGammaGrothendieckRing M :=
  ringCompletionCongr (gammaTraceEquivOfDivisible M hdiv)

@[simp] theorem gammaTraceRingEquivOfDivisible_apply (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) (z : GammaGroundGammaGrothendieckRing P.hc P.B_Γ) :
    gammaTraceRingEquivOfDivisible M hdiv z = gammaTraceRingHom M z := by
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  rw [map_sub, map_sub, gammaTraceRingHom_of, gammaTraceRingHom_of]
  change ringCompletionCongr (gammaTraceEquivOfDivisible M hdiv) (of a) -
      ringCompletionCongr (gammaTraceEquivOfDivisible M hdiv) (of b) = _
  rw [ringCompletionCongr_of, ringCompletionCongr_of]
  rfl

/-- **Bounded o-minimal Euler characteristic `χ_{b,M} : K Γ_M[*] →+* ℤ`**.

Constructed by descending `chiB P` along the isomorphism `gammaTraceRingEquivOfDivisible M hdiv`;
its compatibility with `chiB P` is `chiBM_comp_gammaTraceRingHom`. -/
def chiBM (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    TraceGammaGrothendieckRing M →+* ℤ :=
  (chiB P).comp (gammaTraceRingEquivOfDivisible M hdiv).symm.toRingHom

/-- **Geometric o-minimal Euler characteristic `χ_{g,M} : K Γ_M[*] →+* ℤ`**.

Constructed by descending `chiG P` along `gammaTraceRingEquivOfDivisible M hdiv`; its
compatibility with `chiG P` is `chiGM_comp_gammaTraceRingHom`. -/
def chiGM (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    TraceGammaGrothendieckRing M →+* ℤ :=
  (chiG P).comp (gammaTraceRingEquivOfDivisible M hdiv).symm.toRingHom

/-- Compatibility `χ_{b,M} ∘ trace_{Γ} = χ_b`. -/
theorem chiBM_comp_gammaTraceRingHom (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    (chiBM M hdiv).comp (gammaTraceRingHom M) = chiB P := by
  apply RingHom.ext
  intro z
  change chiB P ((gammaTraceRingEquivOfDivisible M hdiv).symm (gammaTraceRingHom M z)) = chiB P z
  rw [← gammaTraceRingEquivOfDivisible_apply M hdiv z, RingEquiv.symm_apply_apply]

/-- Compatibility `χ_{g,M} ∘ trace_{Γ} = χ_g`. -/
theorem chiGM_comp_gammaTraceRingHom (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    (chiGM M hdiv).comp (gammaTraceRingHom M) = chiG P := by
  apply RingHom.ext
  intro z
  change chiG P ((gammaTraceRingEquivOfDivisible M hdiv).symm (gammaTraceRingHom M z)) = chiG P z
  rw [← gammaTraceRingEquivOfDivisible_apply M hdiv z, RingEquiv.symm_apply_apply]

end GammaEulerDescent

/-! #### Target rings `!K RES_M`, `!K RES_M[[A]^{-1}]`, and vertical arrows `−/R_M` -/

section ReducedRESTraceTargets

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- The quotient projection `−/R_M : !K RES →+* !K RES_M` (right vertical arrow of diagram (3.1)
in the bounded version). -/
abbrev reducedRESTraceQuotient (M : HenselianSubstructure P) :
    ReducedRESRing P →+* ReducedRESTraceRing M :=
  Ideal.Quotient.mk (reducedRESTraceIdeal M)

/-- The class `[G_m]` of the multiplicative torus in `!K RES_M`. -/
abbrev reducedRESTraceTorusClass (M : HenselianSubstructure P) : ReducedRESTraceRing M :=
  reducedRESTraceQuotient M (Retraction.reducedRESTorusClass P)

/-- The image of the degree-`1` point class `[1]` in `!K RES_M` (which equals `1`). -/
abbrev reducedRESTracePointClass (M : HenselianSubstructure P) : ReducedRESTraceRing M :=
  reducedRESTraceQuotient M (Retraction.reducedRESPointClass P)

@[simp] theorem reducedRESTracePointClass_eq_one (M : HenselianSubstructure P) :
    reducedRESTracePointClass M = 1 := by
  unfold reducedRESTracePointClass
  rw [Retraction.reducedRESPointClass_eq_one, map_one]

/-- The class `[A] = [G_m] + 1` of the affine line in `!K RES_M`. -/
abbrev reducedRESTraceAffineClass (M : HenselianSubstructure P) : ReducedRESTraceRing M :=
  reducedRESTraceQuotient M (Retraction.reducedRESAffineClass P)

theorem reducedRESTraceAffineClass_eq (M : HenselianSubstructure P) :
    reducedRESTraceAffineClass M = reducedRESTraceTorusClass M + 1 := by
  unfold reducedRESTraceAffineClass
  rw [Retraction.reducedRESAffineClass_eq, map_add, map_one]

/-- The `[A]`-inverted `M`-constructible reduced residue ring `!K RES_M[[A]^{-1}]`
appearing in the geometric version of diagram (3.1). -/
abbrev ReducedRESTraceAffineLoc (M : HenselianSubstructure P) :=
  Localization.Away (reducedRESTraceAffineClass M)

/-- The inverse `[A]^{-1}` in `!K RES_M[[A]^{-1}]`. -/
def reducedRESTraceAffineInv (M : HenselianSubstructure P) : ReducedRESTraceAffineLoc M :=
  IsLocalization.Away.invSelf (reducedRESTraceAffineClass M)

@[simp] theorem reducedRESTraceAffineClass_mul_inv (M : HenselianSubstructure P) :
    algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)
        (reducedRESTraceAffineClass M) * reducedRESTraceAffineInv M = 1 :=
  Retraction.algebraMap_mul_invSelf (reducedRESTraceAffineClass M)

/-- The point-localized `M`-constructible reduced residue ring `!K RES_M[[1]^{-1}] ≃+* !K RES_M`. -/
abbrev ReducedRESTracePointLoc (M : HenselianSubstructure P) :=
  Localization.Away (reducedRESTracePointClass M)

/-- The inverse `[1]^{-1}` in `!K RES_M[[1]^{-1}]` (which equals `1`). -/
def reducedRESTracePointInv (M : HenselianSubstructure P) : ReducedRESTracePointLoc M :=
  IsLocalization.Away.invSelf (reducedRESTracePointClass M)

@[simp] theorem reducedRESTracePointInv_eq_one (M : HenselianSubstructure P) :
    reducedRESTracePointInv M = 1 :=
  Retraction.invSelf_eq_one_of_eq_one (reducedRESTracePointClass_eq_one M)

/-- Canonical ring isomorphism `!K RES_M[[1]^{-1}] ≃+* !K RES_M`. -/
def reducedRESTracePointLocEquiv (M : HenselianSubstructure P) :
    ReducedRESTracePointLoc M ≃+* ReducedRESTraceRing M :=
  Retraction.localizationAwayOneEquiv (reducedRESTracePointClass_eq_one M)

/-- The ideal `R_M` extended to `!K RES[[A]^{-1}]`. -/
def reducedRESAffineLocTraceIdeal (M : HenselianSubstructure P) : Ideal (ReducedRESAffineLoc P) :=
  Ideal.map (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)) (reducedRESTraceIdeal M)

/-- The right vertical arrow `−/R_M : !K RES[[A]^{-1}] →+* !K RES_M[[A]^{-1}]` in the `[A]`-inverted
version of diagram (3.1), induced by `reducedRESTraceQuotient M : !K RES →+* !K RES_M`. -/
def reducedRESAffineLocTraceHom (M : HenselianSubstructure P) :
    ReducedRESAffineLoc P →+* ReducedRESTraceAffineLoc M :=
  IsLocalization.Away.lift (Retraction.reducedRESAffineClass P)
    (g := (algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)).comp
      (reducedRESTraceQuotient M))
    (IsLocalization.Away.algebraMap_isUnit (reducedRESTraceAffineClass M))

@[simp] theorem reducedRESAffineLocTraceHom_algebraMap (M : HenselianSubstructure P)
    (x : ReducedRESRing P) :
    reducedRESAffineLocTraceHom M
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x) =
      algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)
        (reducedRESTraceQuotient M x) :=
  IsLocalization.Away.lift_eq (Retraction.reducedRESAffineClass P)
    (g := (algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)).comp
      (reducedRESTraceQuotient M))
    (IsLocalization.Away.algebraMap_isUnit (reducedRESTraceAffineClass M)) x

@[simp] theorem reducedRESAffineLocTraceHom_inv (M : HenselianSubstructure P) :
    reducedRESAffineLocTraceHom M (Retraction.reducedRESAffineInv P) =
      reducedRESTraceAffineInv M := by
  have h1 := congrArg (reducedRESAffineLocTraceHom M) (Retraction.reducedRESAffineClass_mul_inv P)
  rw [map_mul, map_one, reducedRESAffineLocTraceHom_algebraMap] at h1
  have h2 := reducedRESTraceAffineClass_mul_inv M
  calc reducedRESAffineLocTraceHom M (Retraction.reducedRESAffineInv P)
      = 1 * reducedRESAffineLocTraceHom M (Retraction.reducedRESAffineInv P) := (one_mul _).symm
    _ = (reducedRESTraceAffineInv M *
          algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)
            (reducedRESTraceAffineClass M)) *
          reducedRESAffineLocTraceHom M (Retraction.reducedRESAffineInv P) := by
            rw [mul_comm (reducedRESTraceAffineInv M), h2]
    _ = reducedRESTraceAffineInv M *
          (algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)
              (reducedRESTraceAffineClass M) *
            reducedRESAffineLocTraceHom M (Retraction.reducedRESAffineInv P)) := mul_assoc _ _ _
    _ = reducedRESTraceAffineInv M := by rw [h1, mul_one]

/-- Exact kernel characterization of `−/R_M` after inverting `[A]`:
`ker(!K RES[[A]^{-1}] → !K RES_M[[A]^{-1}]) = R_M · !K RES[[A]^{-1}]`. -/
theorem ker_reducedRESAffineLocTraceHom_eq (M : HenselianSubstructure P) :
    RingHom.ker (reducedRESAffineLocTraceHom M) = reducedRESAffineLocTraceIdeal M := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hzr⟩ := IsLocalization.surj
      (Submonoid.powers (Retraction.reducedRESAffineClass P)) z
    have hz0 : reducedRESAffineLocTraceHom M z = 0 := RingHom.mem_ker.mp hz
    have hr0 : algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)
        (reducedRESTraceQuotient M r) = 0 := by
      have h := congrArg (reducedRESAffineLocTraceHom M) hzr
      rw [map_mul, hz0, zero_mul, reducedRESAffineLocTraceHom_algebraMap] at h
      exact h.symm
    rw [← map_zero (algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M))] at hr0
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (reducedRESTraceAffineClass M))
        (ReducedRESTraceAffineLoc M)).mp hr0
    dsimp only at hm
    rw [mul_zero] at hm
    have hmem : (Retraction.reducedRESAffineClass P) ^ m * r ∈ reducedRESTraceIdeal M := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change reducedRESTraceQuotient M ((Retraction.reducedRESAffineClass P) ^ m * r) = 0
      rw [map_mul, map_pow]
      exact hm
    have hz_eq : z = algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          ((Retraction.reducedRESAffineClass P) ^ m * r) *
        (Retraction.reducedRESAffineInv P) ^ (m + k) := by
      have hmul : z * algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
            ((Retraction.reducedRESAffineClass P) ^ (m + k)) =
          algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
            ((Retraction.reducedRESAffineClass P) ^ m * r) := by
        rw [pow_add, map_mul, map_mul, ← mul_assoc, mul_comm z, mul_assoc]
        exact congrArg (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (Retraction.reducedRESAffineClass P ^ m) * ·) hzr
      have hinv : algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
            ((Retraction.reducedRESAffineClass P) ^ (m + k)) *
          (Retraction.reducedRESAffineInv P) ^ (m + k) = 1 := by
        rw [map_pow, ← mul_pow, Retraction.reducedRESAffineClass_mul_inv, one_pow]
      calc z = z * 1 := (mul_one z).symm
        _ = z * (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
              ((Retraction.reducedRESAffineClass P) ^ (m + k)) *
            (Retraction.reducedRESAffineInv P) ^ (m + k)) := by rw [hinv]
        _ = (z * algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
              ((Retraction.reducedRESAffineClass P) ^ (m + k))) *
            (Retraction.reducedRESAffineInv P) ^ (m + k) := (mul_assoc _ _ _).symm
        _ = _ := by rw [hmul]
    rw [hz_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem)
  · unfold reducedRESAffineLocTraceIdeal
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change reducedRESAffineLocTraceHom M
      (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P) x) = 0
    rw [reducedRESAffineLocTraceHom_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- Canonical ring homomorphism `K RES_M[*] →+* !K RES_M`, descended from
`Retraction.resToReducedRES P : K RES[*] →+* !K RES` modulo `R_M`. -/
def resTraceToReducedRESTrace (M : HenselianSubstructure P) :
    TraceRESGrothendieckRing M →+* ReducedRESTraceRing M :=
  let e : RingCompletion (GammaGroundRESDirectSum P.hc P.B_Γ) ⧸
      RingHom.ker (resTraceRingHom M) ≃+* TraceRESGrothendieckRing M :=
    RingHom.quotientKerEquivOfSurjective (resTraceRingHom_surjective M)
  (Ideal.Quotient.lift (RingHom.ker (resTraceRingHom M))
    ((reducedRESTraceQuotient M).comp (Retraction.resToReducedRES P))
    (by
      intro z hz
      rw [resTraceRingHom, TraceRetraction.ker_ringCompletionMap_of_surjective
        (resTraceHom M) (resTraceHom_surjective M)] at hz
      change reducedRESTraceQuotient M (Retraction.resToReducedRES P z) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz))).comp
    e.symm.toRingHom

/-- Compatibility `resTraceToReducedRESTrace M ∘ trace_{RES} = (·/R_M) ∘ resToReducedRES`. -/
theorem resTraceToReducedRESTrace_comp_resTraceRingHom (M : HenselianSubstructure P) :
    (resTraceToReducedRESTrace M).comp (resTraceRingHom M) =
      (reducedRESTraceQuotient M).comp (Retraction.resToReducedRES P) := by
  apply RingHom.ext
  intro z
  have hq : (RingHom.quotientKerEquivOfSurjective (resTraceRingHom_surjective M)).symm
      (resTraceRingHom M z) = Ideal.Quotient.mk (RingHom.ker (resTraceRingHom M)) z :=
    (RingHom.quotientKerEquivOfSurjective (resTraceRingHom_surjective M)).symm_apply_eq.mpr rfl
  dsimp only [resTraceToReducedRESTrace, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [hq]
  rfl

/-- Canonical ring homomorphism `K RES_M[*] →+* !K RES_M[[A]^{-1}]`. -/
def resTraceToReducedRESTraceAffineLoc (M : HenselianSubstructure P) :
    TraceRESGrothendieckRing M →+* ReducedRESTraceAffineLoc M :=
  (algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)).comp
    (resTraceToReducedRESTrace M)

/-- Canonical ring homomorphism `K RES_M[*] →+* !K RES_M[[1]^{-1}]`. -/
def resTraceToReducedRESTracePointLoc (M : HenselianSubstructure P) :
    TraceRESGrothendieckRing M →+* ReducedRESTracePointLoc M :=
  (algebraMap (ReducedRESTraceRing M) (ReducedRESTracePointLoc M)).comp
    (resTraceToReducedRESTrace M)

end ReducedRESTraceTargets

/-! #### Kernel of `K RV[*] → K RV_M[*]`, monomial decomposition argument, and descent of `E_b`, `E_g` -/

namespace TraceRetraction

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- If `T₁ ⊔ T₂ ≅ ∅` in `RV_M[k]`, then both `T₁` and `T₂` have empty carrier. -/
theorem traceRV_coprod_empty_of_iso_empty (M : HenselianSubstructure P) {k : ℕ}
    {T₁ T₂ : TraceRVObj M k} (h : Nonempty (T₁.coprod T₂ ≅ TraceRVObj.empty M k)) :
    T₁.carrier = ∅ ∧ T₂.carrier = ∅ := by
  obtain ⟨e⟩ := h
  constructor
  · ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hmem : rvLeftTag T₂.arity a ∈ (T₁.coprod T₂).carrier := Or.inl ⟨a, ha, rfl⟩
    exact (e.hom.toEquiv ⟨rvLeftTag T₂.arity a, hmem⟩).property.1
  · ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    have hmem : rvRightTag T₁.arity b ∈ (T₁.coprod T₂).carrier := Or.inr ⟨b, hb, rfl⟩
    exact (e.hom.toEquiv ⟨rvRightTag T₁.arity b, hmem⟩).property.1

/-- If `traceRVSemiringClass T + y = 0` in `K₊RV_M[*]`, then `T.carrier = ∅` and `y = 0`. -/
theorem traceRV_add_eq_zero_imp (M : HenselianSubstructure P) {k : ℕ}
    (T : TraceRVObj M k) (y : TraceRVPositiveSemiring M)
    (h : traceRVSemiringClass T + y = 0) :
    T.carrier = ∅ ∧ y = 0 := by
  have hdeg := congrArg (fun z => (Trace.traceRVSemiringToIsoDirectSum M z) k) h
  rw [RingHom.map_add, RingHom.map_zero, DirectSum.add_apply, DirectSum.zero_apply,
    Trace.traceRVSemiringToIsoDirectSum_class, DirectSum.of_eq_same] at hdeg
  obtain ⟨S, hS⟩ := Quotient.exists_rep ((Trace.traceRVSemiringToIsoDirectSum M y) k)
  rw [← hS] at hdeg
  have hcop : Nonempty (T.coprod S ≅ TraceRVObj.empty M k) := Quotient.exact hdeg
  have hTemp : T.carrier = ∅ := (traceRV_coprod_empty_of_iso_empty M hcop).1
  obtain ⟨eT⟩ := Trace.rvTraceObj_iso_empty_of_carrier_empty M T hTemp
  have hT0 : traceRVSemiringClass T = 0 :=
    (traceRVSemiringClass_iso eT).trans (traceRVSemiringClass_empty M k)
  rw [hT0, zero_add] at h
  exact ⟨hTemp, h⟩

/-- If a list sum of `TraceRVObj` classes vanishes in `K₊RV_M[*]`, every term has empty carrier. -/
theorem traceRV_list_sum_eq_zero_imp_empty (M : HenselianSubstructure P) {α : Type*}
    (L : List α) (deg : α → ℕ) (T : ∀ a, TraceRVObj M (deg a))
    (h : (L.map (fun a => traceRVSemiringClass (T a))).sum = 0) :
    ∀ a ∈ L, (T a).carrier = ∅ := by
  induction L with
  | nil => intro _ ha; cases ha
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons] at h
    obtain ⟨ha_emp, hL0⟩ := traceRV_add_eq_zero_imp M (T a) _ h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hbL
    · exact ha_emp
    · exact ih hL0 b hbL

/-- Helper avoiding `Module ℚ≥0` searches when mapping `List.sum` under a semiring hom. -/
theorem ringHom_map_list_sum {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (L : List R) :
    f L.sum = (L.map f).sum := by
  induction L with
  | nil => exact RingHom.map_zero f
  | cons a L ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, RingHom.map_add, ih]

/-- An `RV`-substructure `M.sub` is closed under multiplication of nonzero `RV` elements. -/
theorem rvUnit_mul_mem_sub (M : TraceSubstructure P) {u v : (CanonicalRV.RVSort U)ˣ}
    (hu : (u : CanonicalRV.RVSort U).val ∈ M.sub) (hv : (v : CanonicalRV.RVSort U).val ∈ M.sub) :
    ((u * v : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U).val ∈ M.sub := by
  have h := M.sub.fun_mem Fn.rvMul ![(u : CanonicalRV.RVSort U).val, (v : CanonicalRV.RVSort U).val]
    (fun i => by fin_cases i; exact hu; exact hv)
  have heq : ((u * v : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U).val =
      Structure.funMap (L := LRV) Fn.rvMul
        ![(u : CanonicalRV.RVSort U).val, (v : CanonicalRV.RVSort U).val] := by
    rw [Units.val_mul, RVOperations.mul_val]
    rfl
  rwa [heq]

/-- An `RV`-substructure `M.sub` is closed under inversion of nonzero `RV` elements. -/
theorem rvUnit_inv_mem_sub (M : TraceSubstructure P) {u : (CanonicalRV.RVSort U)ˣ}
    (hu : (u : CanonicalRV.RVSort U).val ∈ M.sub) :
    ((u⁻¹ : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U).val ∈ M.sub := by
  have h := M.sub.fun_mem Fn.rvInv ![(u : CanonicalRV.RVSort U).val]
    (fun i => by fin_cases i; exact hu)
  have heq : ((u⁻¹ : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U).val =
      Structure.funMap (L := LRV) Fn.rvInv ![(u : CanonicalRV.RVSort U).val] := by
    have hmul : (u : CanonicalRV.RVSort U) * (u⁻¹ : (CanonicalRV.RVSort U)ˣ) = 1 := u.mul_inv
    have hinv : (u : CanonicalRV.RVSort U) * ((u : CanonicalRV.RVSort U)⁻¹) = 1 :=
      mul_inv_cancel₀ u.ne_zero
    have hcancel : ((u⁻¹ : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U) =
        (u : CanonicalRV.RVSort U)⁻¹ :=
      mul_left_cancel₀ u.ne_zero (hmul.trans hinv.symm)
    rw [hcancel, RVOperations.inv_val]
    rfl
  rwa [heq]

/-- The unit `1 : (CanonicalRV.RVSort U)ˣ` lies in `M.sub`. -/
theorem rvUnit_one_mem_sub (M : TraceSubstructure P) :
    ((1 : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U).val ∈ M.sub := by
  have h : ((1 : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U).val = iRVOne := by
    rw [Units.val_one]
    exact RVOperations.one_val
  rw [h]
  exact Trace.mem_sub_rvOne M

/-- An `RV`-substructure `M.sub` is closed under integer powers of nonzero `RV` elements. -/
theorem rvUnit_zpow_mem_sub (M : TraceSubstructure P) {u : (CanonicalRV.RVSort U)ˣ}
    (hu : (u : CanonicalRV.RVSort U).val ∈ M.sub) (z : ℤ) :
    ((u ^ z : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U).val ∈ M.sub := by
  have hpow : ∀ n : ℕ, ((u ^ n : (CanonicalRV.RVSort U)ˣ) : CanonicalRV.RVSort U).val ∈ M.sub := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact rvUnit_one_mem_sub M
    | succ n ih =>
      rw [pow_succ]
      exact rvUnit_mul_mem_sub M ih hu
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hpow n
  | negSucc n =>
    rw [zpow_negSucc]
    exact rvUnit_inv_mem_sub M (hpow (n + 1))

/-- Monomial maps `h_A` (`A ∈ GL_n(ℤ)`) preserve membership in `M.sub`. -/
theorem monomialMap_mem_sub (M : TraceSubstructure P) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort U)ˣ)
    (hu : ∀ j : Fin n, (u j : CanonicalRV.RVSort U).val ∈ M.sub) :
    ∀ a : Fin n, (monomialMap P A u a : CanonicalRV.RVSort U).val ∈ M.sub := by
  intro a
  rw [monomialMap_apply]
  refine Finset.prod_induction (fun b => u b ^ A.val a b)
    (fun x : (CanonicalRV.RVSort U)ˣ => (x : CanonicalRV.RVSort U).val ∈ M.sub)
    (fun _ _ hx hy => rvUnit_mul_mem_sub M hx hy) (rvUnit_one_mem_sub M)
    (fun b _ => rvUnit_zpow_mem_sub M (hu b) (A.val a b))

/-- Monomial maps `h_A` (`A ∈ GL_n(ℤ)`) and their inverses `h_{A⁻¹}` preserve `M`-points:
`u ∈ RV(M)^n ↔ h_A(u) ∈ RV(M)^n`. -/
theorem monomialMap_mem_sub_iff (M : TraceSubstructure P) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (u : Fin n → (CanonicalRV.RVSort U)ˣ) :
    (∀ j : Fin n, (u j : CanonicalRV.RVSort U).val ∈ M.sub) ↔
      (∀ a : Fin n, (monomialMap P A u a : CanonicalRV.RVSort U).val ∈ M.sub) := by
  constructor
  · exact monomialMap_mem_sub M A u
  · intro h
    have hinv := monomialMap_mem_sub M A⁻¹ (monomialMap P A u) h
    simpa only [monomialMap_inv_left] using hinv

/-- Every `rvFamilyTag i` has all coordinates in `M.sub`. -/
theorem rvFamilyTag_mem_sub (M : TraceSubstructure P) {N : ℕ} (i : Fin N) (j : Fin N) :
    (rvFamilyTag (M := U) i j).val ∈ M.sub := by
  unfold rvFamilyTag
  by_cases h : j = i
  · rw [ite_eq_left h]; exact Trace.mem_sub_rvOne M
  · rw [ite_eq_right h]; exact Trace.mem_sub_rvZero M

/-- If `I : GammaGroundGammaObject P.hc P.B_Γ l` has `M.rvTrace I.rvLift.domain.carrier = ∅`
and `Γ(M)` is divisible, then every piece of `I` is empty and `of [I] = 0` in `K Γ[*]`. -/
theorem gammaObj_of_class_eq_zero_of_rvLift_trace_empty (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {l : ℕ}
    (I : GammaGroundGammaObject P.hc P.B_Γ l)
    (hI : M.rvTrace I.rvLift.domain.carrier = ∅) :
    of (gammaGroundGammaSemiringClass I) = (0 : GammaGroundGammaGrothendieckRing P.hc P.B_Γ) := by
  have hemp : ∀ i : Fin I.tags, (I.piece i).carrier = ∅ := by
    intro i
    by_contra hne
    obtain ⟨u, huI, huM⟩ := nonempty_gammaPiece_preimage_has_trace_point M hdiv (I.piece i)
      (Set.nonempty_iff_ne_empty.mpr hne)
    let c : (codeSpace ((volumeGammaSpace P.hc).power (Fin l))).Carrier :=
      ⟨fun p => (u p.1 : CanonicalRV.RVSort U).val,
        fun j => ⟨(u j : CanonicalRV.RVSort U).property, fun h0 =>
          (u j).ne_zero (Subtype.ext (h0.trans RVOperations.zero_val.symm))⟩⟩
    have hc_mem : ((volumeGammaSpace P.hc).power (Fin l)).decode c ∈ (I.piece i).carrier := by
      have hdec : ((volumeGammaSpace P.hc).power (Fin l)).decode c = rvUnitTupleValues u := by
        funext j
        apply Subtype.ext
        rfl
      rw [hdec]
      exact (mem_gammaPreimage_iff P (I.piece i) u).mp huI
    let t : Fin l → CanonicalRV.RVSort U := fun j => (u j : CanonicalRV.RVSort U)
    have ht_mem : t ∈ (I.rvPieces.piece i).carrier :=
      ⟨⟨c, hc_mem⟩, rfl⟩
    let w : Fin (I.tags + l) → CanonicalRV.RVSort U := rvAppend (rvFamilyTag i) t
    have hw_dom : w ∈ I.rvLift.domain.carrier := ⟨i, ⟨t, ht_mem⟩, rfl⟩
    have hw_M : w ∈ M.rvPoints (I.tags + l) := by
      intro q
      refine Fin.addCases ?_ ?_ q
      · intro a
        change (Fin.append (rvFamilyTag i) t (Fin.castAdd l a)).val ∈ M.sub
        rw [Fin.append_left]
        exact rvFamilyTag_mem_sub M.toTraceSubstructure i a
      · intro b
        change (Fin.append (rvFamilyTag i) t (Fin.natAdd I.tags b)).val ∈ M.sub
        rw [Fin.append_right]
        exact huM b
    have hmem : w ∈ M.rvTrace I.rvLift.domain.carrier := ⟨hw_dom, hw_M⟩
    rw [hI] at hmem
    exact hmem
  have hdiff : I.restrict (I.difference I.piece) = I := by
    cases I with | mk tags piece =>
    congr 1
    funext i
    apply gammaGroundDefSet_eq_of_carrier_eq
    change (piece i).carrier \ (piece i).carrier = (piece i).carrier
    rw [Set.sdiff_self, hemp i]
  have hres : I.restrict I.piece = I := by
    cases I with | mk tags piece => rfl
  have hsc := gammaGroundGammaSemiringClass_scissor (hc := P.hc) (ground := P.B_Γ)
    (⟨I, I.piece, fun _ _ hx => hx, rfl, rfl, rfl, rfl⟩ :
      GammaGroundGammaScissor (I.restrict I.piece) (I.restrict (I.difference I.piece)) I _)
  rw [hres, hdiff, gammaGroundGammaSemiringClass_empty, add_zero] at hsc
  have hof : of (gammaGroundGammaSemiringClass I) + of (gammaGroundGammaSemiringClass I) =
      of (gammaGroundGammaSemiringClass I) := by
    rw [← map_add, hsc]
  have h0 := congrArg (· - of (gammaGroundGammaSemiringClass I)) hof
  simpa only [add_sub_cancel_right, sub_self] using h0

/-- If `V : GammaGroundRESObject P.hc P.B_Γ k` has empty `M`-trace, then its image in `!K RES`
belongs to `R_M = reducedRESTraceIdeal M`. -/
theorem resToReducedRES_mem_ideal_of_rvTrace_empty (M : HenselianSubstructure P) {k : ℕ}
    (V : GammaGroundRESObject P.hc P.B_Γ k)
    (hV : M.rvTrace V.obj.domain.carrier = ∅) :
    Retraction.resToReducedRES P (of (gammaGroundRESDirectSumClass V)) ∈
      reducedRESTraceIdeal M := by
  obtain ⟨eRV⟩ := Trace.rvTraceObj_iso_empty_of_carrier_empty M (M.rvTraceObj V.obj) hV
  have eRES : M.resTraceObj V ≅ TraceRESObj.empty M k := (traceResProperty M k).isoMk eRV
  have h0 : resTraceHom M (gammaGroundRESDirectSumClass V) = 0 := by
    rw [resTraceHom_class, traceRESSemiringClass_iso eRES, traceRESSemiringClass_empty]
  have hcong : resTraceCongruence M (gammaGroundRESDirectSumClass V) 0 := by
    change resTraceHom M (gammaGroundRESDirectSumClass V) = resTraceHom M 0
    rw [h0, RingHom.map_zero]
  have hrel : of (gammaGroundRESDirectSumClass V) ∈
      relationIdeal (fun x y => resTraceCongruence M x y) := by
    have hmem : of (gammaGroundRESDirectSumClass V) - of (0 : GammaGroundRESDirectSum P.hc P.B_Γ) ∈
        relationIdeal (fun x y => resTraceCongruence M x y) :=
      Ideal.subset_span ⟨gammaGroundRESDirectSumClass V, 0, hcong, rfl⟩
    rwa [map_zero, sub_zero] at hmem
  exact Ideal.mem_map_of_mem (Retraction.resToReducedRES P) hrel

end TraceRetraction

section RetractionDescent

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- **Exact generator description of `ker(K RV[*] → K RV_M[*])`**.

The kernel of `rvTraceRingHom M` is the ideal generated by the classes `of [V]` of objects
`V ∈ RV[k]` whose `M`-trace `M.rvTrace V.domain.carrier` is empty. -/
theorem ker_rvTraceRingHom_eq_span_empty_trace (M : HenselianSubstructure P) :
    RingHom.ker (rvTraceRingHom M) =
      Ideal.span {z : GammaGroundRVGrothendieckRing P.hc P.B_Γ |
        ∃ (k : ℕ) (V : GammaGroundRVObject P.hc P.B_Γ k),
          M.rvTrace V.domain.carrier = ∅ ∧ z = of (gammaGroundRVSemiringClass V)} := by
  let J : Ideal (GammaGroundRVGrothendieckRing P.hc P.B_Γ) :=
    Ideal.span {z : GammaGroundRVGrothendieckRing P.hc P.B_Γ |
      ∃ (k : ℕ) (V : GammaGroundRVObject P.hc P.B_Γ k),
        M.rvTrace V.domain.carrier = ∅ ∧ z = of (gammaGroundRVSemiringClass V)}
  apply le_antisymm
  · have hker : RingHom.ker (rvTraceRingHom M) =
        relationIdeal (fun x y => rvTraceCongruence M x y) :=
      TraceRetraction.ker_ringCompletionMap_of_surjective (rvTraceHom M) (rvTraceHom_surjective M)
    rw [hker]
    refine Ideal.span_le.mpr ?_
    rintro z ⟨x, y, hxy, rfl⟩
    change rvTraceHom M x = rvTraceHom M y at hxy
    obtain ⟨s₁, U₁, rfl⟩ := Trace.exists_finset_sum_gammaGroundRV x
    obtain ⟨s₂, U₂, rfl⟩ := Trace.exists_finset_sum_gammaGroundRV y
    let s := s₁ ∪ s₂
    let V₁ (k : ℕ) : GammaGroundRVObject P.hc P.B_Γ k :=
      if k ∈ s₁ then U₁ k else GammaGroundRVObject.empty P.hc P.B_Γ k
    let V₂ (k : ℕ) : GammaGroundRVObject P.hc P.B_Γ k :=
      if k ∈ s₂ then U₂ k else GammaGroundRVObject.empty P.hc P.B_Γ k
    have hx_eq : ∑ k ∈ s₁, gammaGroundRVSemiringClass (U₁ k) =
        ∑ k ∈ s, gammaGroundRVSemiringClass (V₁ k) := by
      have h1 : ∑ k ∈ s₁, gammaGroundRVSemiringClass (U₁ k) =
          ∑ k ∈ s₁, gammaGroundRVSemiringClass (V₁ k) :=
        Finset.sum_congr rfl fun k hk => by simp only [V₁, hk, ↓reduceIte]
      rw [h1]
      exact Finset.sum_subset Finset.subset_union_left fun k _ hk => by
        simp only [V₁, hk, ↓reduceIte, gammaGroundRVSemiringClass_empty]
    have hy_eq : ∑ k ∈ s₂, gammaGroundRVSemiringClass (U₂ k) =
        ∑ k ∈ s, gammaGroundRVSemiringClass (V₂ k) := by
      have h1 : ∑ k ∈ s₂, gammaGroundRVSemiringClass (U₂ k) =
          ∑ k ∈ s₂, gammaGroundRVSemiringClass (V₂ k) :=
        Finset.sum_congr rfl fun k hk => by simp only [V₂, hk, ↓reduceIte]
      rw [h1]
      exact Finset.sum_subset Finset.subset_union_right fun k _ hk => by
        simp only [V₂, hk, ↓reduceIte, gammaGroundRVSemiringClass_empty]
    rw [hx_eq, hy_eq] at hxy ⊢
    have hds := congrArg (Trace.traceRVSemiringToIsoDirectSum M) hxy
    rw [Trace.ringHom_map_sum (rvTraceHom M), Trace.ringHom_map_sum (rvTraceHom M),
      Trace.ringHom_map_sum (Trace.traceRVSemiringToIsoDirectSum M),
      Trace.ringHom_map_sum (Trace.traceRVSemiringToIsoDirectSum M)] at hds
    simp only [rvTraceHom_class, Trace.traceRVSemiringToIsoDirectSum_class] at hds
    have hof_sub :
        of (∑ k ∈ s, gammaGroundRVSemiringClass (V₁ k)) -
          of (∑ k ∈ s, gammaGroundRVSemiringClass (V₂ k)) =
        ∑ k ∈ s, (of (gammaGroundRVSemiringClass (V₁ k)) -
          of (gammaGroundRVSemiringClass (V₂ k))) := by
      rw [map_sum, map_sum, Finset.sum_sub_distrib]
    rw [hof_sub]
    refine Ideal.sum_mem J fun k hk => ?_
    have hdeg := congrArg (fun f : DirectSum ℕ (Trace.TraceRVIsoClasses M) => f k) hds
    have hsum (W : ∀ j, GammaGroundRVObject P.hc P.B_Γ j) :
        (∑ j ∈ s, DirectSum.of (Trace.TraceRVIsoClasses M) j
          (Quotient.mk (Trace.traceRVIsoSetoid M j) (M.rvTraceObj (W j)))) k =
        Quotient.mk (Trace.traceRVIsoSetoid M k) (M.rvTraceObj (W k)) := by
      rw [DirectSum.sum_apply, Finset.sum_eq_single k]
      · exact DirectSum.of_eq_same _ _
      · intro j _ hjk; exact DirectSum.of_eq_of_ne _ _ _ hjk.symm
      · intro hnk; exact False.elim (hnk hk)
    rw [hsum V₁, hsum V₂] at hdeg
    obtain ⟨e⟩ := Quotient.exact hdeg
    obtain ⟨X₁, X₂, hX₁s, hX₂s, hX₁t, hX₂t, F, _⟩ :=
      (traceRVHom_iff_exists_restriction M (V₁ k) (V₂ k) e.hom.toEquiv).mp ⟨e.hom, rfl⟩
    let W₁' := (V₁ k).restrict X₁ hX₁s
    let W₁'' := (V₁ k).restrict ((V₁ k).domain.sdiff X₁) (fun _ h => h.1)
    let W₂' := (V₂ k).restrict X₂ hX₂s
    let W₂'' := (V₂ k).restrict ((V₂ k).domain.sdiff X₂) (fun _ h => h.1)
    have hsc₁ : gammaGroundRVSemiringClass (V₁ k) =
        gammaGroundRVSemiringClass W₁' + gammaGroundRVSemiringClass W₁'' := by
      have hs := gammaGroundRVSemiringClass_scissor (hc := P.hc) (ground := P.B_Γ)
        (⟨V₁ k, X₁, hX₁s, rfl, rfl, rfl, rfl⟩ : gammaGroundRVScissor W₁' W₁'' (V₁ k) _)
      rw [gammaGroundRVSemiringClass_empty, add_zero] at hs
      exact hs.symm
    have hsc₂ : gammaGroundRVSemiringClass (V₂ k) =
        gammaGroundRVSemiringClass W₂' + gammaGroundRVSemiringClass W₂'' := by
      have hs := gammaGroundRVSemiringClass_scissor (hc := P.hc) (ground := P.B_Γ)
        (⟨V₂ k, X₂, hX₂s, rfl, rfl, rfl, rfl⟩ : gammaGroundRVScissor W₂' W₂'' (V₂ k) _)
      rw [gammaGroundRVSemiringClass_empty, add_zero] at hs
      exact hs.symm
    have hIso : gammaGroundRVSemiringClass W₁' = gammaGroundRVSemiringClass W₂' :=
      gammaGroundRVSemiringClass_iso (asIso F)
    have hdiff : of (gammaGroundRVSemiringClass (V₁ k)) -
          of (gammaGroundRVSemiringClass (V₂ k)) =
        of (gammaGroundRVSemiringClass W₁'') - of (gammaGroundRVSemiringClass W₂'') := by
      rw [hsc₁, hsc₂, hIso, map_add, map_add]
      ring
    have hE₁ : M.rvTrace W₁''.domain.carrier = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨htD, htX⟩, htM⟩
      exact htX (hX₁t ⟨htD, htM⟩)
    have hE₂ : M.rvTrace W₂''.domain.carrier = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨htD, htX⟩, htM⟩
      exact htX (hX₂t ⟨htD, htM⟩)
    rw [hdiff]
    exact J.sub_mem
      (Ideal.subset_span ⟨k, W₁'', hE₁, rfl⟩)
      (Ideal.subset_span ⟨k, W₂'', hE₂, rfl⟩)
  · refine Ideal.span_le.mpr ?_
    rintro z ⟨k, V, hV, rfl⟩
    change rvTraceRingHom M (of (gammaGroundRVSemiringClass V)) = 0
    rw [rvTraceRingHom_of, rvTraceHom_class]
    obtain ⟨e⟩ := Trace.rvTraceObj_iso_empty_of_carrier_empty M (M.rvTraceObj V) hV
    rw [traceRVSemiringClass_iso e, traceRVSemiringClass_empty, map_zero]

/-- **Monomial decomposition argument for empty-trace sets `U ⊆ (RV^×)^n`**.

When `Γ(M)` is divisible and `W ⊆ (RV^×)^n` satisfies `M.rvTrace (rvUnitObject P W) = ∅`, each
residue piece `(D.pieces i).residueRESObject` in a monomial decomposition `D` of `W` also has
empty `M`-trace. -/
theorem monomialPiece_residue_trace_empty (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {n : ℕ}
    {W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := U) n)}
    (hW : M.rvTrace (Monomial.rvUnitObject P W).domain.carrier = ∅)
    (D : MonomialDecomposition P W) (i : Fin D.size) :
    M.rvTrace (D.pieces i).residueRESObject.obj.domain.carrier = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨v, rfl⟩, htM⟩
  have hvM : ∀ a : Fin (D.pieces i).m, (v.val a : CanonicalRV.RVSort U).val ∈ M.sub := htM
  obtain ⟨w, hwI, hwM⟩ :=
    nonempty_gammaPiece_preimage_has_trace_point M hdiv (D.pieces i).gamma
      (D.pieces i).gamma_nonempty
  let v' : Fin (D.pieces i).m → (CanonicalRV.RVSort U)ˣ := v.val
  let z : Fin n → (CanonicalRV.RVSort U)ˣ :=
    (Monomial.tupleSplitEquiv (D.pieces i).m_le).symm (v', w)
  have hz_mem : z ∈ monomialMap P (D.pieces i).matrix '' (D.pieces i).piece.carrier := by
    rw [(D.pieces i).image_eq]
    change Monomial.tupleSplitEquiv (D.pieces i).m_le z ∈
      (D.pieces i).residue.carrier ×ˢ (gammaPreimage P (D.pieces i).gamma).carrier
    rw [Equiv.apply_symm_apply]
    exact ⟨v.property, hwI⟩
  obtain ⟨u, hu_piece, huz⟩ := hz_mem
  have hu_eq : u = monomialMap P (D.pieces i).matrix⁻¹ z := by
    rw [← huz, monomialMap_inv_left]
  have hzM : ∀ j : Fin n, (z j : CanonicalRV.RVSort U).val ∈ M.sub := by
    intro j
    have hsplit : Monomial.tupleSplitEquiv (D.pieces i).m_le z = (v', w) :=
      Equiv.apply_symm_apply _ _
    by_cases hj : j.val < (D.pieces i).m
    · have h1 := congrFun (congrArg Prod.fst hsplit) ⟨j.val, hj⟩
      change z ⟨j.val, _⟩ = v' ⟨j.val, hj⟩ at h1
      have hjeq : (⟨j.val, Nat.lt_of_lt_of_le hj (D.pieces i).m_le⟩ : Fin n) = j := Fin.ext rfl
      rw [hjeq] at h1
      rw [h1]
      exact hvM ⟨j.val, hj⟩
    · have hjge : (D.pieces i).m ≤ j.val := not_lt.mp hj
      have hj' : j.val - (D.pieces i).m < n - (D.pieces i).m := Nat.sub_lt_sub_right hjge j.isLt
      have h2 := congrFun (congrArg Prod.snd hsplit) ⟨j.val - (D.pieces i).m, hj'⟩
      change z ⟨(D.pieces i).m + (j.val - (D.pieces i).m), _⟩ = w ⟨j.val - (D.pieces i).m, hj'⟩ at h2
      have hjeq : (⟨(D.pieces i).m + (j.val - (D.pieces i).m),
          by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_of_le hjge)
      rw [hjeq] at h2
      rw [h2]
      exact hwM ⟨j.val - (D.pieces i).m, hj'⟩
  have huM : ∀ j : Fin n, (u j : CanonicalRV.RVSort U).val ∈ M.sub := by
    rw [hu_eq]
    exact TraceRetraction.monomialMap_mem_sub M.toTraceSubstructure (D.pieces i).matrix⁻¹ z hzM
  have huW : u ∈ W.carrier := (D.pieces_cover u).mpr ⟨i, hu_piece⟩
  have hmem : (fun j : Fin n => (u j : CanonicalRV.RVSort U)) ∈
      M.rvTrace (Monomial.rvUnitObject P W).domain.carrier :=
    ⟨⟨⟨u, huW⟩, rfl⟩, huM⟩
  rw [hW] at hmem
  exact hmem

/-- **Explicit monomial-decomposition formula for `E_b([U])` and membership in `R_M`**.

For a definable `W ⊆ (RV^×)^n` with monomial decomposition `D`, expresses
`retractionB P (of [W])` in `!K RES` as the sum over `i : Fin D.size` of
`chiB P [γ_i] * resToReducedRES P [R_i] * [𝔾_m]^{d_i}`. -/
theorem retractionB_monomialDecomposition_eq_sum (P : PaperGround U) {n : ℕ}
    {W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := U) n)}
    (D : MonomialDecomposition P W) :
    retractionB P (of (gammaGroundRVSemiringClass (Monomial.rvUnitObject P W))) =
      ∑ i : Fin D.size,
        (chiB P (of (gammaGroundGammaSemiringClass
            (GammaGroundGammaObject.single (D.pieces i).gamma))) : ReducedRESRing P) *
          Retraction.resToReducedRES P
            (of (gammaGroundRESDirectSumClass (D.pieces i).residueRESObject)) *
          (Retraction.reducedRESTorusClass P) ^ (D.pieces i).freeDim := by
  rw [D.rvClass_eq_sum_pieces, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(D.pieces i).rvClass_eq_psi]
  have hpsi :
      of (psi P
          (gammaGroundRESDirectSumClass (D.pieces i).residueRESObject
            ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
            gammaGroundGammaSemiringClass (GammaGroundGammaObject.single (D.pieces i).gamma))) =
        psiGroup P
          (of (gammaGroundRESDirectSumClass (D.pieces i).residueRESObject)
            ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single (D.pieces i).gamma))) := by
    rw [psiGroup_apply_generators, psi_apply_generators]
  rw [hpsi]
  exact Retraction.retractionB_psiGroup_objects P (D.pieces i).residueRESObject
    (GammaGroundGammaObject.single (D.pieces i).gamma)

/-- When `W(M) = ∅` and `Γ(M)` is divisible, `E_b([W]) ∈ R_M` via monomial decomposition. -/
theorem retractionB_monomialDecomposition_mem_R_M (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {n : ℕ}
    {W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := U) n)}
    (hW : M.rvTrace (Monomial.rvUnitObject P W).domain.carrier = ∅) :
    retractionB P (of (gammaGroundRVSemiringClass (Monomial.rvUnitObject P W))) ∈
      reducedRESTraceIdeal M := by
  obtain ⟨D⟩ := monomialDecomposition_exists P W
  rw [retractionB_monomialDecomposition_eq_sum P D]
  refine Ideal.sum_mem (reducedRESTraceIdeal M) fun i _ => ?_
  have hVi := TraceRetraction.resToReducedRES_mem_ideal_of_rvTrace_empty M
    (D.pieces i).residueRESObject (monomialPiece_residue_trace_empty M hdiv hW D i)
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hVi)

/-- **Explicit monomial-decomposition formula for `E_g([U])`**.

For a definable `W ⊆ (RV^×)^n` with monomial decomposition `D`, expresses
`retractionG P (of [W])` in `!K RES[[A]^{-1}]` as the sum over `i : Fin D.size` of
`chiG P [γ_i] * resToReducedRESAffineLoc P [R_i] * [𝔾_m]^{d_i} * [𝔸]^{-(m_i + d_i)}`. -/
theorem retractionG_monomialDecomposition_eq_sum (P : PaperGround U) {n : ℕ}
    {W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := U) n)}
    (D : MonomialDecomposition P W) :
    retractionG P (of (gammaGroundRVSemiringClass (Monomial.rvUnitObject P W))) =
      ∑ i : Fin D.size,
        (chiG P (of (gammaGroundGammaSemiringClass
            (GammaGroundGammaObject.single (D.pieces i).gamma))) : ReducedRESAffineLoc P) *
          Retraction.resToReducedRESAffineLoc P
            (of (gammaGroundRESDirectSumClass (D.pieces i).residueRESObject)) *
          (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
            (Retraction.reducedRESTorusClass P)) ^ (D.pieces i).freeDim *
          (Retraction.reducedRESAffineInv P) ^ ((D.pieces i).m + (D.pieces i).freeDim) := by
  rw [D.rvClass_eq_sum_pieces, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(D.pieces i).rvClass_eq_psi]
  have hpsi :
      of (psi P
          (gammaGroundRESDirectSumClass (D.pieces i).residueRESObject
            ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring P.hc P.B_Γ]
            gammaGroundGammaSemiringClass (GammaGroundGammaObject.single (D.pieces i).gamma))) =
        psiGroup P
          (of (gammaGroundRESDirectSumClass (D.pieces i).residueRESObject)
            ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
            of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single (D.pieces i).gamma))) := by
    rw [psiGroup_apply_generators, psi_apply_generators]
  rw [hpsi]
  exact Retraction.retractionG_psiGroup_objects P (D.pieces i).residueRESObject
    (GammaGroundGammaObject.single (D.pieces i).gamma)

/-- When `W(M) = ∅` and `Γ(M)` is divisible, `E_g([W]) ∈ R_M · !K RES[[A]^{-1}]`. -/
theorem retractionG_monomialDecomposition_mem_R_M (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {n : ℕ}
    {W : GammaGroundDefSet P.hc P.B_Γ (rawRVUnitSpace (M := U) n)}
    (hW : M.rvTrace (Monomial.rvUnitObject P W).domain.carrier = ∅) :
    retractionG P (of (gammaGroundRVSemiringClass (Monomial.rvUnitObject P W))) ∈
      reducedRESAffineLocTraceIdeal M := by
  obtain ⟨D⟩ := monomialDecomposition_exists P W
  rw [retractionG_monomialDecomposition_eq_sum P D]
  refine Ideal.sum_mem (reducedRESAffineLocTraceIdeal M) fun i _ => ?_
  have hVi := TraceRetraction.resToReducedRES_mem_ideal_of_rvTrace_empty M
    (D.pieces i).residueRESObject (monomialPiece_residue_trace_empty M hdiv hW D i)
  have hVi' : Retraction.resToReducedRESAffineLoc P
      (of (gammaGroundRESDirectSumClass (D.pieces i).residueRESObject)) ∈
      reducedRESAffineLocTraceIdeal M :=
    Ideal.mem_map_of_mem (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)) hVi
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hVi'))

/-- For ANY `V ∈ RV[k]` with `V(M) = ∅` and `Γ(M)` divisible, `E_b([V]) ∈ R_M` and
`E_g([V]) ∈ R_M · !K RES[[A]^{-1}]`. -/
theorem retractions_mem_R_M_of_rvTrace_empty (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {k : ℕ}
    (V : GammaGroundRVObject P.hc P.B_Γ k)
    (hV : M.rvTrace V.domain.carrier = ∅) :
    retractionB P (of (gammaGroundRVSemiringClass V)) ∈ reducedRESTraceIdeal M ∧
      retractionG P (of (gammaGroundRVSemiringClass V)) ∈ reducedRESAffineLocTraceIdeal M := by
  obtain ⟨t, ht⟩ := psi_surjective P (gammaGroundRVSemiringClass V)
  obtain ⟨L, rfl⟩ := gammaGroundUnmeasuredTensor_object_normal_form t
  have hV_sum : gammaGroundRVSemiringClass V =
      (L.map (fun u => gammaGroundRVSemiringClass (u.residue.obj.product u.gamma.rvLift))).sum := by
    rw [← ht, TraceRetraction.ringHom_map_list_sum (psi P), List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    exact psi_apply_generators P u.residue u.gamma
  have htrace_zero :
      (L.map (fun u => traceRVSemiringClass
        (M.rvTraceObj (u.residue.obj.product u.gamma.rvLift)))).sum = 0 := by
    have h1 := congrArg (rvTraceHom M) hV_sum
    rw [rvTraceHom_class] at h1
    obtain ⟨e⟩ := Trace.rvTraceObj_iso_empty_of_carrier_empty M (M.rvTraceObj V) hV
    rw [traceRVSemiringClass_iso e, traceRVSemiringClass_empty] at h1
    rw [TraceRetraction.ringHom_map_list_sum (rvTraceHom M), List.map_map] at h1
    simpa only [Function.comp_def, rvTraceHom_class] using h1.symm
  have hterm_empty : ∀ u ∈ L,
      (M.rvTraceObj (u.residue.obj.product u.gamma.rvLift)).carrier = ∅ :=
    TraceRetraction.traceRV_list_sum_eq_zero_imp_empty M L
      (fun u => u.residueDegree + u.gammaDegree)
      (fun u => M.rvTraceObj (u.residue.obj.product u.gamma.rvLift))
      htrace_zero
  have hof_sum : of (gammaGroundRVSemiringClass V) =
      (L.map (fun u => psiGroup P
        (of (gammaGroundRESDirectSumClass u.residue)
          ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
          of (gammaGroundGammaSemiringClass u.gamma)))).sum := by
    have hof_list : ∀ xs : List (GammaGroundRVPositiveSemiring P.hc P.B_Γ),
        of xs.sum = (xs.map of).sum := by
      intro xs
      induction xs with
      | nil => exact map_zero of
      | cons a xs ih => rw [List.sum_cons, List.map_cons, List.sum_cons, map_add, ih]
    rw [hV_sum, hof_list, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    exact (psiGroup_apply_generators P u.residue u.gamma).symm
  have hfactor : ∀ u ∈ L,
      M.rvTrace u.residue.obj.domain.carrier = ∅ ∨
        M.rvTrace u.gamma.rvLift.domain.carrier = ∅ := by
    intro u hu
    by_contra hboth
    rw [not_or] at hboth
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hboth.1
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hboth.2
    have hmem : rvAppend a b ∈ (M.rvTraceObj (u.residue.obj.product u.gamma.rvLift)).carrier := by
      refine ⟨?_, ?_⟩
      · exact (Trace.mem_gammaGroundRVProductDomain u.residue.obj.domain u.gamma.rvLift.domain
          (rvAppend a b)).mpr
          ⟨by simpa only [rvAppend, Function.comp_def, Fin.append_left] using ha.1,
           by simpa only [rvAppend, Function.comp_def, Fin.append_right] using hb.1⟩
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; simpa only [rvAppend, Fin.append_left] using ha.2 j
        · intro j; simpa only [rvAppend, Fin.append_right] using hb.2 j
    rw [hterm_empty u hu] at hmem
    exact hmem
  constructor
  · rw [hof_sum, TraceRetraction.ringHom_map_list_sum (retractionB P)]
    clear hof_sum hV_sum htrace_zero hterm_empty ht
    induction L with
    | nil => simp
    | cons u L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons]
      refine Ideal.add_mem _ ?_ (ih fun w hw => hfactor w (List.mem_cons_of_mem u hw))
      rw [Retraction.retractionB_psiGroup_objects]
      rcases hfactor u (List.mem_cons_self ..) with hR | hG
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
          (TraceRetraction.resToReducedRES_mem_ideal_of_rvTrace_empty M u.residue hR))
      · rw [TraceRetraction.gammaObj_of_class_eq_zero_of_rvLift_trace_empty M hdiv u.gamma hG,
          map_zero, Int.cast_zero, zero_mul, zero_mul]
        exact Ideal.zero_mem _
  · rw [hof_sum, TraceRetraction.ringHom_map_list_sum (retractionG P)]
    clear hof_sum hV_sum htrace_zero hterm_empty ht
    induction L with
    | nil => simp
    | cons u L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons]
      refine Ideal.add_mem _ ?_ (ih fun w hw => hfactor w (List.mem_cons_of_mem u hw))
      rw [Retraction.retractionG_psiGroup_objects]
      rcases hfactor u (List.mem_cons_self ..) with hR | hG
      · have hmem : Retraction.resToReducedRESAffineLoc P
            (of (gammaGroundRESDirectSumClass u.residue)) ∈
            reducedRESAffineLocTraceIdeal M :=
          Ideal.mem_map_of_mem _
            (TraceRetraction.resToReducedRES_mem_ideal_of_rvTrace_empty M u.residue hR)
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hmem))
      · rw [TraceRetraction.gammaObj_of_class_eq_zero_of_rvLift_trace_empty M hdiv u.gamma hG,
          map_zero, Int.cast_zero, zero_mul, zero_mul, zero_mul]
        exact Ideal.zero_mem _

/-- **`E_b` sends `ker(K RV[*] → K RV_M[*])` into `R_M`**.

In Lean `R_M` as an ideal of `!K RES` is `reducedRESTraceIdeal M` (defined in `Trace.lean`). -/
theorem ker_rvTraceRingHom_le_comap_retractionB (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    RingHom.ker (rvTraceRingHom M) ≤ Ideal.comap (retractionB P) (reducedRESTraceIdeal M) := by
  rw [ker_rvTraceRingHom_eq_span_empty_trace]
  refine Ideal.span_le.mpr ?_
  rintro z ⟨k, V, hV, rfl⟩
  exact (retractions_mem_R_M_of_rvTrace_empty M hdiv V hV).1

/-- **`E_g` sends `ker(K RV[*] → K RV_M[*])` into `R_M · !K RES[[A]^{-1}]`**.

Since `retractionG P` lands in the localization `!K RES[[A]^{-1}]`, the target ideal is the
extended ideal `reducedRESAffineLocTraceIdeal M = Ideal.map (algebraMap _ _) (reducedRESTraceIdeal M)`,
which equals `RingHom.ker (reducedRESAffineLocTraceHom M)`. -/
theorem ker_rvTraceRingHom_le_comap_retractionG (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    RingHom.ker (rvTraceRingHom M) ≤
      Ideal.comap (retractionG P) (reducedRESAffineLocTraceIdeal M) := by
  rw [ker_rvTraceRingHom_eq_span_empty_trace]
  refine Ideal.span_le.mpr ?_
  rintro z ⟨k, V, hV, rfl⟩
  exact (retractions_mem_R_M_of_rvTrace_empty M hdiv V hV).2

/-- Ring-level descended bounded retraction `K RV_M[*] →+* !K RES_M` (before quotienting by `P − 1`). -/
def retractionBM_ring (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    TraceRVGrothendieckRing M →+* ReducedRESTraceRing M :=
  let e : GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ RingHom.ker (rvTraceRingHom M) ≃+*
      TraceRVGrothendieckRing M :=
    RingHom.quotientKerEquivOfSurjective (rvTraceRingHom_surjective M)
  (Ideal.Quotient.lift (RingHom.ker (rvTraceRingHom M))
    ((reducedRESTraceQuotient M).comp (retractionB P))
    (fun z hz => by
      change reducedRESTraceQuotient M (retractionB P z) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (ker_rvTraceRingHom_le_comap_retractionB M hdiv hz))).comp
    e.symm.toRingHom

theorem retractionBM_ring_comp_rvTraceRingHom (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    (retractionBM_ring M hdiv).comp (rvTraceRingHom M) =
      (reducedRESTraceQuotient M).comp (retractionB P) := by
  apply RingHom.ext
  intro z
  have hq : (RingHom.quotientKerEquivOfSurjective (rvTraceRingHom_surjective M)).symm
      (rvTraceRingHom M z) = Ideal.Quotient.mk (RingHom.ker (rvTraceRingHom M)) z :=
    (RingHom.quotientKerEquivOfSurjective (rvTraceRingHom_surjective M)).symm_apply_eq.mpr rfl
  dsimp only [retractionBM_ring, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [hq]
  rfl

/-- Ring-level descended geometric retraction `K RV_M[*] →+* !K RES_M[[A]^{-1}]` (before quotienting
by `P − 1`). -/
def retractionGM_ring (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    TraceRVGrothendieckRing M →+* ReducedRESTraceAffineLoc M :=
  let e : GammaGroundRVGrothendieckRing P.hc P.B_Γ ⧸ RingHom.ker (rvTraceRingHom M) ≃+*
      TraceRVGrothendieckRing M :=
    RingHom.quotientKerEquivOfSurjective (rvTraceRingHom_surjective M)
  (Ideal.Quotient.lift (RingHom.ker (rvTraceRingHom M))
    ((reducedRESAffineLocTraceHom M).comp (retractionG P))
    (fun z hz => by
      change reducedRESAffineLocTraceHom M (retractionG P z) = 0
      rw [← RingHom.mem_ker, ker_reducedRESAffineLocTraceHom_eq]
      exact ker_rvTraceRingHom_le_comap_retractionG M hdiv hz)).comp
    e.symm.toRingHom

theorem retractionGM_ring_comp_rvTraceRingHom (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    (retractionGM_ring M hdiv).comp (rvTraceRingHom M) =
      (reducedRESAffineLocTraceHom M).comp (retractionG P) := by
  apply RingHom.ext
  intro z
  have hq : (RingHom.quotientKerEquivOfSurjective (rvTraceRingHom_surjective M)).symm
      (rvTraceRingHom M z) = Ideal.Quotient.mk (RingHom.ker (rvTraceRingHom M)) z :=
    (RingHom.quotientKerEquivOfSurjective (rvTraceRingHom_surjective M)).symm_apply_eq.mpr rfl
  dsimp only [retractionGM_ring, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [hq]
  rfl

theorem retractionBM_ring_p_sub_one (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    retractionBM_ring M hdiv (rvPrincipalPM M - 1) = 0 := by
  have hp : rvTraceRingHom M (rvPrincipalP P - 1) = rvPrincipalPM M - 1 := by
    rw [rvPrincipalP_eq, map_sub, map_sub, map_one, rvTraceRingHom_of, rvTraceRingHom_of,
      rvTraceHom_class, rvTraceHom_class]
  rw [← hp]
  have hc := RingHom.congr_fun (retractionBM_ring_comp_rvTraceRingHom M hdiv) (rvPrincipalP P - 1)
  change retractionBM_ring M hdiv (rvTraceRingHom M (rvPrincipalP P - 1)) =
    reducedRESTraceQuotient M (retractionB P (rvPrincipalP P - 1)) at hc
  rw [hc, DiamondEuler.rvPrincipalP_eq_rvClassP, retractionB_p_sub_one, map_zero]

theorem retractionGM_ring_p_sub_one (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    retractionGM_ring M hdiv (rvPrincipalPM M - 1) = 0 := by
  have hp : rvTraceRingHom M (rvPrincipalP P - 1) = rvPrincipalPM M - 1 := by
    rw [rvPrincipalP_eq, map_sub, map_sub, map_one, rvTraceRingHom_of, rvTraceRingHom_of,
      rvTraceHom_class, rvTraceHom_class]
  rw [← hp]
  have hc := RingHom.congr_fun (retractionGM_ring_comp_rvTraceRingHom M hdiv) (rvPrincipalP P - 1)
  change retractionGM_ring M hdiv (rvTraceRingHom M (rvPrincipalP P - 1)) =
    reducedRESAffineLocTraceHom M (retractionG P (rvPrincipalP P - 1)) at hc
  rw [hc, DiamondEuler.rvPrincipalP_eq_rvClassP, retractionG_p_sub_one, map_zero]

/-- **The descended bounded retraction `E_{b,M} : K RV_M[*]/(P − 1) →+* !K RES_M`**.

Ring homomorphism lifted from `retractionBM_ring M hdiv` along the quotient by `ispIdealM M`,
defined when `Γ(M)` is divisible. -/
def retractionBM (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    (TraceRVGrothendieckRing M ⧸ ispIdealM M) →+* ReducedRESTraceRing M :=
  Ideal.Quotient.lift (ispIdealM M) (retractionBM_ring M hdiv) (by
    intro z hz
    have hle : ispIdealM M ≤ RingHom.ker (retractionBM_ring M hdiv) := by
      refine Ideal.span_le.mpr ?_
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact retractionBM_ring_p_sub_one M hdiv
    exact hle hz)

@[simp] theorem retractionBM_mk (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    (z : TraceRVGrothendieckRing M) :
    retractionBM M hdiv (Ideal.Quotient.mk (ispIdealM M) z) = retractionBM_ring M hdiv z := rfl

/-- Point-localization form of `E_{b,M}`: `K RV_M[*]/(P − 1) →+* !K RES_M[[1]^{-1}]`. -/
def retractionBMPointLoc (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    (TraceRVGrothendieckRing M ⧸ ispIdealM M) →+* ReducedRESTracePointLoc M :=
  (algebraMap (ReducedRESTraceRing M) (ReducedRESTracePointLoc M)).comp (retractionBM M hdiv)

/-- **The descended geometric retraction `E_{g,M} : K RV_M[*]/(P − 1) →+* !K RES_M[[A]^{-1}]`**.

Ring homomorphism lifted from `retractionGM_ring M hdiv` along the quotient by `ispIdealM M`,
defined when `Γ(M)` is divisible. -/
def retractionGM (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    (TraceRVGrothendieckRing M ⧸ ispIdealM M) →+* ReducedRESTraceAffineLoc M :=
  Ideal.Quotient.lift (ispIdealM M) (retractionGM_ring M hdiv) (by
    intro z hz
    have hle : ispIdealM M ≤ RingHom.ker (retractionGM_ring M hdiv) := by
      refine Ideal.span_le.mpr ?_
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact retractionGM_ring_p_sub_one M hdiv
    exact hle hz)

@[simp] theorem retractionGM_mk (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    (z : TraceRVGrothendieckRing M) :
    retractionGM M hdiv (Ideal.Quotient.mk (ispIdealM M) z) = retractionGM_ring M hdiv z := rfl

/-! #### The formulas (2.5) of Proposition 2.7 on `Ψ_M(x ⊗ y)` for `E_{b,M}` and `E_{g,M}` -/

/-- Degree-`k` homogeneous subgroup `K RES_M[k] ⊆ K RES_M[*]`, image of `K RES[k]` under
`resTraceRingHom M`. -/
def traceRESDegreeSubgroup (M : HenselianSubstructure P) (k : ℕ) :
    AddSubgroup (TraceRESGrothendieckRing M) :=
  ((resTraceRingHom M).toAddMonoidHom.comp (Retraction.resDegreeHom P k)).range

/-- Degree-`l` homogeneous subgroup `K Γ_M[l] ⊆ K Γ_M[*]`, image of `K Γ[l]` under
`gammaTraceRingHom M`. -/
def traceGammaDegreeSubgroup (M : HenselianSubstructure P) (l : ℕ) :
    AddSubgroup (TraceGammaGrothendieckRing M) :=
  ((gammaTraceRingHom M).toAddMonoidHom.comp (Retraction.gammaDegreeHom P l)).range

theorem mem_traceRESDegreeSubgroup_of_obj (M : HenselianSubstructure P) {k : ℕ}
    (T : TraceRESObj M k) :
    of (traceRESSemiringClass T) ∈ traceRESDegreeSubgroup M k := by
  obtain ⟨V, hV⟩ := T.property
  have hT : M.resTraceObj V = T := ObjectProperty.FullSubcategory.ext hV
  refine ⟨of (gammaGroundRESClass V), ?_⟩
  change resTraceRingHom M (Retraction.resDegreeHom P k (of (gammaGroundRESClass V))) =
    of (traceRESSemiringClass T)
  rw [Retraction.resDegreeHom_of_object, resTraceRingHom_of, resTraceHom_class, hT]

theorem mem_traceGammaDegreeSubgroup_of_obj (M : HenselianSubstructure P) {l : ℕ}
    (T : TraceGammaObj M l) :
    of (traceGammaSemiringClass T) ∈ traceGammaDegreeSubgroup M l := by
  obtain ⟨A, rfl⟩ := T.exists_lift
  refine ⟨of (gammaGroundGammaClass A), ?_⟩
  change gammaTraceRingHom M (Retraction.gammaDegreeHom P l (of (gammaGroundGammaClass A))) =
    of (traceGammaSemiringClass (M.gammaTraceObj A))
  rw [Retraction.gammaDegreeHom_of_object, gammaTraceRingHom_of, gammaTraceHom_class]

/-- **Formula (2.5) for `E_{b,M}` on `Ψ_M(x ⊗ y)` in `!K RES_M`**.

Here `x ∈ K RES_M[k]` and `y ∈ K Γ_M[l]` are encoded via membership in the degree subgroups
`traceRESDegreeSubgroup M k` and `traceGammaDegreeSubgroup M l`, `Ψ_M(x ⊗ y)` is
`psiMTensorGroup M (x ⊗ₜ y)` (related to `psiMGroup M` by
`psiMTensorGroup_comp_tensorTraceGroupEquiv`), and `[1] = 1` in `!K RES_M` (for the explicit
`[1]^{-(k+l)}` factor in `!K RES_M[[1]^{-1}]`, see `retractionBMPointLoc_psiMTensorGroup`). -/
theorem retractionBM_psiMTensorGroup (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    {k l : ℕ} {x : TraceRESGrothendieckRing M} (hx : x ∈ traceRESDegreeSubgroup M k)
    {y : TraceGammaGrothendieckRing M} (hy : y ∈ traceGammaDegreeSubgroup M l) :
    retractionBM M hdiv
        (Ideal.Quotient.mk (ispIdealM M)
          (psiMTensorGroup M (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M] y))) =
      (chiBM M hdiv y : ReducedRESTraceRing M) *
        resTraceToReducedRESTrace M x *
        (reducedRESTraceTorusClass M) ^ l := by
  obtain ⟨x₀, rfl⟩ := hx
  obtain ⟨y₀, rfl⟩ := hy
  change retractionBM_ring M hdiv
      (psiMTensorGroup M
        ((resTraceRingHom M (Retraction.resDegreeHom P k x₀))
          ⊗ₜ[TraceFiniteGammaGrothendieckRing M]
          (gammaTraceRingHom M (Retraction.gammaDegreeHom P l y₀)))) = _
  rw [psiMTensorGroup_commutes_psiGroup_tmul]
  have h1 := RingHom.congr_fun (retractionBM_ring_comp_rvTraceRingHom M hdiv)
    (psiGroup P (Retraction.resDegreeHom P k x₀
      ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
      Retraction.gammaDegreeHom P l y₀))
  change retractionBM_ring M hdiv (rvTraceRingHom M _) =
    reducedRESTraceQuotient M (retractionB P _) at h1
  rw [h1, retractionB_psiGroup P x₀ y₀, map_mul, map_mul, map_intCast, map_pow]
  have hchi := RingHom.congr_fun (chiBM_comp_gammaTraceRingHom M hdiv) (Retraction.gammaDegreeHom P l y₀)
  change chiBM M hdiv (gammaTraceRingHom M (Retraction.gammaDegreeHom P l y₀)) =
    chiB P (Retraction.gammaDegreeHom P l y₀) at hchi
  have hres := RingHom.congr_fun (resTraceToReducedRESTrace_comp_resTraceRingHom M)
    (Retraction.resDegreeHom P k x₀)
  change resTraceToReducedRESTrace M (resTraceRingHom M (Retraction.resDegreeHom P k x₀)) =
    reducedRESTraceQuotient M (Retraction.resToReducedRES P (Retraction.resDegreeHom P k x₀)) at hres
  rw [← hchi, ← hres]
  rfl

/-- **Formula (2.5) for `E_{b,M}` on `Ψ_M(x ⊗ y)` in `!K RES_M[[1]^{-1}]`**:
explicitly displays the factor `[1]^{-(k+l)}`. -/
theorem retractionBMPointLoc_psiMTensorGroup (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {k l : ℕ}
    {x : TraceRESGrothendieckRing M} (hx : x ∈ traceRESDegreeSubgroup M k)
    {y : TraceGammaGrothendieckRing M} (hy : y ∈ traceGammaDegreeSubgroup M l) :
    retractionBMPointLoc M hdiv
        (Ideal.Quotient.mk (ispIdealM M)
          (psiMTensorGroup M (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M] y))) =
      (chiBM M hdiv y : ReducedRESTracePointLoc M) *
        resTraceToReducedRESTracePointLoc M x *
        (algebraMap (ReducedRESTraceRing M) (ReducedRESTracePointLoc M)
          (reducedRESTraceTorusClass M)) ^ l *
        (reducedRESTracePointInv M) ^ (k + l) := by
  unfold retractionBMPointLoc
  rw [RingHom.comp_apply, retractionBM_psiMTensorGroup M hdiv hx hy,
    map_mul, map_mul, map_intCast, map_pow, reducedRESTracePointInv_eq_one, one_pow, mul_one]
  rfl

/-- **Formula (2.5) for `E_{g,M}` on `Ψ_M(x ⊗ y)` in `!K RES_M[[A]^{-1}]`**.

Here `x ∈ K RES_M[k]` and `y ∈ K Γ_M[l]` are encoded via membership in `traceRESDegreeSubgroup M k`
and `traceGammaDegreeSubgroup M l`, and `Ψ_M(x ⊗ y)` is `psiMTensorGroup M (x ⊗ₜ y)`. -/
theorem retractionGM_psiMTensorGroup (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    {k l : ℕ} {x : TraceRESGrothendieckRing M} (hx : x ∈ traceRESDegreeSubgroup M k)
    {y : TraceGammaGrothendieckRing M} (hy : y ∈ traceGammaDegreeSubgroup M l) :
    retractionGM M hdiv
        (Ideal.Quotient.mk (ispIdealM M)
          (psiMTensorGroup M (x ⊗ₜ[TraceFiniteGammaGrothendieckRing M] y))) =
      (chiGM M hdiv y : ReducedRESTraceAffineLoc M) *
        resTraceToReducedRESTraceAffineLoc M x *
        (algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)
          (reducedRESTraceTorusClass M)) ^ l *
        (reducedRESTraceAffineInv M) ^ (k + l) := by
  obtain ⟨x₀, rfl⟩ := hx
  obtain ⟨y₀, rfl⟩ := hy
  change retractionGM_ring M hdiv
      (psiMTensorGroup M
        ((resTraceRingHom M (Retraction.resDegreeHom P k x₀))
          ⊗ₜ[TraceFiniteGammaGrothendieckRing M]
          (gammaTraceRingHom M (Retraction.gammaDegreeHom P l y₀)))) = _
  rw [psiMTensorGroup_commutes_psiGroup_tmul]
  have h1 := RingHom.congr_fun (retractionGM_ring_comp_rvTraceRingHom M hdiv)
    (psiGroup P (Retraction.resDegreeHom P k x₀
      ⊗ₜ[GammaGroundFiniteGammaGrothendieckRing P.hc P.B_Γ]
      Retraction.gammaDegreeHom P l y₀))
  change retractionGM_ring M hdiv (rvTraceRingHom M _) =
    reducedRESAffineLocTraceHom M (retractionG P _) at h1
  rw [h1, retractionG_psiGroup P x₀ y₀, map_mul, map_mul, map_mul, map_intCast, map_pow, map_pow,
    reducedRESAffineLocTraceHom_algebraMap, reducedRESAffineLocTraceHom_inv]
  have hchi := RingHom.congr_fun (chiGM_comp_gammaTraceRingHom M hdiv) (Retraction.gammaDegreeHom P l y₀)
  change chiGM M hdiv (gammaTraceRingHom M (Retraction.gammaDegreeHom P l y₀)) =
    chiG P (Retraction.gammaDegreeHom P l y₀) at hchi
  have hres := RingHom.congr_fun (resTraceToReducedRESTrace_comp_resTraceRingHom M)
    (Retraction.resDegreeHom P k x₀)
  change resTraceToReducedRESTrace M (resTraceRingHom M (Retraction.resDegreeHom P k x₀)) =
    reducedRESTraceQuotient M (Retraction.resToReducedRES P (Retraction.resDegreeHom P k x₀)) at hres
  change (chiG P (Retraction.gammaDegreeHom P l y₀) : ReducedRESTraceAffineLoc M) *
      reducedRESAffineLocTraceHom M
        (algebraMap (ReducedRESRing P) (ReducedRESAffineLoc P)
          (Retraction.resToReducedRES P (Retraction.resDegreeHom P k x₀))) * _ * _ = _
  rw [reducedRESAffineLocTraceHom_algebraMap, ← hchi, ← hres]
  rfl

/-- Object-generator specialization of `retractionBM_psiMTensorGroup` for `T ∈ RES_M[k]` and
`I ∈ Γ_M[l]`. -/
theorem retractionBM_psiMTensorGroup_objects (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {k l : ℕ}
    (T : TraceRESObj M k) (I : TraceGammaObj M l) :
    retractionBM M hdiv
        (Ideal.Quotient.mk (ispIdealM M)
          (psiMTensorGroup M
            (of (traceRESSemiringClass T) ⊗ₜ[TraceFiniteGammaGrothendieckRing M]
              of (traceGammaSemiringClass I)))) =
      (chiBM M hdiv (of (traceGammaSemiringClass I)) : ReducedRESTraceRing M) *
        resTraceToReducedRESTrace M (of (traceRESSemiringClass T)) *
        (reducedRESTraceTorusClass M) ^ l :=
  retractionBM_psiMTensorGroup M hdiv (mem_traceRESDegreeSubgroup_of_obj M T)
    (mem_traceGammaDegreeSubgroup_of_obj M I)

/-- Object-generator specialization of `retractionGM_psiMTensorGroup` for `T ∈ RES_M[k]` and
`I ∈ Γ_M[l]`. -/
theorem retractionGM_psiMTensorGroup_objects (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) {k l : ℕ}
    (T : TraceRESObj M k) (I : TraceGammaObj M l) :
    retractionGM M hdiv
        (Ideal.Quotient.mk (ispIdealM M)
          (psiMTensorGroup M
            (of (traceRESSemiringClass T) ⊗ₜ[TraceFiniteGammaGrothendieckRing M]
              of (traceGammaSemiringClass I)))) =
      (chiGM M hdiv (of (traceGammaSemiringClass I)) : ReducedRESTraceAffineLoc M) *
        resTraceToReducedRESTraceAffineLoc M (of (traceRESSemiringClass T)) *
        (algebraMap (ReducedRESTraceRing M) (ReducedRESTraceAffineLoc M)
          (reducedRESTraceTorusClass M)) ^ l *
        (reducedRESTraceAffineInv M) ^ (k + l) :=
  retractionGM_psiMTensorGroup M hdiv (mem_traceRESDegreeSubgroup_of_obj M T)
    (mem_traceGammaDegreeSubgroup_of_obj M I)

end RetractionDescent

/-! ### Part 3 · Right squares and full commutative diagram (3.1) -/

section Diagram31

variable {U : Type} [LRV.Structure U] [U ⊨ Axioms.ACVF] {P : PaperGround U}

/-- **Right square of diagram (3.1), bounded version (`E_b`, `E_{b,M}`)**.

In Lean the quotient maps `−/R_M` on `K RV[*]/(P − 1)` and `!K RES` are
`rvQuotientTraceRingHom M` and `reducedRESTraceQuotient M`, and `E_b` on `K RV[*]/(P − 1)` is
`retractionBOnQuotient P` (from `MilnorSection2.DiamondEuler`). -/
theorem retractionBM_commutes_with_retractionB (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    (retractionBM M hdiv).comp (rvQuotientTraceRingHom M) =
      (reducedRESTraceQuotient M).comp (retractionBOnQuotient P) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro z
  change retractionBM M hdiv (rvQuotientTraceRingHom M (Ideal.Quotient.mk (ispIdeal P) z)) =
    reducedRESTraceQuotient M (retractionBOnQuotient P (Ideal.Quotient.mk (ispIdeal P) z))
  rw [rvQuotientTraceRingHom_mk, retractionBM_mk, retractionBOnQuotient_mk]
  exact RingHom.congr_fun (retractionBM_ring_comp_rvTraceRingHom M hdiv) z

/-- Uniqueness of `E_{b,M}` as the unique ring homomorphism making the bounded right square of
(3.1) commute. -/
theorem retractionBM_unique (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    (f : (TraceRVGrothendieckRing M ⧸ ispIdealM M) →+* ReducedRESTraceRing M)
    (hf : f.comp (rvQuotientTraceRingHom M) =
      (reducedRESTraceQuotient M).comp (retractionBOnQuotient P)) :
    f = retractionBM M hdiv := by
  apply RingHom.ext
  intro q
  obtain ⟨z, rfl⟩ := rvQuotientTraceRingHom_surjective M q
  exact (RingHom.congr_fun hf z).trans
    (RingHom.congr_fun (retractionBM_commutes_with_retractionB M hdiv) z).symm

/-- **Right square of diagram (3.1), geometric (`[A]`-inverted) version (`E_g`, `E_{g,M}`)**.

In Lean the right vertical map on the `[A]`-localized rings is `reducedRESAffineLocTraceHom M`,
and `E_g` on `K RV[*]/(P − 1)` is `retractionGOnQuotient P`. -/
theorem retractionGM_commutes_with_retractionG (M : HenselianSubstructure P)
    (hdiv : M.HasDivisibleGamma) :
    (retractionGM M hdiv).comp (rvQuotientTraceRingHom M) =
      (reducedRESAffineLocTraceHom M).comp (retractionGOnQuotient P) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro z
  change retractionGM M hdiv (rvQuotientTraceRingHom M (Ideal.Quotient.mk (ispIdeal P) z)) =
    reducedRESAffineLocTraceHom M (retractionGOnQuotient P (Ideal.Quotient.mk (ispIdeal P) z))
  rw [rvQuotientTraceRingHom_mk, retractionGM_mk, retractionGOnQuotient_mk]
  exact RingHom.congr_fun (retractionGM_ring_comp_rvTraceRingHom M hdiv) z

/-- Uniqueness of `E_{g,M}` as the unique ring homomorphism making the `[A]`-inverted right square
of (3.1) commute. -/
theorem retractionGM_unique (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma)
    (f : (TraceRVGrothendieckRing M ⧸ ispIdealM M) →+* ReducedRESTraceAffineLoc M)
    (hf : f.comp (rvQuotientTraceRingHom M) =
      (reducedRESAffineLocTraceHom M).comp (retractionGOnQuotient P)) :
    f = retractionGM M hdiv := by
  apply RingHom.ext
  intro q
  obtain ⟨z, rfl⟩ := rvQuotientTraceRingHom_surjective M q
  exact (RingHom.congr_fun hf z).trans
    (RingHom.congr_fun (retractionGM_commutes_with_retractionG M hdiv) z).symm

/-- **Outer composite square of diagram (3.1), bounded version**:
`(E_{b,M} ∘ ∫_M) ∘ (−/F_M) = (−/R_M) ∘ (E_b ∘ ∫)`. -/
theorem diagram_3_1_bounded_outer (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    ((retractionBM M hdiv).comp (traceVFIntegral M).toRingHom).comp (vfTraceRingHom M) =
      (reducedRESTraceQuotient M).comp
        ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom) := by
  rw [RingHom.comp_assoc, traceVFIntegral_commutes_with_vfIntegral M,
    ← RingHom.comp_assoc, retractionBM_commutes_with_retractionB M hdiv, RingHom.comp_assoc]

/-- **Outer composite square of diagram (3.1), geometric (`[A]`-inverted) version**:
`(E_{g,M} ∘ ∫_M) ∘ (−/F_M) = (−/R_M) ∘ (E_g ∘ ∫)`. -/
theorem diagram_3_1_geometric_outer (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    ((retractionGM M hdiv).comp (traceVFIntegral M).toRingHom).comp (vfTraceRingHom M) =
      (reducedRESAffineLocTraceHom M).comp
        ((retractionGOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom) := by
  rw [RingHom.comp_assoc, traceVFIntegral_commutes_with_vfIntegral M,
    ← RingHom.comp_assoc, retractionGM_commutes_with_retractionG M hdiv, RingHom.comp_assoc]

/-- **Full diagram (3.1), bounded version (`∫`, `E_b`, `∫_M`, `E_{b,M}`)**.

Combines the three commutativity identities for `diagram_3_1_bounded`:
- `traceVFIntegral M ∘ vfTraceRingHom M = rvQuotientTraceRingHom M ∘ theorem_2_4_vfIntegral P`,
- `retractionBM M hdiv ∘ rvQuotientTraceRingHom M` equals
  `reducedRESTraceQuotient M ∘ retractionBOnQuotient P`, and
- `(retractionBM M hdiv ∘ traceVFIntegral M) ∘ vfTraceRingHom M` equals
  `reducedRESTraceQuotient M ∘ (retractionBOnQuotient P ∘ theorem_2_4_vfIntegral P)`. -/
theorem diagram_3_1_bounded (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    (traceVFIntegral M).toRingHom.comp (vfTraceRingHom M) =
        (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom ∧
      (retractionBM M hdiv).comp (rvQuotientTraceRingHom M) =
        (reducedRESTraceQuotient M).comp (retractionBOnQuotient P) ∧
      ((retractionBM M hdiv).comp (traceVFIntegral M).toRingHom).comp (vfTraceRingHom M) =
        (reducedRESTraceQuotient M).comp
          ((retractionBOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom) :=
  ⟨traceVFIntegral_commutes_with_vfIntegral M,
   retractionBM_commutes_with_retractionB M hdiv,
   diagram_3_1_bounded_outer M hdiv⟩

/-- **Full diagram (3.1), geometric (`[A]`-inverted) version (`∫`, `E_g`, `∫_M`, `E_{g,M}`)**.

Combines the three commutativity identities for `diagram_3_1_geometric`:
- `traceVFIntegral M ∘ vfTraceRingHom M = rvQuotientTraceRingHom M ∘ theorem_2_4_vfIntegral P`,
- `retractionGM M hdiv ∘ rvQuotientTraceRingHom M` equals
  `reducedRESAffineLocTraceHom M ∘ retractionGOnQuotient P`, and
- `(retractionGM M hdiv ∘ traceVFIntegral M) ∘ vfTraceRingHom M` equals
  `reducedRESAffineLocTraceHom M ∘ (retractionGOnQuotient P ∘ theorem_2_4_vfIntegral P)`. -/
theorem diagram_3_1_geometric (M : HenselianSubstructure P) (hdiv : M.HasDivisibleGamma) :
    (traceVFIntegral M).toRingHom.comp (vfTraceRingHom M) =
        (rvQuotientTraceRingHom M).comp (theorem_2_4_vfIntegral P).toRingHom ∧
      (retractionGM M hdiv).comp (rvQuotientTraceRingHom M) =
        (reducedRESAffineLocTraceHom M).comp (retractionGOnQuotient P) ∧
      ((retractionGM M hdiv).comp (traceVFIntegral M).toRingHom).comp (vfTraceRingHom M) =
        (reducedRESAffineLocTraceHom M).comp
          ((retractionGOnQuotient P).comp (theorem_2_4_vfIntegral P).toRingHom) :=
  ⟨traceVFIntegral_commutes_with_vfIntegral M,
   retractionGM_commutes_with_retractionG M hdiv,
   diagram_3_1_geometric_outer M hdiv⟩

end Diagram31

end MotivicMilnor.Section3
