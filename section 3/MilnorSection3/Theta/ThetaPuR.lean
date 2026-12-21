import MilnorSection3.Theta.RealPoints
import MilnorSection3.TraceRetraction

/-!
# Section 3 · Trace descent `Θ_puR : !K RES_puR →+* K RVar` and diagram (3.8)

Formalization of the second half of Remark 3.12, the ring homomorphism
`Θ_puR : !K RES_puR → K RVar` (equation (3.7)), the commutative square `Θ_puR ∘ Ξ_puR = Ξ ∘ Θ`
(diagram (3.8)), and the surjectivity of `Θ_puR` in Section 3.3 of
*Motivic integration and Milnor fiber* (G. Fichou and Y. Yin).

In Remark 3.12, over the real Puiseux field `puR = ℝ⟨⟨t⟩⟩`, the class
`Ξ(Θ([U])) = [g_r(U(puR))]` in `K RVar` is invariant under `RES_puR`-isomorphisms of `U(puR)`:
* shrinking `U` to a definable subset `U' ⊆ U` containing `U(puR)` leaves the `puR`-trace
  `U'(puR) = U(puR)` unchanged, hence preserves `Ξ(Θ([U'])) = Ξ(Θ([U]))`;
* every morphism `U(puR) → V(puR)` in `RES_puR` is the restriction of a definable bijection
  `F : U' → V'` between definable subsets `U(puR) ⊆ U' ⊆ U` and `V(puR) ⊆ V' ⊆ V`, for which
  `Θ([U']) = Θ([V'])`.

Since the scissor relations and products in `RES_puR` are traces of those in `RES` and `Ξ ∘ Θ`
respects them and kills `[γ^♯] − [𝔾_m]`, the assignment `[U(puR)] ↦ Ξ(Θ([U]))` descends along the
quotient map `Ξ_puR = −/R_puR : !K RES → !K RES_puR` of diagram (3.1) to a ring homomorphism
`Θ_puR : !K RES_puR → K RVar` (equation (3.7)) satisfying `Θ_puR ∘ Ξ_puR = Ξ ∘ Θ` (diagram (3.8)),
which is therefore surjective (no injectivity is asserted).

Concretely, this module establishes:

* the shrinking invariance theorems (`Xi_ThetaAmbient_shrink_restrict`, `Xi_ThetaAmbient_shrink`,
  `Xi_Theta_shrink_restrict`, `Xi_Theta_shrink`);
* the morphism-restriction characterization and invariance (`remark_3_12_morphism_restriction_ambient`,
  `remark_3_12_morphism_restriction`, `Xi_ThetaAmbient_eq_of_traceIso`);
* the kernel inclusion `traceIdeal_le_ker_Xi_ThetaAmbient : reducedRESTraceIdeal M ≤ ker (Ξ ∘ Θ)`
  proved via a `PositiveGrothendieck.Invariant` on `traceRESSemiringPresentation M`;
* the descended ring homomorphisms `ThetaPuRAmbient A` (for any `PuiseuxAmbient A`) and
  `ThetaPuR : ReducedRESTraceRing closedRealPuiseuxHenselianSubstructure →+* KRVar` (equation (3.7));
* diagram (3.8) as exact equalities of ring homomorphisms (`diagram_3_8_ambient`, `diagram_3_8`),
  uniqueness (`ThetaPuRAmbient_unique`, `ThetaPuR_unique`), surjectivity (`ThetaPuRAmbient_surjective`,
  `ThetaPuR_surjective`), and the real Kummer-coordinate generator formula (`ThetaPuR_frame`).

Conventions: the value group `Γ` is written multiplicatively, `KRVar` is presented as the quotient
of `K Var_ℝ` by the ideal of varieties without real points, and the working category of dihedral
varieties uses affine orbit neighbourhoods instead of quasi-projectivity.

## Namespace conventions

* Auxiliary technical lemmas and the positive-presentation invariant live in
  `MotivicMilnor.Section3.Theta.ThetaPuR`.
* Paper-level statements (`Xi_Theta_shrink`, `remark_3_12_morphism_restriction`, `ThetaPuRAmbient`,
  `ThetaPuR`, `diagram_3_8`, `ThetaPuR_surjective`, `ThetaPuR_frame`) live in
  `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

open Classical CategoryTheory
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace Theta.ThetaPuR

local instance concreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance concreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-- Every coordinate of `rationalFrame q (x : ℝ^n)` pushed along `A.e` lies in the real Puiseux
substructure `(realPuiseuxHenselianSubstructure A).sub`. -/
theorem elementaryRVMap_rationalFrame_real_mem_puR (A : PuiseuxAmbient) {n : ℕ}
    (q : Fin n → ℚ) (x : Fin n → ℝ) (j : Fin n) :
    (elementaryRVMap A.e (rationalFrame q (fun i => (x i : ℂ)) j)).val ∈
      (realPuiseuxHenselianSubstructure A).sub := by
  have hreal : realRVTuple (rationalFrame q (fun i => (x i : ℂ))) := by
    intro i
    change puiseuxConjNormalRV (linePoint (q i) (x i : ℂ)) = linePoint (q i) (x i : ℂ)
    rw [RealFrames.puiseuxConjNormalRV_linePoint, Complex.conj_ofReal]
  obtain ⟨f, hf⟩ := (realRVTuple_iff_mem_realPuiseux _).mp hreal j
  have htag : (rationalFrame q (fun i => (x i : ℂ)) j).val =
      Sum.inr (rvOfField (realPuiseuxToComplexPuiseux f)) :=
    congrArg Sum.inr hf.symm
  change A.e (rationalFrame q (fun i => (x i : ℂ)) j).val ∈ _
  rw [htag, ← ambientPuiseux_rv_val A.e (realPuiseuxToComplexPuiseux f)]
  exact Or.inr ⟨CanonicalRV.encodedRv (ambientRealPuiseuxHom A f),
    ⟨ambientRealPuiseuxHom A f, ⟨f, rfl⟩, rfl⟩, rfl⟩

/-- The real locus of `ambientFramedObject A U N a` depends only on the `puR`-trace of
`U.obj.domain.carrier`. -/
theorem realDomain_ambientFramedObject_eq_of_same_trace (A : PuiseuxAmbient) {k l : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (V : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ l)
    (har : U.obj.arity = V.obj.arity)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (htr : ∀ t : Fin U.obj.arity → CanonicalRV.RVSort A.N,
      (∀ j, (t j).val ∈ (realPuiseuxHenselianSubstructure A).sub) →
        (t ∈ U.obj.domain.carrier ↔ (fun j => t (Fin.cast har.symm j)) ∈ V.obj.domain.carrier)) :
    realDomain (ambientFramedObject A U N a) =
      {x : Fin U.obj.arity → ℝ |
        (fun j => x (Fin.cast har.symm j)) ∈
          realDomain (ambientFramedObject A V N (fun j => a (Fin.cast har.symm j)))} := by
  ext x
  change rationalFrame (fun j => (a j : ℚ) / (N : ℕ)) (fun j => (x j : ℂ)) ∈
      (Theta.Realization.realConcreteTrace A U.obj.domain).carrier ↔
    rationalFrame (fun j => (a (Fin.cast har.symm j) : ℚ) / (N : ℕ))
        (fun j => (x (Fin.cast har.symm j) : ℂ)) ∈
      (Theta.Realization.realConcreteTrace A V.obj.domain).carrier
  rw [Theta.Realization.realConcreteTrace_mem, Theta.Realization.realConcreteTrace_mem]
  have hmem : ∀ j, ((elementaryRVMap A.e ∘
      rationalFrame (fun i => (a i : ℚ) / (N : ℕ)) (fun i => (x i : ℂ))) j).val ∈
      (realPuiseuxHenselianSubstructure A).sub :=
    fun j => elementaryRVMap_rationalFrame_real_mem_puR A _ x j
  exact htr _ hmem

/-- Additivity of `reducedRESClass` over a finite disjoint definable partition. -/
theorem reducedRESClass_finite_partition {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    (P : PaperGround M) {k : ℕ} (U : GammaGroundRESObject P.hc P.B_Γ k)
    {I : Type} [Fintype I]
    (pieces : I → GammaGroundDefSet P.hc P.B_Γ (rawRVSpace (M := M) U.obj.arity))
    (hdom : ∀ i, (pieces i).carrier ⊆ U.obj.domain.carrier)
    (hdisj : Pairwise (fun i j => Disjoint (pieces i).carrier (pieces j).carrier))
    (hcov : ∀ u, u ∈ U.obj.domain.carrier ↔ ∃ i, u ∈ (pieces i).carrier) :
    reducedRESClass P U =
      ∑ i : I, reducedRESClass P (U.restrict (pieces i) (hdom i)) := by
  have hcls : gammaGroundRESClass U =
      ∑ i : I, gammaGroundRESClass (U.restrict (pieces i) (hdom i)) :=
    Kummer.gammaGroundRESClass_finite_partition U pieces (fun i j hij => hdisj hij) hcov
  unfold reducedRESClass Section3RESClassCuts.ordinaryClass gammaGroundRESDirectSumClass
  rw [hcls, map_sum, map_sum, map_sum]

/-- Restriction of a `GammaGroundRESObject` to a definable subset `U' ⊆ U` containing `U(puR)`
preserves `Ξ ∘ ThetaAmbient A`. -/
theorem Xi_ThetaAmbient_restrict_eq (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (U' : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVSpace (M := A.N) U.obj.arity))
    (hsub : U'.carrier ⊆ U.obj.domain.carrier)
    (htr : (realPuiseuxHenselianSubstructure A).rvTrace U.obj.domain.carrier ⊆ U'.carrier) :
    Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) (U.restrict U' hsub))) =
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) := by
  obtain ⟨I, hfinI, N, a, pieces, hval, hdisj, hcov⟩ :=
    res_finite_disjoint_union_valueLineProducts_commonLevel (realLaurentKummerGround A) U
  let _ := hfinI
  have hdom (i : I) : (pieces i).carrier ⊆ U.obj.domain.carrier := fun u hu => by
    rw [hcov]; exact Set.mem_iUnion.mpr ⟨i, hu⟩
  let pieces' (i : I) : GammaGroundDefSet (realLaurentPaperGround A).hc
      (realLaurentPaperGround A).B_Γ (rawRVSpace (M := A.N) U.obj.arity) :=
    (pieces i).inter U'
  have hdom' (i : I) : (pieces' i).carrier ⊆ (U.restrict U' hsub).obj.domain.carrier :=
    fun _ hu => hu.2
  have hval' (i : I) : (pieces' i).carrier ⊆ valueLineProductSet (realLaurentKummerGround A) N (a i) :=
    fun _ hu => hval i hu.1
  have hdisj' : Pairwise (fun i j => Disjoint (pieces' i).carrier (pieces' j).carrier) :=
    fun i j hij => Set.disjoint_left.mpr fun _ h1 h2 => Set.disjoint_left.mp (hdisj hij) h1.1 h2.1
  have hcov' : ∀ u, u ∈ (U.restrict U' hsub).obj.domain.carrier ↔ ∃ i, u ∈ (pieces' i).carrier := by
    intro u
    constructor
    · intro hu
      have huU : u ∈ U.obj.domain.carrier := hsub hu
      rw [hcov, Set.mem_iUnion] at huU
      obtain ⟨i, hi⟩ := huU
      exact ⟨i, hi, hu⟩
    · rintro ⟨i, _, hu⟩
      exact hu
  rw [reducedRESClass_finite_partition (realLaurentPaperGround A) U pieces hdom hdisj
      (fun u => by rw [hcov, Set.mem_iUnion]),
    reducedRESClass_finite_partition (realLaurentPaperGround A) (U.restrict U' hsub) pieces' hdom'
      hdisj' hcov',
    map_sum (ThetaAmbient A), map_sum (ThetaAmbient A),
    Trace.ringHom_map_sum Xi, Trace.ringHom_map_sum Xi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Xi_ThetaAmbient_frame A ((U.restrict U' hsub).restrict (pieces' i) (hdom' i)) N (a i) (hval' i),
    Xi_ThetaAmbient_frame A (U.restrict (pieces i) (hdom i)) N (a i) (hval i)]
  apply realConstructibleClass_congr
  have hsame := realDomain_ambientFramedObject_eq_of_same_trace A
    ((U.restrict U' hsub).restrict (pieces' i) (hdom' i))
    (U.restrict (pieces i) (hdom i)) rfl N (a i) (fun t ht => by
      change (t ∈ (pieces i).carrier ∧ t ∈ U'.carrier) ↔ t ∈ (pieces i).carrier
      exact and_iff_left_of_imp fun hti => htr ⟨hdom i hti, ht⟩)
  exact hsame

end Theta.ThetaPuR

/-! ### Part 1: The two facts of Remark 3.12 (shrinking and morphism restrictions) -/

/-- **Remark 3.12 (shrinking invariance, restriction form, general `PuiseuxAmbient`)**:
for any `RES` object `U` over `S = ℝ((t))` and any definable subset `U' ⊆ U` containing `U(puR)`,
we have `U'(puR) = U(puR)` and `Ξ(Θ([U'])) = Ξ(Θ([U]))` in `K RVar`. -/
theorem Xi_ThetaAmbient_shrink_restrict (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (U' : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
      (rawRVSpace (M := A.N) U.obj.arity))
    (hsub : U'.carrier ⊆ U.obj.domain.carrier)
    (htr : (realPuiseuxHenselianSubstructure A).rvTrace U.obj.domain.carrier ⊆ U'.carrier) :
    (realPuiseuxHenselianSubstructure A).rvTrace U'.carrier =
        (realPuiseuxHenselianSubstructure A).rvTrace U.obj.domain.carrier ∧
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) (U.restrict U' hsub))) =
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) :=
  ⟨Set.Subset.antisymm (fun _ h => ⟨hsub h.1, h.2⟩) (fun _ h => ⟨htr h, h.2⟩),
   Theta.ThetaPuR.Xi_ThetaAmbient_restrict_eq A U U' hsub htr⟩

/-- **Remark 3.12 (shrinking invariance, general `PuiseuxAmbient`)**:
if `U` and `V` are `RES` objects over `S = ℝ((t))` in the same ambient `RV^n` with `V ⊆ U` and
`U(puR) ⊆ V`, then `Ξ(Θ([U])) = Ξ(Θ([V]))` in `K RVar`. -/
theorem Xi_ThetaAmbient_shrink (A : PuiseuxAmbient) {k : ℕ}
    (U V : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (har : V.obj.arity = U.obj.arity)
    (hsub : (har ▸ V.obj.domain.carrier) ⊆ U.obj.domain.carrier)
    (htr : (realPuiseuxHenselianSubstructure A).rvTrace U.obj.domain.carrier ⊆
      (har ▸ V.obj.domain.carrier)) :
    Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) =
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) V)) := by
  rcases V with ⟨⟨ar, dom, vol, fin, nz⟩, Vprop⟩
  dsimp only at har hsub htr
  subst har
  have h1 : Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) (U.restrict dom hsub))) =
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) :=
    (Xi_ThetaAmbient_shrink_restrict A U dom hsub htr).2
  have h2 : reducedRESClass (realLaurentPaperGround A) (U.restrict dom hsub) =
      reducedRESClass (realLaurentPaperGround A) ⟨⟨U.obj.arity, dom, vol, fin, nz⟩, Vprop⟩ :=
    reducedRESClass_bijection (realLaurentPaperGround A) _ _ (GammaGroundBijection.id dom)
  rw [← h1, h2]

/-- **Remark 3.12 (shrinking invariance over `closedRealLaurentKummerGround`)**:
if `U' ⊆ U` is an `ℝ((t))`-definable subset of an `RES` object `U` containing `U(puR)`, then
`U'(puR) = U(puR)` and `Ξ(Θ([U'])) = Ξ(Θ([U]))` in `K RVar`. -/
theorem Xi_Theta_shrink_restrict {k : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (U' : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
      (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) U.obj.arity))
    (hsub : U'.carrier ⊆ U.obj.domain.carrier)
    (htr : closedRealPuiseuxHenselianSubstructure.rvTrace U.obj.domain.carrier ⊆ U'.carrier) :
    closedRealPuiseuxHenselianSubstructure.rvTrace U'.carrier =
        closedRealPuiseuxHenselianSubstructure.rvTrace U.obj.domain.carrier ∧
      Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround (U.restrict U' hsub))) =
        Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) :=
  Xi_ThetaAmbient_shrink_restrict DiamondIntegral.Section8.Closed.ambient U U' hsub htr

/-- **Remark 3.12 (shrinking invariance, object form over `closedRealLaurentKummerGround`)**:
if `U, V ∈ RES[k]` share ambient arity with `V ⊆ U` and `U(puR) ⊆ V`, then
`Ξ(Θ([U])) = Ξ(Θ([V]))` in `K RVar`. -/
theorem Xi_Theta_shrink {k : ℕ}
    (U V : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (har : V.obj.arity = U.obj.arity)
    (hsub : (har ▸ V.obj.domain.carrier) ⊆ U.obj.domain.carrier)
    (htr : closedRealPuiseuxHenselianSubstructure.rvTrace U.obj.domain.carrier ⊆
      (har ▸ V.obj.domain.carrier)) :
    Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) =
      Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround V)) :=
  Xi_ThetaAmbient_shrink DiamondIntegral.Section8.Closed.ambient U V har hsub htr

/-- **Remark 3.12 (morphisms of `RES_puR` as restrictions of definable bijections, general
`PuiseuxAmbient`)**:
every morphism `f : U(puR) ⟶ V(puR)` in `RES_puR[k]` is the restriction of a definable bijection
`F : U' ⟶ V'` between definable subsets `U(puR) ⊆ U' ⊆ U` and `V(puR) ⊆ V' ⊆ V`, for which
`Θ([U']) = Θ([V'])` in `K^{δ̂} Var_ℝ` and hence `Ξ(Θ([U])) = Ξ(Θ([V]))` in `K RVar`. -/
theorem remark_3_12_morphism_restriction_ambient (A : PuiseuxAmbient) {k : ℕ}
    (U V : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (f : (realPuiseuxHenselianSubstructure A).resTraceObj U ⟶
      (realPuiseuxHenselianSubstructure A).resTraceObj V) :
    ∃ (U' : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
        (rawRVSpace (M := A.N) U.obj.arity))
      (V' : GammaGroundDefSet (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ
        (rawRVSpace (M := A.N) V.obj.arity))
      (hU'_sub : U'.carrier ⊆ U.obj.domain.carrier)
      (hV'_sub : V'.carrier ⊆ V.obj.domain.carrier)
      (hU'_tr : (realPuiseuxHenselianSubstructure A).rvTrace U.obj.domain.carrier ⊆ U'.carrier)
      (_ : (realPuiseuxHenselianSubstructure A).rvTrace V.obj.domain.carrier ⊆ V'.carrier)
      (F : U.restrict U' hU'_sub ⟶ V.restrict V' hV'_sub),
      (∀ a : ((realPuiseuxHenselianSubstructure A).resTraceObj U).obj.carrier,
        (F.hom.map ⟨a.val, hU'_tr a.property⟩).val = (f.hom.toEquiv a).val) ∧
      ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) (U.restrict U' hU'_sub)) =
        ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) (V.restrict V' hV'_sub)) ∧
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) =
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) V)) := by
  obtain ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, F, hF⟩ :=
    (traceRESHom_iff_exists_restriction (realPuiseuxHenselianSubstructure A) U V f.hom.toEquiv).mp
      ⟨f, rfl⟩
  have hTheta : ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) (U.restrict U' hU'_sub)) =
      ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) (V.restrict V' hV'_sub)) :=
    congrArg (ThetaAmbient A) (reducedRESClass_bijection (realLaurentPaperGround A) _ _ F.hom)
  have hXi : Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) =
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) V)) := by
    rw [← (Xi_ThetaAmbient_shrink_restrict A U U' hU'_sub hU'_tr).2,
      ← (Xi_ThetaAmbient_shrink_restrict A V V' hV'_sub hV'_tr).2, hTheta]
  exact ⟨U', V', hU'_sub, hV'_sub, hU'_tr, hV'_tr, F, hF, hTheta, hXi⟩

/-- **Remark 3.12 (morphisms of `RES_puR` as restrictions of definable bijections)**:
specialized to `Theta` over `closedRealLaurentKummerGround` and `closedRealPuiseuxHenselianSubstructure`. -/
theorem remark_3_12_morphism_restriction {k : ℕ}
    (U V : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (f : closedRealPuiseuxHenselianSubstructure.resTraceObj U ⟶
      closedRealPuiseuxHenselianSubstructure.resTraceObj V) :
    ∃ (U' : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) U.obj.arity))
      (V' : GammaGroundDefSet closedRealLaurentKummerGround.hc closedRealLaurentKummerGround.B_Γ
        (rawRVSpace (M := DiamondIntegral.Section8.Closed.ambient.N) V.obj.arity))
      (hU'_sub : U'.carrier ⊆ U.obj.domain.carrier)
      (hV'_sub : V'.carrier ⊆ V.obj.domain.carrier)
      (hU'_tr : closedRealPuiseuxHenselianSubstructure.rvTrace U.obj.domain.carrier ⊆ U'.carrier)
      (_ : closedRealPuiseuxHenselianSubstructure.rvTrace V.obj.domain.carrier ⊆ V'.carrier)
      (F : U.restrict U' hU'_sub ⟶ V.restrict V' hV'_sub),
      (∀ a : (closedRealPuiseuxHenselianSubstructure.resTraceObj U).obj.carrier,
        (F.hom.map ⟨a.val, hU'_tr a.property⟩).val = (f.hom.toEquiv a).val) ∧
      Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround (U.restrict U' hU'_sub)) =
        Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround (V.restrict V' hV'_sub)) ∧
      Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) =
        Xi (Theta (reducedRESClass closedRealLaurentKummerGround.toPaperGround V)) :=
  remark_3_12_morphism_restriction_ambient DiamondIntegral.Section8.Closed.ambient U V f

/-- `Ξ(Θ([U]))` is invariant under isomorphisms of `U(puR)` in `RES_puR[k]`. -/
theorem Xi_ThetaAmbient_eq_of_traceIso (A : PuiseuxAmbient) {k : ℕ}
    (U V : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k)
    (e : (realPuiseuxHenselianSubstructure A).resTraceObj U ≅
      (realPuiseuxHenselianSubstructure A).resTraceObj V) :
    Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) =
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) V)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hXi⟩ :=
    remark_3_12_morphism_restriction_ambient A U V e.hom
  exact hXi

/-! ### Part 2: Trace descent of `Ξ ∘ Θ` to `Θ_puR : !K RES_puR →+* K RVar` and diagram (3.8) -/

namespace Theta.ThetaPuR

/-- Choose a representing `RES[k]` object over `ℝ((t))` for an object `T ∈ RES_puR[k]`. -/
def traceRESRep (A : PuiseuxAmbient) {k : ℕ}
    (T : TraceRESObj (realPuiseuxHenselianSubstructure A) k) :
    GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k :=
  Classical.choose T.property

theorem resTraceObj_traceRESRep (A : PuiseuxAmbient) {k : ℕ}
    (T : TraceRESObj (realPuiseuxHenselianSubstructure A) k) :
    (realPuiseuxHenselianSubstructure A).resTraceObj (traceRESRep A T) = T :=
  ObjectProperty.FullSubcategory.ext (Classical.choose_spec T.property)

theorem Xi_ThetaAmbient_traceRESRep_eq (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k) :
    Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
        (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj U)))) =
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) := by
  apply Xi_ThetaAmbient_eq_of_traceIso A
  exact eqToIso (resTraceObj_traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj U))

/-- The scissor-multiplicative invariant on `traceRESSemiringPresentation (realPuiseuxHenselianSubstructure A)`
sending `[U(puR)] ↦ Ξ(Θ([U])) ∈ KRVar`. -/
def traceRESKRVarInvariant (A : PuiseuxAmbient) :
    PositiveGrothendieck.Invariant
      (traceRESSemiringPresentation (realPuiseuxHenselianSubstructure A)) (R := KRVar) where
  toFun T := Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) (traceRESRep A T.2)))
  iso := by
    rintro _ _ ⟨k, a, b, ⟨e⟩, rfl, rfl⟩
    apply Xi_ThetaAmbient_eq_of_traceIso A
    exact (eqToIso (resTraceObj_traceRESRep A a)) ≪≫ e ≪≫ (eqToIso (resTraceObj_traceRESRep A b)).symm
  empty := by
    change Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
        (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj
          (GammaGroundRESObject.empty (realLaurentPaperGround A).hc
            (realLaurentPaperGround A).B_Γ 0))))) = 0
    rw [Xi_ThetaAmbient_traceRESRep_eq A, reducedRESClass_empty _ _ rfl, map_zero, map_zero]
  unit := by
    change Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
        (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj
          (GammaGroundRESObject.unit (realLaurentPaperGround A).hc
            (realLaurentPaperGround A).B_Γ))))) = 1
    rw [Xi_ThetaAmbient_traceRESRep_eq A, reducedRESClass_unit, map_one, map_one]
  product := fun T₁ T₂ => by
    let U₁ := traceRESRep A T₁.2
    let U₂ := traceRESRep A T₂.2
    have hprod : T₁.2.product T₂.2 =
        (realPuiseuxHenselianSubstructure A).resTraceObj (U₁.product U₂) := by
      apply ObjectProperty.FullSubcategory.ext
      change T₁.2.obj.product T₂.2.obj =
        (realPuiseuxHenselianSubstructure A).rvTraceObj (U₁.obj.product U₂.obj)
      rw [rvTraceObj_product]
      exact congrArg₂ TraceRVObj.product
        (congrArg ObjectProperty.FullSubcategory.obj (resTraceObj_traceRESRep A T₁.2)).symm
        (congrArg ObjectProperty.FullSubcategory.obj (resTraceObj_traceRESRep A T₂.2)).symm
    change Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
        (traceRESRep A (T₁.2.product T₂.2)))) = _
    rw [hprod, Xi_ThetaAmbient_traceRESRep_eq A, reducedRESClass_product, map_mul, map_mul]
  scissor := fun {X Y Z W} h => by
    rcases h with ⟨k, a, b, d, e, ⟨V, D, hD, ha, hb, hd, he⟩, rfl, rfl, rfl, rfl⟩ |
      ⟨k, rfl, rfl, rfl, rfl⟩
    · subst ha; subst hb; subst hd; subst he
      change Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
          (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj (V.restrict D hD))))) +
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
          (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj
            (V.restrict (V.obj.domain.sdiff D) (fun _ h => h.1)))))) =
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
          (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj V)))) +
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
          (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj
            (GammaGroundRESObject.empty (realLaurentPaperGround A).hc
              (realLaurentPaperGround A).B_Γ k)))))
      rw [Xi_ThetaAmbient_traceRESRep_eq A, Xi_ThetaAmbient_traceRESRep_eq A,
        Xi_ThetaAmbient_traceRESRep_eq A, Xi_ThetaAmbient_traceRESRep_eq A,
        reducedRESClass_empty _ (GammaGroundRESObject.empty _ _ k) rfl,
        map_zero, map_zero, add_zero,
        ← RingHom.map_add Xi, ← map_add (ThetaAmbient A), ← reducedRESClass_cut]
    · change Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
          (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj
            (GammaGroundRESObject.empty (realLaurentPaperGround A).hc
              (realLaurentPaperGround A).B_Γ k))))) +
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
          (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj
            (GammaGroundRESObject.empty (realLaurentPaperGround A).hc
              (realLaurentPaperGround A).B_Γ 0))))) =
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
          (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj
            (GammaGroundRESObject.empty (realLaurentPaperGround A).hc
              (realLaurentPaperGround A).B_Γ 0))))) +
        Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A)
          (traceRESRep A ((realPuiseuxHenselianSubstructure A).resTraceObj
            (GammaGroundRESObject.empty (realLaurentPaperGround A).hc
              (realLaurentPaperGround A).B_Γ 0)))))
      rw [Xi_ThetaAmbient_traceRESRep_eq A, Xi_ThetaAmbient_traceRESRep_eq A,
        reducedRESClass_empty _ (GammaGroundRESObject.empty _ _ k) rfl,
        reducedRESClass_empty _ (GammaGroundRESObject.empty _ _ 0) rfl,
        map_zero, map_zero]

/-- The induced positive semiring homomorphism `K₊RES_puR[*] →+* K RVar`. -/
def traceRESToKRVar (A : PuiseuxAmbient) :
    TraceRESPositiveSemiring (realPuiseuxHenselianSubstructure A) →+* KRVar :=
  PositiveGrothendieck.lift
    (traceRESSemiringPresentation (realPuiseuxHenselianSubstructure A))
    (traceRESKRVarInvariant A)

theorem traceRESToKRVar_class (A : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ k) :
    traceRESToKRVar A (traceRESSemiringClass ((realPuiseuxHenselianSubstructure A).resTraceObj U)) =
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U)) := by
  change PositiveGrothendieck.lift _ (traceRESKRVarInvariant A)
      (PositiveGrothendieck.of _ ⟨k, (realPuiseuxHenselianSubstructure A).resTraceObj U⟩) = _
  rw [PositiveGrothendieck.lift_of]
  exact Xi_ThetaAmbient_traceRESRep_eq A U

/-- Compatibility of `traceRESToKRVar A` with `resTraceHom` on all elements of `K₊RES[*]`. -/
theorem traceRESToKRVar_comp_resTraceHom (A : PuiseuxAmbient)
    (x : GammaGroundRESDirectSum (realLaurentPaperGround A).hc (realLaurentPaperGround A).B_Γ) :
    traceRESToKRVar A (resTraceHom (realPuiseuxHenselianSubstructure A) x) =
      Xi (ThetaAmbient A (Retraction.resToReducedRES (realLaurentPaperGround A) (of x))) := by
  induction x using DirectSum.induction_on with
  | zero =>
    rw [RingHom.map_zero (resTraceHom _), RingHom.map_zero (traceRESToKRVar A),
      map_zero of, RingHom.map_zero (Retraction.resToReducedRES _),
      map_zero (ThetaAmbient A), RingHom.map_zero Xi]
  | of k a =>
    obtain ⟨U, rfl⟩ := gammaGroundRESClass_surjective a
    change traceRESToKRVar A (resTraceHom (realPuiseuxHenselianSubstructure A)
        (gammaGroundRESDirectSumClass U)) =
      Xi (ThetaAmbient A (reducedRESClass (realLaurentPaperGround A) U))
    rw [resTraceHom_class, traceRESToKRVar_class]
  | add x y hx hy =>
    rw [RingHom.map_add (resTraceHom _), RingHom.map_add (traceRESToKRVar A),
      map_add of, RingHom.map_add (Retraction.resToReducedRES _),
      map_add (ThetaAmbient A), RingHom.map_add Xi, hx, hy]

end Theta.ThetaPuR

/-- **Kernel inclusion for trace descent of `Ξ ∘ Θ` (Remark 3.12)**:
the `puR`-trace ideal `R_puR = reducedRESTraceIdeal (realPuiseuxHenselianSubstructure A)` of
`!K RES` lies in `RingHom.ker (Ξ ∘ ThetaAmbient A)`. -/
theorem traceIdeal_le_ker_Xi_ThetaAmbient (A : PuiseuxAmbient) :
    reducedRESTraceIdeal (realPuiseuxHenselianSubstructure A) ≤
      RingHom.ker (Xi.comp (ThetaAmbient A).toRingHom) := by
  unfold reducedRESTraceIdeal
  rw [Ideal.map_le_iff_le_comap]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨x, y, hxy, rfl⟩
  change Xi (ThetaAmbient A (Retraction.resToReducedRES (realLaurentPaperGround A)
    (of x - of y))) = 0
  rw [RingHom.map_sub (Retraction.resToReducedRES _), map_sub (ThetaAmbient A),
    RingHom.map_sub Xi, sub_eq_zero,
    ← Theta.ThetaPuR.traceRESToKRVar_comp_resTraceHom A x,
    ← Theta.ThetaPuR.traceRESToKRVar_comp_resTraceHom A y]
  exact congrArg (Theta.ThetaPuR.traceRESToKRVar A) hxy

/-- **Remark 3.12 and equation (3.7) (general `PuiseuxAmbient`)**:
the descended ring homomorphism `Θ_puR : !K RES_puR →+* K RVar` sending `[U(puR)] ↦ Ξ(Θ([U]))`. -/
def ThetaPuRAmbient (A : PuiseuxAmbient) :
    ReducedRESTraceRing (realPuiseuxHenselianSubstructure A) →+* KRVar :=
  Ideal.Quotient.lift (reducedRESTraceIdeal (realPuiseuxHenselianSubstructure A))
    (Xi.comp (ThetaAmbient A).toRingHom)
    (fun _ hx => traceIdeal_le_ker_Xi_ThetaAmbient A hx)

/-- **Diagram (3.8) (general `PuiseuxAmbient`)**:
`ThetaPuRAmbient A ∘ Ξ_puR = Ξ ∘ ThetaAmbient A` as ring homomorphisms
`!K RES →+* K RVar`, where `Ξ_puR = reducedRESTraceQuotient (realPuiseuxHenselianSubstructure A)` is
the quotient map `−/R_puR` from diagram (3.1). -/
theorem diagram_3_8_ambient (A : PuiseuxAmbient) :
    (ThetaPuRAmbient A).comp (reducedRESTraceQuotient (realPuiseuxHenselianSubstructure A)) =
      Xi.comp (ThetaAmbient A).toRingHom :=
  rfl

@[simp]
theorem ThetaPuRAmbient_quotient (A : PuiseuxAmbient)
    (x : ReducedRESRing (realLaurentPaperGround A)) :
    ThetaPuRAmbient A (reducedRESTraceQuotient (realPuiseuxHenselianSubstructure A) x) =
      Xi (ThetaAmbient A x) :=
  rfl

/-- Uniqueness of `ThetaPuRAmbient A` as the unique ring homomorphism making diagram (3.8) commute. -/
theorem ThetaPuRAmbient_unique (A : PuiseuxAmbient)
    (f : ReducedRESTraceRing (realPuiseuxHenselianSubstructure A) →+* KRVar)
    (hf : f.comp (reducedRESTraceQuotient (realPuiseuxHenselianSubstructure A)) =
      Xi.comp (ThetaAmbient A).toRingHom) :
    f = ThetaPuRAmbient A := by
  apply Ideal.Quotient.ringHom_ext
  exact hf

/-- **Remark 3.12 (surjectivity of `Θ_puR`, general `PuiseuxAmbient`)**:
`ThetaPuRAmbient A : !K RES_puR →+* K RVar` is surjective (no injectivity is asserted). -/
theorem ThetaPuRAmbient_surjective (A : PuiseuxAmbient) :
    Function.Surjective (ThetaPuRAmbient A) := by
  intro y
  obtain ⟨x, hx⟩ := (lemma_3_10.comp (ThetaAmbient_surjective A)) y
  exact ⟨reducedRESTraceQuotient (realPuiseuxHenselianSubstructure A) x, hx⟩

/-- **Remark 3.12 and equation (3.7) (`Θ_puR : !K RES_puR →+* K RVar`)**:
over `S = ℝ((t))` inside the fixed saturated Puiseux ambient (`closedRealLaurentKummerGround`),
the ring homomorphism `Θ_puR : !K RES_puR →+* K RVar` induced by `[U(puR)] ↦ Ξ(Θ([U]))`.

How the Lean form compares to the paper:
* the domain is `ReducedRESTraceRing closedRealPuiseuxHenselianSubstructure`, the quotient
  `!K RES ⧸ R_puR` from Section 3.1;
* the codomain is `KRVar = K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩`;
* no injectivity claim is made for `ThetaPuR`. -/
def ThetaPuR :
    ReducedRESTraceRing closedRealPuiseuxHenselianSubstructure →+* KRVar :=
  ThetaPuRAmbient DiamondIntegral.Section8.Closed.ambient

/-- **Remark 3.12 and diagram (3.8) (`Θ_puR ∘ Ξ_puR = Ξ ∘ Θ`)**:
the square relating `Θ : !K RES → K^{δ̂} Var_ℝ`, `Ξ_puR = −/R_puR : !K RES → !K RES_puR`,
`Ξ : K^{δ̂} Var_ℝ → K RVar`, and `Θ_puR : !K RES_puR → K RVar` commutes as an exact equality of ring
homomorphisms. -/
theorem diagram_3_8 :
    ThetaPuR.comp (reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure) =
      Xi.comp Theta.toRingHom :=
  diagram_3_8_ambient DiamondIntegral.Section8.Closed.ambient

@[simp]
theorem ThetaPuR_quotient (x : ReducedRESRing closedRealLaurentKummerGround.toPaperGround) :
    ThetaPuR (reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure x) =
      Xi (Theta x) :=
  rfl

/-- Uniqueness of `ThetaPuR` from diagram (3.8). -/
theorem ThetaPuR_unique
    (f : ReducedRESTraceRing closedRealPuiseuxHenselianSubstructure →+* KRVar)
    (hf : f.comp (reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure) =
      Xi.comp Theta.toRingHom) :
    f = ThetaPuR :=
  ThetaPuRAmbient_unique DiamondIntegral.Section8.Closed.ambient f hf

/-- **Remark 3.12 (surjectivity of `Θ_puR`)**:
the ring homomorphism `Θ_puR : !K RES_puR →+* K RVar` of equation (3.7) is surjective, as an
immediate consequence of diagram (3.8), surjectivity of `Θ`, and surjectivity of `Ξ` (Lemma 3.10).
No injectivity is claimed. -/
theorem ThetaPuR_surjective : Function.Surjective ThetaPuR :=
  ThetaPuRAmbient_surjective DiamondIntegral.Section8.Closed.ambient

/-- **Remark 3.12 (generator evaluation of `Θ_puR` on framed `RES` objects)**:
for any `RES` object `U` over `S = ℝ((t))` contained in `∏_j L_{a_j/N}`, `Θ_puR([U(puR)])` in
`K RVar` equals the class of the real algebraically constructible set `g_r(U(puR)) ⊆ ℝ^n`
(stated both via `reducedRESTraceQuotient` and via `resTraceToReducedRESTrace`). -/
theorem ThetaPuR_frame {k : ℕ}
    (U : GammaGroundRESObject closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ k)
    (N : ℕ+) (a : Fin U.obj.arity → ℤ)
    (hs : U.obj.domain.carrier ⊆ valueLineProductSet closedRealLaurentKummerGround N a) :
    ThetaPuR (reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure
        (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) =
      realConstructibleClass (kummerCoordRealImage N a U.obj.domain.carrier)
        (kummerCoordRealImage_isAlgConstructible N a U.obj.domain) ∧
    ThetaPuR (resTraceToReducedRESTrace closedRealPuiseuxHenselianSubstructure
        (of (traceRESSemiringClass (closedRealPuiseuxHenselianSubstructure.resTraceObj U)))) =
      realConstructibleClass (kummerCoordRealImage N a U.obj.domain.carrier)
        (kummerCoordRealImage_isAlgConstructible N a U.obj.domain) := by
  have h1 : ThetaPuR (reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure
      (reducedRESClass closedRealLaurentKummerGround.toPaperGround U)) =
      realConstructibleClass (kummerCoordRealImage N a U.obj.domain.carrier)
        (kummerCoordRealImage_isAlgConstructible N a U.obj.domain) :=
    Xi_Theta_frame U N a hs
  have htr : resTraceToReducedRESTrace closedRealPuiseuxHenselianSubstructure
        (of (traceRESSemiringClass (closedRealPuiseuxHenselianSubstructure.resTraceObj U))) =
      reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure
        (reducedRESClass closedRealLaurentKummerGround.toPaperGround U) := by
    have hcomp := RingHom.congr_fun
      (resTraceToReducedRESTrace_comp_resTraceRingHom closedRealPuiseuxHenselianSubstructure)
      (of (gammaGroundRESDirectSumClass U))
    change resTraceToReducedRESTrace closedRealPuiseuxHenselianSubstructure
        (resTraceRingHom closedRealPuiseuxHenselianSubstructure (of (gammaGroundRESDirectSumClass U))) =
      reducedRESTraceQuotient closedRealPuiseuxHenselianSubstructure
        (reducedRESClass closedRealLaurentKummerGround.toPaperGround U) at hcomp
    rw [resTraceRingHom_of, resTraceHom_class] at hcomp
    exact hcomp
  exact ⟨h1, by rw [htr]; exact h1⟩

end MotivicMilnor.Section3
