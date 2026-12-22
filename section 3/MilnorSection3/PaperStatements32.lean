import MilnorSection3.Dihedral
import MilnorSection3.Variety.RealDescentRing
import MilnorSection3.Variety.RealPointComparison
import MilnorSection3.Variety.DihedralTwistIdeal
import MilnorSection3.Variety.VirtualPoincare
import MilnorSection3.Literature

/-!
# Paper statements for Section 3.2 (Grothendieck rings in real and complex geometry)

This module collects the paper statements of Subsection 3.2 of *Motivic integration and Milnor
fiber* (G. Fichou and Y. Yin), in the numbering of the revised text, proved by direct reference to
the supporting modules of `MilnorSection3`.

## Numbering gap

Statements 3.7–3.9 (formerly Definitions 3.7 and 3.9, Remark 3.8, and equation (3.3)) are deleted
in the revised text while keeping their numbers; Subsection 3.2 therefore jumps directly from
Remark 3.6 to Lemma 3.10, equation (3.4), diagram (3.5), and Remark 3.11.

## Conventions and named literature hypotheses

* Varieties over a field `k` are reduced separated schemes of finite type over `Spec k`. In the
  working categories of real forms (`RealForm.Object`) and dihedral varieties
  (`DihedralVariety.Object`), quasi-projectivity is replaced by the condition that every
  conjugation or `δ̂`-orbit lies in an affine open subset (which every quasi-projective variety
  satisfies).
* The Grothendieck ring isomorphism `K Var_ℝ ≃+* K^c Var_ℂ` is proved directly by affine real
  descent on finite invariant affine presentations, without first constructing global categorical
  scheme descent for all quasi-projective real forms.
* The ring `K RVar` is defined via its quotient presentation
  `KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ`. Taking real points into the independent
  Bochnak–Coste–Roy presentation `RealConstructible.K ℝ` of real algebraically constructible sets
  modulo piecewise biregular isomorphisms is proved unconditionally to be surjective and to kill
  all varieties without real points; the reverse kernel inclusion is isolated as the named
  hypothesis `GFMACorollary111` (G. Fichou, *On Grothendieck rings and algebraically constructible
  functions*, Math. Ann. 369 (2017), Corollary 1.11), which the paper statements take through the
  field `realPointKernel` of the literature structure `Section3Literature` (`Literature.lean`).
* Mathlib writes semidirect products `N ⋊[φ] G` with the normal subgroup `N` on the left and the
  acting group `G` on the right, whereas the paper writes `G ⋉ N`.
* Existence and uniqueness of the virtual Poincaré polynomial `β : K RVar →+* ℤ[u]` (Remark 3.11)
  are the theorem of C. McCrory and A. Parusiński (*Virtual Betti numbers of real algebraic
  varieties*, C. R. Math. Acad. Sci. Paris 336 (2003)). Here it is derived from Theorem 3.23 for
  `R = ℝ` (`Section3Literature.mccroryParusinski`).

## Definitions recorded by reference

* **Varieties over a field and Grothendieck rings `K Var_k`**: `Variety.Object`,
  `Variety.Morphism`, `Variety.Iso`, `Variety.Point`, `Variety.FieldPoint`
  (`MilnorSection3/Variety/Basic.lean`), `Variety.emptyObject`, `Variety.pointObject`,
  `Variety.product` (`MilnorSection3/Variety/Products.lean`), `Variety.immersedObject`,
  `Variety.closedObject`, `Variety.openObject` (`MilnorSection3/Variety/Immersions.lean`),
  `Variety.ClosedOpen`, `Variety.presentation`, `Variety.KPlus`, `Variety.K`, `Variety.cls`,
  `Variety.universalEquiv`, `KVar`, `KVarR`, `KVarC` (`MilnorSection3/Variety/Scissors.lean`),
  `Variety.AffinePresentation`, `Variety.affineRingEquiv`
  (`MilnorSection3/Variety/AffinePresentation.lean`).
* **Algebraic real structures, real forms, complexification, and `K^c Var_ℂ`**: `specConj`,
  `specConjAut`, `RealStructure`, `RealForm.Object`, `RealForm.Morphism`, `RealForm.Iso`,
  `RealForm.conjPoint`, `RealForm.Point`, `RealForm.product`, `RealForm.pointProductEquiv`
  (`MilnorSection3/Variety/RealStructure.lean`), `specRealToComplexBase`, `complexificationScheme`,
  `complexify`, `complexifyMap`, `complexifyIso`, `complexifyFunctor`, `complexPointConj`,
  `complexificationComplexPointEquiv`, `realPointEquivFixedComplexPoint`,
  `complexificationPointEquiv` (`MilnorSection3/Variety/Complexification.lean`),
  `RealForm.immersedObject`, `RealForm.ClosedOpen`
  (`MilnorSection3/Variety/RealFormOperations.lean`), `RealForm.KPlus`, `RealForm.K`,
  `RealForm.cls`, `KcVarC` (`MilnorSection3/Variety/RealFormRing.lean`), `AffineRealAlgebra`,
  `fixedAlgebra`, `scalarExtensionEquiv`, `descendAffine`
  (`MilnorSection3/Variety/AffineRealDescent.lean`), `complexificationHom`, `realDescentHom`,
  `realFormEquiv` (`MilnorSection3/Variety/RealDescentRing.lean`).
* **Real points, `K RVar`, and real algebraically constructible sets**:
  `RealVariety.emptyPointRelations`, `RealVariety.emptyPointIdeal`, `RealVariety.K`,
  `RealVariety.realPoints`, `KRVar`, `XiR` (`MilnorSection3/Variety/RealPointQuotient.lean`),
  `RealConstructible.AlgFormula`, `RealConstructible.IsAlgConstructible`,
  `RealConstructible.RegularAt`, `RealConstructible.RegularMap`, `RealConstructible.BiregularIso`,
  `RealConstructible.PiecewiseBiregularIso`, `RealConstructible.Object`, `RealConstructible.K`,
  `RealConstructible.cls` (`MilnorSection3/Variety/RealAlgebraicSets.lean`), `pointsBCR`,
  `pointsBCRQuot`, `GFMACorollary111`, `bcrEquiv`
  (`MilnorSection3/Variety/RealPointComparison.lean`).
* **Notation 3.2 (dihedral groups `δ_n`, `δ̂`)**: `galComplexInvAction`,
  `galComplexEquivGalPuiseuxOverReal`, `galPuiseuxOverRealInvAction`, `deltaN`, `deltaNInl`,
  `deltaNInr`, `deltaNConj`, `deltaNEquivDihedralGroup`, `deltaNTransition`, `deltaHatSubgroup`,
  `deltaHat`, `deltaHatProj`, `deltaHatInl`, `deltaHatInr`, `deltaHatConj`,
  `deltaHatEquivSemidirect`, `deltaHatEquivGalois` (`MilnorSection3/Dihedral.lean`).
* **Definition 3.4 (good `δ̂`-actions, `K^{♭,δ̂} Var_ℝ`, linear-action ideal (3.2), and
  `K^{δ̂} Var_ℝ`)**: `deltaNBaseAction`, `deltaHatBaseAction`, `IsGoodDeltaHatAction`,
  `DihedralVariety.Object`, `DihedralVariety.Object.action`, `DihedralVariety.objectEquivGoodAction`,
  `DihedralVariety.Morphism`, `DihedralVariety.Iso`, `DihedralVariety.trivialAction`
  (`MilnorSection3/Variety/DihedralObject.lean`), `DihedralVariety.product`
  (`MilnorSection3/Variety/DihedralProducts.lean`), `DihedralVariety.invariantImmersedObject`,
  `DihedralVariety.closedObject`, `DihedralVariety.openObject`
  (`MilnorSection3/Variety/DihedralImmersions.lean`), `DihedralVariety.ClosedOpen`,
  `DihedralVariety.presentation`, `DihedralVariety.KPlus`, `DihedralVariety.Raw`,
  `DihedralVariety.cls`, `KPlusFlatDeltaHatVarR`, `KFlatDeltaHatVarR`
  (`MilnorSection3/Variety/DihedralRing.lean`), `RealStructure.affine`, `RealForm.affine`,
  `DihedralVariety.GoodLinearAction`, `DihedralVariety.linearObject`,
  `DihedralVariety.affineTrivial`, `DihedralVariety.linearRelations`,
  `DihedralVariety.linearIdeal`, `DihedralVariety.K`, `DihedralVariety.quotient`,
  `DihedralVariety.clsK`, `DihedralVariety.liftK`, `KDeltaHatVarR`
  (`MilnorSection3/Variety/DihedralLinearIdeal.lean`).
* **Remark 3.5 (automorphism `φ`, twisted variety `𝐗^φ`, ring involutions)**:
  `IsTopologicalGenerator`, `remark_3_5_aut` (`MilnorSection3/Dihedral.lean`),
  `DihedralVariety.twist`, `DihedralVariety.twistTwiceIso`, `DihedralVariety.twistChangeIso`,
  `DihedralVariety.twistRaw`, `remark_3_5_involutionRaw`
  (`MilnorSection3/Variety/DihedralTwist.lean`), `DihedralVariety.GoodLinearAction.twist`,
  `DihedralVariety.twistLinearObjectIso`, `DihedralVariety.twistK`, `remark_3_5_involution`
  (`MilnorSection3/Variety/DihedralTwistIdeal.lean`).
* **Remark 3.6 (roots of `t` and finite real levels)**: `ComplexNthRootsOfT`,
  `complexCanonicalNthRoot`, `realPuiseuxLevel`, `realPuiseuxLevelRoot`, `halfPNat`,
  `realPuiseuxLevelSignFlip` (`MilnorSection3/Dihedral.lean`).
* **Lemma 3.10 and diagram (3.5)**: `qDelta`, `forgetRotationRaw`, `forgetRotation`, `Phi`, `Xi`,
  `trivialRotation`, `qMu`, `forgetMuRaw`, `forgetMu`, `forgetRealRaw`, `forgetReal`,
  `forgetRealForm`, `scalarExtension` (`MilnorSection3/Variety/DihedralForgetful.lean`).
* **Remark 3.11 (virtual Poincaré polynomial `β`)**: `VirtualPoincare.IsAlgebraicSet`,
  `VirtualPoincare.IsCompactNonsingularAlgebraicSet`, `VirtualPoincare.algebraicSetClass`,
  `VirtualPoincare.homologyF2`, `VirtualPoincare.bettiF2`, `VirtualPoincare.poincareF2`,
  `VirtualPoincare.Normalizes`, `McCroryParusinskiTheorem`, `beta`
  (`MilnorSection3/Variety/VirtualPoincare.lean`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory HahnSeries
open DiamondIntegral.Section5
open MotivicMilnor.Section2
open MotivicMilnor.Section3

namespace MotivicMilnor.Section3.Paper

/-! ### Opening of Section 3.2: complexification, real points, and `K Var_ℝ ≅ K^c Var_ℂ` -/

/-- **Opening of Section 3.2 (complexification, real points, and `K Var_ℝ ≅ K^c Var_ℂ`)**:

1. For every variety `X` over `ℝ`, the `ℝ`-points `X(ℝ)` are in canonical bijection with the
   conjugation-fixed complex points of `X(ℂ)` and naturally in bijection with the real points of
   the complexification `X ⊗_ℝ ℂ`.
2. Every affine real form `Y` descends to an affine variety `descendAffine Y` over `ℝ` whose
   complexification is isomorphic to `Y`, and conversely descending the complexification of an
   affine variety `X` over `ℝ` recovers `X`.
3. Extension of scalars `X ↦ X ⊗_ℝ ℂ` induces a ring isomorphism `K Var_ℝ ≃+* K^c Var_ℂ`, with
   inverse given by affine real descent on finite invariant affine presentations.

Lean form: the working categories use affine neighbourhoods of conjugation orbits rather than
quasi-projectivity, and categorical descent is carried out for affine real forms while the
Grothendieck ring isomorphism `realFormEquiv` holds globally. -/
theorem section_3_2_complexification_and_descent :
    (∀ X : Variety.Object ℝ,
      Nonempty (Variety.Point X ≃ {p : Variety.FieldPoint X ℂ // complexPointConj X p = p}) ∧
      Nonempty (Variety.Point X ≃ RealForm.Point (complexify X))) ∧
    (∀ {X Y : Variety.Object ℝ} (f : Variety.Morphism X Y) (p : Variety.Point X),
      RealForm.pointMap (complexifyMap f) (complexificationPointEquiv X p) =
        complexificationPointEquiv Y (Variety.pointMap f p)) ∧
    (∀ (X : RealForm.Object) [IsAffine X.X.scheme],
      Nonempty (RealForm.Iso (complexify (descendAffine X)) X)) ∧
    (∀ (Y : Variety.Object ℝ) [IsAffine Y.scheme],
      Nonempty (@Variety.Iso ℝ _ (@descendAffine (complexify Y) (complexify_isAffine Y)) Y)) ∧
    Nonempty (KVarR ≃+* KcVarC) ∧
    (∀ X : Variety.Object ℝ, realFormEquiv (Variety.cls X) = RealForm.cls (complexify X)) ∧
    realDescentHom.comp complexificationHom = RingHom.id KVarR ∧
    complexificationHom.comp realDescentHom = RingHom.id KcVarC :=
  ⟨fun X => ⟨⟨realPointEquivFixedComplexPoint X⟩, ⟨complexificationPointEquiv X⟩⟩,
   fun f p => complexificationPointEquiv_naturality f p,
   fun X _ => ⟨complexifyDescendAffineIso X⟩,
   fun Y _ => ⟨descendAffineComplexifyIso Y⟩,
   ⟨realFormEquiv⟩,
   realFormEquiv_class,
   realDescentHom_comp_complexificationHom,
   complexificationHom_comp_realDescentHom⟩

/-! ### Opening of Section 3.2: `K RVar` and comparison with real algebraic sets -/

/-- **Opening of Section 3.2 (unconditional real-point homomorphisms)**:

Unconditionally (without literature hypotheses):
1. In the quotient presentation `KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ`, the canonical
   homomorphism `Ξ_ℝ : K Var_ℝ →+* K RVar` is surjective with kernel generated by varieties over
   `ℝ` without real points (in particular killing `Spec ℂ` viewed over `ℝ`).
2. Taking real points into the Bochnak–Coste–Roy Grothendieck ring `RealConstructible.K ℝ` of
   real algebraically constructible sets modulo piecewise biregular isomorphisms yields a
   surjective ring homomorphism `pointsBCR : K Var_ℝ →+* RealConstructible.K ℝ` whose kernel
   contains all varieties without real points, factoring as a surjection
   `pointsBCRQuot : KRVar →+* RealConstructible.K ℝ`. -/
theorem section_3_2_real_points_unconditional :
    Function.Surjective XiR ∧
    RingHom.ker XiR = RealVariety.emptyPointIdeal ℝ ∧
    (∀ X : Variety.Object ℝ, IsEmpty (Variety.Point X) → XiR (Variety.cls X) = 0) ∧
    XiR (Variety.cls Variety.RealPointQuotient.specComplexOverReal) = 0 ∧
    Function.Surjective pointsBCR ∧
    RealVariety.emptyPointIdeal ℝ ≤ RingHom.ker pointsBCR ∧
    Function.Surjective pointsBCRQuot :=
  ⟨XiR_surjective,
   ker_XiR,
   XiR_cls_eq_zero_of_isEmpty_point,
   Variety.RealPointQuotient.XiR_specComplexOverReal,
   real_points_surjective_hom,
   emptyPointIdeal_le_ker_pointsBCR,
   pointsBCRQuot_surjective⟩

/-- **Opening of Section 3.2 (comparison of `K RVar` with real algebraic sets)**:

With the reverse kernel inclusion of Fichou (2017, Corollary 1.11), supplied by `L.realPointKernel`
for `L : Section3Literature`, the real-points map `pointsBCR : K Var_ℝ →+* RealConstructible.K ℝ`
is a surjective ring homomorphism whose kernel is the ideal generated by `ℝ`-varieties having no
real points, and the induced comparison map is a ring isomorphism `KRVar ≃+* RealConstructible.K ℝ`
intertwining `Ξ_ℝ` with `pointsBCR`.

Lean form: the Bochnak–Coste–Roy category of real varieties is modeled at the Grothendieck ring
level by `RealConstructible.K ℝ` (real algebraically constructible subsets of `ℝ^n` modulo
piecewise biregular isomorphisms and constructible cuts), and the nontrivial kernel inclusion is
supplied by `L.realPointKernel`. -/
theorem section_3_2_real_points_comparison (L : Section3Literature) :
    Function.Surjective pointsBCR ∧
    RingHom.ker pointsBCR = RealVariety.emptyPointIdeal ℝ ∧
    Function.Bijective pointsBCRQuot ∧
    Nonempty (KRVar ≃+* RealConstructible.K ℝ) ∧
    (∀ z : KVarR, bcrEquiv L.realPointKernel (XiR z) = pointsBCR z) :=
  ⟨real_points_surjective_hom,
   real_points_kernel L.realPointKernel,
   ⟨pointsBCRQuot_injective L.realPointKernel, pointsBCRQuot_surjective⟩,
   ⟨bcrEquiv L.realPointKernel⟩,
   bcrEquiv_XiR L.realPointKernel⟩

/-! ### Notation 3.2 -/

/-- **Notation 3.2 (the dihedral groups `δ_n` and `δ̂`)**:

1. For every `n ≥ 1`, `δ_n = Gal(ℂ / ℝ) ⋉ μ_n` is a dihedral group of order `2 n` (isomorphic to
   `DihedralGroup n`) in which complex conjugation acts on `μ_n` by inversion (`c ζ c = ζ⁻¹`).
2. `δ̂ = lim_n δ_n` satisfies the universal property of the inverse limit of `(δ_n)_n` along the
   transition maps `δ_M →* δ_N` (`N ∣ M`).
3. `δ̂` is canonically isomorphic to `Gal(ℂ⟨⟨t⟩⟩ / ℝ⟨⟨t⟩⟩) ⋉ μ̂`, with conjugation acting on `μ̂` by
   inversion, and is identified with the Galois group `Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))`, sending `c` to
   coefficientwise complex conjugation.
4. Explicitly, a coherent system `σ = (σ_n)_n ∈ μ̂` acts on a Puiseux series `∑ a_k t^{k/m}` by
   multiplying the `(k/m)`-th coefficient by `σ_m^k`, while `c` conjugates every coefficient.

Lean form: Mathlib writes semidirect products as `N ⋊[φ] G` with the normal subgroup on the left. -/
theorem notation_3_2 :
    (∀ n : ℕ+,
      Nat.card (deltaN n) = 2 * (n : ℕ) ∧
      Nonempty (deltaN n ≃* DihedralGroup (n : ℕ)) ∧
      (∀ ζ : rootsOfUnity (n : ℕ) ℂ,
        deltaNConj n * deltaNInl n ζ * deltaNConj n = (deltaNInl n ζ)⁻¹)) ∧
    (∀ {G : Type} [Group G] (f : ∀ n : ℕ+, G →* deltaN n),
      (∀ (N M : ℕ+) (h : (N : ℕ) ∣ (M : ℕ)) (g : G), deltaNTransition h (f M g) = f N g) →
      ∃! F : G →* deltaHat, ∀ (n : ℕ+) (g : G), deltaHatProj n (F g) = f n g) ∧
    Nonempty (deltaHat ≃*
      (muHat ⋊[galPuiseuxOverRealInvAction]
        (ComplexPuiseux ≃ₐ[realPuiseuxInPuiseux] ComplexPuiseux))) ∧
    (∀ σ : muHat, galPuiseuxOverRealInvAction puiseuxConjOverRealPuiseux σ = σ⁻¹) ∧
    Nonempty (deltaHat ≃* (ComplexPuiseux ≃ₐ[realLaurentInPuiseux] ComplexPuiseux)) ∧
    deltaHatEquivGalois deltaHatConj = puiseuxConjOverRealLaurent ∧
    (∀ (σ : muHat) (m : ℕ+) (a : HahnSeries ℤ ℂ),
      (∀ k : ℤ,
        ((deltaHatEquivGalois (deltaHatInl σ) (laurentToPuiseux m.pos a) : ComplexPuiseux) :
            HahnSeries ℚ ℂ).coeff ((k : ℚ) / (m : ℕ)) =
          a.coeff k * ((muHatProj m σ).val : ℂ) ^ k) ∧
      (∀ q : ℚ, q ∉ Set.range (rationalExponentMap (m : ℕ)) →
        ((deltaHatEquivGalois (deltaHatInl σ) (laurentToPuiseux m.pos a) : ComplexPuiseux) :
            HahnSeries ℚ ℂ).coeff q = 0)) ∧
    (∀ (m : ℕ+) (a : HahnSeries ℤ ℂ),
      (∀ k : ℤ,
        ((deltaHatEquivGalois deltaHatConj (laurentToPuiseux m.pos a) : ComplexPuiseux) :
            HahnSeries ℚ ℂ).coeff ((k : ℚ) / (m : ℕ)) =
          starRingEnd ℂ (a.coeff k)) ∧
      (∀ q : ℚ, q ∉ Set.range (rationalExponentMap (m : ℕ)) →
        ((deltaHatEquivGalois deltaHatConj (laurentToPuiseux m.pos a) : ComplexPuiseux) :
            HahnSeries ℚ ℂ).coeff q = 0)) :=
  ⟨fun n => ⟨deltaN_card n, ⟨deltaNEquivDihedralGroup n⟩, deltaN_conj_mul_inl_mul_conj n⟩,
   fun f hf => deltaHat_universal f hf,
   ⟨deltaHatEquivSemidirect⟩,
   galPuiseuxOverRealInvAction_conj,
   ⟨deltaHatEquivGalois⟩,
   deltaHatEquivGalois_conj,
   deltaHatEquivGalois_inl_laurentToPuiseux,
   deltaHatEquivGalois_conj_laurentToPuiseux⟩

/-! ### Lemma 3.3 -/

/-- **Lemma 3.3**:

For every element `σ ∈ μ̂`, the dihedral relation `c σ c σ = 1` (equivalently `c σ c = σ⁻¹`) holds
in `δ̂`, and hence also in `Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))`. -/
theorem lemma_3_3 (σ : muHat) :
    deltaHatConj * deltaHatInl σ * deltaHatConj * deltaHatInl σ = 1 ∧
    deltaHatConj * deltaHatInl σ * deltaHatConj = (deltaHatInl σ)⁻¹ ∧
    puiseuxConjOverRealLaurent * deltaHatEquivGalois (deltaHatInl σ) *
      puiseuxConjOverRealLaurent * deltaHatEquivGalois (deltaHatInl σ) = 1 :=
  ⟨MotivicMilnor.Section3.lemma_3_3 σ, lemma_3_3_conj σ, lemma_3_3_galois σ⟩

/-! ### Definition 3.4 -/

/-- **Definition 3.4 (good `δ̂`-actions, `K^{♭,δ̂} Var_ℝ`, the ideal (3.2), and `K^{δ̂} Var_ℝ`)**:

1. Objects `DihedralVariety.Object` (complexified `ℝ`-varieties equipped with good `δ̂`-actions)
   correspond bijectively to pairs `(X, ĥ)` of a real form `X` and a good `δ̂`-action `ĥ` on `X`
   (factoring through some finite `δ_n`, inducing the canonical real structure on `c`, covering the
   base action on `Spec ℂ`, and having affine neighbourhoods of orbits); full `δ̂`-equivariance of
   a morphism is equivalent to equivariance for both `μ̂` and the real structure.
2. The raw Grothendieck ring `K^{♭,δ̂} Var_ℝ` (`KFlatDeltaHatVarR = DihedralVariety.Raw`)
   satisfies isomorphism invariance, `[∅] = 0`, `[Spec ℂ] = 1`, multiplicativity on products, and
   invariant closed-open scissor relations.
3. Forming the quotient of `K^{♭,δ̂} Var_ℝ` by `DihedralVariety.linearIdeal` yields `K^{δ̂} Var_ℝ`
   (`KDeltaHatVarR = DihedralVariety.K`); this ideal is generated by the differences (3.2),
   `[𝐗 × (𝔸^n_ℂ, ĥ)] − [𝐗 × (𝔸^n_ℂ, c)]` for good linear `δ̂`-actions `ĥ` (equivalently, by
   `[(𝔸^n_ℂ, ĥ)] − [(𝔸^n_ℂ, c)]`), so both forms of (3.2) vanish in `K^{δ̂} Var_ℝ`.

Lean form: the working category uses affine neighbourhoods of `δ̂`-orbits in place of
quasi-projectivity. -/
theorem definition_3_4 :
    Nonempty (DihedralVariety.Object ≃
      Σ X : RealForm.Object,
        {hHat : deltaHat →* Aut X.X.scheme // IsGoodDeltaHatAction X hHat}) ∧
    (∀ {X Y : DihedralVariety.Object} (f : X.rot.scheme ⟶ Y.rot.scheme),
      (∀ g : deltaHat, (X.action g).asIso.hom ≫ f = f ≫ (Y.action g).asIso.hom) ↔
      ((∀ η : muHat, (X.rot.action η).asIso.hom ≫ f = f ≫ (Y.rot.action η).asIso.hom) ∧
        X.real.sigma.asIso.hom ≫ f = f ≫ Y.real.sigma.asIso.hom)) ∧
    ((∀ {X Y : DihedralVariety.Object},
        DihedralVariety.Iso X Y → DihedralVariety.cls X = DihedralVariety.cls Y) ∧
      DihedralVariety.cls DihedralVariety.emptyObject = 0 ∧
      DihedralVariety.cls DihedralVariety.pointObject = 1 ∧
      (∀ X Y : DihedralVariety.Object,
        DihedralVariety.cls (DihedralVariety.product X Y) =
          DihedralVariety.cls X * DihedralVariety.cls Y) ∧
      (∀ {X Y Z : DihedralVariety.Object},
        DihedralVariety.ClosedOpen X Y Z →
          DihedralVariety.cls X = DihedralVariety.cls Y + DihedralVariety.cls Z)) ∧
    (Function.Surjective DihedralVariety.quotient ∧
      RingHom.ker DihedralVariety.quotient = DihedralVariety.linearIdeal ∧
      DihedralVariety.linearIdeal =
        Ideal.span {z : KFlatDeltaHatVarR | ∃ (n : ℕ) (a : DihedralVariety.GoodLinearAction n),
          z = DihedralVariety.cls (DihedralVariety.linearObject a) -
            DihedralVariety.cls (DihedralVariety.affineTrivial n)}) ∧
    ((∀ (X : DihedralVariety.Object) {n : ℕ} (a : DihedralVariety.GoodLinearAction n),
        DihedralVariety.clsK (DihedralVariety.product X (DihedralVariety.linearObject a)) =
          DihedralVariety.clsK (DihedralVariety.product X (DihedralVariety.affineTrivial n))) ∧
      (∀ {n : ℕ} (a : DihedralVariety.GoodLinearAction n),
        DihedralVariety.clsK (DihedralVariety.linearObject a) =
          DihedralVariety.clsK (DihedralVariety.affineTrivial n))) :=
  ⟨⟨DihedralVariety.objectEquivGoodAction⟩,
   fun f => DihedralVariety.equivariant_iff f,
   ⟨fun e => DihedralVariety.cls_iso e,
    DihedralVariety.cls_emptyObject,
    DihedralVariety.cls_pointObject,
    DihedralVariety.cls_mul,
    fun h => DihedralVariety.cls_scissor h⟩,
   ⟨DihedralVariety.quotient_surjective,
    DihedralVariety.ker_quotient,
    DihedralVariety.linearIdeal_eq_span_unit⟩,
   ⟨fun X {_} a => DihedralVariety.clsK_linear X a,
    fun a => DihedralVariety.clsK_linear_self a⟩⟩

/-! ### Remark 3.5 -/

/-- **Remark 3.5 (the twisting automorphism `φ` of `δ̂`, the twisted variety `𝐗^φ`, and the natural
ring involutions of `K^{♭,δ̂} Var_ℝ` and `K^{δ̂} Var_ℝ`)**:

1. Group level: `μ̂` admits a topological generator (`windingRootSystem`). For every `ξ ∈ μ̂` (in
   particular any topological generator), the assignment `c ↦ c ξ`, `σ ↦ σ` (`σ ∈ μ̂`) defines a
   unique automorphism `φ` of `δ̂`, whose square `φ²` is conjugation by `ξ⁻¹`. Any other
   topological generator `ξ'` has the form `ξ ρ²` for a unique `ρ ∈ μ̂`, and its automorphism is
   `conj(ρ⁻¹) ∘ φ`.
2. Variety level: for every `𝐗 = (X, ĥ)` and `ξ ∈ μ̂`, twisting produces `𝐗^φ` with real structure
   `c ĥ(ξ)` and good `δ̂`-action `ĥ ∘ φ`. The map `ĥ(ξ⁻¹)` gives an isomorphism `𝐗 ≅ (𝐗^φ)^φ`,
   replacing `ξ` by `ξ ρ²` changes `𝐗^φ` by the isomorphism `ĥ(ρ⁻¹)`, and twisting respects
   products and closed-open scissor decompositions.
3. Linear-action ideal and both rings: up to a `ℂ`-linear change of basis on `ℂ^n`, any
   antilinear involution agrees with coordinatewise complex conjugation; consequently `[𝐗] ↦ [𝐗^φ]`
   maps the generators (3.2) to elements of the same form and preserves
   `DihedralVariety.linearIdeal`. This yields natural ring involutions `remark_3_5_involutionRaw` on
   `K^{♭,δ̂} Var_ℝ` and `remark_3_5_involution` on `K^{δ̂} Var_ℝ`, independent of the choice of
   topological generator `ξ` and commuting with the quotient map `qDelta`. -/
theorem remark_3_5 :
    IsTopologicalGenerator windingRootSystem ∧
    (∀ ξ : muHat,
      remark_3_5_aut ξ deltaHatConj = deltaHatConj * deltaHatInl ξ ∧
      (∀ σ : muHat, remark_3_5_aut ξ (deltaHatInl σ) = deltaHatInl σ) ∧
      (∀ f : deltaHat →* deltaHat,
        f deltaHatConj = deltaHatConj * deltaHatInl ξ →
        (∀ σ : muHat, f (deltaHatInl σ) = deltaHatInl σ) →
        f = (remark_3_5_aut ξ).toMonoidHom) ∧
      (remark_3_5_aut ξ) ^ 2 = MulAut.conj (deltaHatInl ξ⁻¹)) ∧
    (∀ {ξ ξ' : muHat}, IsTopologicalGenerator ξ → IsTopologicalGenerator ξ' →
      ∃! ρ : muHat,
        ξ' = ξ * ρ ^ 2 ∧
        remark_3_5_aut ξ' = MulAut.conj (deltaHatInl ρ⁻¹) * remark_3_5_aut ξ) ∧
    (∀ (ξ : muHat) (X : DihedralVariety.Object),
      (DihedralVariety.twist ξ X).sigma = X.sigma * X.rot.action ξ ∧
      (DihedralVariety.twist ξ X).action = X.action.comp (remark_3_5_aut ξ).toMonoidHom ∧
      IsGoodDeltaHatAction (DihedralVariety.twist ξ X).toRealForm
        (X.action.comp (remark_3_5_aut ξ).toMonoidHom) ∧
      (DihedralVariety.twistTwiceIso ξ X).rot.iso.hom = (X.rot.action ξ⁻¹).asIso.hom ∧
      (∀ ρ : muHat,
        (DihedralVariety.twistChangeIso ξ ρ X).rot.iso.hom = (X.rot.action ρ⁻¹).asIso.hom) ∧
      (∀ Y : DihedralVariety.Object,
        Nonempty (DihedralVariety.Iso (DihedralVariety.twist ξ (DihedralVariety.product X Y))
          (DihedralVariety.product (DihedralVariety.twist ξ X) (DihedralVariety.twist ξ Y)))) ∧
      (∀ {Y Z : DihedralVariety.Object},
        DihedralVariety.ClosedOpen X Y Z →
        DihedralVariety.ClosedOpen (DihedralVariety.twist ξ X)
          (DihedralVariety.twist ξ Y) (DihedralVariety.twist ξ Z))) ∧
    (∀ {n : ℕ} (s : (Fin n → ℂ) → (Fin n → ℂ)),
      (∀ u v, s (u + v) = s u + s v) →
      (∀ (z : ℂ) (v : Fin n → ℂ), s (z • v) = Complex.conjAe z • s v) →
      Function.Involutive s →
      ∃ g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
        ∀ v : Fin n → ℂ, g (s v) = fun i => Complex.conjAe (g v i)) ∧
    (∀ (ξ : muHat),
      (∀ (X : DihedralVariety.Object) {n : ℕ} (a : DihedralVariety.GoodLinearAction n),
        DihedralVariety.twistRaw ξ
            (DihedralVariety.cls (DihedralVariety.product X (DihedralVariety.linearObject a)) -
              DihedralVariety.cls (DihedralVariety.product X (DihedralVariety.affineTrivial n))) =
          DihedralVariety.cls
              (DihedralVariety.product (DihedralVariety.twist ξ X)
                (DihedralVariety.linearObject (a.twist ξ))) -
            DihedralVariety.cls
              (DihedralVariety.product (DihedralVariety.twist ξ X)
                (DihedralVariety.affineTrivial n))) ∧
      Ideal.map (DihedralVariety.twistRaw ξ).toRingHom DihedralVariety.linearIdeal =
        DihedralVariety.linearIdeal) ∧
    (Function.Involutive remark_3_5_involutionRaw ∧
      (∀ {ξ : muHat}, IsTopologicalGenerator ξ →
        remark_3_5_involutionRaw = DihedralVariety.twistRaw ξ) ∧
      Function.Involutive remark_3_5_involution ∧
      (∀ {ξ : muHat}, IsTopologicalGenerator ξ →
        remark_3_5_involution = DihedralVariety.twistK ξ) ∧
      (∀ {ξ : muHat}, IsTopologicalGenerator ξ →
        ∀ X : DihedralVariety.Object,
          remark_3_5_involution (DihedralVariety.clsK X) =
            DihedralVariety.clsK (DihedralVariety.twist ξ X)) ∧
      remark_3_5_involution.toRingHom.comp qDelta =
        qDelta.comp remark_3_5_involutionRaw.toRingHom) :=
  ⟨isTopologicalGenerator_windingRootSystem,
   fun ξ => ⟨remark_3_5_aut_conj ξ, remark_3_5_aut_inl ξ, remark_3_5_aut_unique ξ,
     remark_3_5_aut_sq ξ⟩,
   fun hξ hξ' => remark_3_5_change_generator hξ hξ',
   fun ξ X => ⟨DihedralVariety.twist_sigma ξ X,
     DihedralVariety.twist_action ξ X,
     DihedralVariety.twist_isGoodDeltaHatAction ξ X,
     DihedralVariety.twistTwiceIso_hom ξ X,
     fun ρ => DihedralVariety.twistChangeIso_hom ξ ρ X,
     fun Y => ⟨DihedralVariety.twistProductIso ξ X Y⟩,
     fun h => h.twist ξ⟩,
   fun s hadd hsmul hinv => antilinearInvolution_linearly_conjugate_conj s hadd hsmul hinv,
   fun ξ => ⟨fun X {_} a => DihedralVariety.twistRaw_linearRelation ξ X a,
     DihedralVariety.twistRaw_linearIdeal ξ⟩,
   ⟨remark_3_5_involutionRaw_involutive,
    fun hξ => remark_3_5_involutionRaw_eq hξ,
    remark_3_5_involution_involutive,
    fun hξ => remark_3_5_involution_eq hξ,
    fun hξ X => remark_3_5_involution_clsK hξ X,
    remark_3_5_involution_comp_qDelta⟩⟩

/-! ### Remark 3.6 -/

/-- **Remark 3.6 (roots of `t`, triviality of `Gal(ℝ⟨⟨t⟩⟩ / ℝ((t)))`, and even finite levels)**:

1. For every `N ≥ 1`, `μ̂` acts on the `N`-th roots of `t` in `ℂ⟨⟨t⟩⟩` through the surjective
   projection `μ̂ →* μ_N`, with `μ_N` acting simply transitively; `δ̂ ≅ Gal(ℂ⟨⟨t⟩⟩ / ℝ((t)))` acts
   on them extending `μ̂`, and complex conjugation `c` fixes precisely the roots lying in `ℝ⟨⟨t⟩⟩`.
2. In contrast, `Gal(ℝ⟨⟨t⟩⟩ / ℝ((t)))` is trivial (of cardinality `1`): in `ℝ⟨⟨t⟩⟩`, `t` has a
   unique positive `N`-th root for every `N ≥ 1`, and a unique `N`-th root altogether when `N` is
   odd.
3. For every even `n ≥ 1`, the finite level `ℝ((t^{1/n}))` contains the two distinct `n`-th roots
   `± t^{1/n}` (and no other `n`-th roots of `t`), and its group of `ℝ((t))`-automorphisms has
   order `2`, generated by the sign flip `t^{1/n} ↦ -t^{1/n}`, whose fixed field is precisely
   `ℝ((t^{2/n}))`. -/
theorem remark_3_6 :
    (∀ N : ℕ+,
      Function.Surjective (muHatProj N) ∧
      (∀ (σ : muHat) (τ : ComplexNthRootsOfT N), σ • τ = (muHatProj N σ) • τ) ∧
      Nonempty (ComplexNthRootsOfT N) ∧
      (∀ τ₁ τ₂ : ComplexNthRootsOfT N, ∃! ζ : rootsOfUnity (N : ℕ) ℂ, ζ • τ₁ = τ₂) ∧
      (∀ (σ : muHat) (τ : ComplexNthRootsOfT N), (deltaHatInl σ) • τ = σ • τ) ∧
      (∀ τ : ComplexNthRootsOfT N, deltaHatConj • τ = τ ↔ τ.val ∈ realPuiseuxInPuiseux)) ∧
    (Subsingleton (RealPuiseux ≃ₐ[puiseuxBaseSubfield ℝ] RealPuiseux) ∧
      Nat.card (RealPuiseux ≃ₐ[puiseuxBaseSubfield ℝ] RealPuiseux) = 1) ∧
    (∀ N : ℕ+,
      ∃! τ : RealPuiseux, 0 < τ ∧ τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val) ∧
    (∀ {N : ℕ+}, Odd (N : ℕ) →
      ∃! τ : RealPuiseux, τ ^ (N : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val) ∧
    (∀ {n : ℕ+} (hn : Even (n : ℕ)),
      (puiseuxRoot (k := ℝ) n ∈ realPuiseuxLevel n ∧
        -puiseuxRoot (k := ℝ) n ∈ realPuiseuxLevel n ∧
        puiseuxRoot (k := ℝ) n ≠ -puiseuxRoot (k := ℝ) n ∧
        (puiseuxRoot (k := ℝ) n) ^ (n : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val ∧
        (-puiseuxRoot (k := ℝ) n) ^ (n : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val ∧
        (∀ τ : realPuiseuxLevel n,
          τ.val ^ (n : ℕ) = (puiseuxBaseUniformizer (k := ℝ)).val ↔
            τ = realPuiseuxLevelRoot n ∨ τ = -realPuiseuxLevelRoot n)) ∧
      realPuiseuxLevelSignFlip hn (realPuiseuxLevelRoot n) = -realPuiseuxLevelRoot n ∧
      Nat.card (realPuiseuxLevel n ≃ₐ[puiseuxBaseSubfield ℝ] realPuiseuxLevel n) = 2 ∧
      orderOf (realPuiseuxLevelSignFlip hn) = 2 ∧
      Subgroup.zpowers (realPuiseuxLevelSignFlip hn) = ⊤ ∧
      (∀ x : realPuiseuxLevel n,
        realPuiseuxLevelSignFlip hn x = x ↔ x.val ∈ realPuiseuxLevel (halfPNat n hn))) :=
  ⟨fun N => ⟨(remark_3_6_muHat_acts_through_muN N).1,
     (remark_3_6_muHat_acts_through_muN N).2.1,
     (remark_3_6_muHat_acts_through_muN N).2.2.1,
     (remark_3_6_muHat_acts_through_muN N).2.2.2,
     remark_3_6_deltaHat_inl_smul N,
     remark_3_6_conj_fixes_real_iff N⟩,
   ⟨remark_3_6_gal_realPuiseux_trivial, remark_3_6_gal_realPuiseux_card⟩,
   remark_3_6_realPuiseux_unique_pos_root,
   fun hN => remark_3_6_realPuiseux_unique_root_of_odd hN,
   fun hn => ⟨remark_3_6_even_level_contains_pm_roots hn,
     realPuiseuxLevelSignFlip_root hn,
     (remark_3_6_even_level_aut_order_two hn).1,
     (remark_3_6_even_level_aut_order_two hn).2.1,
     (remark_3_6_even_level_aut_order_two hn).2.2,
     remark_3_6_even_level_signFlip_fixed_iff hn⟩⟩

/-! ### Numbers 3.7–3.9 are deleted statements in the revised text -/

/-! ### Lemma 3.10 (and equation (3.4)) -/

/-- **Lemma 3.10 and equation (3.4) (surjective ring homomorphism `Ξ : K^{δ̂} Var_ℝ → K RVar`)**:

Forgetting the `μ̂`-action kills the linear-action ideal (3.2) and induces a surjective ring
homomorphism `Φ : K^{δ̂} Var_ℝ →+* K Var_ℝ`, with a right inverse `trivialRotation` equipping each
complexified real variety with the trivial `μ̂`-action. Composing `Φ` with `Ξ_ℝ : K Var_ℝ →+* K RVar`
gives a surjective ring homomorphism `Ξ : K^{δ̂} Var_ℝ →+* K RVar` (equation (3.4)).

Lean form: `K RVar` is presented as `KRVar = K Var_ℝ ⧸ RealVariety.emptyPointIdeal ℝ` and
`K^{δ̂} Var_ℝ` is constructed on the working category with affine orbit neighbourhoods. -/
theorem lemma_3_10 :
    DihedralVariety.linearIdeal ≤ RingHom.ker forgetRotationRaw ∧
    (∀ X : DihedralVariety.Object,
      Phi (DihedralVariety.clsK X) = realFormEquiv.symm (RealForm.cls X.toRealForm)) ∧
    Xi = XiR.comp Phi ∧
    (∀ X : DihedralVariety.Object,
      Xi (DihedralVariety.clsK X) = XiR (realFormEquiv.symm (RealForm.cls X.toRealForm))) ∧
    Phi.comp trivialRotation = RingHom.id KVarR ∧
    Function.Surjective Phi ∧
    Function.Surjective Xi :=
  ⟨linearIdeal_le_forgetRotation_ker,
   Phi_clsK,
   diagram_3_5_real,
   Xi_clsK,
   Phi_trivialRotation,
   Phi_surjective,
   MotivicMilnor.Section3.lemma_3_10⟩

/-! ### Diagram (3.5) -/

/-- **Diagram (3.5) (compatibility of dihedral and complex equivariant forgetful homomorphisms)**:

The two-square diagram relating the top row `K^{♭,δ̂} Var_ℝ —qDelta→ K^{δ̂} Var_ℝ —Φ→ K Var_ℝ`
(extended by `Ξ_ℝ : K Var_ℝ → K RVar`) to the bottom row
`K^{♭,μ̂} Var_ℂ —qMu→ K^{μ̂} Var_ℂ —forgetMu→ K Var_ℂ` via the vertical maps forgetting the real
structure (`forgetRealRaw`, `forgetReal`, `scalarExtension`) commutes, with `Ξ = Ξ_ℝ ∘ Φ`,
`scalarExtension = forgetRealForm ∘ realFormEquiv`, and both quotient maps `qDelta`, `qMu`
surjective. -/
theorem diagram_3_5 :
    forgetReal.comp qDelta = qMu.comp forgetRealRaw ∧
    scalarExtension.comp Phi = forgetMu.comp forgetReal ∧
    Xi = XiR.comp Phi ∧
    scalarExtension = forgetRealForm.comp realFormEquiv.toRingHom ∧
    Function.Surjective qDelta ∧
    Function.Surjective qMu :=
  ⟨diagram_3_5_left,
   diagram_3_5_right,
   diagram_3_5_real,
   scalarExtension_eq_forgetRealForm_comp_realFormEquiv,
   qDelta_surjective,
   qMu_surjective⟩

/-! ### Remark 3.11 -/

/-- **Remark 3.11 (virtual Poincaré polynomial `β : K RVar → ℤ[u]`)**:

By the McCrory–Parusiński theorem, derived from the literature structure `L : Section3Literature`
as the case `R = ℝ` of Theorem 3.23 (`L.mccroryParusinski`), there is a unique ring homomorphism `β : K RVar →+* ℤ[u]` coinciding with
the mod-2 singular Poincaré polynomial on every compact nonsingular real algebraic set, witnessed by
`L.beta`.

Lean form: `K RVar` is in its quotient presentation `KRVar`, compact nonsingular real varieties
are formalized as pure-dimensional compact nonsingular real algebraic subsets `V ⊆ ℝ^n`
(`VirtualPoincare.IsCompactNonsingularAlgebraicSet`), and the mod-2 Poincaré polynomial
`VirtualPoincare.poincareF2 V` is summed over `0 ≤ i ≤ n` using Mathlib's singular homology with
`𝔽₂` coefficients. -/
theorem remark_3_11 (L : Section3Literature) :
    (∃! β : KRVar →+* Polynomial ℤ, VirtualPoincare.Normalizes β) ∧
    VirtualPoincare.Normalizes L.beta ∧
    (∀ β : KRVar →+* Polynomial ℤ, VirtualPoincare.Normalizes β → β = L.beta) :=
  ⟨MotivicMilnor.Section3.remark_3_11 L.mccroryParusinski,
   beta_normalizes L.mccroryParusinski,
   fun _ hβ => beta_unique L.mccroryParusinski hβ⟩

end MotivicMilnor.Section3.Paper
