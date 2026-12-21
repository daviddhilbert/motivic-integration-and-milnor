import MilnorSection3.Theta.GraphStrata
import MilnorSection3.Theta.RawRealRESComparison
import FubiniTheorems.Decomposition.RawGeometricComparison
import FubiniTheorems.Decomposition.ImmersionCoordinateIsomorphisms
import FubiniTheorems.Decomposition.ImmersedObjectPartitions
import FubiniTheorems.Decomposition.ImmersedProductCoordinateClasses
import FubiniTheorems.Decomposition.DiagonalPresentationPartitions

/-!
# Section 3 · Raw geometric comparison between dihedral constructible sets and dihedral varieties

Formalization of the raw ring isomorphism

`rawRealGeometricComparison : DihedralConstructible.Raw ≃+* DihedralVariety.Raw`

between the raw Grothendieck ring of dihedral constructible sets and `K^{♭, δ̂} Var_ℝ` (built from
complexified `ℝ`-varieties equipped with good `δ̂`-actions), together with its
compatibility with the complex comparison `DiagonalConstructible.rawGeometricComparison` after
forgetting the real structure and its composition with `rawRealRESComparison`.

This completes the second equivalence in the raw realization chain underlying the homomorphism
`Θ : !K RES → K^{δ̂} Var_ℝ` at the start of Section 3.3 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin).

In the paper, Kummer coordinates give the homomorphism `Θ : !K RES → K^{δ̂} Var_ℝ` of (3.6) (as in
[Forey–Yin, *Fubini*, Notation 7.3] and [HL, §4.3]): for `U ∈ RES` contained in a product of residue lines
`∏_j L_{a_j/N}`, `Θ([U])` is the class of the image `g_r(U(puC)) ⊆ ℂ^n` under the Kummer coordinates
for the positive root `r = rv(t^{1/N})` in `puR`, with `σ ∈ μ̂` acting by `x_j ↦ σ_N^{a_j} x_j` and `c`
by complex conjugation.

Concretely, this module establishes:

* `toVarietyRing : DihedralConstructible.Raw →+* DihedralVariety.Raw`, lifting
  `DihedralConstructible.geometricValue` via the universal property of `DihedralConstructible.Raw`;
* `DihedralConstructible.spectrumObject` and `DihedralConstructible.immersedObject`, assigning a
  dihedral constructible set to every `δ̂`-invariant constructible locus or `δ̂`-equivariantly
  immersed subvariety of `diagonalObject q`;
* `geometricPreimage : DihedralVariety.Object → DihedralConstructible.Raw`, defined from any
  `DihedralVariety.DiagonalPresentation` and proved independent of the chosen presentation and
  coordinate embeddings via common immersion refinements and conjugation-invariant coordinate
  graphs;
* finite-partition additivity, emptiness, isomorphism invariance, closed-open scissors, unit, and
  product laws for `geometricPreimage`, giving the inverse ring homomorphism
  `toConstructibleRing : DihedralVariety.Raw →+* DihedralConstructible.Raw`;
* both generator identities `toVarietyRing_preimage` and `toConstructibleRing_value`, the ring
  isomorphism `rawRealGeometricComparison : DihedralConstructible.Raw ≃+* DihedralVariety.Raw`,
  and compatibility `geometric_forgetReal` (and `geometric_forgetReal_symm`) with
  `DiagonalConstructible.rawGeometricComparison`;
* the composite raw equivalence `rawRealVarietyComparison : RealRawRES ≃+* DihedralVariety.Raw`
  and its real-forgetful compatibility `rawRealVarietyComparison_forgetReal`.

## Namespace conventions

* Auxiliary coordinate-graph, partition, and presentation lemmas live in
  `MotivicMilnor.Section3.Theta.RawRealGeometricComparison`.
* Constructible spectrum and immersion constructors live in
  `MotivicMilnor.Section3.DihedralConstructible`.
* The forward/inverse ring maps, preimage, comparison equivalences, and forgetful compatibility
  theorems live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open FirstOrder FirstOrder.Language
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

namespace MotivicMilnor.Section3

/-! ### Forward ring homomorphism `toVarietyRing` -/

namespace DihedralConstructible

/-- The scissor-multiplicative dihedral constructible invariant taking values in
`DihedralVariety.Raw` (`K^{♭, δ̂} Var_ℝ`) via `geometricValue`. -/
def geometricInvariant : Invariant DihedralVariety.Raw where
  toFun := geometricValue
  iso e := geometricValue_iso e
  empty := geometricValue_empty emptyObject rfl
  unit := geometricValue_unit
  product := geometricValue_product
  scissor := geometricValue_scissor

end DihedralConstructible

/-- The forward geometric comparison ring homomorphism from the raw dihedral constructible ring to
`DihedralVariety.Raw` (`K^{♭, δ̂} Var_ℝ`). -/
def toVarietyRing : DihedralConstructible.Raw →+* DihedralVariety.Raw :=
  DihedralConstructible.lift DihedralConstructible.geometricInvariant

@[simp]
theorem toVarietyRing_cls (X : DihedralConstructible.Object) :
    toVarietyRing (DihedralConstructible.cls X) = DihedralConstructible.geometricValue X :=
  DihedralConstructible.lift_cls DihedralConstructible.geometricInvariant X

/-! ### Dihedral constructible objects from invariant spectrum loci and immersions -/

namespace DihedralConstructible

/-- The dihedral constructible object carved out by the complex tuple points of a `δ̂`-invariant
constructible subset `D ⊆ Spec ℂ[x₁, …, xₙ]` inside `diagonalObject q`. -/
def spectrumObject {n : ℕ} (q : Fin n → ℚ)
    (D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) (hD : IsConstructible D)
    (hiD : (DihedralVariety.diagonalObject q).Invariant D) : Object where
  rot := DiagonalConstructible.spectrumObject q D hD hiD.toRot
  real x := by
    change complexTupleSpectrumPoint (tupleConj x) ∈ D ↔ complexTupleSpectrumPoint x ∈ D
    have hσ := DihedralVariety.diagonalObject_point_action_conj q x
    rw [schemePointAction, DihedralVariety.Object.action_conj] at hσ
    change (DihedralVariety.diagonalObject q).real.sigma.asIso.hom
        (complexTupleSpectrumPoint x) =
      complexTupleSpectrumPoint (tupleConj x) at hσ
    rw [← hσ]
    exact hiD.sigma _

@[simp]
theorem spectrumObject_rot {n : ℕ} (q : Fin n → ℚ)
    (D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) (hD : IsConstructible D)
    (hiD : (DihedralVariety.diagonalObject q).Invariant D) :
    (spectrumObject q D hD hiD).rot = DiagonalConstructible.spectrumObject q D hD hiD.toRot :=
  rfl

theorem spectrumObject_geometricValue {n : ℕ} (q : Fin n → ℚ)
    (D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) (hD : IsConstructible D)
    (hiD : (DihedralVariety.diagonalObject q).Invariant D) :
    geometricValue (spectrumObject q D hD hiD) =
      DihedralVariety.constructibleClass (DihedralVariety.diagonalObject q) D hD hiD :=
  DihedralVariety.constructibleClass_set_congr _ _ _ _ _ _ _
    (spectrumObject_extension q D hD hiD.toRot)

/-- The dihedral constructible object given by the complex coordinate image of a `δ̂`-equivariant
immersion `f : Y ⟶ diagonalObject q`. -/
def immersedObject {n : ℕ} (q : Fin n → ℚ) {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    [IsImmersion f.rot.hom] : Object :=
  spectrumObject q (Set.range f.rot.hom)
    (by
      have := (DihedralVariety.diagonalObject q).noetherian
      exact locallyClosed_constructible_of_noetherian f.rot.hom.isLocallyClosed_range)
    (DihedralVariety.Object.Invariant.range_of_morphism f)

@[simp]
theorem immersedObject_rot {n : ℕ} (q : Fin n → ℚ) {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    [IsImmersion f.rot.hom] :
    (immersedObject q f).rot = DiagonalConstructible.immersedObject q f.rot :=
  rfl

theorem immersedObject_geometricValue {n : ℕ} (q : Fin n → ℚ) {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    [IsImmersion f.rot.hom] :
    geometricValue (immersedObject q f) = DihedralVariety.cls Y :=
  (spectrumObject_geometricValue q (Set.range f.rot.hom) _
    (DihedralVariety.Object.Invariant.range_of_morphism f)).trans
      (DihedralVariety.constructibleClass_of_immersion f)

end DihedralConstructible

/-! ### Auxiliary coordinate-graph, partition, and diagonal-presentation lemmas -/

namespace Theta.RawRealGeometricComparison

local instance morphism_comp_isImmersion {X Y Z : DihedralVariety.Object}
    (g : DihedralVariety.Morphism Y Z) (f : DihedralVariety.Morphism X Y)
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    IsImmersion (g.comp f).rot.hom :=
  inferInstanceAs (IsImmersion (f.rot.hom ≫ g.rot.hom))

local instance diagonalProductMap_isImmersion_inst {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    {Y Z : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    (g : DihedralVariety.Morphism Z (DihedralVariety.diagonalObject r))
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    IsImmersion (DihedralVariety.diagonalProductMap q r f g).rot.hom :=
  DihedralVariety.diagonalProductMap_immersion q r f g

/-- The paired `δ̂`-equivariant morphism `Y ⟶ diagonalObject (Fin.append q r)` induced by two
equivariant morphisms `f : Y ⟶ diagonalObject q` and `g : Y ⟶ diagonalObject r`. -/
def diagonalPair {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    (g : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject r)) :
    DihedralVariety.Morphism Y (DihedralVariety.diagonalObject (Fin.append q r)) where
  rot := rationalAffinePair q r f.rot g.rot
  commutes := by
    apply rationalAffine_product_hom_ext q r
    · calc
        (Y.real.sigma.asIso.hom ≫ rationalAffinePairMap q r f.rot g.rot) ≫
            (rationalAffineLeft q r).hom
            = Y.real.sigma.asIso.hom ≫
                (rationalAffinePairMap q r f.rot g.rot ≫ (rationalAffineLeft q r).hom) :=
              Category.assoc _ _ _
        _ = Y.real.sigma.asIso.hom ≫ f.rot.hom := by rw [rationalAffinePairMap_fst]
        _ = f.rot.hom ≫ (DihedralVariety.diagonalObject q).real.sigma.asIso.hom := f.commutes
        _ = (rationalAffinePairMap q r f.rot g.rot ≫ (rationalAffineLeft q r).hom) ≫
              (DihedralVariety.diagonalObject q).real.sigma.asIso.hom := by
            rw [rationalAffinePairMap_fst]
        _ = rationalAffinePairMap q r f.rot g.rot ≫
              ((DihedralVariety.diagonalLeft q r).rot.hom ≫
                (DihedralVariety.diagonalObject q).real.sigma.asIso.hom) :=
            Category.assoc _ _ _
        _ = rationalAffinePairMap q r f.rot g.rot ≫
              ((DihedralVariety.diagonalObject (Fin.append q r)).real.sigma.asIso.hom ≫
                (DihedralVariety.diagonalLeft q r).rot.hom) := by
            rw [(DihedralVariety.diagonalLeft q r).commutes]
        _ = (rationalAffinePairMap q r f.rot g.rot ≫
              (DihedralVariety.diagonalObject (Fin.append q r)).real.sigma.asIso.hom) ≫
            (rationalAffineLeft q r).hom :=
            (Category.assoc _ _ _).symm
    · calc
        (Y.real.sigma.asIso.hom ≫ rationalAffinePairMap q r f.rot g.rot) ≫
            (rationalAffineRight q r).hom
            = Y.real.sigma.asIso.hom ≫
                (rationalAffinePairMap q r f.rot g.rot ≫ (rationalAffineRight q r).hom) :=
              Category.assoc _ _ _
        _ = Y.real.sigma.asIso.hom ≫ g.rot.hom := by rw [rationalAffinePairMap_snd]
        _ = g.rot.hom ≫ (DihedralVariety.diagonalObject r).real.sigma.asIso.hom := g.commutes
        _ = (rationalAffinePairMap q r f.rot g.rot ≫ (rationalAffineRight q r).hom) ≫
              (DihedralVariety.diagonalObject r).real.sigma.asIso.hom := by
            rw [rationalAffinePairMap_snd]
        _ = rationalAffinePairMap q r f.rot g.rot ≫
              ((DihedralVariety.diagonalRight q r).rot.hom ≫
                (DihedralVariety.diagonalObject r).real.sigma.asIso.hom) :=
            Category.assoc _ _ _
        _ = rationalAffinePairMap q r f.rot g.rot ≫
              ((DihedralVariety.diagonalObject (Fin.append q r)).real.sigma.asIso.hom ≫
                (DihedralVariety.diagonalRight q r).rot.hom) := by
            rw [(DihedralVariety.diagonalRight q r).commutes]
        _ = (rationalAffinePairMap q r f.rot g.rot ≫
              (DihedralVariety.diagonalObject (Fin.append q r)).real.sigma.asIso.hom) ≫
            (rationalAffineRight q r).hom :=
            (Category.assoc _ _ _).symm

theorem diagonalPair_immersion {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    (g : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject r))
    [IsImmersion f.rot.hom] :
    IsImmersion (diagonalPair q r f g).rot.hom :=
  rationalAffinePair_immersion q r f.rot g.rot

/-- A complete definable, rotation- and conjugation-invariant functional graph gives a
`DihedralConstructible.Iso`. -/
def dihedralIsoOfTupleGraph (X Y : DihedralConstructible.Object)
    (G : Set (Fin (X.rot.arity + Y.rot.arity) → ℂ))
    (hG : (Set.univ : Set ℂ).Definable Language.ring G)
    (hiG : RationalInvariant (Fin.append X.rot.weights Y.rot.weights) G)
    (hcG : ConjInvariant G)
    (hContained : ∀ z ∈ G, (fun i => z (Fin.castAdd Y.rot.arity i)) ∈ X.rot.domain ∧
      (fun j => z (Fin.natAdd X.rot.arity j)) ∈ Y.rot.domain)
    (hX : ∀ x : X.rot.domain, ∃! y : Y.rot.domain, Fin.append x.val y.val ∈ G)
    (hY : ∀ y : Y.rot.domain, ∃! x : X.rot.domain, Fin.append x.val y.val ∈ G) :
    DihedralConstructible.Iso X Y := by
  let R := fun x : X.rot.domain => fun y : Y.rot.domain => Fin.append x.val y.val ∈ G
  let e := equivalenceOfGraph R hX hY
  have he : framedEquivGraph X.rot.domain Y.rot.domain e = G := by
    ext z
    constructor
    · rintro ⟨x, hx, hy⟩
      have hR : Fin.append x.val (e x).val ∈ G :=
        (equivalenceOfGraph_iff R hX hY x (e x)).mpr rfl
      have hz : Fin.append x.val (e x).val = z := by
        rw [← hx, ← hy]
        exact Fin.append_castAdd_natAdd (f := z)
      exact hz ▸ hR
    · intro hz
      obtain ⟨hx, hy⟩ := hContained z hz
      let x : X.rot.domain := ⟨(fun i => z (Fin.castAdd Y.rot.arity i)), hx⟩
      let y : Y.rot.domain := ⟨(fun j => z (Fin.natAdd X.rot.arity j)), hy⟩
      have hR : R x y := by
        change Fin.append (fun i => z (Fin.castAdd Y.rot.arity i))
          (fun j => z (Fin.natAdd X.rot.arity j)) ∈ G
        simpa only [Fin.append_castAdd_natAdd] using hz
      have hxy : e x = y := (equivalenceOfGraph_iff R hX hY x y).mp hR
      exact ⟨x, rfl, (congrArg Subtype.val hxy).symm⟩
  exact
    { rot :=
        { equiv := e
          graph_definable := he.symm ▸ hG
          graph_invariant := he.symm ▸ hiG }
      realGraph := he.symm ▸ hcG }

/-- Two `δ̂`-equivariant immersions of the same dihedral variety `Y` into diagonal affine spaces
yield isomorphic dihedral constructible image objects. -/
def dihedralIsoOfImmersions {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ) {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    (g : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject r))
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    DihedralConstructible.Iso (DihedralConstructible.immersedObject q f)
      (DihedralConstructible.immersedObject r g) := by
  letI : IsImmersion (diagonalPair q r f g).rot.hom := diagonalPair_immersion q r f g
  let Gobj := DihedralConstructible.immersedObject (Fin.append q r) (diagonalPair q r f g)
  exact dihedralIsoOfTupleGraph _ _ Gobj.rot.domain Gobj.rot.definable Gobj.rot.invariant Gobj.real
    (immersionCoordinateGraph_contained q r f.rot g.rot)
    (fun x => by
      obtain ⟨y, hy, hxy⟩ := immersionCoordinateGraph_left_exists q r f.rot g.rot x.val x.property
      exact ⟨⟨y, hy⟩, hxy, fun z hz => Subtype.ext
        (immersionCoordinateGraph_left_unique q r f.rot g.rot x.val z.val y hz hxy)⟩)
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := immersionCoordinateGraph_right_exists q r f.rot g.rot y.val y.property
      exact ⟨⟨x, hx⟩, hxy, fun z hz => Subtype.ext
        (immersionCoordinateGraph_right_unique q r f.rot g.rot y.val z.val x hz hxy)⟩)

theorem dihedralImmersedObject_class_eq {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    (g : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject r))
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    DihedralConstructible.cls (DihedralConstructible.immersedObject q f) =
      DihedralConstructible.cls (DihedralConstructible.immersedObject r g) :=
  DihedralConstructible.cls_iso (dihedralIsoOfImmersions q r f g)

/-- A finite scheme-point immersed partition of `Y` induces an additive constructible partition in
any diagonal embedding `f : Y ⟶ diagonalObject q`. -/
theorem dihedralImmersedObject_finite_partition {n : ℕ} (q : Fin n → ℚ)
    {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q)) [IsImmersion f.rot.hom]
    {ι : Type} [Fintype ι] (P : ι → DihedralVariety.Object)
    (p : ∀ i, DihedralVariety.Morphism (P i) Y) [∀ i, IsImmersion (p i).rot.hom]
    (hpart : ∀ y : Y.rot.scheme, ∃! i, y ∈ Set.range (p i).rot.hom) :
    DihedralConstructible.cls (DihedralConstructible.immersedObject q f) =
      ∑ i, DihedralConstructible.cls (DihedralConstructible.immersedObject q (f.comp (p i))) := by
  let A := DihedralConstructible.immersedObject q f
  let T := fun i => DihedralConstructible.immersedObject q (f.comp (p i))
  have hpoint (x : Fin n → ℂ) : x ∈ A.rot.domain ↔ ∃! i, x ∈ (T i).rot.domain :=
    injective_image_unique_partition f.rot.hom f.rot.hom.isEmbedding.injective
      (fun i => (p i).rot.hom) hpart (complexTupleSpectrumPoint x)
  have hsub (i : ι) (x : Fin n → ℂ) (hx : x ∈ (T i).rot.domain) : x ∈ A.rot.domain := by
    obtain ⟨z, hz⟩ := hx
    exact ⟨(p i).rot.hom z, hz⟩
  have hdisj : Pairwise (fun i j => Disjoint (T i).rot.domain (T j).rot.domain) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k, _, huniq⟩ := (hpoint x).mp (hsub i x hxi)
    exact hne ((huniq i hxi).trans (huniq j hxj).symm)
  have hcover (x : Fin n → ℂ) : x ∈ A.rot.domain ↔ ∃ i, x ∈ (T i).rot.domain :=
    ⟨fun hx => ((hpoint x).mp hx).exists, fun ⟨i, hi⟩ => hsub i x hi⟩
  change DihedralConstructible.setClass q A.rot.domain A.rot.definable A.rot.invariant A.real =
    ∑ i, DihedralConstructible.setClass q (T i).rot.domain (T i).rot.definable
      (T i).rot.invariant (T i).real
  exact DihedralConstructible.finite_partition_class q A.rot.domain A.rot.definable
    A.rot.invariant A.real (fun i => (T i).rot.domain) (fun i => (T i).rot.definable)
    (fun i => (T i).rot.invariant) (fun i => (T i).real) hdisj hcover

/-- The complex coordinate image of `diagonalProductMap q r f g` is the tuple product of the
coordinate images of `f` and `g`. -/
theorem dihedralImmersedProduct_coordinate_domain {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    {Y Z : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    (g : DihedralVariety.Morphism Z (DihedralVariety.diagonalObject r))
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    letI := DihedralVariety.diagonalProductMap_immersion q r f g
    (DihedralConstructible.immersedObject (Fin.append q r)
        (DihedralVariety.diagonalProductMap q r f g)).rot.domain =
      tupleProductSet (DihedralConstructible.immersedObject q f).rot.domain
        (DihedralConstructible.immersedObject r g).rot.domain := by
  ext z
  change complexTupleSpectrumPoint z ∈ Set.range (DihedralVariety.diagonalProductMap q r f g).rot.hom ↔
    complexTupleSpectrumPoint (fun i => z (Fin.castAdd m i)) ∈ Set.range f.rot.hom ∧
      complexTupleSpectrumPoint (fun j => z (Fin.natAdd n j)) ∈ Set.range g.rot.hom
  rw [DihedralVariety.diagonalProductMap_range]
  have hL : (DihedralVariety.diagonalLeft q r).rot.hom (complexTupleSpectrumPoint z) =
      complexTupleSpectrumPoint (fun i => z (Fin.castAdd m i)) :=
    complexTupleSpectrumPoint_coordinate (Fin.castAdd m) z
  have hR : (DihedralVariety.diagonalRight q r).rot.hom (complexTupleSpectrumPoint z) =
      complexTupleSpectrumPoint (fun j => z (Fin.natAdd n j)) :=
    complexTupleSpectrumPoint_coordinate (Fin.natAdd n) z
  exact and_congr (Iff.of_eq (congrArg (fun p => p ∈ Set.range f.rot.hom) hL))
    (Iff.of_eq (congrArg (fun p => p ∈ Set.range g.rot.hom) hR))

theorem dihedralImmersedProduct_coordinate_class {n m : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    {Y Z : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q))
    (g : DihedralVariety.Morphism Z (DihedralVariety.diagonalObject r))
    [IsImmersion f.rot.hom] [IsImmersion g.rot.hom] :
    letI := DihedralVariety.diagonalProductMap_immersion q r f g
    DihedralConstructible.cls
        (DihedralConstructible.immersedObject (Fin.append q r)
          (DihedralVariety.diagonalProductMap q r f g)) =
      DihedralConstructible.cls (DihedralConstructible.immersedObject q f) *
        DihedralConstructible.cls (DihedralConstructible.immersedObject r g) := by
  have := DihedralVariety.diagonalProductMap_immersion q r f g
  let A := DihedralConstructible.immersedObject q f
  let B := DihedralConstructible.immersedObject r g
  let P := DihedralConstructible.immersedObject (Fin.append q r)
    (DihedralVariety.diagonalProductMap q r f g)
  exact (DihedralConstructible.setClass_congr (Fin.append q r) P.rot.domain
      (tupleProductSet A.rot.domain B.rot.domain)
      P.rot.definable P.rot.invariant P.real
      (DihedralConstructible.product A B).rot.definable
      (DihedralConstructible.product A B).rot.invariant
      (DihedralConstructible.product A B).real
      (dihedralImmersedProduct_coordinate_domain q r f g)).trans
    (DihedralConstructible.cls_product A B)

/-- An immersed presentation of the spectrum extension of a dihedral constructible object `X`
recovers `DihedralConstructible.cls X` as the sum of the immersed-object classes of its pieces. -/
theorem dihedralObject_presentation_partition (X : DihedralConstructible.Object)
    (c : DihedralVariety.ImmersedPresentation (DihedralVariety.diagonalObject X.rot.weights)
      (complexSpectrumExtension X.rot.domain X.rot.definable)) :
    letI := c.finite
    letI (i : c.index) := c.immersion i
    DihedralConstructible.cls X =
      ∑ i, DihedralConstructible.cls
        (DihedralConstructible.immersedObject X.rot.weights (c.inclusion i)) := by
  let _ := c.finite
  have (i : c.index) := c.immersion i
  let T := fun i => DihedralConstructible.immersedObject X.rot.weights (c.inclusion i)
  have hpoint (x : Fin X.rot.arity → ℂ) : x ∈ X.rot.domain ↔ ∃! i, x ∈ (T i).rot.domain :=
    (complexSpectrumExtension_point X.rot.domain X.rot.definable x).symm.trans
      (c.partition (complexTupleSpectrumPoint x))
  have hsub (i : c.index) (x : Fin X.rot.arity → ℂ) (hx : x ∈ (T i).rot.domain) :
      x ∈ X.rot.domain :=
    (complexSpectrumExtension_point X.rot.domain X.rot.definable x).mp (c.contained i hx)
  have hdisj : Pairwise (fun i j => Disjoint (T i).rot.domain (T j).rot.domain) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k, _, huniq⟩ := (hpoint x).mp (hsub i x hxi)
    exact hne ((huniq i hxi).trans (huniq j hxj).symm)
  have hcover (x : Fin X.rot.arity → ℂ) : x ∈ X.rot.domain ↔ ∃ i, x ∈ (T i).rot.domain :=
    ⟨fun hx => ((hpoint x).mp hx).exists, fun ⟨i, hi⟩ => hsub i x hi⟩
  change DihedralConstructible.setClass X.rot.weights X.rot.domain X.rot.definable
      X.rot.invariant X.real =
    ∑ i, DihedralConstructible.setClass X.rot.weights (T i).rot.domain (T i).rot.definable
      (T i).rot.invariant (T i).real
  exact DihedralConstructible.finite_partition_class X.rot.weights X.rot.domain X.rot.definable
    X.rot.invariant X.real (fun i => (T i).rot.domain) (fun i => (T i).rot.definable)
    (fun i => (T i).rot.invariant) (fun i => (T i).real) hdisj hcover

/-- The dihedral constructible class computed from a `DiagonalPresentation` of a dihedral variety. -/
def presentationPreimage {X : DihedralVariety.Object}
    (c : DihedralVariety.DiagonalPresentation X) : DihedralConstructible.Raw :=
  letI := c.presentation.finite
  letI (i : c.presentation.index) := c.immersion i
  ∑ i, DihedralConstructible.cls (DihedralConstructible.immersedObject (c.weights i) (c.embedding i))

theorem presentationPreimage_value {X : DihedralVariety.Object}
    (c : DihedralVariety.DiagonalPresentation X) :
    toVarietyRing (presentationPreimage c) = DihedralVariety.cls X := by
  let _ := c.presentation.finite
  have (i : c.presentation.index) := c.immersion i
  change toVarietyRing (∑ i, DihedralConstructible.cls
      (DihedralConstructible.immersedObject (c.weights i) (c.embedding i))) = _
  rw [map_sum]
  have hi (i : c.presentation.index) :
      toVarietyRing (DihedralConstructible.cls
          (DihedralConstructible.immersedObject (c.weights i) (c.embedding i))) =
        DihedralVariety.cls (c.presentation.piece i) :=
    (toVarietyRing_cls _).trans (DihedralConstructible.immersedObject_geometricValue _ _)
  simp_rw [hi]
  exact c.cls_eq_sum.symm

/-- Any two `DiagonalPresentation`s of the same dihedral variety `X` yield the same class in
`DihedralConstructible.Raw`. -/
theorem presentationPreimage_independent {X : DihedralVariety.Object}
    (c d : DihedralVariety.DiagonalPresentation X) :
    presentationPreimage c = presentationPreimage d := by
  let _ := c.presentation.finite
  let _ := d.presentation.finite
  have (i : c.presentation.index) := c.presentation.immersion i
  have (j : d.presentation.index) := d.presentation.immersion j
  have (i : c.presentation.index) := c.immersion i
  have (j : d.presentation.index) := d.immersion j
  let P := fun i j =>
    DihedralVariety.commonImmersionObject (c.presentation.inclusion i) (d.presentation.inclusion j)
  let L := fun i j =>
    DihedralVariety.commonImmersionLeft (c.presentation.inclusion i) (d.presentation.inclusion j)
  let R := fun i j =>
    DihedralVariety.commonImmersionRight (c.presentation.inclusion i) (d.presentation.inclusion j)
  have hImmL : ∀ (i : c.presentation.index) (j : d.presentation.index),
      IsImmersion (L i j).rot.hom := fun _ _ => DihedralVariety.commonImmersionLeft_isImmersion _ _
  have hImmR : ∀ (i : c.presentation.index) (j : d.presentation.index),
      IsImmersion (R i j).rot.hom := fun _ _ => DihedralVariety.commonImmersionRight_isImmersion _ _
  have hc (i : c.presentation.index) :
      DihedralConstructible.cls
          (DihedralConstructible.immersedObject (c.weights i) (c.embedding i)) =
        ∑ j, DihedralConstructible.cls
          (DihedralConstructible.immersedObject (c.weights i) ((c.embedding i).comp (L i j))) := by
    have (j : d.presentation.index) : IsImmersion (L i j).rot.hom := hImmL i j
    apply dihedralImmersedObject_finite_partition (c.weights i) (c.embedding i) (P i) (L i)
    intro x
    have hp := (d.presentation.partition ((c.presentation.inclusion i).rot.hom x)).mp (Set.mem_univ _)
    have he (j : d.presentation.index) : x ∈ Set.range (L i j).rot.hom ↔
        (c.presentation.inclusion i).rot.hom x ∈ Set.range (d.presentation.inclusion j).rot.hom := by
      rw [DihedralVariety.commonImmersionLeft_range]
      rfl
    obtain ⟨j, hj, huniq⟩ := hp
    exact ⟨j, (he j).mpr hj, fun k hk => huniq k ((he k).mp hk)⟩
  have hd (j : d.presentation.index) :
      DihedralConstructible.cls
          (DihedralConstructible.immersedObject (d.weights j) (d.embedding j)) =
        ∑ i, DihedralConstructible.cls
          (DihedralConstructible.immersedObject (d.weights j) ((d.embedding j).comp (R i j))) := by
    have (i : c.presentation.index) : IsImmersion (R i j).rot.hom := hImmR i j
    apply dihedralImmersedObject_finite_partition (d.weights j) (d.embedding j)
      (fun i => P i j) (fun i => R i j)
    intro y
    have hp := (c.presentation.partition ((d.presentation.inclusion j).rot.hom y)).mp (Set.mem_univ _)
    have he (i : c.presentation.index) : y ∈ Set.range (R i j).rot.hom ↔
        (d.presentation.inclusion j).rot.hom y ∈ Set.range (c.presentation.inclusion i).rot.hom := by
      rw [DihedralVariety.commonImmersionRight_range]
      rfl
    obtain ⟨i, hi, huniq⟩ := hp
    exact ⟨i, (he i).mpr hi, fun k hk => huniq k ((he k).mp hk)⟩
  change (∑ i, DihedralConstructible.cls
      (DihedralConstructible.immersedObject (c.weights i) (c.embedding i))) =
    ∑ j, DihedralConstructible.cls
      (DihedralConstructible.immersedObject (d.weights j) (d.embedding j))
  simp_rw [hc, hd]
  calc
    _ = ∑ i, ∑ j, DihedralConstructible.cls
          (DihedralConstructible.immersedObject (d.weights j) ((d.embedding j).comp (R i j))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        have : IsImmersion (L i j).rot.hom := hImmL i j
        have : IsImmersion (R i j).rot.hom := hImmR i j
        exact dihedralImmersedObject_class_eq (c.weights i) (d.weights j)
          ((c.embedding i).comp (L i j)) ((d.embedding j).comp (R i j))
    _ = _ := Finset.sum_comm

/-- Singleton `DiagonalPresentation` of a dihedral variety embedded into `diagonalObject q`. -/
def diagonalSingletonPresentation {n : ℕ} (q : Fin n → ℚ) {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q)) [IsImmersion f.rot.hom] :
    DihedralVariety.DiagonalPresentation Y where
  presentation :=
    { index := PUnit
      finite := inferInstance
      piece := fun _ => Y
      inclusion := fun _ => DihedralVariety.Morphism.id Y
      immersion := fun _ => inferInstanceAs (IsImmersion (𝟙 Y.rot.scheme))
      contained := fun _ => Set.subset_univ _
      partition := fun y =>
        ⟨fun _ => ⟨PUnit.unit, ⟨y, rfl⟩, fun _ _ => Subsingleton.elim _ _⟩, fun _ => trivial⟩ }
  arity := fun _ => n
  weights := fun _ => q
  embedding := fun _ => f
  immersion := fun _ => inferInstance

end Theta.RawRealGeometricComparison

/-! ### Geometric preimage and inverse ring homomorphism `toConstructibleRing` -/

/-- The preimage in `DihedralConstructible.Raw` of a dihedral variety `X`, computed from a finite
`DiagonalPresentation` of `X` and independent of that choice. -/
def geometricPreimage (X : DihedralVariety.Object) : DihedralConstructible.Raw :=
  Theta.RawRealGeometricComparison.presentationPreimage
    (Classical.choice (DihedralVariety.finite_diagonal_presentation X))

theorem geometricPreimage_eq_presentation (X : DihedralVariety.Object)
    (c : DihedralVariety.DiagonalPresentation X) :
    geometricPreimage X = Theta.RawRealGeometricComparison.presentationPreimage c :=
  Theta.RawRealGeometricComparison.presentationPreimage_independent _ c

/-- First generator identity: applying `toVarietyRing` to `geometricPreimage X` recovers
`DihedralVariety.cls X` in `K^{♭, δ̂} Var_ℝ`. -/
theorem toVarietyRing_preimage (X : DihedralVariety.Object) :
    toVarietyRing (geometricPreimage X) = DihedralVariety.cls X :=
  Theta.RawRealGeometricComparison.presentationPreimage_value
    (Classical.choice (DihedralVariety.finite_diagonal_presentation X))

theorem geometricPreimage_of_immersion {n : ℕ} (q : Fin n → ℚ) {Y : DihedralVariety.Object}
    (f : DihedralVariety.Morphism Y (DihedralVariety.diagonalObject q)) [IsImmersion f.rot.hom] :
    geometricPreimage Y =
      DihedralConstructible.cls (DihedralConstructible.immersedObject q f) := by
  rw [geometricPreimage_eq_presentation Y
    (Theta.RawRealGeometricComparison.diagonalSingletonPresentation q f)]
  simp [Theta.RawRealGeometricComparison.presentationPreimage,
    Theta.RawRealGeometricComparison.diagonalSingletonPresentation]

namespace Theta.RawRealGeometricComparison

/-- Finite immersed-partition additivity for `geometricPreimage`. -/
theorem geometricPreimage_finite_partition (X : DihedralVariety.Object) {ι : Type} [Fintype ι]
    (Y : ι → DihedralVariety.Object) (p : ∀ i, DihedralVariety.Morphism (Y i) X)
    [∀ i, IsImmersion (p i).rot.hom]
    (hpart : ∀ x : X.rot.scheme, ∃! i, x ∈ Set.range (p i).rot.hom) :
    geometricPreimage X = ∑ i, geometricPreimage (Y i) := by
  obtain ⟨c⟩ := DihedralVariety.finite_diagonal_presentation X
  let _ := c.presentation.finite
  have (j : c.presentation.index) := c.presentation.immersion j
  have (j : c.presentation.index) := c.immersion j
  let P := fun j i => DihedralVariety.commonImmersionObject (c.presentation.inclusion j) (p i)
  let L := fun j i => DihedralVariety.commonImmersionLeft (c.presentation.inclusion j) (p i)
  let R := fun j i => DihedralVariety.commonImmersionRight (c.presentation.inclusion j) (p i)
  have hImmL : ∀ (j : c.presentation.index) (i : ι), IsImmersion (L j i).rot.hom :=
    fun _ _ => DihedralVariety.commonImmersionLeft_isImmersion _ _
  have hImmR : ∀ (j : c.presentation.index) (i : ι), IsImmersion (R j i).rot.hom :=
    fun _ _ => DihedralVariety.commonImmersionRight_isImmersion _ _
  have hLpart (j : c.presentation.index) (x : (c.presentation.piece j).rot.scheme) :
      ∃! i, x ∈ Set.range (L j i).rot.hom := by
    have hp := hpart ((c.presentation.inclusion j).rot.hom x)
    have he (i : ι) : x ∈ Set.range (L j i).rot.hom ↔
        (c.presentation.inclusion j).rot.hom x ∈ Set.range (p i).rot.hom := by
      rw [DihedralVariety.commonImmersionLeft_range]
      rfl
    obtain ⟨i, hi, huniq⟩ := hp
    exact ⟨i, (he i).mpr hi, fun k hk => huniq k ((he k).mp hk)⟩
  have hRpart (i : ι) (y : (Y i).rot.scheme) : ∃! j, y ∈ Set.range (R j i).rot.hom := by
    have hp := (c.presentation.partition ((p i).rot.hom y)).mp (Set.mem_univ _)
    have he (j : c.presentation.index) : y ∈ Set.range (R j i).rot.hom ↔
        (p i).rot.hom y ∈ Set.range (c.presentation.inclusion j).rot.hom := by
      rw [DihedralVariety.commonImmersionRight_range]
      rfl
    obtain ⟨j, hj, huniq⟩ := hp
    exact ⟨j, (he j).mpr hj, fun k hk => huniq k ((he k).mp hk)⟩
  let d : ∀ i, DihedralVariety.DiagonalPresentation (Y i) := fun i =>
    { presentation :=
        { index := c.presentation.index
          finite := c.presentation.finite
          piece := fun j => P j i
          inclusion := fun j => R j i
          immersion := fun j => hImmR j i
          contained := fun _ => Set.subset_univ _
          partition := fun y => ⟨fun _ => hRpart i y, fun _ => Set.mem_univ _⟩ }
      arity := c.arity
      weights := c.weights
      embedding := fun j => (c.embedding j).comp (L j i)
      immersion := fun j =>
        letI := hImmL j i
        morphism_comp_isImmersion (c.embedding j) (L j i) }
  have : ∀ (j : c.presentation.index) (i : ι),
      IsImmersion ((c.embedding j).comp (L j i)).rot.hom := fun j i => (d i).immersion j
  have hc (j : c.presentation.index) :
      DihedralConstructible.cls
          (DihedralConstructible.immersedObject (c.weights j) (c.embedding j)) =
        ∑ i, DihedralConstructible.cls
          (DihedralConstructible.immersedObject (c.weights j) ((c.embedding j).comp (L j i))) := by
    have (i : ι) : IsImmersion (L j i).rot.hom := hImmL j i
    exact dihedralImmersedObject_finite_partition (c.weights j) (c.embedding j) (P j) (L j) (hLpart j)
  rw [geometricPreimage_eq_presentation X c]
  have hd (i : ι) : geometricPreimage (Y i) =
      ∑ j, DihedralConstructible.cls
        (DihedralConstructible.immersedObject (c.weights j) ((c.embedding j).comp (L j i))) :=
    geometricPreimage_eq_presentation (Y i) (d i)
  change (∑ j, DihedralConstructible.cls
      (DihedralConstructible.immersedObject (c.weights j) (c.embedding j))) = _
  simp_rw [hc, hd]
  exact Finset.sum_comm

theorem geometricPreimage_empty (X : DihedralVariety.Object) (hX : IsEmpty X.rot.scheme) :
    geometricPreimage X = 0 := by
  let Y := fun i : Fin 0 => (Fin.elim0 i : DihedralVariety.Object)
  let p : ∀ i, DihedralVariety.Morphism (Y i) X := fun i => Fin.elim0 i
  have (i : Fin 0) : IsImmersion (p i).rot.hom := Fin.elim0 i
  have hh := geometricPreimage_finite_partition X Y p (fun x => (hX.false x).elim)
  simpa using hh

theorem geometricPreimage_iso {X Y : DihedralVariety.Object} (e : DihedralVariety.Iso X Y) :
    geometricPreimage X = geometricPreimage Y := by
  let P := fun _ : Fin 1 => X
  let p : ∀ i : Fin 1, DihedralVariety.Morphism (P i) Y := fun _ => e.toMorphism
  have hImm : ∀ i : Fin 1, IsImmersion (p i).rot.hom :=
    fun _ => inferInstanceAs (IsImmersion e.rot.iso.hom)
  have hh := @geometricPreimage_finite_partition Y (Fin 1) inferInstance P p hImm (fun y =>
    ⟨0, (Scheme.homeoOfIso e.rot.iso).surjective y, fun _ _ => Subsingleton.elim _ _⟩)
  simpa using hh.symm

theorem geometricPreimage_scissor {X Y Z : DihedralVariety.Object}
    (h : DihedralVariety.ClosedOpen X Y Z) :
    geometricPreimage X = geometricPreimage Y + geometricPreimage Z := by
  rcases h with ⟨i, j, hi, hj, hcomp⟩
  let K : Bool → DihedralVariety.Object := fun | false => Y | true => Z
  let k : ∀ b : Bool, DihedralVariety.Morphism (K b) X := fun | false => i | true => j
  have : ∀ b : Bool, IsImmersion (k b).rot.hom := fun b => by
    cases b
    · exact inferInstanceAs (IsImmersion i.rot.hom)
    · exact inferInstanceAs (IsImmersion j.rot.hom)
  have hh := geometricPreimage_finite_partition X K k (fun x => by
    by_cases hx : x ∈ Set.range i.rot.hom
    · refine ⟨false, hx, fun b hb => ?_⟩
      cases b
      · rfl
      · have hb' : x ∈ Set.range j.rot.hom := hb
        rw [hcomp] at hb'
        exact False.elim (hb' hx)
    · have hy : x ∈ Set.range j.rot.hom := hcomp.superset hx
      refine ⟨true, hy, fun b hb => ?_⟩
      cases b
      · exact False.elim (hx hb)
      · rfl)
  simpa [K, add_comm] using hh

theorem geometricPreimage_pointObject : geometricPreimage DihedralVariety.pointObject = 1 := by
  let U := DihedralVariety.diagonalObject (Fin.elim0 : Fin 0 → ℚ)
  have : IsIso U.rot.toC := rationalAffineObject_zero_toC_isIso
  have hiso : geometricPreimage DihedralVariety.pointObject = geometricPreimage U :=
    (geometricPreimage_iso (DihedralVariety.isoPointOfIsIso U)).symm
  rw [hiso]
  let f := DihedralVariety.Morphism.id U
  have : IsImmersion f.rot.hom := inferInstanceAs (IsImmersion (𝟙 U.rot.scheme))
  let A := DihedralConstructible.immersedObject (Fin.elim0 : Fin 0 → ℚ) f
  have hA : A.rot.domain = Set.univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨complexTupleSpectrumPoint x, rfl⟩⟩
  have hc : DihedralConstructible.cls A = 1 :=
    (DihedralConstructible.setClass_congr (Fin.elim0 : Fin 0 → ℚ) A.rot.domain Set.univ
      A.rot.definable A.rot.invariant A.real
      DihedralConstructible.unit.rot.definable DihedralConstructible.unit.rot.invariant
      DihedralConstructible.unit.real hA).trans DihedralConstructible.cls_unit
  exact (geometricPreimage_of_immersion (Fin.elim0 : Fin 0 → ℚ) f).trans hc

theorem geometricPreimage_product (X Y : DihedralVariety.Object) :
    geometricPreimage (DihedralVariety.product X Y) =
      geometricPreimage X * geometricPreimage Y := by
  obtain ⟨c⟩ := DihedralVariety.finite_diagonal_presentation X
  obtain ⟨d⟩ := DihedralVariety.finite_diagonal_presentation Y
  let _ := c.presentation.finite
  let _ := d.presentation.finite
  have (i : c.presentation.index) := c.presentation.immersion i
  have (j : d.presentation.index) := d.presentation.immersion j
  have (i : c.presentation.index) : IsImmersion (c.embedding i).rot.hom := c.immersion i
  have (j : d.presentation.index) : IsImmersion (d.embedding j).rot.hom := d.immersion j
  let Q := fun a : c.presentation.index × d.presentation.index =>
    DihedralVariety.product (c.presentation.piece a.1) (d.presentation.piece a.2)
  let p := fun a : c.presentation.index × d.presentation.index =>
    DihedralVariety.productMap (c.presentation.inclusion a.1) (d.presentation.inclusion a.2)
  have hpart (z : (DihedralVariety.product X Y).rot.scheme) :
      ∃! a : c.presentation.index × d.presentation.index, z ∈ Set.range (p a).rot.hom := by
    have he (a : c.presentation.index × d.presentation.index) : z ∈ Set.range (p a).rot.hom ↔
        (DihedralVariety.productFst X Y).rot.hom z ∈ Set.range (c.presentation.inclusion a.1).rot.hom ∧
          (DihedralVariety.productSnd X Y).rot.hom z ∈ Set.range (d.presentation.inclusion a.2).rot.hom := by
      rw [DihedralVariety.productMap_range]
      rfl
    obtain ⟨i, hi, hui⟩ :=
      (c.presentation.partition ((DihedralVariety.productFst X Y).rot.hom z)).mp (Set.mem_univ _)
    obtain ⟨j, hj, huj⟩ :=
      (d.presentation.partition ((DihedralVariety.productSnd X Y).rot.hom z)).mp (Set.mem_univ _)
    refine ⟨(i, j), (he (i, j)).mpr ⟨hi, hj⟩, fun a ha => ?_⟩
    have hh := (he a).mp ha
    exact Prod.ext (hui a.1 hh.1) (huj a.2 hh.2)
  let cP : DihedralVariety.DiagonalPresentation (DihedralVariety.product X Y) :=
    { presentation :=
        { index := c.presentation.index × d.presentation.index
          finite := inferInstance
          piece := Q
          inclusion := p
          immersion := fun a => DihedralVariety.productMap_immersion _ _
          contained := fun _ => Set.subset_univ _
          partition := fun z => ⟨fun _ => hpart z, fun _ => Set.mem_univ _⟩ }
      arity := fun a => c.arity a.1 + d.arity a.2
      weights := fun a => Fin.append (c.weights a.1) (d.weights a.2)
      embedding := fun a =>
        DihedralVariety.diagonalProductMap (c.weights a.1) (d.weights a.2)
          (c.embedding a.1) (d.embedding a.2)
      immersion := fun a => DihedralVariety.diagonalProductMap_immersion _ _ _ _ }
  have : ∀ a : c.presentation.index × d.presentation.index,
      IsImmersion (DihedralVariety.diagonalProductMap (c.weights a.1) (d.weights a.2)
        (c.embedding a.1) (d.embedding a.2)).rot.hom := cP.immersion
  rw [geometricPreimage_eq_presentation (DihedralVariety.product X Y) cP,
    geometricPreimage_eq_presentation X c, geometricPreimage_eq_presentation Y d]
  change (∑ a : c.presentation.index × d.presentation.index,
      DihedralConstructible.cls (DihedralConstructible.immersedObject
        (Fin.append (c.weights a.1) (d.weights a.2))
        (DihedralVariety.diagonalProductMap (c.weights a.1) (d.weights a.2)
          (c.embedding a.1) (d.embedding a.2)))) =
    (∑ i, DihedralConstructible.cls
        (DihedralConstructible.immersedObject (c.weights i) (c.embedding i))) *
      (∑ j, DihedralConstructible.cls
        (DihedralConstructible.immersedObject (d.weights j) (d.embedding j)))
  have hterm (a : c.presentation.index × d.presentation.index) :
      DihedralConstructible.cls (DihedralConstructible.immersedObject
          (Fin.append (c.weights a.1) (d.weights a.2))
          (DihedralVariety.diagonalProductMap (c.weights a.1) (d.weights a.2)
            (c.embedding a.1) (d.embedding a.2))) =
        DihedralConstructible.cls
            (DihedralConstructible.immersedObject (c.weights a.1) (c.embedding a.1)) *
          DihedralConstructible.cls
            (DihedralConstructible.immersedObject (d.weights a.2) (d.embedding a.2)) :=
    dihedralImmersedProduct_coordinate_class (c.weights a.1) (d.weights a.2)
      (c.embedding a.1) (d.embedding a.2)
  simp_rw [hterm]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- The scissor-multiplicative dihedral variety invariant valued in `DihedralConstructible.Raw`
given by `geometricPreimage`. -/
def constructibleInvariant : DihedralVariety.Invariant DihedralConstructible.Raw where
  toFun := geometricPreimage
  iso e := geometricPreimage_iso e
  empty := geometricPreimage_empty DihedralVariety.emptyObject DihedralVariety.emptyObject_isEmpty
  unit := geometricPreimage_pointObject
  product := geometricPreimage_product
  scissor h := geometricPreimage_scissor h

end Theta.RawRealGeometricComparison

/-- The inverse geometric comparison ring homomorphism from `DihedralVariety.Raw`
(`K^{♭, δ̂} Var_ℝ`) to `DihedralConstructible.Raw`. -/
def toConstructibleRing : DihedralVariety.Raw →+* DihedralConstructible.Raw :=
  DihedralVariety.lift Theta.RawRealGeometricComparison.constructibleInvariant

@[simp]
theorem toConstructibleRing_cls (X : DihedralVariety.Object) :
    toConstructibleRing (DihedralVariety.cls X) = geometricPreimage X :=
  DihedralVariety.lift_cls Theta.RawRealGeometricComparison.constructibleInvariant X

/-! ### Second generator identity, raw geometric equivalence, and complex compatibility -/

/-- Second generator identity: applying `toConstructibleRing` to `geometricValue X` recovers
`DihedralConstructible.cls X`. -/
theorem toConstructibleRing_value (X : DihedralConstructible.Object) :
    toConstructibleRing (DihedralConstructible.geometricValue X) =
      DihedralConstructible.cls X := by
  let c := Classical.choice (DihedralVariety.invariant_constructible_immersed_presentation
    (DihedralVariety.diagonalObject X.rot.weights)
    (complexSpectrumExtension X.rot.domain X.rot.definable)
    (complexSpectrumExtension_constructible _ _)
    (Theta.ConstructibleClasses.complexSpectrumExtension_dihedral_invariant
      _ _ _ X.rot.invariant X.real))
  let _ := c.finite
  have (i : c.index) := c.immersion i
  have hC : DihedralConstructible.geometricValue X = c.value :=
    DihedralVariety.constructibleClass_eq_presentation _ _ _ _ c
  rw [hC]
  change toConstructibleRing (∑ i, DihedralVariety.cls (c.piece i)) = _
  rw [map_sum]
  simp only [toConstructibleRing_cls]
  have hi (i : c.index) : geometricPreimage (c.piece i) =
      DihedralConstructible.cls
        (DihedralConstructible.immersedObject X.rot.weights (c.inclusion i)) :=
    geometricPreimage_of_immersion X.rot.weights (c.inclusion i)
  simp_rw [hi]
  exact (Theta.RawRealGeometricComparison.dihedralObject_presentation_partition X c).symm

theorem toVarietyRing_comp_toConstructibleRing :
    toVarietyRing.comp toConstructibleRing = RingHom.id DihedralVariety.Raw := by
  apply DihedralVariety.hom_ext
  intro X
  change toVarietyRing (toConstructibleRing (DihedralVariety.cls X)) = DihedralVariety.cls X
  rw [toConstructibleRing_cls]
  exact toVarietyRing_preimage X

theorem toConstructibleRing_comp_toVarietyRing :
    toConstructibleRing.comp toVarietyRing = RingHom.id DihedralConstructible.Raw := by
  apply DihedralConstructible.hom_ext
  intro X
  change toConstructibleRing (toVarietyRing (DihedralConstructible.cls X)) =
    DihedralConstructible.cls X
  rw [toVarietyRing_cls]
  exact toConstructibleRing_value X

/-- The raw real geometric comparison ring isomorphism
`DihedralConstructible.Raw ≃+* DihedralVariety.Raw` between the raw Grothendieck ring of dihedral
constructible sets and `K^{♭, δ̂} Var_ℝ`.

This is the second raw isomorphism in the chain realizing the homomorphism
`Θ : !K RES → K^{δ̂} Var_ℝ` of Section 3.3 of *Motivic integration and Milnor fiber*
(before imposing the value-line / linear-action reduction ideals). -/
def rawRealGeometricComparison : DihedralConstructible.Raw ≃+* DihedralVariety.Raw :=
  RingEquiv.ofRingHom toVarietyRing toConstructibleRing
    toVarietyRing_comp_toConstructibleRing toConstructibleRing_comp_toVarietyRing

@[simp]
theorem rawRealGeometricComparison_toRingHom :
    rawRealGeometricComparison.toRingHom = toVarietyRing := rfl

@[simp]
theorem rawRealGeometricComparison_symm_toRingHom :
    rawRealGeometricComparison.symm.toRingHom = toConstructibleRing := rfl

/-- Compatibility of the raw real geometric comparison with the complex comparison
`DiagonalConstructible.rawGeometricComparison` after forgetting the real structure. -/
theorem geometric_forgetReal :
    forgetRealRaw.comp toVarietyRing =
      DiagonalConstructible.rawGeometricComparison.toRingHom.comp
        DihedralConstructible.forgetReal := by
  apply DihedralConstructible.hom_ext
  intro X
  change forgetRealRaw (toVarietyRing (DihedralConstructible.cls X)) =
    DiagonalConstructible.toVarietyRing
      (DihedralConstructible.forgetReal (DihedralConstructible.cls X))
  rw [toVarietyRing_cls, DihedralConstructible.forgetReal_cls,
    DiagonalConstructible.toVarietyRing_objectClass]
  exact DihedralConstructible.forgetRealRaw_geometricValue X

/-- Compatibility of the inverse comparison `toConstructibleRing` with
`DiagonalConstructible.rawGeometricComparison.symm` after forgetting the real structure. -/
theorem geometric_forgetReal_symm :
    DihedralConstructible.forgetReal.comp toConstructibleRing =
      DiagonalConstructible.rawGeometricComparison.symm.toRingHom.comp forgetRealRaw := by
  apply DihedralVariety.hom_ext
  intro X
  have h := congrArg (fun f : DihedralConstructible.Raw →+* EquivariantVariety.Ring =>
    f (toConstructibleRing (DihedralVariety.cls X))) geometric_forgetReal
  simp only [RingHom.comp_apply] at h
  have hvt : toVarietyRing (toConstructibleRing (DihedralVariety.cls X)) =
      DihedralVariety.cls X :=
    RingHom.congr_fun toVarietyRing_comp_toConstructibleRing (DihedralVariety.cls X)
  rw [hvt] at h
  have h2 := congrArg DiagonalConstructible.rawGeometricComparison.symm h
  change DiagonalConstructible.rawGeometricComparison.symm
      (forgetRealRaw (DihedralVariety.cls X)) =
    DiagonalConstructible.rawGeometricComparison.symm
      (DiagonalConstructible.rawGeometricComparison
        (DihedralConstructible.forgetReal (toConstructibleRing (DihedralVariety.cls X)))) at h2
  rw [RingEquiv.symm_apply_apply] at h2
  exact h2.symm

/-! ### Composite raw real comparison `RealRawRES ≃+* DihedralVariety.Raw` -/

/-- The composite raw real ring isomorphism `RealRawRES ≃+* DihedralVariety.Raw`
(`K^{♭, δ̂} Var_ℝ`) obtained by composing `rawRealRESComparison` and `rawRealGeometricComparison`. -/
def rawRealVarietyComparison : RealRawRES ≃+* DihedralVariety.Raw :=
  rawRealRESComparison.trans rawRealGeometricComparison

theorem rawRealVarietyComparison_apply (x : RealRawRES) :
    rawRealVarietyComparison x = toVarietyRing (frameHom x) := rfl

section ComplexVarietyCompatibility

open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section4

local instance rawRealVarietyComparisonStructure : LRV.Structure Carrier := canonicalInterpret
local instance rawRealVarietyComparisonModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-- Compatibility of the composite raw real comparison `RealRawRES ≃+* DihedralVariety.Raw` with
the complex comparison `PuiseuxOriginal.rawVarietyComparison` after forgetting the real structure
and enlarging the ground from `ℝ((t))` to `ℂ((t))`. -/
theorem rawRealVarietyComparison_forgetReal :
    forgetRealRaw.comp rawRealVarietyComparison.toRingHom =
      PuiseuxOriginal.rawVarietyComparison.toRingHom.comp enlargeRawRES := by
  change forgetRealRaw.comp (toVarietyRing.comp frameHom) =
    (DiagonalConstructible.rawGeometricComparison.toRingHom.comp
      PuiseuxOriginal.rawRESComparison.toRingHom).comp enlargeRawRES
  rw [← RingHom.comp_assoc, geometric_forgetReal, RingHom.comp_assoc, frame_forgetReal,
    ← RingHom.comp_assoc]

end ComplexVarietyCompatibility

end MotivicMilnor.Section3
