import MilnorSection2.Integral
import FubiniTheorems.Fubini.NativeVFPolynomialMaps
import IntegrationSection3ACVF.ResidueReductionSyntax
import Section4.VFRealFibres

/-!
# Section 3 · Definable reduction in affine coordinates

The reduction used in Lemma 3.26 is a definable map on integral affine tuples after coding
the residue coordinates in RV. Pulling a constructible condition back through this map
gives the definable domains over the pieces of a residue-field chart partition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section5
open IntegrationInACVF.Section3ACVF

namespace MotivicMilnor.Section3.SmoothProjectiveReduction

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
variable {hc : CanonicalStructure.IsCanonical (M := M)} {B : Base (M := M)}
variable {n : ℕ}

/-- The coordinatewise reduction graph in Lemma 3.26, using RV codes for residue points. -/
def reductionGraph (n : ℕ) :
    Set ((Fin n → VFType (M := M)) × (Fin n → CanonicalRV.RVSort M)) :=
  {z | ∃ x : Fin n → (Values.presentationValuation (M := M)).valuationSubring,
    (fun i => (x i).val) = z.1 ∧
      (fun i => residueRV (IsLocalRing.residue _ (x i))) = z.2}

theorem reductionGraph_definable (B : Base (M := M)) (n : ℕ) :
    GammaGroundDefinable hc B (rawMixedSpace (M := M) n n) (reductionGraph n) := by
  apply GammaGroundDefinable.of_real
  change (B.real : Set M).Definable LRV
    (((rawVFSpace n).prod (rawRVSpace n)).preimage (reductionGraph n))
  let coordinate (i : Fin n) :=
    fun z : Fin n ⊕ Fin n → M => z ∘ (![Sum.inl i, Sum.inr i] : Fin 2 → Fin n ⊕ Fin n)
  have he : ((rawVFSpace (M := M) n).prod (rawRVSpace n)).preimage (reductionGraph n) =
      ⋂ i, coordinate i ⁻¹' ResidueReductionSyntax.rawGraph := by
    ext z
    change (∃ hz : z ∈ ((rawVFSpace (M := M) n).prod (rawRVSpace n)).domain,
      ((rawVFSpace n).prod (rawRVSpace n)).decode ⟨z, hz⟩ ∈ reductionGraph n) ↔ _
    simp only [Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨hz, x, h₁, h₂⟩ i
      apply (ResidueReductionSyntax.rawGraph_iff _).mpr
      refine ⟨x i, ?_, ?_⟩
      · exact (congrArg Subtype.val (congrFun h₁ i)).trans
          (congrFun (vfValues_decode ⟨z ∘ Sum.inl, hz.1⟩) i)
      · exact (congrArg Subtype.val (congrFun h₂ i)).trans
          (congrFun (rvValues_decode ⟨z ∘ Sum.inr, hz.2⟩) i)
    · intro h
      choose x hx hy using fun i =>
        (ResidueReductionSyntax.rawGraph_iff (coordinate i z)).mp (h i)
      let h₁ : z ∘ Sum.inl ∈ (rawVFSpace (M := M) n).domain :=
        ⟨fun i => (x i).val, funext hx⟩
      let h₂ : z ∘ Sum.inr ∈ (rawRVSpace (M := M) n).domain :=
        ⟨fun i => residueRV (IsLocalRing.residue _ (x i)), funext hy⟩
      refine ⟨⟨h₁, h₂⟩, x, ?_, ?_⟩
      · funext i
        exact Subtype.ext ((hx i).trans (congrFun (vfValues_decode ⟨_, h₁⟩) i).symm)
      · funext i
        exact Subtype.ext ((hy i).trans (congrFun (rvValues_decode ⟨_, h₂⟩) i).symm)
  rw [he]
  exact Set.definable_iInter_of_finite (fun i : Fin n =>
    (ResidueReductionSyntax.rawGraph_definable (B.real : Set M)).preimage_comp
      (![Sum.inl i, Sum.inr i] : Fin 2 → Fin n ⊕ Fin n))

/-- The integral affine domain on which reduction in Lemma 3.26 is defined. -/
def integralDomain (hc : CanonicalStructure.IsCanonical (M := M)) (B : Base (M := M))
    (n : ℕ) : GammaGroundDefSet hc B (rawVFSpace (M := M) n) where
  carrier := {x | ∀ i, x i ∈ (Values.presentationValuation (M := M)).valuationSubring}
  definable := by
    apply ((reductionGraph_definable (hc := hc) B n).image
      (universalProductFst (rawVFSpace n) (rawRVSpace n) B.real)).congr
    intro v
    constructor
    · rintro ⟨⟨v, _⟩, ⟨x, h₁, _⟩, rfl⟩ i
      change v i ∈ _
      have hi : (x i).val = v i := congrFun h₁ i
      exact hi ▸ (x i).property
    · intro h
      let x : Fin n → (Values.presentationValuation (M := M)).valuationSubring :=
        fun i => ⟨v i, h i⟩
      exact ⟨(v, fun i => residueRV (IsLocalRing.residue _ (x i))), ⟨x, rfl, rfl⟩, rfl⟩

/-- Definable reduction of integral tuples, as used in the affine-chart argument of Lemma 3.26. -/
def reduceTuple (hc : CanonicalStructure.IsCanonical (M := M)) (B : Base (M := M))
    (n : ℕ) :
    GammaGroundMap (integralDomain hc B n) (GammaGroundDefSet.univ hc B (rawRVSpace (M := M) n)) where
  toFun x := ⟨fun i => residueRV (IsLocalRing.residue _ ⟨x.val i, x.property i⟩), Set.mem_univ _⟩
  graph_definable := by
    apply (reductionGraph_definable (hc := hc) B n).congr
    rintro ⟨x, y⟩
    constructor
    · rintro ⟨u, rfl, rfl⟩
      exact ⟨⟨fun i => (u i).val, fun i => (u i).property⟩, rfl, rfl⟩
    · rintro ⟨u, rfl, rfl⟩
      exact ⟨fun i => ⟨u.val i, u.property i⟩, rfl, rfl⟩

@[simp] theorem reduceTuple_apply (x : integralDomain hc B n) (i : Fin n) :
    (reduceTuple hc B n x).val i =
      residueRV (IsLocalRing.residue _ ⟨x.val i, x.property i⟩) := rfl

/-- Integral tuples reducing to a chosen definable residue piece, as in Lemma 3.26. -/
def reductionPreimage (D : GammaGroundDefSet hc B (rawRVSpace (M := M) n)) :
    GammaGroundDefSet hc B (rawVFSpace (M := M) n) :=
  (reduceTuple hc B n).preimage D

/-- The integral points of an affine locus reducing to a chosen residue piece in Lemma 3.26.
The ambient affine locus can be the common zero locus of the equations of the chart. -/
def affineTube (D : GammaGroundDefSet hc B (rawMixedSpace (M := M) n 0))
    (R : GammaGroundDefSet hc B (rawRVSpace (M := M) n)) :
    GammaGroundFiniteVFObject hc B where
  vfArity := n
  rvArity := 0
  domain := D.inter
    ⟨{q | q.1 ∈ (reductionPreimage R).carrier}, (reductionPreimage R).definable.preimage
      (universalProductFst (rawVFSpace n) (rawRVSpace 0) B.real)⟩
  finite _ := Set.toFinite _

/-- The reduction map on an affine tube of Lemma 3.26 lands in the chosen residue piece. -/
def affineTubeReduction (D : GammaGroundDefSet hc B (rawMixedSpace (M := M) n 0))
    (R : GammaGroundDefSet hc B (rawRVSpace (M := M) n)) :
    GammaGroundMap (affineTube D R).domain R := by
  let coordinates : GammaGroundMap (affineTube D R).domain (integralDomain hc B n) :=
    GammaGroundMap.ofGlobal _ _ (universalProductFst (rawVFSpace n) (rawRVSpace 0) B.real)
      (fun x => (reduceTuple hc B n).preimage_subset _ x.property.2)
  apply ((reduceTuple hc B n).comp coordinates).corestrict
  intro x
  obtain ⟨y, hy, hR⟩ := x.property.2
  change (reduceTuple hc B n (coordinates x)).val ∈ R.carrier
  have hxy : coordinates x = y := Subtype.ext hy.symm
  exact hxy.symm ▸ hR

/-- The definable reduction on an affine tube applies the residue map coordinatewise. -/
theorem affineTubeReduction_apply (D : GammaGroundDefSet hc B (rawMixedSpace (M := M) n 0))
    (R : GammaGroundDefSet hc B (rawRVSpace (M := M) n)) (x : (affineTube D R).domain) (i : Fin n) :
    (affineTubeReduction D R x).val i =
      residueRV (IsLocalRing.residue _ ⟨x.val.1 i,
        (reduceTuple hc B n).preimage_subset _ x.property.2 i⟩) := rfl

/-- The translated coordinates of Lemma 3.26 are definable when written as polynomials on an
affine chart. This is the chart map into the valued-field factor of an RV lift. -/
def polynomialChart (D : GammaGroundDefSet hc B (rawMixedSpace (M := M) n 0)) {d : ℕ}
    (p : Fin d → MvPolynomial (Fin n) (VFType (M := M)))
    (hp : ∀ i a, ((p i).coeff a).val ∈ B.real) :
    GammaGroundMap D (GammaGroundDefSet.univ hc B (rawVFSpace (M := M) d)) :=
  (GammaGroundMap.ofGlobal _ _ (universalProductFst (rawVFSpace d) (rawRVSpace 0) B.real)
    (fun _ => Set.mem_univ _)).comp (nativeVFPolynomialMap D p hp)

theorem polynomialChart_apply (D : GammaGroundDefSet hc B (rawMixedSpace (M := M) n 0)) {d : ℕ}
    (p : Fin d → MvPolynomial (Fin n) (VFType (M := M)))
    (hp : ∀ i a, ((p i).coeff a).val ∈ B.real) (x : D) :
    (polynomialChart D p hp x).val = fun i => MvPolynomial.eval x.val.1 (p i) := rfl

end MotivicMilnor.Section3.SmoothProjectiveReduction
