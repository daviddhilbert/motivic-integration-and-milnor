import MilnorSection3.Poincare.SmoothProjectiveAffineTube
import MilnorSection3.Theta.RealPoints

/-!
# Residue charts for Lemma 3.26

A polynomial chart on a constructible locus determines a labeled residue
object. At weight zero its equivariant realization has trivial rotation;
an immersion identifies the class with that of the corresponding real
subvariety.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

open Classical AlgebraicGeometry CategoryTheory
open FirstOrder FirstOrder.Language
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.SmoothProjectiveResidueChart

open RealConstructible (AlgFormula)
open SmoothProjectiveResidue
open Theta.RealPoints
open Variety.RealPointComparison (affineSpace)

local notation "A" => DiamondIntegral.Section8.Closed.ambient
local notation "G" => closedRealLaurentKummerGround
local notation "P" => closedRealLaurentKummerGround.toPaperGround
private abbrev Residue := ModelResidue DiamondIntegral.Section8.Closed.ambient.N
local notation "κ" => Residue

attribute [local instance] ambientResidueFieldAlgebra

variable {m n : ℕ}

/-- The subset of the ambient residue field given by a real polynomial formula. -/
def domain (φ : AlgFormula ℝ m) : Set (Fin m → κ) :=
  KummerReal.liftRealFormulaSet (ringFormula φ)

theorem mem_domain (φ : AlgFormula ℝ m) (x : Fin m → κ) :
    x ∈ domain φ ↔ φ.holdsIn x :=
  Set.ext_iff.mp (SmoothProjectiveAffineTube.liftRingFormula_eq φ) x

private def graphFormula (φ : AlgFormula ℝ m) (p : Fin n → MvPolynomial (Fin m) ℝ) :
    AlgFormula ℝ (m + n) :=
  (φ.rename (Fin.castAdd n)).and (AlgFormula.conjList (List.ofFn fun j =>
    AlgFormula.zero (MvPolynomial.X (Fin.natAdd m j) -
      MvPolynomial.rename (Fin.castAdd n) (p j))))

private theorem holdsIn_graphFormula (φ : AlgFormula ℝ m) (p : Fin n → MvPolynomial (Fin m) ℝ)
    (z : Fin (m + n) → κ) :
    (graphFormula φ p).holdsIn z ↔
      φ.holdsIn (z ∘ Fin.castAdd n) ∧
        z ∘ Fin.natAdd m = fun j => MvPolynomial.aeval (z ∘ Fin.castAdd n) (p j) := by
  rw [graphFormula, AlgFormula.holdsIn_and, PuiseuxVarieties.holdsIn_rename,
    PuiseuxVarieties.Chart.holdsIn_conjList]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    AlgFormula.holdsIn_zero, map_sub, MvPolynomial.aeval_X, sub_eq_zero, funext_iff,
    MvPolynomial.aeval_rename, Function.comp_apply]

/-- A polynomial map with finite fibers and nonzero values on a residue
stratum gives the degree-`n` residue object used in **Lemma 3.26**. -/
def data (φ : AlgFormula ℝ m) (p : Fin n → MvPolynomial (Fin m) ℝ)
    (finite : ∀ y, {x : domain φ | (fun j => MvPolynomial.aeval x.val (p j)) = y}.Finite)
    (nonzero : ∀ (x : domain φ) j, MvPolynomial.aeval x.val (p j) ≠ 0) : Data m n where
  domain := domain φ
  domain_definable := KummerReal.liftRealFormulaSet_definable _
  value x j := MvPolynomial.aeval x.val (p j)
  graph_definable := by
    have h : Set.range (fun x : domain φ => Fin.append x.val
        (fun j => MvPolynomial.aeval x.val (p j))) = domain (graphFormula φ p) := by
      ext z
      rw [mem_domain, holdsIn_graphFormula]
      constructor
      · rintro ⟨x, rfl⟩
        have hx := (mem_domain φ x.val).mp x.property
        constructor
        · simpa [Function.comp_def] using hx
        · funext j
          simp [Function.comp_def]
      · rintro ⟨hz, hp⟩
        refine ⟨⟨z ∘ Fin.castAdd n, (mem_domain φ _).mpr hz⟩, ?_⟩
        change Fin.append (z ∘ Fin.castAdd n)
          (fun j => MvPolynomial.aeval (z ∘ Fin.castAdd n) (p j)) = z
        rw [← hp]
        exact Fin.append_castAdd_natAdd
    rw [h]
    exact KummerReal.liftRealFormulaSet_definable _
  finite := finite
  nonzero := nonzero

/-- The zero-weight residue realization in **Lemma 3.26** for an immersed
stratum presented by a Boolean polynomial formula in affine space. In Lean
the range equality is stated on the prime spectrum so that it determines
the equivariant constructible class directly. -/
theorem theta_of_immersion (D : Data m n) (φ : AlgFormula ℝ m)
    (hD : D.domain = domain φ) {Z : Variety.Object ℝ}
    (i : Variety.Morphism Z (affineSpace ℝ m)) [IsImmersion i.hom]
    (hi : Set.range i.hom = φ.spectrumLocus) :
    Theta (retractionBOnQuotient P
        (Ideal.Quotient.mk (ispIdeal P) (of (gammaGroundRVSemiringClass D.object.obj)))) =
      DihedralVariety.clsK (DihedralVariety.trivialAction (complexify Z)) := by
  rw [SmoothProjectiveIntegral.retraction_res, Theta_frame D.object 1 (fun _ => 0) D.support]
  let q : Fin m → ℚ := fun _ => ((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℕ)
  have hq : q = fun _ => 0 := by funext j; simp [q]
  have he : ∀ (r : Fin m → ℚ), r = (fun _ => 0) →
      ∃ e : DihedralVariety.Iso (DihedralVariety.diagonalObject r)
        (DihedralVariety.affineTrivial m),
      e.symm.rot.iso.hom = 𝟙 (Spec (.of (MvPolynomial (Fin m) ℂ))) := by
    intro r hr
    subst r
    exact ⟨DihedralVariety.diagonalObjectZeroIso m, rfl⟩
  obtain ⟨e, he⟩ := he q hq
  let f := e.symm.toMorphism.comp (DihedralVariety.trivialMorphism
    ((complexifyAffineIso m).toMorphism.comp (complexifyMap i)))
  have hf : f.rot.hom = (complexifyMap i).hom.hom ≫ (complexifyAffineIso m).iso.hom := by
    change ((complexifyMap i).hom.hom ≫ (complexifyAffineIso m).iso.hom) ≫ e.symm.rot.iso.hom = _
    rw [he]
    exact Category.comp_id _
  have : IsImmersion f.rot.hom := by
    rw [hf]
    let := complexifyMap_isImmersion i
    infer_instance
  let C := kummerCoordComplexImage 1 (fun _ => 0) D.object.obj.domain.carrier
  have hC (x : Fin m → ℂ) : x ∈ C ↔ φ.holdsIn x := by
    change x ∈ kummerCoordComplexImage 1 (fun _ => 0) D.object.obj.domain.carrier ↔ _
    rw [D.complexDomain, Set.mem_ofPred_eq, hD, domain,
      KummerReal.liftRealFormulaSet_complex_iff, ringFormula_realize_complex]
  have hrange : Set.range f.rot.hom =
      complexSpectrumExtension C (kummerCoordComplexImage_definable 1 (fun _ => 0) D.object.obj.domain) := by
    rw [Theta.RealPoints.complexSpectrumExtension_eq_preimage_spectrumLocus _ _ φ hC, hf]
    ext z
    have hpt : (complexifyAffineIso m).iso.inv z ∈ Set.range (complexifyMap i).hom.hom ↔
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) Complex.ofRealHom))) z ∈
          φ.spectrumLocus := by
      rw [complexifyMap_range, Set.mem_preimage, ← hi]
      exact Iff.of_eq (congrArg (fun a => a z ∈ Set.range i.hom)
        (complexifyAffineIso_inv_comp_fst m))
    change (∃ w, ((complexifyMap i).hom.hom ≫ (complexifyAffineIso m).iso.hom) w = z) ↔
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin m) Complex.ofRealHom))) z ∈
        φ.spectrumLocus
    refine Iff.trans ?_ hpt
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      change _ = ((complexifyMap i).hom.hom ≫ (complexifyAffineIso m).iso.hom ≫
        (complexifyAffineIso m).iso.inv) w
      rw [(complexifyAffineIso m).iso.hom_inv_id, Category.comp_id]
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have h := congrArg (fun x => (complexifyAffineIso m).iso.hom x) hw
      change ((complexifyMap i).hom.hom ≫ (complexifyAffineIso m).iso.hom) w =
        (((complexifyAffineIso m).iso.inv ≫ (complexifyAffineIso m).iso.hom) z) at h
      rw [(complexifyAffineIso m).iso.inv_hom_id] at h
      exact h
  apply congrArg qDelta
  rw [← DihedralVariety.constructibleClass_of_immersion f]
  exact DihedralVariety.constructibleClass_set_congr _ _ _ _ _ _ _ hrange.symm

end MotivicMilnor.Section3.SmoothProjectiveResidueChart
