import MilnorSection3.Zeta.RealLattice
import MilnorSection3.Zeta.RealConstantLift

/-!
# Section 3 · A special covariant lift over the real Laurent ground

The proof of Lemma 3.15 uses a special covariant bijection to the literal lift of a
doubly bounded RV object. Forey–Yin's lifting theorem over VF-generated parameters
provides the chain on the real ground, including in degree zero. We retain the chain
together with its measured morphism and identify the representative of the diamond integral
given by this particular lift.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section6 DiamondIntegral.Section6.DiamondCategory
open DiamondIntegral.Section6.DiamondLift DiamondIntegral.Section6.DiamondSurjectivity
open DiamondIntegral.Section6.DiamondTransport
open DiamondIntegral.Section7 DiamondIntegral.Section7.ChartOfMeasured
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open MotivicMilnor.Section2 MotivicMilnor.Section2.Bounded

namespace MotivicMilnor.Section3

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround

namespace RealLift

/-- The paper's properness conditions give a proper invariant object on the ambient model.
Lattice-valued radii are definable over the ground because they are rational powers of v(t). -/
theorem properInvariant_of_cutoff {n l : ℕ}
    (A : DefSet (rawMixedSpace (M := (C).N) n l) ((P).S : Set (C).N))
    (m : ℕ+) (β : Fin n → Values.Gamma (M := (C).N))
    (hβ : ∀ i, InLattice (uniformizerValue C) m (β i))
    (hVF : ∀ p ∈ A.carrier, ∀ i, (1 : Values.Gamma (M := (C).N)).val ≤ vfValue (p.1 i))
    (hRV : RVSupportDoublyBounded A.carrier)
    (hInv : ∀ t, AlphaInvariant β (vfFibre A.carrier t)) :
    ProperInvariant ((P).S : Set (C).N) A.carrier := by
  refine ⟨A.definable, ⟨1, hVF⟩, hRV, fun t => ⟨β, ?_, hInv t⟩⟩
  intro i
  obtain ⟨z, hz⟩ := eq_qpow_of_inLattice m.ne_zero (hβ i)
  have hi : GammaDefinableClosureAtBase (P).B_Γ (β i) := by
    rw [hz]
    exact RealLattice.qpow_definable C _
  exact ((gammaDefinable_BT_iff_raw P (β i)).mp
    ((gammaDefinable_B_Γ_iff_BT P (β i)).mp hi)).mono Set.subset_union_left

/-- The object `(A,0)` has the multiplicative constant form `1`. -/
def zeroFormObject {n l : ℕ}
    (A : DefSet (rawMixedSpace (M := (C).N) n l) ((P).S : Set (C).N))
    (hA : ProperInvariant ((P).S : Set (C).N) A.carrier)
    (hfin : ∀ x : Fin n → VF (C).N, {u | (x, u) ∈ A.carrier}.Finite) :
    DiamondVFObject P n where
  labels := l
  carrier := A
  form := gammaOneMap (P).hc A
  proper := hA
  formCovariant t := by
    obtain ⟨α, hα, _⟩ := hA.radii t
    exact ⟨α, hα, fun _ _ _ _ _ => rfl⟩
  finiteRV := hfin

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

/-- Retain the special chain in the measure-preserving lifting theorem. -/
theorem exists_liftData (Q : PaperGround M) {n : ℕ} (A : DiamondVFObject Q n) :
    let _ := Q.valued
    ∃ ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (Q.S : Set M)),
      (∀ p, (ω p).val = (A.form p).val) ∧
        Nonempty (MeasuredRVLiftData (G := Q.G) A.carrier ω) := by
  let _ := Q.valued
  cases n with
  | zero =>
    obtain ⟨_, _, _, hL⟩ := lemma_6_21_zero_arity (G := Q.G) (k := 1) Q.h00 A.carrier A.proper
      (fun _ => A.carrier) (fun _ => le_rfl) (fun _ => A.proper) A.form
    obtain ⟨L, _, _⟩ := hL 0 A.finiteRV
    exact ⟨_, fun _ => rfl, ⟨L⟩⟩
  | succ n =>
    let ω := gammaFormExtension A.form
    let D : Fin 1 → DefSet (rawMixedSpace (M := M) (n + 1) A.labels) (Q.S : Set M) :=
      fun _ => A.carrier
    have hLevels : ∀ i γ, ProperInvariantGeometry {p | p ∈ (D i).carrier ∧ ω p = γ} := by
      intro i γ
      have e : {p | p ∈ (D i).carrier ∧ ω p = γ} = A.levelSet γ := by
        ext p
        exact ⟨fun ⟨hp, hγ⟩ => ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).symm.trans hγ⟩,
          fun ⟨hp, hγ⟩ => ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).trans hγ⟩⟩
      exact e.symm ▸ A.levelSet_geometry γ
    obtain ⟨_, hL⟩ := lemma_6_21_vfGenerated (G := Q.G) Q.h00 Q.hc
      (GammaQE.gamma_piecewise_rational_affine (M := M)) Q.hκ Q.hs Q.hv Q.S Q.B₀ Q.hsmall
      Q.hΓ Q.hntB A.carrier D (fun _ => le_rfl) (fun _ => A.proper) (fun p hp => ⟨0, hp⟩)
      ω (gammaFormExtension_graph_definable A.form) hLevels
    obtain ⟨L, _, _⟩ := hL 0 A.finiteRV
    exact ⟨_, fun p => gammaFormExtension_at A.form p, ⟨L⟩⟩

/-- All labels of the lift carry the constant form of the source. -/
theorem lift_form_one (Q : PaperGround M) {n : ℕ} (A : DiamondVFObject Q n)
    (hA : ∀ p, gammaMapValue A.form p = 1) :
    let _ := Q.valued
    ∀ {ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (Q.S : Set M))},
      (∀ p, (ω p).val = (A.form p).val) →
      ∀ (D : MeasuredRVLiftData (G := Q.G) A.carrier ω) u,
        gammaMapValue (liftDataObject D).form u = 1 := by
  let _ := Q.valued
  dsimp only
  intro ω hω D u
  obtain ⟨x, hx⟩ := SpecialTransformations.Section4.tupleRV_surjective (D.object.value u)
  let q : rvLift D.object := ⟨(x, u.val), ⟨u, rfl, hx.symm⟩⟩
  obtain ⟨p, hp⟩ := (D.special.bijective Q.h00).surjective q
  have hu : D.labelMap p = u := Subtype.ext ((D.label_eq p).trans (congrArg (fun a => a.val.2) hp))
  change gammaMapValue D.rvForm u = 1
  rw [← hu]
  unfold gammaMapValue
  rw [D.form_preserves p, hω p]
  exact hA p

/-- The literal map of the special chain is a measured diamond morphism. -/
theorem lift_morphism_exact (Q : PaperGround M) {n : ℕ} (A : DiamondVFObject Q n) :
    let _ := Q.valued
    ∀ {ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (Q.S : Set M))},
      (∀ p, (ω p).val = (A.form p).val) →
      ∀ (D : MeasuredRVLiftData (G := Q.G) A.carrier ω)
        (hP : ProperInvariant (Q.S : Set M) (rvLift (liftDataObject D).object).carrier),
        ∃ F : DiamondMorphismRaw Q A (liftObject (liftDataObject D) hP), F.toMap = D.map := by
  let _ := Q.valued
  let _ := Q.charZero
  dsimp only
  intro ω hω D hP
  let lin := GammaQE.gamma_piecewise_rational_affine (M := M)
  let B := liftObject (liftDataObject D) hP
  have hform : ∀ p, gammaMapValue B.form (D.map p) = gammaMapValue A.form p := by
    intro p
    have hlabel : liftLabelMap (liftDataObject D).object (D.map p) = D.labelMap p :=
      Subtype.ext (D.label_eq p).symm
    change gammaMapValue (liftForm (liftDataObject D)) (D.map p) = _
    rw [liftForm_value, hlabel]
    exact (D.form_preserves p).trans (hω p)
  obtain ⟨Y, hXY, hY⟩ := special_objects Q.h00 Q.hc lin Q.hκ Q.hs Q.hv Q.hsmall Q.hΓ D.special
    (ofObject A)
  have hYB : ∀ q, gammaMapValue Y.form q = gammaMapValue B.form q := by
    intro q
    obtain ⟨p, rfl⟩ := (D.special.bijective Q.h00).surjective q
    exact (hY p).trans (hform p).symm
  have hchain : ObjectFactorization Q.G A B D.map := by
    have h := ObjectFactorization.comp hXY
      (ObjectFactorization.step (DiamondTransport.id_step Q.h00 Q.hc lin Q.hκ Q.hs Q.hv
        Q.hsmall Q.hΓ Y (ofObject B) hYB))
    exact (id_comp_map D.map) ▸ h
  refine morphism_of_generic_exact Q (A := A) (B := B) D.map (D.special.bijective Q.h00) hchain fun p hp => ?_
  obtain ⟨J, hJ, hdet⟩ := D.special.unit_derivative_of_independent Q.h00 Q.hc Q.hκ.le Q.hs
    Q.hsmall Q.hv p hp
  refine ⟨J, hJ, ?_⟩
  rw [hdet, hform, div_self']
  exact (map_one Values.vfValueHom).trans (map_one Values.gammaValHom).symm

/-- The bounded chart of the chosen literal lift represents the diamond integral. -/
theorem integral_lift (Q : PaperGround M) {n : ℕ} (A : DiamondVFObject Q n) :
    let _ := Q.valued
    ∀ {ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := M)) (Q.S : Set M))},
      (∀ p, (ω p).val = (A.form p).val) →
      ∀ (D : MeasuredRVLiftData (G := Q.G) A.carrier ω),
        theorem_2_6_diamondIntegral Q (diamondKVFClass Q A) =
          Ideal.Quotient.mk (relativeAnnularIdeal Q) (RVBoundedRing.objectClass
            (objOf Q.hc Q.S (liftDataObject D) (liftDataObject_doublyBounded D))) := by
  let _ := Q.valued
  dsimp only
  intro ω hω D
  let U := liftDataObject D
  have hU := liftDataObject_doublyBounded D
  let a : RVBoundedCharts.BoundedChart Q.BT n := objOf Q.hc Q.S U hU
  have hlin := GammaQE.gamma_piecewise_rational_affine (M := M)
  have hiso := isomorphic_of_liftData Q.h00 Q.hc hlin Q.hκ Q.hs Q.hv Q.hsmall Q.hΓ A hω D
    (measuredRVLift_properInvariant Q.h00 Q.hc Q.hκ Q.hs Q.hv U hU)
  let U' := LiftClasses.dbObj Q.hc Q.h00 Q.hκ Q.hs Q.S Q.hsmall Q.hΓ a
  let e : MeasuredRVIso U U'.1 :=
    (measuredIso_chartOf Q.hc U).symm.comp
      (MeasuredRVBridge.measuredIso Q.hc (StrictCharts.strictIso Q.h00 (chartOf Q.hc U)))
  obtain ⟨F, -⟩ := DiamondLiftHomomorphism.lemma_6_33_diamond (G := Q.G) Q.h00 Q.hc hlin
    Q.hκ Q.hs Q.hv Q.S Q.B₀ Q.hsmall Q.hΓ Q.hntB e hU U'.2 _ _
  have hEquiv := DiamondGroupoid.isomorphic_equivalence (G := Q.G) (S := (Q.S : Set M)) (n := n)
    Q.h00 Q.hc Q.hκ.le Q.hs Q.hsmall Q.hv
  have hChart : Isomorphic Q.G A (Theorem726.liftOf Q.G Q.h00 Q.hc Q.hκ Q.hs Q.hv Q.S Q.hsmall Q.hΓ a) :=
    hEquiv.trans hiso ⟨F⟩
  have he : muBoundedLiftRing Q (RVBoundedRing.objectClass a) = diamondKVFClass Q A := by
    rw [muBoundedLiftRing, Radius.liftRingHom_objectClass]
    exact (DiamondRing.ringClass_iso Q.G Q.hc (Radius.diamondUnit Q) hChart).symm
  rw [← he, theorem_2_6_diamondIntegral_lift]

end RealLift

/-- The special covariant lift used in the proof of Lemma 3.15.

The paper's form `0` is `1` in the multiplicative value group. The lift data has a
doubly bounded RV object, the special chain on its literal lift, and the exactly
matching map of a measured morphism. All definability is over `ℝ((t))`. -/
theorem exists_specialCovariantLift {n : ℕ} (A : DiamondVFObject P n)
    (hA : ∀ p, gammaMapValue A.form p = 1) :
    let _ := (P).valued
    ∃ ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := (C).N)) ((P).S : Set (C).N)),
      ∃ D : MeasuredRVLiftData (G := (P).G) A.carrier ω,
        (∀ p, (ω p).val = (A.form p).val) ∧ (liftDataObject D).doublyBounded ∧
        (∀ u, gammaMapValue (liftDataObject D).form u = 1) ∧
        ∃ hP : ProperInvariant ((P).S : Set (C).N) (rvLift (liftDataObject D).object).carrier,
          ∃ F : DiamondMorphismRaw P A (liftObject (liftDataObject D) hP), F.toMap = D.map := by
  let _ := (P).valued
  obtain ⟨ω, hω, ⟨D⟩⟩ := RealLift.exists_liftData P A
  have hD := liftDataObject_doublyBounded D
  have hP := measuredRVLift_properInvariant (P).h00 (P).hc (P).hκ (P).hs (P).hv (liftDataObject D) hD
  exact ⟨ω, D, hω, hD, RealLift.lift_form_one P A hA hω D, hP,
    RealLift.lift_morphism_exact P A hω D hP⟩

end MotivicMilnor.Section3
