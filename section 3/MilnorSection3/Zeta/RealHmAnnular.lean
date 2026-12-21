import MilnorSection3.Zeta.RealHmAnnularGeometry
import MilnorSection3.Zeta.RealHmNatural

/-! # The annular ideal and Lemma 8.3 over the real Laurent ground

The lattice contribution of each source piece and its endpoint and shell slices has an annular
factor. In the reduced RES ring a definable value fibre has the torus class, and the affine line
class is the torus class plus one. Consequently every coefficient homomorphism into a ring where
the affine line class is a unit gives the same divisibility by `[A] T⁻¹ - 1`. Laurent evaluation
kills that factor even when the source of the evaluation is an ideal intersection.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicMilnor.Section3

open Classical FirstOrder FirstOrder.Language
open MotivicMilnor.Section2
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts RVVolumeMaps FiniteTupleBlocks
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.ValueMaps DiamondIntegral.Section8.RESPieces
open AnnularBlowup BlowupChart BlowupRelation RelativeAnnularGenerators

namespace RealHmAnnular

open RealLattice RealHm RealHmAnnularGeometry
open Hm (level)

variable (P : PuiseuxAmbient) {R : Type*} [CommRing R]
variable (θ : ReducedRESRing (realLaurentKummerGround P).toPaperGround →+* R)

local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P
local notation "Pᵣ" => KummerGround.toPaperGround (realLaurentKummerGround P)

theorem theta_torus :
    θ (Retraction.reducedRESTorusClass Pᵣ) = θ (Retraction.reducedRESAffineClass Pᵣ) - 1 := by
  rw [Retraction.reducedRESAffineClass_eq, map_add, map_one, add_sub_cancel_right]

theorem nativeRESChartClass_fibre (α : Γ) (hα : GammaDefinableClosureAtBase (RealLattice.B P) α) :
    nativeRESChartClass (RESFibreObjects.fibre (RealLattice.B P) α 1 hα (GammaGroupNames.one_definable_base _)) =
      Retraction.reducedRESTorusClass Pᵣ := by
  rw [nativeRESChartClass, ← RESDimensionFreeReduction.fromGradedReduced_raw,
    RESOrdinaryReduction.fibre_class]
  rfl

variable {k : ℕ} (D : AnnularDatum (RealLattice.B P) k) (m : ℕ+)


theorem exponent_qpow {w : Γ} (hw : w ∈ weights P D.chart D.bounded m) (n : ℕ) :
    -(m : ℚ) * ratValue π (w * qpow π ((n : ℚ) / (m : ℕ))) = -(m : ℚ) * ratValue π w - n := by
  rw [weights_complex] at hw
  exact Hm.exponent_qpow P (complexDatum P D) m hw n

/-! ### The source -/

theorem hm_source :
    hmValue P θ D.chart D.bounded m =
      ∑ p ∈ weights P D.chart D.bounded m ×ˢ apValues P D m,
        AddMonoidAlgebra.single (-(m : ℚ) * ratValue π p.1) (θ (pieceClass P D m p.1 p.2)) := by
  rw [hmValue, Finset.sum_product]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hmTerm, class_source, map_sum]
  exact map_sum (AddMonoidAlgebra.singleAddHom (-(m : ℚ) * ratValue π w)) _ _

/-! ### The endpoint -/

theorem endpoint_class (w' : Γ) :
    nativeRESChartClass (fibreChart P (endC P D) (endC_bounded P D) m w') =
      ∑ p ∈ (weights P D.chart D.bounded m ×ˢ apValues P D m).filter (fun p => p.1 * p.2 = w'),
        pieceClass P D m p.1 p.2 := by
  rw [← classOn_domain, fibreChart_domain, endpoint_fibre,
    classOn_biUnion _ _ _
      (fun p hp => endPiece_definable P D m p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      (fun p hp => fun u hu => by
        rw [fibreChart_domain, ← (Finset.mem_filter.mp hp).2]
        exact endPiece_subset P D m hu)
      (endPieces_disjoint P D m w')]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hT, hw⟩ := Finset.mem_filter.mp hp
  rw [← hw]
  exact endpoint_pieceClass P D m (Finset.mem_product.mp hT).2

theorem hm_endpoint :
    hmValue P θ (endC P D) (endC_bounded P D) m =
      ∑ p ∈ weights P D.chart D.bounded m ×ˢ apValues P D m,
        AddMonoidAlgebra.single (-(m : ℚ) * ratValue π p.1 - level P m p.2)
          (θ (pieceClass P D m p.1 p.2)) := by
  have hfib : ∀ w', nativeRESChartClass (fibreChart P (endC P D) (endC_bounded P D) m w') =
      ∑ p ∈ (weights P D.chart D.bounded m ×ˢ apValues P D m).filter
        (fun p : Γ × Γ => (fun p : Γ × Γ => p.1 * p.2) p = w'),
        (fun p : Γ × Γ => pieceClass P D m p.1 p.2) p := endpoint_class P D m
  rw [hmValue_decomp P θ (endC P D) (endC_bounded P D) m (weights P D.chart D.bounded m ×ˢ apValues P D m)
    (fun p : Γ × Γ => p.1 * p.2) (fun p : Γ × Γ => pieceClass P D m p.1 p.2) hfib fun w' hw' => ?_]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    congr 1
    conv_lhs => rw [Hm.apValue_eq_level P (complexDatum P D) m h2]
    exact exponent_qpow P D m h1 _
  · obtain ⟨u, hu⟩ := (mem_weights P _ (endC_bounded P D) m w').mp hw'
    rw [endpoint_fibre] at hu
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter] at hu
    obtain ⟨p, ⟨hp, hpw⟩, -⟩ := hu
    exact ⟨p, hp, hpw⟩

theorem shell_fibre (w' : Γ) :
    latticeFibre P (shC P D) m w' =
      ⋃ t ∈ (Hm.shellIdx P (complexDatum P D) m).filter (fun t => Hm.shellWt P m t = w'),
        shellPiece P D m t.1.1 t.1.2 (t.2 + 1) :=
  Hm.shell_fibre P (complexDatum P D) m w'

theorem shell_class (w' : Γ) :
    nativeRESChartClass (fibreChart P (shC P D) (shC_bounded P D) m w') =
      ∑ t ∈ (Hm.shellIdx P (complexDatum P D) m).filter (fun t => Hm.shellWt P m t = w'),
        pieceClass P D m t.1.1 t.1.2 * Retraction.reducedRESTorusClass Pᵣ := by
  rw [← classOn_domain, fibreChart_domain, shell_fibre P D m w',
    classOn_biUnion _ _ _
      (fun t ht => shellPiece_definable P D m t.1.1
        ((Hm.mem_shellIdx P (complexDatum P D) m t).mp (Finset.mem_filter.mp ht).1).2.1 (t.2 + 1))
      (fun t ht => fun u hu => by
        rw [fibreChart_domain, ← (Finset.mem_filter.mp ht).2]
        exact shellPiece_subset P D m (t.2 + 1) hu)
      (Hm.shellPieces_disjoint P (complexDatum P D) m w')]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨hT, hw⟩ := Finset.mem_filter.mp ht
  obtain ⟨-, hg, hi⟩ := (Hm.mem_shellIdx P (complexDatum P D) m t).mp hT
  rw [← hw]
  have h := shell_pieceClass P D m (w := t.1.1) hg (Nat.le_add_left 1 t.2) hi
  rw [nativeRESChartClass_fibre] at h
  exact h

theorem hm_shell :
    hmValue P θ (shC P D) (shC_bounded P D) m =
      ∑ p ∈ weights P D.chart D.bounded m ×ˢ apValues P D m, ∑ i ∈ Finset.range (level P m p.2),
        AddMonoidAlgebra.single (-(m : ℚ) * ratValue π p.1 - ((i : ℚ) + 1))
          (θ (pieceClass P D m p.1 p.2) * (θ (Retraction.reducedRESAffineClass Pᵣ) - 1)) := by
  rw [hmValue_decomp P θ (shC P D) (shC_bounded P D) m (Hm.shellIdx P (complexDatum P D) m) (Hm.shellWt P m)
    (fun t => pieceClass P D m t.1.1 t.1.2 * Retraction.reducedRESTorusClass Pᵣ) (shell_class P D m)
    fun w' hw' => ?_, Hm.shellIdx, Finset.sum_sigma, ← weights_complex P D m]
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, theta_torus]
    congr 1
    rw [Hm.shellWt, exponent_qpow P D m (Finset.mem_product.mp hp).1]
    push_cast; ring
  · obtain ⟨u, hu⟩ := (mem_weights P _ (shC_bounded P D) m w').mp hw'
    rw [shell_fibre] at hu
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter] at hu
    obtain ⟨t, ⟨ht, htw⟩, -⟩ := hu
    exact ⟨t, ht, htw⟩

section ClosedGround

local notation "A" => DiamondIntegral.Section8.Closed.ambient
local notation "G" => closedRealLaurentKummerGround.toPaperGround

/-- Annular data of the bounded RV ring can be promoted to the RES base just as its charts are. -/
def promoteDatum {k : ℕ} (D : RelativeAnnularDatum G k) : AnnularDatum (B A) k where
  chart := Radius.chartBTToBGamma G D.chart
  coordinate := D.coordinate
  finite := D.finite
  bounded := D.bounded
  aperture :=
    { aperture := D.aperture.aperture
      graph_definable := Radius.definableOverBase_BT_to_BGamma G D.aperture.graph_definable
      nonzero := D.aperture.nonzero
      nonnegative := D.aperture.nonnegative
      bound := D.aperture.bound
      bounded := D.aperture.bounded }

variable {S : Type*} [CommRing S] (φ : ReducedRESRing G →+* S)
variable {j : ℕ} (E : RelativeAnnularDatum G j) (n : ℕ+)

/-- The counting map on an annular generator is a sum of annular factors. -/
theorem hm_generator :
    hm φ n E.generator =
      ∑ p ∈ weights A (promoteDatum E).chart (promoteDatum E).bounded n ×ˢ apValues A (promoteDatum E) n,
        AddMonoidAlgebra.single (-(n : ℚ) * ratValue (uniformizerValue A) p.1)
          (φ (pieceClass A (promoteDatum E) n p.1 p.2)) *
          Hm.annPoly (φ (Retraction.reducedRESAffineClass G)) (level A n p.2) := by
  rw [AnnularDatum.generator_eq, map_sub, map_add, hm_objectClass, hm_objectClass, hm_objectClass]
  change hmValue A φ (shC A (promoteDatum E)) (shC_bounded A (promoteDatum E)) n +
    hmValue A φ (endC A (promoteDatum E)) (endC_bounded A (promoteDatum E)) n -
    hmValue A φ (promoteDatum E).chart (promoteDatum E).bounded n = _
  rw [hm_shell, hm_endpoint, hm_source, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Hm.single_mul_annPoly]
  rfl

theorem hm_generator_mem (L : Sˣ) (hL : (L : S) = φ (Retraction.reducedRESAffineClass G)) :
    hm φ n E.generator ∈
      Ideal.span {PuiseuxPolynomial.ofLaurent S (PuiseuxPolynomial.annularElement L)} := by
  rw [hm_generator]
  refine Ideal.sum_mem _ fun p _ => ?_
  rw [← hL, ← Hm.ofLaurent_annularFactor]
  exact PuiseuxPolynomial.annular_mem_span L _ _ _

end ClosedGround

end RealHmAnnular

/-- **Section 3.3, using [Forey–Yin, Lemma 8.3]**.

The target is a commutative ring `R` with an arbitrary coefficient homomorphism `θ` out of
`!K RES` and a unit `L = θ([A])`. No additional condition on `θ` is needed: the identities
`[γ^♯] = [G_m]` for definable `γ` and `[A] = [G_m] + 1` already hold in `!K RES`. -/
theorem lemma_8_3_real {R : Type*} [CommRing R]
    (θ : ReducedRESRing closedRealLaurentKummerGround.toPaperGround →+* R) (m : ℕ+)
    (L : Rˣ) (hL : (L : R) = θ (Retraction.reducedRESAffineClass closedRealLaurentKummerGround.toPaperGround))
    (x : naturalRing θ m)
    (hx : (x : MeasuredBoundedRVRing closedRealLaurentKummerGround.toPaperGround) ∈
      relativeAnnularIdeal closedRealLaurentKummerGround.toPaperGround) :
    etaHm θ m L x = 0 := by
  refine PuiseuxPolynomial.etaNatural_eq_zero (hm θ m) L _ ?_ x hx
  rintro g ⟨k, D, rfl⟩
  exact RealHmAnnular.hm_generator_mem θ D m L hL

end MotivicMilnor.Section3
