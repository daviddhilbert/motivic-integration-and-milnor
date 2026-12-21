import MilnorSection3.Zeta.RealLattice
import MilnorSection2.DiamondEuler
import MilnorSection2.Pillars
import «section 8».GraphSeries
import «section 8».VolComparison

/-!
# Section 3 · The lattice-point series of a graph

The proof of Theorem 3.19 restricts the summation to value tuples on the
level-`m` lattice and then uses a change of variables and the substitution
`T ↦ T^N`. We keep the original coordinates of each value tuple. Their
lattice conditions already impose the fixed-coordinate divisibility condition
in the paper. The first output coordinate of the graph is the corrected
weight, so its lattice condition keeps exactly the integer exponents of
`h_m`. For the paper's zero-form charts those exponents are already integral
by Remark 3.14.

The graph weight is an integral linear coordinate function, so we can apply
the uniformizer-generic form of Forey–Yin Lemma 8.9 directly. Projection gives
the Euler characteristic of the value set. On bounded sets the geometric
Euler characteristic in the lattice-point lemma equals the bounded one
used by the diamond retraction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 GammaOrderLogic GammaDefinableMaps
open GammaBijectiveRelations FiniteTupleBlocks
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2 Algebra.GrothendieckAddGroup

namespace MotivicMilnor.Section3.RealGraphSeries

variable (P : PuiseuxAmbient)

local notation "G" => realLaurentPaperGround P
local notation "B" => RealLattice.B P
local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

/-- The geometric Euler characteristic of a value set over the real Laurent ground. -/
def chi {n : ℕ} (I : Set (Fin n → Γ)) (hI : GammaDefinable B I) : ℤ :=
  GammaIteratedIntegral.integrateAll (G).h00 (G).hκ.le (G).hs B (G).hsmall (G).context.small_gamma
    EulerKind.geometric n (GammaIndicators.indicatorFamily B I hI)

/-- The bounded and geometric Euler characteristics agree on a bounded set. -/
theorem chiB_eq_chi {n : ℕ} (I : GammaGroundGammaPiece (G).hc B n) (β : Γ)
    (hβ : ∀ z : Fin n → Γ, z ∈ I.carrier → ∀ i, β⁻¹ ≤ z i ∧ z i ≤ β) :
    chiB G (of (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single I))) =
      chi P I.carrier ((Section3GammaCodeBridge.native_iff I.carrier).mp I.definable) := by
  rw [Retraction.chiB_single_piece, chi]
  apply GammaBoundedFamilies.integrateAll_bounded_comparison (G).h00 (G).hκ.le (G).hs B
    (G).hsmall (G).context.small_gamma EulerKind.bounded EulerKind.geometric n _ β⁻¹ β
  intro z hz i
  exact hβ z (by by_contra h; exact hz (by simp [GammaIndicators.indicatorFamily, h])) i

/-- Definable bijections preserve the geometric Euler characteristic. -/
theorem chi_eq_of_bijOn {n m : ℕ} (I : Set (Fin m → Γ)) (hI : GammaDefinable B I)
    (J : Set (Fin n → Γ)) (hJ : GammaDefinable B J)
    (E : (Fin m → Γ) → Fin n → Γ) (hE : GammaDefinable B (graphOn I E))
    (hbij : Set.BijOn E I J) : chi P I hI = chi P J hJ :=
  integrateAll_bijOn (G).h00 DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    (G).hκ.le (G).hs B (G).hsmall (G).context.small_gamma (G).context.nontrivial_definable_gamma
    EulerKind.geometric n m I hI J hJ E hE hbij

private theorem chi_graphOn {ℓ k : ℕ} (I : Set (Fin ℓ → Γ)) (hI : GammaDefinable B I)
    (E : (Fin ℓ → Γ) → Fin k → Γ) (hE : GammaDefinable B (graphOn I E)) :
    chi P (graphOn I E) hE = chi P I hI := by
  refine chi_eq_of_bijOn P _ hE I hI (fun z => z ∘ headIndex k ℓ)
    (GammaTupleMaps.graph_definable B _ hE _ fun i => projection_definable B (headIndex k ℓ i))
    ⟨fun z hz => hz.1, ?_, ?_⟩
  · intro z hz z' hz' h
    refine funext_blocks h ?_
    rw [← hz.2, ← hz'.2]
    exact congrArg E h
  · intro δ hδ
    exact ⟨join k ℓ δ (E δ), (graphOn_join I E δ (E δ)).mpr ⟨hδ, rfl⟩,
      funext (join_head k ℓ δ (E δ))⟩

private theorem substructureValues_rational :
    ∀ γ ∈ DiamondIntegral.Section2.GammaStable.substructureValues
      (Substructure.closure LRV ((G).S : Set P.N)), ∃ q : ℚ, γ = qpow π q := by
  rw [Substructure.closure_eq, Pillars.substructureValues_S_eq_gamma G]
  change ∀ γ ∈ (realLaurentKummerGround P).gamma, ∃ q : ℚ, γ = qpow π q
  rw [show (realLaurentKummerGround P).gamma = Subgroup.zpowers (realLaurentKummerGround P).tGamma
    from (realLaurentKummerGround P).gamma_eq_zpowers, RealLattice.tGamma_eq P]
  rintro γ ⟨z, hz⟩
  exact ⟨z, hz.symm.trans (qpow_intCast π z).symm⟩

private theorem graph_hasLimit_of_graph {ℓ k : ℕ} (I : Set (Fin ℓ → Γ)) (hI : GammaDefinable B I)
    (E : (Fin ℓ → Γ) → Fin (k + 1) → Γ) (hE : GammaDefinable B (graphOn I E))
    (N : ℕ) (hN : ∀ z ∈ graphOn I E, ∀ i, π ^ (-(N : ℤ)) ≤ z i ∧ z i ≤ π ^ (N : ℤ))
    {R : Type*} [CommRing R] (A : Rˣ) :
    RationalSeries.HasLimit A (graphSeries P A I E) (-(chi P I hI : R)) := by
  have hX : GammaDefinable (G).BT (graphOn I E) := DiamondEuler.transferBGammaToBT G hE
  have hπ : GammaDefinableClosureAtBase (G).BT π := by
    rw [← RealLattice.tGamma_eq P]
    exact (G).gamma_names _ (realLaurentKummerGround P).tGamma_mem_gamma
  have h := hasLimit_gamma (G).hc (G).h00 (G).hκ (G).hs (G).homogeneous
    ((G).S : Set P.N) (G).hsmall (one_lt_uniformizerValue P) hπ (substructureValues_rational P)
    (graphOn I E) hX N hN (ρ := Unit) (fun _ => graphOn I E) (fun _ => hX)
    (fun z hz => Set.mem_iUnion.mpr ⟨(), hz⟩)
    (fun _ i => if i = Fin.rev (tailIndex (k + 1) ℓ 0) then -1 else 0) (fun _ => 0) graphWt
    (fun _ x _ _ => by simp [graphWt, ite_mul, Finset.sum_ite_eq']) A
  rw [graphSeries_eq]
  have hc := DiamondIntegral.Section8.VolComparison.integrateAll_base (G).h00 (G).hκ.le (G).hs (G).BT B
    (G).hsmall (by simpa using Cardinal.aleph0_pos.trans (G).hκ) (G).hsmall (G).context.small_gamma
    EulerKind.geometric (k + 1 + ℓ) (GammaIndicators.indicatorFamily (G).BT (graphOn I E) hX)
    (GammaIndicators.indicatorFamily B (graphOn I E) hE) rfl
  change _ = chi P (graphOn I E) hE at hc
  rw [hc, chi_graphOn P I hI E hE] at h
  exact h

/-- The proof of Theorem 3.19 uses [Forey–Yin, Lemma 8.9]: the lattice-point series `Z(σ')(S)`
of a piecewise ℤ-affine function on a bounded definable set lies in the dagger ring, has degree
at most `0`, and its limit at infinity is minus the Euler characteristic of the set.

The coefficient ring here is an arbitrary commutative ring with a distinguished unit.
We apply the lattice lemma to the graph before rescaling. The first output coordinate
supplies the integral linear weight on the graph, and projection identifies the graph's
geometric Euler characteristic with that of its support. -/
theorem graph_hasLimit {ℓ k : ℕ} (I : Set (Fin ℓ → Γ)) (hI : GammaDefinable B I)
    (β : Γ) (hβ : ∀ z ∈ I, ∀ i, β⁻¹ ≤ z i ∧ z i ≤ β)
    (E : (Fin ℓ → Γ) → Fin (k + 1) → Γ) (hE : ∀ j, MapDefinable B (fun δ => E δ j))
    {R : Type*} [CommRing R] (A : Rˣ) :
    RationalSeries.HasLimit A (graphSeries P A I E) (-(chi P I hI : R)) := by
  obtain ⟨N, hN⟩ := graphOn_bounded P I (RealLattice.toComplex P hI) β hβ E
    (fun j => RealLattice.toComplex P (hE j))
  exact graph_hasLimit_of_graph P I hI E (GammaTupleMaps.graph_definable B I hI E hE) N hN A

end MotivicMilnor.Section3.RealGraphSeries
