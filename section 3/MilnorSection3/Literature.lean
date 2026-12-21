import MilnorSection3.Poincare.Corollary327Unconditional
import MilnorSection3.Poincare.CircleValues
import MilnorSection3.Poincare.RealClosedQE
import MilnorSection3.Poincare.LimitPoincare
import MilnorSection3.Milnor.RealMilnorFiber

/-!
# The literature used in Section 3

Section 3 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin) uses results from the
literature that are not formalized in this library. Each of them is stated as a proposition of
its own (a structure of type `Prop`) in the file where it is first used. This file collects all of
them in one structure, `Section3Literature`, records the source of each field, and derives from
it the consequences that are used in several places.

The structure holds only published results and standard facts of real algebraic geometry and
algebraic topology. It contains no step of a proof of the paper.

Two inputs that earlier files take on their own are derived here from the quantifier elimination
field: Tarski–Seidenberg (projections of semialgebraic sets are semialgebraic) and the transfer
principle between real closed fields. The normalization `β([A]) = u`, which Remark 3.25 takes as a
hypothesis, is derived from the homology of the circle.
-/

set_option autoImplicit false

noncomputable section

open scoped MotivicMilnor.Section3.RealPuiseuxClosed

namespace MotivicMilnor.Section3

/-- The results of the literature used in Section 3, one field for each, with its source.

* `realPointKernel`, `puiseuxPointKernel`: taking real points identifies the Grothendieck ring of
  real varieties with the quotient of the Grothendieck ring of varieties over the field by the
  classes of varieties without real points (G. Fichou, *On Grothendieck rings and algebraically
  constructible functions*, Math. Ann. 369 (2017), Corollary 1.11). The paper cites this for `ℝ` in
  Section 3.2; Section 3.5 uses the same statement over the real closed field of real Puiseux
  series, where it holds by the same argument. Surjectivity and one inclusion of the kernel are
  proved in this library; the fields hold the remaining inclusion.
* `mccroryParusinski`: existence and uniqueness of the virtual Poincaré polynomial (C. McCrory and
  A. Parusiński, *Virtual Betti numbers of real algebraic varieties*, C. R. Math. Acad. Sci. Paris
  336 (2003)).
* `theorem323`: the virtual Poincaré polynomial over an arbitrary real closed field, with
  semialgebraic homology in place of singular homology (Theorem 3.23 of the paper, whose proof is
  that of McCrory–Parusiński with the semialgebraic Poincaré duality of H. Delfs and M. Knebusch,
  *On the homology of algebraic varieties over real closed fields*, J. Reine Angew. Math. 335
  (1982)).
* `singularComparison`: over `ℝ`, semialgebraic homology of a closed bounded semialgebraic set
  agrees with singular homology (J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*,
  Springer, 1998, §11.7).
* `quantifierElimination`: Tarski's quantifier elimination for real closed fields, uniformly in the
  field (A. Tarski, *A decision method for elementary algebra and geometry*, 1951;
  Bochnak–Coste–Roy, Chapter 2 and Proposition 5.2.3).
* `bettiBaseChange`: the mod-two semialgebraic Betti numbers of a closed bounded nonsingular
  algebraic set do not change under an extension of real closed fields (Delfs–Knebusch, op. cit.;
  used in Remark 3.24).
* `closedBoundedGeneration`, `smoothProjectiveGeneration`: generation of the Grothendieck ring of
  real varieties, over a real closed field by the classes of closed bounded nonsingular algebraic
  sets, and over `ℝ` by the real points of smooth projective varieties. Both follow from Hironaka's
  resolution of singularities (H. Hironaka, Ann. of Math. 79 (1964)), the second through the
  presentation of F. Bittner, *The universal Euler characteristic for varieties of characteristic
  zero*, Compos. Math. 140 (2004). They are used in Remark 3.24 and Corollary 3.27.
* `bittnerDuality`: the duality involution on the localized Grothendieck ring of real varieties,
  with its values on compact nonsingular classes and on the real motivic Milnor fiber (Bittner,
  op. cit.; used in Remark 3.21).
* `circleSingular`, `circleSemialgebraic`: the mod-two homology of the circle, singular over `ℝ`
  and semialgebraic over every real closed field (Bochnak–Coste–Roy, §11.7; Delfs–Knebusch, op.
  cit.). They give the values of the virtual Poincaré polynomial in Examples 3.22 and 3.28. -/
structure Section3Literature : Prop where
  /-- The kernel of taking real points over `ℝ`. -/
  realPointKernel : GFMACorollary111
  /-- The kernel of taking real points over the real Puiseux series. -/
  puiseuxPointKernel : PuiseuxVariety.RealPointComparison RealPuiseux
  /-- The virtual Poincaré polynomial over `ℝ` (McCrory–Parusiński). -/
  mccroryParusinski : McCroryParusinskiTheorem
  /-- The virtual Poincaré polynomial over every real closed field (Theorem 3.23). -/
  theorem323 : ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [TopologicalSpace R] [OrderTopology R], Theorem323Hypothesis R
  /-- Semialgebraic and singular homology agree over `ℝ`. -/
  singularComparison : RealSemialgebraicHomologyComparison
  /-- Quantifier elimination for real closed fields (Tarski). -/
  quantifierElimination : RealClosedQuantifierElimination
  /-- Semialgebraic Betti numbers are invariant under real closed field extension. -/
  bettiBaseChange : ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [TopologicalSpace R] [OrderTopology R] (R' : Type) [Field R']
    [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R'] [TopologicalSpace R']
    [OrderTopology R'] [Algebra R R'], SemialgebraicBettiBaseChange R R'
  /-- Closed bounded nonsingular classes generate, over every real closed field. -/
  closedBoundedGeneration : ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [TopologicalSpace R] [OrderTopology R], ClosedBoundedNonsingularGeneration R
  /-- Real points of smooth projective varieties generate, over `ℝ`. -/
  smoothProjectiveGeneration : SmoothProjectiveRealPointGeneration
  /-- Bittner's duality on the localized Grothendieck ring of real varieties. -/
  bittnerDuality : BittnerDualityHypothesis
  /-- Singular homology of the circle mod two. -/
  circleSingular : RealCircleHomologyHypothesis
  /-- Semialgebraic homology of the circle mod two, over every real closed field. -/
  circleSemialgebraic : ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [TopologicalSpace R] [OrderTopology R], SemialgebraicCircleHomologyHypothesis R

namespace Section3Literature

variable (L : Section3Literature)

/-- Tarski–Seidenberg over every real closed field, from quantifier elimination. -/
theorem tarskiSeidenberg (L : Section3Literature) (R : Type) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] : Semialgebraic.TarskiSeidenberg R :=
  L.quantifierElimination.tarskiSeidenberg R

/-- The transfer principle between real closed fields, from quantifier elimination. -/
theorem realClosedFieldTransfer (L : Section3Literature) (R S : Type) [Field R] [Field S]
    [LinearOrder R] [LinearOrder S] [IsStrictOrderedRing R] [IsStrictOrderedRing S]
    [IsRealClosed R] [IsRealClosed S] [Algebra R S] : Semialgebraic.RealClosedFieldTransfer R S :=
  L.quantifierElimination.realClosedFieldTransfer R S

/-- The virtual Poincaré polynomial `β : K RVar → ℤ[u]` (Remark 3.11). -/
def beta : KRVar →+* Polynomial ℤ :=
  MotivicMilnor.Section3.beta L.mccroryParusinski

/-- The virtual Poincaré polynomial `β^R` over a real closed field `R` (Theorem 3.23). -/
def betaR (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [TopologicalSpace R] [OrderTopology R] : RealVariety.K R →+* Polynomial ℤ :=
  MotivicMilnor.Section3.betaR (L.theorem323 R)

/-- The homomorphism `β^lim` of Section 3.5. -/
def betaLim : PuiseuxVariety.KPuiseux →+* Polynomial ℤ :=
  MotivicMilnor.Section3.betaLim L.mccroryParusinski

/-- The homomorphism `β^puR` of Section 3.5. -/
def betaPuR : PuiseuxVariety.KPuiseux →+* Polynomial ℤ :=
  MotivicMilnor.Section3.betaPuR L.puiseuxPointKernel (L.theorem323 RealPuiseux)

/-- `β([A]) = u`: the class of the real affine line has virtual Poincaré polynomial `u`, from the
homology of the circle. This is the normalization that Remark 3.25 needs. -/
theorem beta_affineClass (L : Section3Literature) : L.beta krVarAffineClass = Polynomial.X := by
  rw [krVarAffineClass_eq]
  exact beta_affineLine L.mccroryParusinski L.circleSingular

/-- **Remark 3.25**: the extension of `β` to `K RVar[[A]⁻¹]` with values in `ℤ[u, u⁻¹]`, with the
normalization `β([A]) = u` proved. -/
def betaAffineLoc : KRVarAffineLoc →+* LaurentPolynomial ℤ :=
  MotivicMilnor.Section3.betaAffineLoc L.mccroryParusinski L.beta_affineClass

/-- **Remark 3.25**: the homomorphism `β^lim_g` with values in `ℤ[u, u⁻¹]`. -/
def betaLimG : PuiseuxVariety.KPuiseux →+* LaurentPolynomial ℤ :=
  MotivicMilnor.Section3.betaLimG L.mccroryParusinski L.beta_affineClass

/-- **Remark 3.24** from the literature structure: the virtual Poincaré polynomial is invariant
under an extension `R → R'` of real closed fields. The base change of varieties descends to the
real-point quotients by the transfer principle, which the structure provides. -/
theorem remark_3_24 (L : Section3Literature) (R : Type) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R]
    [IsRealClosed R] [TopologicalSpace R] [OrderTopology R] (R' : Type) [Field R']
    [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R'] [TopologicalSpace R']
    [OrderTopology R'] [Algebra R R'] :
    letI := L.realClosedFieldTransfer R R'
    (L.betaR R').comp (RealVariety.baseChange R') = L.betaR R := by
  let := L.realClosedFieldTransfer R R'
  exact MotivicMilnor.Section3.remark_3_24 (L.theorem323 R) (L.theorem323 R')
    (L.bettiBaseChange R R') (L.closedBoundedGeneration R)

/-- **Corollary 3.27** from the literature structure: for every variety `X` over `ℝ`, the limit
virtual Poincaré polynomial of the constant real Puiseux variety `X(puR)` and its virtual Poincaré
polynomial over the real Puiseux field both equal `β([X])`. Lemma 3.26, on which it rests, is proved
for every smooth projective real variety (`lemma_3_26'`) and needs no input from the literature. -/
theorem corollary_3_27 (L : Section3Literature) (X : Variety.Object ℝ) :
    L.betaLim (PuiseuxVariety.cls (Corollary327.puiseuxObject X)) = L.beta (RealVariety.cls X) ∧
      L.beta (RealVariety.cls X) = L.betaPuR (PuiseuxVariety.cls (Corollary327.puiseuxObject X)) :=
  corollary_3_27' L.quantifierElimination L.smoothProjectiveGeneration L.puiseuxPointKernel
    L.mccroryParusinski (L.theorem323 ℝ) (L.theorem323 RealPuiseux) L.singularComparison
    (L.bettiBaseChange ℝ RealPuiseux) (L.closedBoundedGeneration ℝ) X

end Section3Literature

end MotivicMilnor.Section3
