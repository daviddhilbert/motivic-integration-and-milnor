import MilnorSection3.Poincare.RealClosedQEDictionary
import MilnorSection3.Poincare.RealClosedQESemialgebraic
import MilnorSection3.Poincare.Remark324
import HilbertMathlib.Foundation.ModelTheory.ElementaryTupleProjections

/-!
# Projection and transfer over real closed fields

Tarski's quantifier elimination gives semialgebraic projection by eliminating the existential
quantifiers over the projected coordinates. It gives transfer because an ordered-field embedding
preserves and reflects the quantifier-free equivalent of each formula. These consequences supply
the projection input to semialgebraic homology in Theorem 3.23 and the point-transfer input to
scalar extension in Remark 3.24.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3

open FirstOrder FirstOrder.Language

namespace Semialgebraic

/-- The semialgebraic sets used in Theorem 3.23 are exactly the sets defined by quantifier-free
ordered-ring formulas with parameters. Lean represents the parameters by the left summand of the
free variables, evaluated at their names in `R`. This dictionary holds over any ordered field. -/
theorem isSemialgebraic_iff_exists_isQF {R : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (s : Set (Fin n → R)) :
    IsSemialgebraic s ↔ ∃ φ : orderedRingLanguage.Formula (R ⊕ Fin n),
      φ.IsQF ∧ s = {x | φ.Realize (Sum.elim id x)} := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨RealClosedQESemialgebraic.toFirstOrder φ,
      RealClosedQESemialgebraic.toFirstOrder_isQF φ,
      Set.ext fun x => (RealClosedQESemialgebraic.realize_toFirstOrder_self φ x).symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨ψ, hψ⟩ := Formula.exists_of_isQF φ hφ
    exact ⟨ψ, Set.ext fun x => (hψ x).symm⟩

end Semialgebraic

namespace RealClosedQuantifierElimination

/-- Tarski–Seidenberg ([BCR, Theorem 2.2.1]), providing the projection input for Theorem 3.23.
Existential quantification over a finite block of coordinates preserves semialgebraicity.
The result supplies the existing `TarskiSeidenberg` instance from uniform quantifier elimination. -/
theorem tarskiSeidenberg (hQE : RealClosedQuantifierElimination) (R : Type)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    Semialgebraic.TarskiSeidenberg R where
  project := by
    intro n m s hs
    obtain ⟨φ, _, rfl⟩ := (Semialgebraic.isSemialgebraic_iff_exists_isQF s).mp hs
    let projected := (DiamondIntegral.Section5.splitTupleFormula φ).iExs (Fin m)
    obtain ⟨ψ, hψ, he⟩ := hQE.eliminate projected
    apply (Semialgebraic.isSemialgebraic_iff_exists_isQF _).mpr
    refine ⟨ψ, hψ, Set.ext fun x => ?_⟩
    change (∃ y : Fin m → R, φ.Realize (Sum.elim id (Fin.append x y))) ↔
      ψ.Realize (Sum.elim id x)
    rw [← he R (Sum.elim id x), Formula.realize_iExs]
    exact exists_congr fun y =>
      (DiamondIntegral.Section5.splitTupleFormula_realize φ id x y).symm

variable {R S : Type} [Field R] [Field S] [LinearOrder R] [LinearOrder S]
  [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]

/-- The real closed field transfer principle used in Remark 3.24 ([BCR, Proposition 5.2.3]).
An extension preserves and reflects realization of any ordered-ring formula when its parameter
values are mapped into the extension. This states the transfer in first-order form. -/
theorem realize_algebraMap (hQE : RealClosedQuantifierElimination) [Algebra R S]
    {α : Type} (φ : orderedRingLanguage.Formula α) (v : α → R) :
    φ.Realize (algebraMap R S ∘ v) ↔ φ.Realize v := by
  obtain ⟨ψ, hψ, he⟩ := hQE.eliminate φ
  rw [he S (algebraMap R S ∘ v), he R v]
  let f := RealClosedQELanguage.orderedRingEmbedding (algebraMap R S)
    (BaseChangeReal.strictMono_algebraMap (R := R) (S := S))
  change ψ.Realize (f ∘ v) ↔ ψ.Realize v
  have hzero : f ∘ (default : Fin 0 → R) = (default : Fin 0 → S) := Subsingleton.elim _ _
  simpa only [Formula.Realize, hzero] using hψ.realize_embedding f (v := v) (xs := default)

/-- The semialgebraic transfer principle used in Remark 3.24 ([BCR, Proposition 5.2.3]).
A semialgebraic set over the base field is nonempty exactly when the same polynomial tests
with extended coefficients have a common solution over the extension field. -/
theorem baseChange_nonempty_iff (hQE : RealClosedQuantifierElimination) [Algebra R S]
    {n : ℕ} (φ : Semialgebraic.Formula R n) :
    (∃ x, (φ.baseChange S).holds x) ↔ ∃ x, φ.holds x := by
  simpa only [Formula.realize_iExs, Function.comp_id, RealClosedQESemialgebraic.realize_toFirstOrder,
    RealClosedQESemialgebraic.realize_toFirstOrder_self] using
    hQE.realize_algebraMap (S := S) ((RealClosedQESemialgebraic.toFirstOrder φ).iExs (Fin n)) id

/-- The real closed field transfer instance for Remark 3.24, obtained by reflecting nonemptiness
along coefficient extension. The instance supplies the direction used to descend the variety
base-change map to the real-point quotient. -/
theorem realClosedFieldTransfer (hQE : RealClosedQuantifierElimination) (R S : Type)
    [Field R] [Field S] [LinearOrder R] [LinearOrder S]
    [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
    [Algebra R S] : Semialgebraic.RealClosedFieldTransfer R S where
  reflect_nonempty φ := (hQE.baseChange_nonempty_iff φ).mp

end RealClosedQuantifierElimination

namespace SemialgebraicHomology

open CategoryTheory

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

/-- The mod-two semialgebraic homology used in Theorem 3.23 is functorial. The category in this
formulation uses the projection theorem obtained from real closed field quantifier elimination. -/
abbrev homologyFunctor_of_realClosedQE (hQE : RealClosedQuantifierElimination) (i : ℕ) :
    letI := hQE.tarskiSeidenberg R
    Semialgebraic.Object R ⥤ ModuleCat.{0} (ZMod 2) := by
  letI := hQE.tarskiSeidenberg R
  exact homologyFunctor i

/-- A semialgebraic homeomorphism induces an isomorphism on the homology modules of Theorem 3.23.
Quantifier elimination supplies the projection theorem used to compose semialgebraic maps. -/
def homologyIso_of_realClosedQE (hQE : RealClosedQuantifierElimination)
    {X Y : Semialgebraic.Object R} (e : Semialgebraic.Homeomorph X Y) (i : ℕ) :
    homologyF2 X i ≅ homologyF2 Y i := by
  letI := hQE.tarskiSeidenberg R
  exact homologyIso e i

/-- The Betti numbers used in Theorem 3.23 are invariant under semialgebraic homeomorphism.
Real closed field quantifier elimination supplies the projection input for this invariance. -/
theorem bettiF2_eq_of_homeomorph_of_realClosedQE (hQE : RealClosedQuantifierElimination)
    {X Y : Semialgebraic.Object R} (e : Semialgebraic.Homeomorph X Y) (i : ℕ) :
    bettiF2 X i = bettiF2 Y i := by
  let := hQE.tarskiSeidenberg R
  exact bettiF2_eq_of_homeomorph e i

end SemialgebraicHomology

section Remark324

variable {R S : Type} [Field R] [Field S] [LinearOrder R] [LinearOrder S]
  [IsStrictOrderedRing R] [IsStrictOrderedRing S] [IsRealClosed R] [IsRealClosed S]
  [TopologicalSpace R] [TopologicalSpace S] [OrderTopology R] [OrderTopology S] [Algebra R S]

/-- **Remark 3.24** on the real-point quotient Grothendieck rings. Scalar extension commutes
with the virtual Poincaré polynomial. Quantifier elimination supplies the point transfer for
scalar extension, while the Betti comparison and additive generation are separate hypotheses. -/
theorem remark_3_24_of_realClosedQE (hQE : RealClosedQuantifierElimination)
    (h : Theorem323Hypothesis R) (h' : Theorem323Hypothesis S)
    (hbetti : SemialgebraicBettiBaseChange R S) (hgen : ClosedBoundedNonsingularGeneration R) :
    letI := hQE.realClosedFieldTransfer R S
    (betaR h').comp (RealVariety.baseChange S) = betaR h := by
  let := hQE.realClosedFieldTransfer R S
  exact remark_3_24 h h' hbetti hgen

/-- **Remark 3.24** for a variety. The virtual Poincaré polynomial of its reduced scalar extension
equals that of the original variety, using their classes in the real-point quotient rings.
Quantifier elimination provides the real closed field transfer input. -/
theorem remark_3_24_variety_of_realClosedQE (hQE : RealClosedQuantifierElimination)
    (h : Theorem323Hypothesis R) (h' : Theorem323Hypothesis S)
    (hbetti : SemialgebraicBettiBaseChange R S) (hgen : ClosedBoundedNonsingularGeneration R)
    (X : Variety.Object R) :
    betaR h' (RealVariety.cls (Variety.baseChange S X)) = betaR h (RealVariety.cls X) := by
  let := hQE.realClosedFieldTransfer R S
  exact remark_3_24_variety h h' hbetti hgen X

end Remark324

end MotivicMilnor.Section3
