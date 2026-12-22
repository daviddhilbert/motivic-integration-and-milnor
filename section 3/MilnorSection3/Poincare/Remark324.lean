import MilnorSection3.Poincare.BaseChangeCompact
import MilnorSection3.Poincare.Theorem323

/-!
# Remark 3.24 · Extension of real closed fields

The virtual Poincaré polynomial commutes with extension of real closed fields. The proof uses
the semialgebraic Betti number comparison on closed bounded nonsingular algebraic sets, then
extends the equality to the real-point Grothendieck ring by additive generation. The two
literature inputs are stated separately.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3

open AlgebraicSets SemialgebraicHomology

variable (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

namespace Remark324

/-- The classes of the affine normalizing sets in the real-point Grothendieck ring. -/
def normalizingClasses : Set (RealVariety.K R) :=
  {z | ∃ (n : ℕ) (V : Set (Fin n → R)), IsClosedBoundedNonsingularAlgebraicSet V ∧
    z = algebraicSetClass V}

end Remark324

/-- The additive generation used in **Remark 3.24**. In the real-point quotient presentation the
generators are the classes of the closed bounded nonsingular affine models used to normalize `betaR`
in Theorem 3.23. The statement is derived in `Theorem323Proof.lean` from the presentation of the
Grothendieck group by smooth projective varieties. -/
def ClosedBoundedNonsingularGeneration : Prop :=
  AddSubgroup.closure (Remark324.normalizingClasses R) = ⊤

variable (R' : Type) [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [IsRealClosed R']
  [TopologicalSpace R'] [OrderTopology R'] [Algebra R R']

/-- The semialgebraic homology input to **Remark 3.24**, in the form of a named Betti number
hypothesis (Delfs–Knebusch and Bochnak–Coste–Roy, §11.7). Each mod-two Betti number of a closed
bounded nonsingular algebraic set is preserved when its defining equations are interpreted in
the extension field. The Lean statement uses the affine models of Theorem 3.23 and takes the
dimension of each homology module. -/
def SemialgebraicBettiBaseChange : Prop :=
  ∀ (n : ℕ) (V : Set (Fin n → R)) (hV : IsClosedBoundedNonsingularAlgebraicSet V) (i : ℕ),
    bettiF2 (extend_isAlgebraic R' V).toSemialgebraic i = bettiF2 hV.algebraic.toSemialgebraic i

variable {R R'} [Semialgebraic.RealClosedFieldTransfer R R']

/-- **Remark 3.24** on the real-point Grothendieck ring. The polynomial after scalar extension
equals the original polynomial. Lean states the equality as an identity of ring homomorphisms.
The proof applies the two normalizations on the closed bounded nonsingular affine generators,
uses the semialgebraic Betti number comparison there, and extends the identity by additivity.
The real-point quotient uses the named real closed field transfer principle to descend scalar
extension to the quotient. -/
theorem remark_3_24 (h : Theorem323Statement R) (h' : Theorem323Statement R')
    (hbetti : SemialgebraicBettiBaseChange R R')
    (hgen : ClosedBoundedNonsingularGeneration R) :
    (betaR h').comp (RealVariety.baseChange R') = betaR h := by
  apply RingHom.ext
  intro z
  have hz : z ∈ AddSubgroup.closure (Remark324.normalizingClasses R) := by
    rw [hgen]
    exact AddSubgroup.mem_top z
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨n, V, hV, rfl⟩ := hz
    change betaR h' (RealVariety.baseChange R' (algebraicSetClass V)) = betaR h (algebraicSetClass V)
    rw [RealVariety.baseChange_algebraicSetClass]
    ext i
    rw [betaR_coeff h' _ (extend_closedBoundedNonsingular hV), betaR_coeff h V hV]
    exact congrArg (fun b : ℕ => (b : ℤ)) (hbetti n V hV i)
  | zero => simp only [RingHom.map_zero]
  | add x y _ _ hx hy => simp only [RingHom.map_add, hx, hy]
  | neg x _ hx => simp only [RingHom.map_neg, hx]

/-- **Remark 3.24** in its variety form. The virtual Poincaré polynomial of the extended
variety over `R'` equals that of the original variety over `R`, using their classes in the
real-point quotient rings. -/
theorem remark_3_24_variety (h : Theorem323Statement R) (h' : Theorem323Statement R')
    (hbetti : SemialgebraicBettiBaseChange R R')
    (hgen : ClosedBoundedNonsingularGeneration R) (X : Variety.Object R) :
    betaR h' (RealVariety.cls (Variety.baseChange R' X)) = betaR h (RealVariety.cls X) := by
  simpa only [RingHom.comp_apply, RealVariety.baseChange_cls] using
    DFunLike.congr_fun (remark_3_24 h h' hbetti hgen) (RealVariety.cls X)

end MotivicMilnor.Section3
