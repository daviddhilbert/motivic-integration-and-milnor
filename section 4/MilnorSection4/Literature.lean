import MilnorSection3.Literature
import MilnorSection4.QEComparison
import MilnorSection4.TConvexIntegral
import MilnorSection4.SemialgebraicEuler
import MilnorSection4.Trivialization
import MilnorSection4.ComplexMilnorFiber

/-!
# The literature used in Section 4

Section 4 of *Motivic integration and Milnor fiber* (G. Fichou and Y. Yin) relies on published
results from model theory of o-minimal and T-convex valued fields, semialgebraic geometry, and
singularity theory that are not proved from scratch in this library. This module gathers all of
them into one `Prop`-valued structure, `Section4Literature`, records the source of every field, and
derives the standard consequences reused across Section 4.

The fields are published results, with one exception: `complexMilnorBoundary` is a consequence of
published results in the form in which the proof of Theorem 4.23 uses it, for the germ charts of this
package.

Section 3's quantifier-elimination field (`section3.quantifierElimination`) implies Section 4's
ordered-field quantifier elimination for `rcfTheory` via
`eliminatesQuantifiers_rcfTheory_of_realClosedQE`, so quantifier elimination for real closed fields
appears only once.
-/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-- The literature results used in Section 4, one field for each, together with their sources. The
module docstring says which field is not a published result as it stands.

* `section3`: the inputs used in Section 3 (`Section3Literature`), including
  Tarski's uniform quantifier elimination for real closed fields (`section3.quantifierElimination`;
  A. Tarski, *A decision method for elementary algebra and geometry*, 1951; J. Bochnak, M. Coste
  and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Chapter 2 and Proposition 5.2.3).
  Ordered-field quantifier elimination for `rcfTheory` is derived from this field.
* `hQEv`: relative quantifier elimination for the proper `T`-convex theory of the universal
  definitional expansion of real closed fields (L. van den Dries and A. H. Lewenberg,
  *T-convexity and tame extensions*, J. Symbolic Logic 60 (1995), §§2–3, Theorem 3.10).
* `residueModel`: existence of the canonical ordered `T`-structure on the residue field of a proper
  `T`-convex valuation ring, together with maximal elementary residue sections and compatibility
  with parameter-free definable continuous functions (van den Dries–Lewenberg, op. cit., §2,
  Theorems 2.12 and 2.15, Remark 2.16, and Proposition 2.20).
* `pullback`: existence of residue sections for the restriction of a `T`-convex valuation ring to
  an elementary field submodel, including the trivially valued case (van den Dries–Lewenberg,
  op. cit., §2, Theorems 2.12 and 2.15, Remark 2.16, and Proposition 2.20).
* `wilkie`: the Wilkie inequality bounding the sum of relative residue rank and relative value
  dimension by one in a one-generator extension, including when the base field is trivially valued
  (L. van den Dries, *T-convexity and tame extensions II*, J. Symbolic Logic 62 (1997),
  Corollary 5.6 and Remark 5.7).
* `tyne`: the valuation property and the residue property for one-generator extensions of proper
  power-bounded `T`-convex pairs (J. Tyne, *T-Levels and T-Convexity*, Ph.D. thesis, University of
  Illinois at Urbana–Champaign, 2003, Theorems 12.10 and 13.4).
* `geometry'`: the geometric integration inputs without Holly normal form: definability of the
  induced residue structure (van den Dries, *T-convexity and tame extensions II*, Theorem A),
  nowhere density of definable residue sets with empty interior (L. van den Dries,
  *Tame topology and o-minimal structures*, Cambridge University Press, 1998, Chapter 4, (1.1) and
  (1.8)), ambient `RV`-cell decomposition with injective coordinate projections onto sets with
  interior (D. Macpherson, D. Marker and C. Steinhorn, *Weakly o-minimal structures and real closed
  fields*, Trans. Amer. Math. Soc. 352 (2000), Theorem 4.11), and smooth monotone partitions of
  unary definable field functions with differentiability, mean-value, and intermediate-value
  properties (van den Dries, *Tame topology and o-minimal structures*, Chapter 3 (1.2), Chapter 6
  §3, and Chapter 7 (2.3) and (3.2)).
* `vanDenDries`: derivation of the unary Boolean decomposition into points, order rays, value
  equalities, and open balls from the valuation property (van den Dries, *T-convexity and tame
  extensions II*, Proposition 7.6; compare Tyne, op. cit., remarks following Theorem 12.10).
* `euler'`: semilinearity of definable subsets of the unsigned value group (van den Dries,
  *T-convexity and tame extensions II*, Theorem B), together with closed-interval Euler data on
  the value group and the ordinary Euler measure and dimension-Euler classification of definable
  sets in the residue field (van den Dries, *Tame topology and o-minimal structures*, Chapters 3–4
  and Chapter 8, (2.11)).
* `mms44`: topological projection dimension in weakly o-minimal structures with definable-closure
  exchange takes maxima over finite definable unions (Macpherson–Marker–Steinhorn, op. cit.,
  Corollary 4.4).
* `mms47`: invariance of topological projection dimension under definable bijections in weakly
  o-minimal structures with definable-closure exchange (Macpherson–Marker–Steinhorn, op. cit.,
  Theorem 4.7).
* `mms412`: the rank bound comparing definable-closure independence in a saturated weakly
  o-minimal structure with topological projection dimension (Macpherson–Marker–Steinhorn, op. cit.,
  Theorem 4.12).
* `cellDecomposition`: cell decomposition of semialgebraic sets over any real closed field into
  finitely many disjoint pieces semialgebraically bijective to open unit boxes (van den Dries,
  *Tame topology and o-minimal structures*, Chapter 3, (2.11)).
* `eulerExistence`: existence of the o-minimal Euler characteristic on semialgebraic sets over
  every real closed field, invariant under semialgebraic bijections, additive on disjoint unions,
  and normalized to `1` on a point (van den Dries, *Tame topology and o-minimal structures*,
  Chapter 4, (2.1)–(2.2)).
* `trivialization`: semialgebraic trivialization of one-parameter semialgebraic families over a
  finite partition of the base line over any real closed field, in bijection form (van den Dries,
  *Tame topology and o-minimal structures*, Chapter 9, (1.2)).
* `complexMilnorBoundary`: vanishing of every semialgebraic Euler characteristic over `ℝ` on the
  boundary of the closed complex topological Milnor fibre for sufficiently small radii and fibre
  values in an étale complex germ chart, combining transversality with small spheres (for
  an isolated singularity J. Milnor, *Singular points of complex hypersurfaces*, Princeton
  University Press, 1968; in general H. A. Hamm and Lê D. T., *Un théorème de Zariski du type de
  Lefschetz*, Ann. Sci. École Norm. Sup. 6 (1973), 317–366), Poincaré duality
  for compact odd-dimensional smooth manifolds without boundary, and equality of the o-minimal and
  topological Euler characteristics on compact semialgebraic sets (M. Coste, *Real algebraic sets*,
  §1.8). -/
structure Section4Literature : Prop where
  /-- Literature inputs from Section 3 (including Tarski's quantifier elimination). -/
  section3 : MotivicMilnor.Section3.Section3Literature
  /-- Relative quantifier elimination for the proper `T`-convex theory of `rcfUnivTheory`
  (van den Dries–Lewenberg). -/
  hQEv : EliminatesQuantifiers rcfUnivConvexTheory
  /-- Canonical ordered `T`-structure on the residue field and maximal elementary residue sections
  (van den Dries–Lewenberg). -/
  residueModel : ∀ (A : Type 0) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    [rcfUnivLanguage.Structure A] (O : ValuationSubring A),
    letI := Preorder.topology A
    ∀ ho : IsTConvex rcfUnivLanguage O,
      InterpretsOrderedFieldTerms (A := A) rcfUnivTerms → A ⊨ rcfUnivTheory →
      O.valuation.IsNontrivial →
      Nonempty (TConvexResidueModel rcfUnivTheory rcfUnivTerms O ho.isOrderConvex)
  /-- Residue sections on elementary pullbacks of `T`-convex valuation rings
  (van den Dries–Lewenberg). -/
  pullback : ResidueSectionsOnElementaryPullbacks.{0, 0, 0} rcfUnivTheory
  /-- One-generator Wilkie inequality for `rcfUnivTheory` (van den Dries). -/
  wilkie : OneGeneratorWilkieBounds.{0, 0, 0, 0}
    (rcfUnivTheory_eliminatesQuantifiers
      (eliminatesQuantifiers_rcfTheory_of_realClosedQE section3.quantifierElimination))
    rcfUnivTerms rcfUnivRationalPowerGraph
  /-- Valuation and residue properties for one-generator extensions (Tyne). -/
  tyne : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
      rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
    letI := c.field; letI := c.order; letI := c.languageStructure
    HasTyneAdjunctionProperties rcfUnivTerms c.orderedTerms c.ring
  /-- Induced residue definability, nowhere density, ambient `RV`-cell decomposition, and smooth
  monotone partitions (van den Dries; Macpherson–Marker–Steinhorn; *Tame topology*). -/
  geometry' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
      rcfUnivTerms rcfUnivRationalPowerGraph A),
    c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c
  /-- Unary Boolean normal form from the valuation property (van den Dries; Tyne). -/
  vanDenDries : VanDenDries1997Proposition76.{0, 0, 0} rcfUnivTheory rcfUnivTerms
  /-- Value-group semilinearity, closed-interval Euler data, and residue-field Euler
  classification (van den Dries; *Tame topology*). -/
  euler' : ∀ {A : Type 0} (c : CanonicalQEModel rcfUnivTheory rcfUnivConvexTheory
      rcfUnivTerms rcfUnivRationalPowerGraph A), c.satisfiesTCVF →
    letI := c.field
    ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base
  /-- Finite-union law for weakly o-minimal projection dimension
  (Macpherson–Marker–Steinhorn, Corollary 4.4). -/
  mms44 : MMSFiniteUnionDimension.{0}
  /-- Bijection invariance for weakly o-minimal projection dimension
  (Macpherson–Marker–Steinhorn, Theorem 4.7). -/
  mms47 : MMSBijectionDimension.{0}
  /-- Definable-closure rank bound for weakly o-minimal projection dimension
  (Macpherson–Marker–Steinhorn, Theorem 4.12). -/
  mms412 : MMSRankDimension.{0}
  /-- Semialgebraic cell decomposition over every real closed field (*Tame topology*). -/
  cellDecomposition : SemialgebraicCellDecomposition
  /-- Existence of the o-minimal Euler characteristic on semialgebraic sets (*Tame topology*). -/
  eulerExistence : SemialgebraicEulerExistence
  /-- Semialgebraic trivialization of one-parameter families (*Tame topology*). -/
  trivialization : SemialgebraicTrivialization
  /-- Vanishing of the Euler characteristic on the boundary of the complex topological Milnor
  fibre (Milnor; Coste). -/
  complexMilnorBoundary : ComplexMilnorBoundaryEuler

namespace Section4Literature

/-- Uniform quantifier elimination for ordered-ring formulas over all real closed fields,
projected from `section3`. -/
theorem realClosedQE (L : Section4Literature) :
    MotivicMilnor.Section3.RealClosedQuantifierElimination :=
  L.section3.quantifierElimination

/-- Ordered-field quantifier elimination for `rcfTheory`, derived from `realClosedQE`. -/
theorem hQE (L : Section4Literature) : EliminatesQuantifiers rcfTheory :=
  eliminatesQuantifiers_rcfTheory_of_realClosedQE L.realClosedQE

/-- Existence of the `T`-convex integration and Euler characteristic data over `RealPuiseux`
(together with `TwoPointEulerFacts`), from `realPuiseux_tconvex_integration_and_euler`. -/
theorem integrationAndEuler (L : Section4Literature) :
    TwoPointEulerFacts ∧ Nonempty RealPuiseuxIntegrationAndEulerData :=
  realPuiseux_tconvex_integration_and_euler L.hQE L.hQEv L.residueModel L.pullback L.wilkie
    L.tyne L.geometry' L.vanDenDries L.euler' L.mms44 L.mms47 L.mms412

/-- Existence of `RealPuiseuxIntegrationAndEulerData` over `RealPuiseux`. -/
theorem nonempty_integrationAndEulerData (L : Section4Literature) :
    Nonempty RealPuiseuxIntegrationAndEulerData :=
  L.integrationAndEuler.2

/-- Existence of `RealPuiseuxTGammaAndPsiData` over `RealPuiseux`, from
`realPuiseux_tGamma_and_psiT`. -/
theorem nonempty_tGammaAndPsiData (L : Section4Literature) :
    Nonempty RealPuiseuxTGammaAndPsiData :=
  realPuiseux_tGamma_and_psiT L.hQE L.hQEv L.residueModel L.pullback L.wilkie
    L.tyne L.geometry' L.vanDenDries L.euler' L.mms44 L.mms47 L.mms412

/-- The canonical ring isomorphism `K TRES ≃+* ℤ`, from `kTRESEquivInt`. -/
def eK (L : Section4Literature) : KTRES ≃+* ℤ :=
  kTRESEquivInt L.hQE L.residueModel L.geometry' L.euler' L.mms44 L.mms47

/-- The o-minimal Euler characteristic ring isomorphism `KDef R ≃+* ℤ` for a real closed field `R`,
derived from semialgebraic cell decomposition and existence of the Euler characteristic. -/
def ominimalEuler (L : Section4Literature) (R : Type) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] : KDef R ≃+* ℤ :=
  MotivicMilnor.Section4.ominimalEuler L.cellDecomposition L.eulerExistence R

end Section4Literature

end MotivicMilnor.Section4
