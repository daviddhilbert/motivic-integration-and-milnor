import MilnorSection3.Zeta.RealHmMonomial
import MilnorSection3.Zeta.RealWeightPartition

/-!
# Section 3 · Formula (3.11)

The monomial formula is obtained by cutting each weight fibre into its pieces of
constant value tuple. The initial partition records the refinement on which the
corrected weight contracts to the value group. A Section 2 monomial decomposition
of each part gives the residue coefficient and the finite sum of weights in (3.11).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.RESPieces
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

open RealLattice RealHmMonomial

/-- Partition of the chart `a` into pieces obtained by first splitting by corrected weight and
then taking the Section 2 monomial decomposition of each part, so that `a.correctedWeight`
factors through a function `sigma j i` of the RV-unit values on every piece.

The Section 2 encoding uses nonzero RV coordinates, so the covering property implies that the
domain has nonzero coordinates. -/
structure WeightedMonomialDecomposition (P : PuiseuxAmbient) {k : ℕ} (a : Chart (B P) k) where
  size : ℕ
  parts : Fin size → UnitDefSet P a.arity
  decompositions : ∀ j, MonomialDecomposition (realLaurentKummerGround P).toPaperGround (parts j)
  pairwise_disjoint : ∀ i j, i ≠ j → Disjoint (parts i).carrier (parts j).carrier
  covers : ∀ u : Fin a.arity → P.N,
    u ∈ a.domain ↔ ∃ j, u ∈ encode P '' (parts j).carrier
  sigma : ∀ j, Fin (decompositions j).size → (Fin a.arity → Values.Gamma (M := P.N)) →
    Values.Gamma (M := P.N)
  contracts : ∀ j i u, u ∈ ((decompositions j).pieces i).piece.carrier →
    a.correctedWeight (encode P u) = sigma j i (rvUnitTupleValues u)

namespace RealHmFormula

variable {P : PuiseuxAmbient} {k : ℕ} {a : Chart (B P) k}

local notation "G" => KummerGround.toPaperGround (realLaurentKummerGround P)
local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

abbrev PieceIndex (D : WeightedMonomialDecomposition P a) :=
  Σ j : Fin D.size, Fin (D.decompositions j).size

abbrev ValueTuple (a : Chart (B P) k) := Fin a.arity → Γ

/-- Apply the Section 2 monomial decomposition to each part of a weight partition. -/
def ofWeightPartition (U : UnitDefSet P a.arity)
    (hU : ∀ u, u ∈ a.domain ↔ u ∈ encode P '' U.carrier)
    {J : ℕ} (Q : Fin J → UnitDefSet P a.arity) (f : Fin J → ValueTuple a → Γ)
    (hdis : ∀ i j, i ≠ j → Disjoint (Q i).carrier (Q j).carrier)
    (hcov : ∀ u, u ∈ U.carrier ↔ ∃ j, u ∈ (Q j).carrier)
    (hf : ∀ j u, u ∈ (Q j).carrier → a.correctedWeight (encode P u) = f j (rvUnitTupleValues u)) :
    WeightedMonomialDecomposition P a where
  size := J
  parts := Q
  decompositions j := Classical.choice (monomialDecomposition_exists G (Q j))
  pairwise_disjoint := hdis
  covers u := by
    rw [hU]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨j, hj⟩ := (hcov v).mp hv
      exact ⟨j, v, hj, rfl⟩
    · rintro ⟨j, v, hv, he⟩
      exact ⟨v, (hcov v).mpr ⟨j, hv⟩, he⟩
  sigma j _ γ := f j γ
  contracts j i u hu :=
    hf j u (((Classical.choice (monomialDecomposition_exists G (Q j))).pieces_cover u).mpr ⟨i, hu⟩)

abbrev TermIndex (D : WeightedMonomialDecomposition P a) :=
  Σ _ : PieceIndex D, ValueTuple a

abbrev piece (D : WeightedMonomialDecomposition P a) (i : PieceIndex D) :=
  (D.decompositions i.1).pieces i.2

def latticeValues (D : WeightedMonomialDecomposition P a) (i : PieceIndex D) (m : ℕ+) :
    Set (ValueTuple a) :=
  {γ | γ ∈ (piece D i).values.carrier ∧ ∀ j, InLattice π m (γ j)}

theorem encode_injective {n : ℕ} : Function.Injective (@encode P n) := by
  intro u v huv
  funext i
  apply Units.ext
  apply Subtype.ext
  exact congrFun huv i

theorem piece_subset (D : WeightedMonomialDecomposition P a) (i : PieceIndex D)
    {u : UnitsTuple P a.arity} (hu : u ∈ (piece D i).piece.carrier) :
    encode P u ∈ a.domain :=
  (D.covers _).mpr ⟨i.1, u, ((D.decompositions i.1).pieces_cover u).mpr ⟨i.2, hu⟩, rfl⟩

theorem latticeValues_finite (D : WeightedMonomialDecomposition P a) (i : PieceIndex D)
    (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+) : (latticeValues D i m).Finite := by
  let aC : RVBoundedCharts.BoundedChart (base P) k := ⟨complexChart P a, ha⟩
  obtain ⟨N, hN⟩ := Hm.chart_pow_bound P aC
  refine (lattice_box_finite P m.ne_zero N).subset ?_
  rintro γ ⟨hγ, hl⟩
  rw [← (D.decompositions i.1).piece_vrv_eq i.2] at hγ
  obtain ⟨u, hu, rfl⟩ := hγ
  intro j
  refine ⟨hl j, ?_⟩
  rw [← codeValue_encode]
  exact hN (encode P u) (piece_subset D i hu) j (nonzero_encode P u j)

/-- Finite set of lattice-valued tuples in `(piece D i).values` whose coordinates lie in
`(m⁻¹ℤ)` (finite because `Dᵢ` is doubly bounded). -/
def valueFinset (D : WeightedMonomialDecomposition P a) (i : PieceIndex D)
    (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+) : Finset (ValueTuple a) :=
  (latticeValues_finite D i ha m).toFinset

theorem mem_valueFinset (D : WeightedMonomialDecomposition P a) (i : PieceIndex D)
    (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+) (γ : ValueTuple a) :
    γ ∈ valueFinset D i ha m ↔
      γ ∈ (piece D i).values.carrier ∧ ∀ j, InLattice π m (γ j) :=
  Set.Finite.mem_toFinset _

theorem value_definable (D : WeightedMonomialDecomposition P a) (i : PieceIndex D)
    (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+) {γ : ValueTuple a}
    (hγ : γ ∈ valueFinset D i ha m) (j : Fin a.arity) :
    GammaDefinableClosureAtBase (B P) (γ j) := by
  obtain ⟨z, hz⟩ := eq_qpow_of_inLattice m.ne_zero (((mem_valueFinset D i ha m γ).mp hγ).2 j)
  rw [hz]
  exact RealLattice.qpow_definable P _

def termFinset (D : WeightedMonomialDecomposition P a) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) : Finset (TermIndex D) :=
  Finset.univ.sigma fun i => valueFinset D i ha m

def weight (D : WeightedMonomialDecomposition P a) (t : TermIndex D) : Γ :=
  D.sigma t.1.1 t.1.2 t.2

def residueCoeff (D : WeightedMonomialDecomposition P a) (i : PieceIndex D) : ReducedRESRing G :=
  Retraction.resToReducedRES G (Section3RESClassCuts.ordinaryClass (piece D i).residueRESObject) *
    Retraction.reducedRESTorusClass G ^ (piece D i).freeDim

def valueFibre (D : WeightedMonomialDecomposition P a) (t : TermIndex D) : Set (Fin a.arity → P.N) :=
  encode P '' ((piece D t.1).piece.carrier ∩ rvUnitTupleValues ⁻¹' {t.2})

theorem member_fibre (D : WeightedMonomialDecomposition P a) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) {t : TermIndex D} (ht : t ∈ termFinset D ha m) :
    ∀ u ∈ valueFibre D t, u ∈ latticeFibre P a m (weight D t) := by
  rintro _ ⟨u, ⟨hu, hv⟩, rfl⟩
  change rvUnitTupleValues u = t.2 at hv
  have ht' := (mem_valueFinset D t.1 ha m t.2).mp (Finset.mem_sigma.mp ht).2
  refine ⟨⟨piece_subset D t.1 hu, fun j => ?_⟩, ?_⟩
  · rw [codeValue_encode, hv]
    exact ht'.2 j
  · rw [D.contracts t.1.1 t.1.2 u hu, hv]
    rfl

theorem valueFibre_nonempty (D : WeightedMonomialDecomposition P a) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) {t : TermIndex D} (ht : t ∈ termFinset D ha m) : (valueFibre D t).Nonempty := by
  have hv := ((mem_valueFinset D t.1 ha m t.2).mp (Finset.mem_sigma.mp ht).2).1
  rw [← (D.decompositions t.1.1).piece_vrv_eq] at hv
  obtain ⟨u, hu, hval⟩ := hv
  exact ⟨encode P u, u, ⟨hu, hval⟩, rfl⟩

theorem weight_rational (D : WeightedMonomialDecomposition P a) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) {t : TermIndex D} (ht : t ∈ termFinset D ha m) :
    IsRationalValue π (weight D t) := by
  obtain ⟨u, hu⟩ := valueFibre_nonempty D ha m ht
  exact RealLattice.weight_rational P ha m ((mem_weights P a ha m _).mpr
    ⟨u, member_fibre D ha m ht u hu⟩)

theorem fibre_union (D : WeightedMonomialDecomposition P a) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (w : Γ) :
    latticeFibre P a m w =
      ⋃ t ∈ (termFinset D ha m).filter (fun t => weight D t = w), valueFibre D t := by
  ext v
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hv, hl⟩, hw⟩
    obtain ⟨j, u, hu, rfl⟩ := (D.covers v).mp hv
    obtain ⟨i, hi⟩ := ((D.decompositions j).pieces_cover u).mp hu
    let t : TermIndex D := ⟨⟨j, i⟩, rvUnitTupleValues u⟩
    refine ⟨t, ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, u, ⟨hi, rfl⟩, rfl⟩
    · refine (mem_valueFinset D ⟨j, i⟩ ha m _).mpr ⟨?_, fun l => ?_⟩
      · rw [← (D.decompositions j).piece_vrv_eq]
        exact ⟨u, hi, rfl⟩
      · change InLattice π m (rvUnitTupleValues u l)
        rw [← codeValue_encode]
        exact hl l
    · exact (D.contracts j i u hi).symm.trans hw
  · rintro ⟨t, ⟨ht, rfl⟩, hv⟩
    exact member_fibre D ha m ht v hv

theorem fibres_disjoint (D : WeightedMonomialDecomposition P a) :
    (Set.univ : Set (TermIndex D)).PairwiseDisjoint (valueFibre D) := by
  rintro ⟨⟨j, i⟩, γ⟩ _ ⟨⟨j', i'⟩, γ'⟩ _ h
  refine Set.disjoint_left.mpr ?_
  rintro v ⟨u, ⟨hu, uv⟩, hv⟩ ⟨u', ⟨hu', uv'⟩, hv'⟩
  obtain rfl : u = u' := encode_injective (P := P) (hv.trans hv'.symm)
  have hj : j = j' := by
    by_contra hj
    exact Set.disjoint_left.mp (D.pairwise_disjoint j j' hj)
      (((D.decompositions j).pieces_cover u).mpr ⟨i, hu⟩)
      (((D.decompositions j').pieces_cover u).mpr ⟨i', hu'⟩)
  subst j'
  have hi : i = i' := by
    by_contra hi
    exact Set.disjoint_left.mp ((D.decompositions j).pieces_pairwise_disjoint i i' hi) hu hu'
  subst i'
  change rvUnitTupleValues u = γ at uv
  change rvUnitTupleValues u = γ' at uv'
  exact h (by rw [← uv, ← uv'])

theorem class_fibres (D : WeightedMonomialDecomposition P a) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (w : Γ) :
    nativeRESChartClass (fibreChart P a ha m w) =
      ∑ t ∈ (termFinset D ha m).filter (fun t => weight D t = w), residueCoeff D t.1 := by
  let C := fibreChart P a ha m w
  let T := (termFinset D ha m).filter (fun t => weight D t = w)
  have ht (t) (ht : t ∈ T) := (Finset.mem_filter.mp ht).1
  have hv (t) (ht' : t ∈ T) := value_definable D t.1 ha m (Finset.mem_sigma.mp (ht t ht')).2
  have dom (t) (ht' : t ∈ T) :
      (Section3RVChartBridge.chartRES (pieceFibreRES P (piece D t.1) t.2 (hv t ht'))).domain =
        valueFibre D t :=
    pieceFibre_domain P (piece D t.1) t.2 (hv t ht')
  have hdef (t) (ht' : t ∈ T) :
      DefinableOverBase (B P) (fun _ : Fin a.arity => .rv) (valueFibre D t) :=
    (dom t ht') ▸ (Section3RVChartBridge.chartRES
      (pieceFibreRES P (piece D t.1) t.2 (hv t ht'))).domain_definable
  have hsub (t) (ht' : t ∈ T) : valueFibre D t ⊆ C.domain := by
    intro u hu
    have h' := member_fibre D ha m (ht t ht') u hu
    rw [(Finset.mem_filter.mp ht').2] at h'
    exact h'
  change nativeRESChartClass C = ∑ t ∈ T, _
  rw [← classOn_domain C, fibreChart_domain P a ha m w, fibre_union D ha m w,
    classOn_biUnion _ _ _ hdef hsub
    ((fibres_disjoint D).subset (Set.subset_univ _))]
  refine Finset.sum_congr rfl fun t ht' => ?_
  let F := Section3RVChartBridge.chartRES (pieceFibreRES P (piece D t.1) t.2 (hv t ht'))
  have hc : classOn C (valueFibre (a := a) D t) = nativeRESChartClass F :=
    classOn_eq_of_domain C _ (hdef t ht') (hsub t ht') F rfl
      (fun u => by
        change u ∈ valueFibre (a := a) D t ↔ u ∈ F.domain
        exact Set.ext_iff.mp (dom t ht').symm u)
  refine hc.trans ?_
  exact pieceFibre_class P (piece D t.1) t.2 (hv t ht') (by
    rw [(D.decompositions t.1.1).piece_vrv_eq]
    exact ((mem_valueFinset D t.1 ha m t.2).mp (Finset.mem_sigma.mp (ht t ht')).2).1)

theorem hmValue_monomial {R : Type*} [CommRing R] (θ : ReducedRESRing G →+* R)
    (D : WeightedMonomialDecomposition P a) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+) :
    RealHm.hmValue P θ a ha m =
      ∑ j, ∑ i, AddMonoidAlgebra.single 0 (θ (residueCoeff D ⟨j, i⟩)) *
        ∑ γ ∈ valueFinset D ⟨j, i⟩ ha m,
          AddMonoidAlgebra.single (-(m : ℚ) * ratValue π (D.sigma j i γ)) (1 : R) := by
  rw [RealHm.hmValue_decomp P θ a ha m (termFinset D ha m) (weight D)
    (fun t => residueCoeff D t.1) (class_fibres D ha m)]
  · rw [termFinset, Finset.sum_sigma]
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rfl
  · intro w hw
    obtain ⟨u, hu⟩ := (mem_weights P a ha m w).mp hw
    rw [fibre_union D ha m w] at hu
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter] at hu
    obtain ⟨t, ht, _⟩ := hu
    exact ⟨t, ht.1, ht.2⟩

end RealHmFormula

/-- The chart is assumed to have its domain in the paper's nonzero RV sort. The initial parts
come from the real-definable contraction partition, and each part has its own Section 2
monomial decomposition. -/
theorem weightedMonomialDecomposition_exists (P : PuiseuxAmbient) {k : ℕ}
    (a : Chart (B P) k) (h : ∀ u ∈ a.domain, Proper u) :
    Nonempty (WeightedMonomialDecomposition P a) := by
  obtain ⟨_, Q, f, hdis, hcov, hf⟩ := correctedWeight_value_partition P a h
  exact ⟨RealHmFormula.ofWeightPartition (RealWeightPartition.unitDomain P a)
    (RealWeightPartition.mem_domain_iff P a h) Q (fun j => (f j).val) hdis hcov hf⟩

local notation "P" => DiamondIntegral.Section8.Closed.ambient
local notation "G" => closedRealLaurentKummerGround.toPaperGround

/-- Equation (3.11): `h_m(U) = ∑ᵢ Θ([Vᵢ])[G_m]^{ℓᵢ} ∑_{γ ∈ D_{i,m}} T^{-m σᵢ(γ)}`.

The indices are grouped by the initial corrected-weight partition and the Section 2
monomial pieces within it. Each `valueFinset` is `Dᵢ ∩ (m⁻¹ℤ)ⁿ`. The coefficient
is the image under `θ` of the residue class times the indicated power of the torus
class. Multiplicative values are converted to rational exponents relative to `v(t)`.
-/
theorem formula_3_11 {R : Type*} [CommRing R] (θ : ReducedRESRing G →+* R)
    (m : ℕ+) {k : ℕ} (U : RVBoundedCharts.BoundedChart (G).BT k)
    (D : WeightedMonomialDecomposition P (RealHm.promoteBounded P U).toChart) :
    hm θ m (RVBoundedRing.objectClass U) =
      ∑ j, ∑ i, AddMonoidAlgebra.single 0
          (θ (Retraction.resToReducedRES G
            (Section3RESClassCuts.ordinaryClass ((D.decompositions j).pieces i).residueRESObject)) *
            (θ (Retraction.reducedRESTorusClass G)) ^ ((D.decompositions j).pieces i).freeDim) *
        ∑ γ ∈ RealHmFormula.valueFinset D ⟨j, i⟩ (RealHm.promoteBounded P U).domain_bounded m,
          AddMonoidAlgebra.single (-(m : ℚ) * ratValue (uniformizerValue P) (D.sigma j i γ)) (1 : R) := by
  rw [hm_objectClass]
  have h := RealHmFormula.hmValue_monomial θ D (RealHm.promoteBounded P U).domain_bounded m
  rw [h]
  simp only [RealHmFormula.residueCoeff, map_mul, map_pow]
  rfl

end MotivicMilnor.Section3
