import MilnorSection3.RealGround
import «section 8».HmIso
import «section 8».MapLattice

/-!
# Section 3 · Lattice fibres over the real Laurent ground

The fibre `U^{(m)}_w` of a bounded measured RV chart is a real-definable RES chart.
Its domain consists of tuples whose values lie in `m⁻¹ℤ` and whose corrected weight is `w`.
Only finitely many weights occur. The arguments about finiteness and preservation of the
lattice under definable maps use the complex Laurent ground by enlarging parameters.
The fibres and their restricted isomorphisms are constructed over the real ground.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts RVVolumeMaps FiniteTupleBlocks
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.ValueMaps
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealLattice

variable (P : PuiseuxAmbient)

local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

abbrev B : Base (M := P.N) := (realLaurentKummerGround P).B_Γ

/-- Enlarge the real Laurent ground to the complex Laurent ground and eliminate ground
value-group names, which are already definable on the real ground. -/
theorem toComplex {n : ℕ} {sn : Fin n → SortTag} {A : Set (Fin n → P.N)}
    (hA : DefinableOverBase (B P) sn A) : DefinableOverBase (base P) sn A := by
  have hS : (B P).real ⊆ (base P).real := by
    have h := realLaurentKummerGround_S_subset_puiseux P
    rw [puiseuxPaperGround_S_eq] at h
    exact h
  refine hA.eliminate_definable_params (fun x hx => (subset_closureBase (base P)).1 (hS hx)) ?_
  intro γ hγ
  exact ((realLaurentKummerGround P).gamma_names γ hγ).mono hS Set.Subset.rfl

/-- The same chart with its data regarded as definable over the complex Laurent ground. -/
def complexChart {k : ℕ} (a : Chart (B P) k) : Chart (base P) k where
  arity := a.arity
  domain := a.domain
  domain_definable := toComplex P a.domain_definable
  coordinate := a.coordinate
  coordinate_definable := toComplex P a.coordinate_definable
  coordinate_proper := a.coordinate_proper
  finite_fibres := a.finite_fibres
  volume := a.volume
  volume_definable := toComplex P a.volume_definable

theorem tGamma_eq : (realLaurentKummerGround P).tGamma = π := by
  rw [realLaurentKummerGround_tGamma_eq_complex P]
  rfl

theorem rationalValue_eq_qpow (q : ℚ) :
    rationalValue (realLaurentKummerGround P) q = qpow π q :=
  HasUniqueRoots.pow_left_injective q.den_ne_zero (by
    change rationalValue (realLaurentKummerGround P) q ^ q.den = qpow π q ^ q.den
    rw [rationalValue_pow_den, qpow_pow_den, tGamma_eq])

theorem qpow_definable (q : ℚ) : GammaDefinableClosureAtBase (B P) (qpow π q) := by
  rw [← rationalValue_eq_qpow]
  exact (rationalValue_definable_rat (realLaurentKummerGround P) q).mono Set.Subset.rfl
    (Set.empty_subset _)

/-- In the concrete Puiseux model, a leading term lies on the real-ground lattice exactly
when the level-`m` Kummer automorphism fixes it. This automorphism fixes the complex Laurent
ground and hence the real Laurent ground. RV zero is fixed and has lattice code `1`. -/
theorem inLattice_iff_fixed (m : ℕ+) (r : PuiseuxOriginal.RV) :
    InLattice (realLaurentKummerGround P).tGamma m (codeValue (P.e (Sum.inr r))) ↔
      rvAction (Galois.levelRoots m) r = r := by
  rw [tGamma_eq]
  cases r with
  | none => exact ⟨fun _ => Galois.rvAction_none _, fun _ => by
      rw [Galois.codeValue_rv_none P]
      exact inLattice_one _ _⟩
  | some u => exact Galois.inLattice_iff_fixed P m u

theorem latticeBox_definable {m : ℕ} (hm : m ≠ 0) (N : ℕ) :
    GammaDefinableOverBase (B P) (DiamondIntegral.Section8.Hm.latticeBox P m N) := by
  let L := DiamondIntegral.Section8.Hm.latticeBox P m N
  have hfin : L.Finite := DiamondIntegral.Section8.Hm.latticeBox_finite P hm N
  have he : L = ⋃ γ ∈ hfin.toFinset, ({γ} : Set Γ) := by
    ext γ
    simp
  change GammaDefinableOverBase (B P) L
  rw [he]
  refine GammaOrderLogic.finite_union_definable_base (B P) _ _ fun γ hγ => ?_
  obtain ⟨z, hz⟩ := eq_qpow_of_inLattice hm ((hfin.mem_toFinset.mp hγ).1)
  rw [hz]
  exact qpow_definable P _

def latticeDomain {k : ℕ} (a : Chart (B P) k) (m : ℕ) : Set (Fin a.arity → P.N) :=
  {u | u ∈ a.domain ∧ ∀ i, InLattice π m (codeValue (u i))}

theorem latticeDomain_subset {k : ℕ} (a : Chart (B P) k) (m : ℕ) :
    latticeDomain P a m ⊆ a.domain := fun _ h => h.1

theorem forall_coord_definable {n : ℕ} {I : Set (Fin n → P.N)}
    (hI : DefinableOverBase (B P) (fun _ : Fin n => .rv) I) {L : Set Γ}
    (hL : GammaDefinableOverBase (B P) L) (s : Finset (Fin n)) :
    DefinableOverBase (B P) (fun _ : Fin n => .rv)
      {u | u ∈ I ∧ ∀ i ∈ s, codeValue (u i) ∈ L} := by
  induction s using Finset.induction_on with
  | empty => simpa using hI
  | insert j s hj ih =>
    have h := DefinableOverBase.inter ih (preimage_definable (B P) hI
      (coord_volume_definable (B P) hI j) hL)
    convert h using 1
    refine Set.ext fun u => ⟨fun ⟨hu, hl⟩ => ⟨⟨hu, fun i hi => hl i (Finset.mem_insert_of_mem hi)⟩,
      hu, hl j (Finset.mem_insert_self j s)⟩, fun ⟨⟨hu, hl⟩, _, hj'⟩ => ⟨hu, fun i hi => ?_⟩⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj'
    · exact hl i hi

theorem latticeDomain_definable {k : ℕ} (a : RVBoundedCharts.BoundedChart (B P) k) {m : ℕ}
    (hm : m ≠ 0) : DefinableOverBase (B P) (fun _ : Fin a.arity => .rv)
      (latticeDomain P a.toChart m) := by
  let aC : RVBoundedCharts.BoundedChart (base P) k := ⟨complexChart P a.toChart, a.domain_bounded⟩
  obtain ⟨N, hN⟩ := DiamondIntegral.Section8.Hm.chart_pow_bound P aC
  have he := DiamondIntegral.Section8.Hm.latticeDomain_eq_box P aC m N hN
  change latticeDomain P a.toChart m =
    {u | u ∈ a.domain ∧ ∀ i, codeValue (u i) ∈ DiamondIntegral.Section8.Hm.latticeBox P m N} at he
  rw [he]
  simpa using forall_coord_definable P a.domain_definable (latticeBox_definable P hm N) Finset.univ

theorem latticeWeights_finite {k : ℕ} (a : RVBoundedCharts.BoundedChart (B P) k) {m : ℕ}
    (hm : m ≠ 0) : (a.correctedWeight '' latticeDomain P a.toChart m).Finite :=
  DiamondIntegral.Section8.Hm.latticeWeights_finite P
    ⟨complexChart P a.toChart, a.domain_bounded⟩ hm

theorem latticeWeights_definable {k : ℕ}
    (a : RVBoundedCharts.BoundedChart (B P) k) {m : ℕ} (hm : m ≠ 0) :
    GammaDefinableOverBase (B P) (a.correctedWeight '' latticeDomain P a.toChart m) :=
  image_definable (B P) (volume_restrict (B P) (weight_volume_definable (B P) a.toChart)
    (latticeDomain_definable P a hm) (latticeDomain_subset P a.toChart m))

theorem latticeWeight_definable {k : ℕ} (a : RVBoundedCharts.BoundedChart (B P) k) {m : ℕ}
    (hm : m ≠ 0) {w : Γ} (hw : w ∈ a.correctedWeight '' latticeDomain P a.toChart m) :
    GammaDefinableClosureAtBase (B P) w := by
  have hfin := latticeWeights_finite P a hm
  refine gamma_finset_element_definable_base (B P) hfin.toFinset ?_ w (hfin.mem_toFinset.mpr hw)
  rw [hfin.coe_toFinset]
  exact latticeWeights_definable P a hm

theorem latticeWeight_rational {k : ℕ} (a : RVBoundedCharts.BoundedChart (B P) k) {m : ℕ}
    (hm : m ≠ 0) {w : Γ} (hw : w ∈ a.correctedWeight '' latticeDomain P a.toChart m) :
    ∃ q : ℚ, w = qpow π q :=
  PuiseuxValues.definable_point_rational P (toComplex P (latticeWeight_definable P a hm hw))

def latticeFibre {k : ℕ} (a : Chart (B P) k) (m : ℕ) (w : Γ) : Set (Fin a.arity → P.N) :=
  {u | u ∈ latticeDomain P a m ∧ a.correctedWeight u = w}

theorem latticeFibre_definable' {k : ℕ} (a : Chart (B P) k)
    (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+) (w : Γ) :
    DefinableOverBase (B P) (fun _ : Fin a.arity => .rv) (latticeFibre P a m w) := by
  let ab : RVBoundedCharts.BoundedChart (B P) k := ⟨a, ha⟩
  have hL := latticeDomain_definable P ab m.ne_zero
  by_cases hw : w ∈ a.correctedWeight '' latticeDomain P a m
  · exact preimage_definable (B P) hL (volume_restrict (B P)
      (weight_volume_definable (B P) a) hL (latticeDomain_subset P a m))
      (latticeWeight_definable P ab m.ne_zero hw)
  · have he : latticeFibre P a m w = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => hw ⟨u, hu.1, hu.2⟩
    rw [he]
    simpa using (BlowupChart.rv_universe_definable (B P) a.arity).compl

/-- The weight fibre as an RES chart with the original real parameter base. -/
def fibreChart {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+)
    (w : Γ) : RESChart (B P) k :=
  ⟨(RVChartRestrictions.restrict (RVChartDisjointUnion.ofChart a) (latticeFibre P a m w)
      (latticeFibre_definable' P a ha m w) (fun _ hu => hu.1.1)).toChart,
    DiamondIntegral.Section8.Hm.fibre_finite_values P (complexChart P a) ha m w⟩

theorem fibreChart_domain {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (w : Γ) : (fibreChart P a ha m w).domain = latticeFibre P a m w := rfl

def weights {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+) :
    Finset Γ :=
  (latticeWeights_finite P ⟨a, ha⟩ m.ne_zero).toFinset

theorem mem_weights {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (w : Γ) : w ∈ weights P a ha m ↔ (latticeFibre P a m w).Nonempty := by
  simp only [weights, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨u, hu, huw⟩ => ⟨u, hu, huw⟩, fun ⟨u, hu, huw⟩ => ⟨u, hu, huw⟩⟩

theorem weight_rational {k : ℕ} {a : Chart (B P) k} (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) {w : Γ} (hw : w ∈ weights P a ha m) : IsRationalValue π w := by
  obtain ⟨u, hu, huw⟩ := (mem_weights P a ha m w).mp hw
  obtain ⟨q, rfl⟩ := latticeWeight_rational P ⟨a, ha⟩ m.ne_zero ⟨u, hu, huw⟩
  exact isRationalValue_qpow _ q

/-- A real-definable map preserves the lattice, by the fixed-point argument for the level-`m`
Kummer subgroup on the complex ground. The ground extension has the same uniformizer value. -/
theorem map_lattice {n n' : ℕ} {A : Set (Fin n → P.N)}
    (hA : DefinableOverBase (B P) (fun _ : Fin n => .rv) A) (F : (Fin n → P.N) → (Fin n' → P.N))
    (hF : DefinableOverBase (B P) (fun _ : Fin (n' + n) => .rv) (graphOn A F)) (m : ℕ+)
    {u : Fin n → P.N} (hu : u ∈ A) (hl : ∀ i, InLattice π m (codeValue (u i))) (j : Fin n') :
    InLattice π m (codeValue (F u j)) :=
  DiamondIntegral.Section8.Hm.map_lattice P (toComplex P hA) F (toComplex P hF) m hu hl j

/-- The isomorphism itself is unchanged when enlarging the parameter ground. -/
def complexIso {k : ℕ} {a b : Chart (B P) k} (F : Iso a b) :
    Iso (complexChart P a) (complexChart P b) :=
  ⟨F.equiv, toComplex P F.graph_definable, F.weight_eq⟩

theorem iso_lattice {k : ℕ} {a b : Chart (B P) k} (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (F : Iso a b) (m : ℕ+) (u : a.domain)
    (hu : u.val ∈ latticeDomain P a m) : (F.equiv u).val ∈ latticeDomain P b m :=
  DiamondIntegral.Section8.Hm.iso_lattice P ha hb (complexIso P F) m u hu

abbrev isoMap {k : ℕ} {a b : Chart (B P) k} (F : Iso a b) :
    (Fin a.arity → P.N) → (Fin b.arity → P.N) :=
  RVUnderlyingIsomorphisms.Iso.extension (RVMeasuredIsomorphisms.underlying F)

theorem fibre_bijOn {k : ℕ} {a b : Chart (B P) k} (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (F : Iso a b) (m : ℕ+) (w : Γ) :
    Set.BijOn (isoMap P F) (latticeFibre P a m w) (latticeFibre P b m w) :=
  DiamondIntegral.Section8.Hm.fibre_bijOn P ha hb (complexIso P F) m w

theorem fibre_graph_definable {k : ℕ} {a b : Chart (B P) k}
    (ha : RVMeasuredBounds.DomainBounded a) (F : Iso a b) (m : ℕ+) (w : Γ) :
    DefinableOverBase (B P) (fun _ : Fin (b.arity + a.arity) => .rv)
      (graphOn (latticeFibre P a m w) (isoMap P F)) := by
  have hg := RVUnderlyingIsomorphisms.Iso.extension_graph (RVMeasuredIsomorphisms.underlying F)
  have h := hg.inter ((latticeFibre_definable' P a ha m w).preimage_real
    (fun _ : Fin (b.arity + a.arity) => .rv) (headIndex b.arity a.arity))
  convert h using 1
  refine Set.ext fun z => ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.1.1, h2⟩, h1, ?_⟩,
    fun ⟨⟨_, h2⟩, h3, _⟩ => ⟨h3, h2⟩⟩
  exact hg.proper z ⟨h1.1.1, h2⟩

/-- Restriction of a real-definable isomorphism to a lattice weight fibre. -/
def fibreIso {k : ℕ} {a b : Chart (B P) k} (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (F : Iso a b) (m : ℕ+) (w : Γ) :
    RVUnderlyingIsomorphisms.Iso (fibreChart P a ha m w).toChart (fibreChart P b hb m w).toChart :=
  RVUnderlyingIsomorphisms.ofMap _ _ (isoMap P (a := a) (b := b) F) (fibre_graph_definable P ha F m w)
    (fibre_bijOn P ha hb F m w)

end MotivicMilnor.Section3.RealLattice

namespace MotivicMilnor.Section3

/-- For a weight `w ∈ Γ` and denominator `m : ℕ+`, the `RES`-chart carving out the elements `u` of
`U` whose RV coordinates lie in the lattice `(m⁻¹ℤ)ⁿ` and whose corrected weight equals `w`.

The value group is multiplicative and the chart carries the given structural coordinates and
volume form. For the ambient chart formalism, RV-zero coordinates are allowed and are assigned
`codeValue = 1` (the lattice origin). -/
def realLatticePart (P : PuiseuxAmbient) {k : ℕ}
    (U : RVBoundedCharts.BoundedChart (RealLattice.B P) k) (m : ℕ+)
    (w : Values.Gamma (M := P.N)) : RESChart (RealLattice.B P) k :=
  RealLattice.fibreChart P U.toChart U.domain_bounded m w

/-- `realLatticePart P U m w` is nonempty for only finitely many weights `w ∈ Γ`, because the
realized weights form the image of the finite lattice domain under the corrected weight map. -/
theorem realLatticePart_finite (P : PuiseuxAmbient) {k : ℕ}
    (U : RVBoundedCharts.BoundedChart (RealLattice.B P) k) (m : ℕ+) :
    {w : Values.Gamma (M := P.N) | (realLatticePart P U m w).domain.Nonempty}.Finite := by
  refine (RealLattice.latticeWeights_finite P U m.ne_zero).subset ?_
  rintro w ⟨u, hu, huw⟩
  exact ⟨u, hu, huw⟩

end MotivicMilnor.Section3
