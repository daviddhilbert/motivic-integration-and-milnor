import MilnorSection3.Zeta.RealLattice
import MilnorSection2.Radius
import MilnorSection2.Retraction
import «section 8».PuiseuxPolynomials
import «section 8».HmRing

/-!
# Section 3 · Counting homomorphisms over the real Laurent ground

The `h_m` of *Motivic integration and Milnor fiber*, §3.3, sends a doubly bounded measured
RV chart to the sum of its reduced RES classes on the `m`-lattice, indexed by corrected
weight. We apply an arbitrary coefficient homomorphism to these classes. The proofs of the
ring relations follow the disjoint-union presentation in `diamond-integral`, Section 8.

Section 2 presents the bounded RV ring over the real parameters with the empty `Γ` base
and the reduced RES ring with the named value group of the ground. We promote the chart
parameters before forming the fibre classes. The underlying sets, weights and maps are
preserved by this promotion.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicMilnor.Section3

open Classical FirstOrder FirstOrder.Language
open MotivicMilnor.Section2
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts FiniteTupleBlocks
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.RESPieces DiamondIntegral.Section8.GammaCells
open RVMeasuredProduct RVMeasuredProductProperties RVRealProducts
open RVChartDisjointUnion RVNamedTuples RVTaggedCoproduct

namespace RealHm

open RealLattice

variable (P : PuiseuxAmbient) {R : Type*} [CommRing R]
variable (θ : ReducedRESRing (realLaurentKummerGround P).toPaperGround →+* R)

local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

/-- The term of `h_m` of weight `w`. -/
def hmTerm {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+)
    (w : Γ) : PuiseuxPolynomial R :=
  AddMonoidAlgebra.single (-(m : ℚ) * ratValue π w)
    (θ (nativeRESChartClass (fibreChart P a ha m w)))

/-- **`h_m` on a bounded chart.** -/
def hmValue {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+) :
    PuiseuxPolynomial R :=
  ∑ w ∈ weights P a ha m, hmTerm P θ a ha m w

theorem hmTerm_eq_zero {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (w : Γ) (hw : w ∉ weights P a ha m) : hmTerm P θ a ha m w = 0 := by
  have he : (fibreChart P a ha m w).domain = ∅ := by
    rw [fibreChart_domain]
    exact Set.not_nonempty_iff_eq_empty.mp fun h => hw ((mem_weights P a ha m w).mpr h)
  simp [hmTerm, nativeRESChartClass_empty _ he]

/-- The sum defining `h_m` may be taken over any finite superset of the weights. -/
theorem hmValue_eq_sum {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (S : Finset Γ) (hS : weights P a ha m ⊆ S) :
    hmValue P θ a ha m = ∑ w ∈ S, hmTerm P θ a ha m w :=
  Finset.sum_subset hS fun w _ hw => hmTerm_eq_zero P θ a ha m w hw

/-- `h_m` vanishes on empty charts. -/
theorem hmValue_empty {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (h : a.domain = ∅) : hmValue P θ a ha m = 0 := by
  rw [hmValue_eq_sum P θ a ha m ∅ fun w hw => ?_]
  · simp
  · obtain ⟨u, hu, -⟩ := (mem_weights P a ha m w).mp hw
    have : u ∈ a.domain := hu.1
    rw [h] at this
    exact absurd this (Set.notMem_empty u)

/-- **`h_m` is invariant under isomorphisms.** -/
theorem hmValue_iso {k : ℕ} {a b : Chart (B P) k} (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (F : Iso a b) (m : ℕ+) :
    hmValue P θ a ha m = hmValue P θ b hb m := by
  have hbij := fibre_bijOn P ha hb F m
  have hw : weights P a ha m = weights P b hb m := Finset.ext fun w => by
    rw [mem_weights, mem_weights]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨_, (hbij w).mapsTo hu⟩
    · rintro ⟨v, hv⟩
      obtain ⟨u, hu, -⟩ := (hbij w).surjOn hv
      exact ⟨u, hu⟩
  unfold hmValue
  rw [hw]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold hmTerm
  rw [nativeRESChartClass_iso _ _ (fibreIso P ha hb F m w)]

/-! ### Disjoint unions -/

section union

variable {n k : ℕ} (a b : Data (B P) n k) (hd : Disjoint a.domain b.domain)

theorem latticeFibre_union (m : ℕ) (w : Γ) :
    latticeFibre P (disjointUnion a b hd).toChart m w =
      latticeFibre P a.toChart m w ∪ latticeFibre P b.toChart m w := by
  ext u
  constructor
  · rintro ⟨⟨hu, hl⟩, hw⟩
    rcases hu with hu | hu
    · exact Or.inl ⟨⟨hu, hl⟩, by rw [← disjointUnion_weight_left a b hd u hu]; exact hw⟩
    · exact Or.inr ⟨⟨hu, hl⟩, by rw [← disjointUnion_weight_right a b hd u hu]; exact hw⟩
  · rintro (⟨⟨hu, hl⟩, hw⟩ | ⟨⟨hu, hl⟩, hw⟩)
    · exact ⟨⟨Or.inl hu, hl⟩, by rw [disjointUnion_weight_left a b hd u hu]; exact hw⟩
    · exact ⟨⟨Or.inr hu, hl⟩, by rw [disjointUnion_weight_right a b hd u hu]; exact hw⟩

/-- **`h_m` is additive on disjoint unions.** -/
theorem hmValue_union (hu : RVMeasuredBounds.DomainBounded (disjointUnion a b hd).toChart)
    (ha : RVMeasuredBounds.DomainBounded a.toChart) (hb : RVMeasuredBounds.DomainBounded b.toChart)
    (m : ℕ+) :
    hmValue P θ (disjointUnion a b hd).toChart hu m = hmValue P θ a.toChart ha m + hmValue P θ b.toChart hb m := by
  have hterm : ∀ w, hmTerm P θ _ hu m w = hmTerm P θ _ ha m w + hmTerm P θ _ hb m w := by
    intro w
    have hdom : (fibreChart P _ hu m w).domain =
        latticeFibre P a.toChart m w ∪ latticeFibre P b.toChart m w :=
      (fibreChart_domain P _ hu m w).trans (latticeFibre_union P a b hd m w)
    have hcls : nativeRESChartClass (fibreChart P _ hu m w) =
        nativeRESChartClass (fibreChart P _ ha m w) + nativeRESChartClass (fibreChart P _ hb m w) := by
      rw [← classOn_domain (fibreChart P _ hu m w), hdom,
        classOn_union _ _ _ (latticeFibre_definable' P _ ha m w) (latticeFibre_definable' P _ hb m w)
          (fun u h => hdom ▸ Or.inl h) (fun u h => hdom ▸ Or.inr h)
          (Set.disjoint_of_subset (fun _ h => h.1.1) (fun _ h => h.1.1) hd),
        classOn_eq_of_domain (fibreChart P _ hu m w) _ (latticeFibre_definable' P _ ha m w) (fun u h => hdom ▸ Or.inl h)
          (fibreChart P _ ha m w) rfl (fun u => by simp only [Fin.cast_refl, Function.comp_id]; rfl),
        classOn_eq_of_domain (fibreChart P _ hu m w) _ (latticeFibre_definable' P _ hb m w) (fun u h => hdom ▸ Or.inr h)
          (fibreChart P _ hb m w) rfl (fun u => by simp only [Fin.cast_refl, Function.comp_id]; rfl)]
    simp only [hmTerm, hcls, map_add, AddMonoidAlgebra.single_add]
  have hS : weights P _ hu m ⊆ weights P _ ha m ∪ weights P _ hb m := by
    intro w hw
    rw [mem_weights] at hw
    obtain ⟨u, hu'⟩ := hw
    rw [latticeFibre_union] at hu'
    rcases hu' with h | h
    · exact Finset.mem_union_left _ ((mem_weights P _ ha m w).mpr ⟨u, h⟩)
    · exact Finset.mem_union_right _ ((mem_weights P _ hb m w).mpr ⟨u, h⟩)
  rw [hmValue_eq_sum P θ _ hu m _ hS, hmValue_eq_sum P θ _ ha m _ Finset.subset_union_left,
    hmValue_eq_sum P θ _ hb m _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => hterm w

end union

/-! ### One-point charts and the unit -/

theorem nativeRESChartClass_unit : nativeRESChartClass (RESChartRing.unit (B P)) = 1 := by
  change RESDimensionFreeReduction.fromOrdinary (B P)
    (RESOrdinaryRing.objectClass (RESChartRing.unit (B P))) = 1
  rw [RESOrdinaryRing.objectClass_unit, map_one]

theorem hmTerm_one_of_class {k : ℕ} (a : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (h : nativeRESChartClass (fibreChart P a ha m 1) = 1) : hmTerm P θ a ha m 1 = 1 := by
  rw [hmTerm, h, map_one, ratValue_one (one_lt_uniformizerValue P), mul_zero]
  rfl

/-- `h_m` is `1` on a one-point chart whose coordinates have lattice values. -/
theorem hmValue_tuple {nn : ℕ} (x : Fin nn → P.N) (hx : ∀ i, DefinableClosureAtBase (B P) .rv (x i))
    (h : RVMeasuredBounds.DomainBounded (tupleChart (B P) x hx)) (m : ℕ+)
    (hl : ∀ i, InLattice π m (codeValue (x i))) :
    hmValue P θ (tupleChart (B P) x hx) h m = 1 := by
  have hweight : ∀ u, (tupleChart (B P) x hx).correctedWeight u = 1 := fun u => by
    change 1 * (∏ i : Fin 0, codeValue (Fin.elim0 i)) = 1
    simp
  have hfib : latticeFibre P (tupleChart (B P) x hx) m 1 = {x} := by
    ext u
    constructor
    · rintro ⟨⟨hu, -⟩, -⟩; exact hu
    · intro hu
      have hux : u = x := hu
      rw [hux]
      exact ⟨⟨rfl, hl⟩, hweight x⟩
  have hsub : weights P _ h m ⊆ {1} := by
    intro w hw
    obtain ⟨u, -, hu⟩ := (mem_weights P _ h m w).mp hw
    rw [← hu, hweight]
    exact Finset.mem_singleton_self 1
  rw [hmValue_eq_sum P θ _ h m {1} hsub, Finset.sum_singleton]
  refine hmTerm_one_of_class P θ _ h m ?_
  rw [← nativeRESChartClass_unit P]
  refine nativeRESChartClass_iso _ _ (RVUnderlyingIsomorphisms.ofMap _ _ (fun u => u ∘ (Fin.elim0 : Fin 0 → Fin nn))
    (RVCoordinateMaps.coordinate_graph_definable (B P) _ (latticeFibre_definable' P _ h m 1) Fin.elim0)
    ⟨fun _ _ => Set.mem_univ _, fun u hu v hv _ => ?_, fun y _ => ⟨x, ?_, ?_⟩⟩)
  · have hu' : u ∈ latticeFibre P (tupleChart (B P) x hx) m 1 := hu
    have hv' : v ∈ latticeFibre P (tupleChart (B P) x hx) m 1 := hv
    rw [hfib] at hu' hv'
    exact hu'.trans hv'.symm
  · show x ∈ latticeFibre P (tupleChart (B P) x hx) m 1
    rw [hfib]; rfl
  · funext i
    exact Fin.elim0 (show Fin 0 from i)

/-- `h_m` is `1` on the unit chart. -/
theorem hmValue_unit (h : RVMeasuredBounds.DomainBounded (RVChartRing.unit (B P))) (m : ℕ+) :
    hmValue P θ (RVChartRing.unit (B P)) h m = 1 := by
  have hweight : ∀ u, (RVChartRing.unit (B P)).correctedWeight u = 1 := fun u =>
    weightedUnit_correctedWeight _ _ _ u
  have hfib : latticeFibre P (RVChartRing.unit (B P)) m 1 = Set.univ := by
    ext u
    exact ⟨fun _ => Set.mem_univ u, fun _ => ⟨⟨Set.mem_univ u, fun i => i.elim0⟩, hweight u⟩⟩
  have hsub : weights P _ h m ⊆ {1} := by
    intro w hw
    obtain ⟨u, -, hu⟩ := (mem_weights P _ h m w).mp hw
    rw [← hu, hweight]
    exact Finset.mem_singleton_self 1
  rw [hmValue_eq_sum P θ _ h m {1} hsub, Finset.sum_singleton]
  refine hmTerm_one_of_class P θ _ h m ?_
  rw [← nativeRESChartClass_unit P]
  refine class_eq_of_domain _ _ rfl fun u => ?_
  simp only [Fin.cast_refl, Function.comp_id]
  rw [fibreChart_domain, hfib]
  exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩

/-- `h_m` does not see a cast of the grade. -/
theorem hmValue_castGrade {nn k l : ℕ} (h : k = l) (a : Data (B P) nn k)
    (ha : RVMeasuredBounds.DomainBounded (castGrade h a).toChart)
    (ha' : RVMeasuredBounds.DomainBounded a.toChart) (m : ℕ+) :
    hmValue P θ (castGrade h a).toChart ha m = hmValue P θ a.toChart ha' m := by
  subst h
  rfl

section product

variable {k l : ℕ} (a : Chart (B P) k) (b : Chart (B P) l)

theorem product_weight (u : Fin (b.arity + a.arity) → P.N) :
    (product a b).correctedWeight u =
      a.correctedWeight (u ∘ headIndex b.arity a.arity) * b.correctedWeight (u ∘ tailIndex b.arity a.arity) := by
  conv_lhs => rw [← join_reconstruct b.arity a.arity u]
  exact product_weight_join a b _ _

theorem latticeDomain_product (m : ℕ) (u : Fin (b.arity + a.arity) → P.N) :
    u ∈ latticeDomain P (product a b) m ↔
      u ∘ headIndex b.arity a.arity ∈ latticeDomain P a m ∧
        u ∘ tailIndex b.arity a.arity ∈ latticeDomain P b m := by
  constructor
  · rintro ⟨⟨h1, h2⟩, hl⟩
    exact ⟨⟨h1, fun i => hl _⟩, ⟨h2, fun i => hl _⟩⟩
  · rintro ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩
    exact ⟨⟨h1, h2⟩, GammaBoundedProducts.all_coordinates b.arity a.arity
      (fun t => InLattice π m (codeValue t)) u hl1 hl2⟩

/-- The pairs of weights of `a` and `b` with product `w`. -/
def weightPairs (ha : RVMeasuredBounds.DomainBounded a) (hb : RVMeasuredBounds.DomainBounded b)
    (m : ℕ+) (w : Γ) : Finset (Γ × Γ) :=
  (weights P a ha m ×ˢ weights P b hb m).filter fun p => p.1 * p.2 = w

theorem latticeFibre_product (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (m : ℕ+) (w : Γ) :
    latticeFibre P (product a b) m w =
      ⋃ p ∈ weightPairs P a b ha hb m w, productSet (latticeFibre P a m p.1) (latticeFibre P b m p.2) := by
  ext u
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hu, hw⟩
    obtain ⟨h1, h2⟩ := (latticeDomain_product P a b m u).mp hu
    refine ⟨(a.correctedWeight (u ∘ headIndex b.arity a.arity),
      b.correctedWeight (u ∘ tailIndex b.arity a.arity)), ?_, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(mem_weights P a ha m _).mpr ⟨_, h1, rfl⟩,
      (mem_weights P b hb m _).mpr ⟨_, h2, rfl⟩⟩, ?_⟩
    rw [← product_weight]
    exact hw
  · rintro ⟨p, hp, ⟨h1, hw1⟩, ⟨h2, hw2⟩⟩
    refine ⟨(latticeDomain_product P a b m u).mpr ⟨h1, h2⟩, ?_⟩
    rw [product_weight, hw1, hw2]
    exact (Finset.mem_filter.mp hp).2

theorem weightPairs_disjoint (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (m : ℕ+) (w : Γ) :
    ((weightPairs P a b ha hb m w : Finset (Γ × Γ)) : Set (Γ × Γ)).PairwiseDisjoint
      (fun p => productSet (latticeFibre P a m p.1) (latticeFibre P b m p.2)) := by
  intro p _ q _ hpq
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩ ⟨⟨_, hq1⟩, ⟨_, hq2⟩⟩
  exact hpq (Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2))

theorem class_fibre_product (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (hab : RVMeasuredBounds.DomainBounded (product a b))
    (m : ℕ+) (w : Γ) :
    nativeRESChartClass (fibreChart P (product a b) hab m w) =
      ∑ p ∈ weightPairs P a b ha hb m w,
        nativeRESChartClass (fibreChart P a ha m p.1) * nativeRESChartClass (fibreChart P b hb m p.2) := by
  have hdom : (fibreChart P (product a b) hab m w).domain =
      ⋃ p ∈ weightPairs P a b ha hb m w, productSet (latticeFibre P a m p.1) (latticeFibre P b m p.2) :=
    (fibreChart_domain P _ hab m w).trans (latticeFibre_product P a b ha hb m w)
  have hdef : ∀ p ∈ weightPairs P a b ha hb m w, DefinableOverBase (B P)
      (fun _ : Fin (b.arity + a.arity) => .rv) (productSet (latticeFibre P a m p.1) (latticeFibre P b m p.2)) :=
    fun p _ => productSet_definable (B P) _ _ (latticeFibre_definable' P a ha m p.1)
      (latticeFibre_definable' P b hb m p.2)
  have hsub : ∀ p ∈ weightPairs P a b ha hb m w,
      productSet (latticeFibre P a m p.1) (latticeFibre P b m p.2) ⊆
        (fibreChart P (product a b) hab m w).domain := fun p hp u hu => by
    rw [hdom]; exact Set.mem_biUnion hp hu
  rw [← classOn_domain (fibreChart P (product a b) hab m w), hdom,
    classOn_biUnion _ _ _ hdef hsub (weightPairs_disjoint P a b ha hb m w)]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact (classOn_eq_of_domain (fibreChart P (product a b) hab m w) _ (hdef p hp) (hsub p hp)
    (resProduct (fibreChart P a ha m p.1) (fibreChart P b hb m p.2)) rfl
    (fun u => by simp only [Fin.cast_refl, Function.comp_id]; rfl)).trans
    (nativeRESChartClass_product _ _)

/-- **`h_m` is multiplicative.** -/
theorem hmValue_product (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (hab : RVMeasuredBounds.DomainBounded (product a b))
    (m : ℕ+) : hmValue P θ (product a b) hab m = hmValue P θ a ha m * hmValue P θ b hb m := by
  let S : Finset Γ := (weights P a ha m ×ˢ weights P b hb m).image fun p => p.1 * p.2
  have hS : weights P (product a b) hab m ⊆ S := by
    intro w hw
    obtain ⟨u, hu⟩ := (mem_weights P _ hab m w).mp hw
    rw [latticeFibre_product P a b ha hb m w] at hu
    simp only [Set.mem_iUnion, exists_prop] at hu
    obtain ⟨p, hp, -⟩ := hu
    exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hterm : ∀ w, hmTerm P θ (product a b) hab m w =
      ∑ p ∈ weightPairs P a b ha hb m w, hmTerm P θ a ha m p.1 * hmTerm P θ b hb m p.2 := by
    intro w
    have hsingle : ∀ (c : ℚ) (s : Finset (Γ × Γ)) (f : Γ × Γ → R),
        AddMonoidAlgebra.single c (∑ x ∈ s, f x) = ∑ x ∈ s, AddMonoidAlgebra.single c (f x) :=
      fun c s f => map_sum (AddMonoidAlgebra.singleAddHom c) f s
    unfold hmTerm
    rw [class_fibre_product P a b ha hb hab m w, map_sum, hsingle]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hpw⟩ := Finset.mem_filter.mp hp
    obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hp1
    rw [AddMonoidAlgebra.single_mul_single, map_mul, ← hpw,
      ratValue_mul (one_lt_uniformizerValue P) (weight_rational P ha m hw1)
        (weight_rational P hb m hw2)]
    congr 1
    ring
  rw [hmValue_eq_sum P θ _ hab m S hS]
  simp only [hterm, weightPairs]
  rw [Finset.sum_fiberwise_of_maps_to (s := weights P a ha m ×ˢ weights P b hb m) (t := S)
    (g := fun p => p.1 * p.2) (fun p hp => Finset.mem_image_of_mem _ hp)
    (f := fun p => hmTerm P θ a ha m p.1 * hmTerm P θ b hb m p.2)]
  rw [Finset.sum_product, hmValue, hmValue, Finset.sum_mul_sum]

end product

theorem finite_bounded {k : ℕ} (a : Chart (B P) k) (h : a.domain.Finite) :
    RVMeasuredBounds.DomainBounded a :=
  RVMeasuredBounds.finite_patterns_bounded a (a.finite_domain_values h)

theorem tagZero_bounded : RVMeasuredBounds.DomainBounded (tagZero (B P)) :=
  finite_bounded P _ (Set.finite_singleton _)

theorem tagOne_bounded : RVMeasuredBounds.DomainBounded (tagOne (B P)) :=
  finite_bounded P _ (Set.finite_singleton _)

theorem zeros_bounded (n : ℕ) : RVMeasuredBounds.DomainBounded (zeros (B P) n) :=
  finite_bounded P _ (Set.finite_singleton _)

theorem codeValue_zero : codeValue (iRVZero : P.N) = 1 := by
  have h : ¬ NonzeroRV (iRVZero : P.N) := fun h => h.2 rfl
  simp only [codeValue, h, ↓reduceDIte]

theorem hmValue_tagZero (h : RVMeasuredBounds.DomainBounded (tagZero (B P))) (m : ℕ+) :
    hmValue P θ (tagZero (B P)) h m = 1 :=
  hmValue_tuple P θ _ _ h m fun i => by
    fin_cases i
    change InLattice π m (codeValue (iRVZero : P.N))
    rw [codeValue_zero]; exact inLattice_one _ _

theorem hmValue_tagOne (h : RVMeasuredBounds.DomainBounded (tagOne (B P))) (m : ℕ+) :
    hmValue P θ (tagOne (B P)) h m = 1 :=
  hmValue_tuple P θ _ _ h m fun i => by
    fin_cases i
    change InLattice π m (codeValue (iRVOne : P.N))
    rw [nativeCodeValue_one]; exact inLattice_one _ _

theorem hmValue_zeros (n : ℕ) (h : RVMeasuredBounds.DomainBounded (zeros (B P) n)) (m : ℕ+) :
    hmValue P θ (zeros (B P) n) h m = 1 :=
  hmValue_tuple P θ _ _ h m fun i => by
    rw [codeValue_zero]; exact inLattice_one _ _

theorem bounded_of_domain_eq {k l : ℕ} {a : Chart (B P) k} {b : Chart (B P) l}
    (h : a.arity = b.arity) (hd : ∀ u : Fin a.arity → P.N, u ∈ a.domain ↔ u ∘ Fin.cast h.symm ∈ b.domain)
    (hb : RVMeasuredBounds.DomainBounded b) : RVMeasuredBounds.DomainBounded a := by
  obtain ⟨β, hβ⟩ := hb
  refine ⟨β, fun u hu i hi => ?_⟩
  have := hβ _ ((hd u).mp hu) (Fin.cast h i) (by simpa using hi)
  simpa using this

/-- **`h_m` is additive on tagged coproducts.** -/
theorem hmValue_coproduct {k : ℕ} (a b : Chart (B P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (hb : RVMeasuredBounds.DomainBounded b) (hc : RVMeasuredBounds.DomainBounded (coproduct a b))
    (m : ℕ+) : hmValue P θ (coproduct a b) hc m = hmValue P θ a ha m + hmValue P θ b hb m := by
  have hL1 := product_domain_bounded _ _ (tagZero_bounded P) ha
  have hL2 := product_domain_bounded _ _ hL1 (zeros_bounded P b.arity)
  have hR1 := product_domain_bounded _ _ (tagOne_bounded P) (zeros_bounded P a.arity)
  have hR2 := product_domain_bounded _ _ hR1 hb
  have hL : RVMeasuredBounds.DomainBounded (leftData a b).toChart :=
    bounded_of_domain_eq P (a := (leftData a b).toChart)
      (b := product (product (tagZero (B P)) a) (zeros (B P) b.arity)) rfl (fun u => by
      simp only [Fin.cast_refl, Function.comp_id]
      change u ∈ (leftData a b).domain ↔ u ∈ (product (product (tagZero (B P)) a) (zeros (B P) b.arity)).domain
      rw [leftData, castGrade_domain]; rfl) hL2
  have hR : RVMeasuredBounds.DomainBounded (rightData a b).toChart := hR2
  change hmValue P θ (disjointUnion (leftData a b) (rightData a b) (tagged_disjoint a b)).toChart hc m = _
  rw [hmValue_union P θ _ _ _ hc hL hR]
  congr 1
  · change hmValue P θ (castGrade (Nat.zero_add k) (leftRawData a b)).toChart hL m = _
    rw [hmValue_castGrade P θ (Nat.zero_add k) (leftRawData a b) hL hL2]
    change hmValue P θ (product (product (tagZero (B P)) a) (zeros (B P) b.arity)) hL2 m = _
    rw [hmValue_product P θ _ _ hL1 (zeros_bounded P b.arity) hL2,
      hmValue_product P θ _ _ (tagZero_bounded P) ha hL1, hmValue_tagZero, hmValue_zeros, one_mul, mul_one]
  · change hmValue P θ (product (product (tagOne (B P)) (zeros (B P) a.arity)) b) hR2 m = _
    rw [hmValue_product P θ _ _ hR1 hb hR2,
      hmValue_product P θ _ _ (tagOne_bounded P) (zeros_bounded P a.arity) hR1, hmValue_tagOne,
      hmValue_zeros, one_mul, one_mul]

/-- `h_m` as an invariant of the disjoint-union presentation of `K μRV^db[*]`. -/
def hmInvariant (m : ℕ+) :
    RVFamilyDisjointPresentation.Invariant (RVBoundedDisjointPresentation.family (B P))
      (PuiseuxPolynomial R) where
  value _ a ha := hmValue P θ a ha m
  iso _ _ _ ha hb F := hmValue_iso P θ ha hb F m
  coproduct _ a b ha hb := hmValue_coproduct P θ a b ha hb _ m
  unit := hmValue_unit P θ _ m
  product _ _ a b ha hb := hmValue_product P θ a b ha hb _ m
  empty _ a ha h := hmValue_empty P θ a ha m h


/-- If the class of the lattice part of each weight `w'` is the sum of the `c t` with
`wt t = w'`, then `h_m` is the sum of the `T^{-m r(wt t)} Θ(c t)`. -/
theorem hmValue_decomp {kk : ℕ} (a : Chart (B P) kk) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) {ι : Type*} (T : Finset ι) (wt : ι → Γ) (c : ι → RESDimensionFreeReduction.Ring (B P))
    (hfib : ∀ w', nativeRESChartClass (fibreChart P a ha m w') =
      ∑ t ∈ T.filter (fun t => wt t = w'), c t)
    (hsupp : ∀ w' ∈ weights P a ha m, ∃ t ∈ T, wt t = w') :
    hmValue P θ a ha m =
      ∑ t ∈ T, AddMonoidAlgebra.single (-(m : ℚ) * ratValue π (wt t)) (θ (c t)) := by
  rw [hmValue_eq_sum P θ a ha m (T.image wt) fun w' hw' => by
      obtain ⟨t, ht, rfl⟩ := hsupp w' hw'
      exact Finset.mem_image_of_mem wt ht,
    ← Finset.sum_fiberwise_of_maps_to (g := wt) (t := T.image wt)
      (fun t ht => Finset.mem_image_of_mem wt ht)]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [hmTerm, hfib, map_sum]
  refine (map_sum (AddMonoidAlgebra.singleAddHom (-(m : ℚ) * ratValue π w'))
    (fun t => θ (c t)) (T.filter (fun t => wt t = w'))).trans
    (Finset.sum_congr rfl fun t ht => ?_)
  rw [(Finset.mem_filter.mp ht).2]
  rfl

/-- Naming the value group of the real parameters preserves the bounded chart. -/
def promoteBounded {k : ℕ} (a : RVBoundedCharts.BoundedChart (realLaurentKummerGround P).BT k) :
    RVBoundedCharts.BoundedChart (B P) k :=
  ⟨Radius.chartBTToBGamma _ a.toChart, a.domain_bounded⟩

/-- The parameter change on the bounded ring used by Section 2. -/
def promoteChartRing :
    MeasuredBoundedRVRing (realLaurentKummerGround P).toPaperGround →+* RVBoundedRing.Ring (B P) :=
  RVBoundedRing.lift _
    { value := fun _ a => RVBoundedRing.objectClass (promoteBounded P a)
      unit := RVBoundedRing.objectClass_unit _
      product := fun _ _ a b => RVBoundedRing.objectClass_product (promoteBounded P a) (promoteBounded P b)
      iso := fun _ a b F => RVBoundedRing.objectClass_iso
        (a := promoteBounded P a) (b := promoteBounded P b) (Radius.isoBTToBGamma _ F)
      empty := fun _ a h => RVBoundedRing.objectClass_empty (promoteBounded P a) h
      scissor := fun _ a b c d h => RVBoundedRing.objectClass_scissor (promoteBounded P a)
        (promoteBounded P b) (promoteBounded P c) (promoteBounded P d) h }

theorem promoteChartRing_objectClass {k : ℕ}
    (a : RVBoundedCharts.BoundedChart (realLaurentKummerGround P).BT k) :
    promoteChartRing P (RVBoundedRing.objectClass a) =
      RVBoundedRing.objectClass (promoteBounded P a) :=
  RVBoundedRing.lift_objectClass _ _ a

end RealHm

open RealLattice

local notation "P" => DiamondIntegral.Section8.Closed.ambient
local notation "G" => closedRealLaurentKummerGround.toPaperGround

variable {R : Type*} [CommRing R] (θ : ReducedRESRing G →+* R)

/-- The ring homomorphism `h_m : MeasuredBoundedRVRing G →+* PuiseuxPolynomial R` over `ℝ((t))`
in the closed Puiseux ambient, taking coefficients via an arbitrary ring homomorphism
`θ : ReducedRESRing G →+* R`. No assumption on `θ([𝔸])` is needed for the ring relations;
evaluating at `[𝔸]` is handled separately. -/
def hm (m : ℕ+) : MeasuredBoundedRVRing G →+* PuiseuxPolynomial R :=
  ((RVFamilyDisjointPresentation.lift _ (RealHm.hmInvariant P θ m)).comp
    (RVBoundedDisjointPresentation.fromChartRing (B P))).comp (RealHm.promoteChartRing P)

/-- `h_m(U) = ∑_w Θ([U^{(m)}_w]) T^{-mw}`. The measured object is given by a bounded chart over
`ℝ((t))`; its chart is promoted to the named value-group base used for reduced RES classes.
The finite weight set and the rational coordinate relative to `val(t)` implement the sum and
its exponents. -/
theorem hm_objectClass (m : ℕ+) {k : ℕ} (a : RVBoundedCharts.BoundedChart (G).BT k) :
    hm θ m (RVBoundedRing.objectClass a) =
      RealHm.hmValue P θ (RealHm.promoteBounded P a).toChart (RealHm.promoteBounded P a).domain_bounded m := by
  change RVFamilyDisjointPresentation.lift _ _ (RVBoundedDisjointPresentation.fromChartRing (B P)
    (RealHm.promoteChartRing P (RVBoundedRing.objectClass a))) = _
  rw [RealHm.promoteChartRing_objectClass, RVBoundedDisjointPresentation.fromChartRing_class]
  exact RVFamilyDisjointPresentation.lift_objectClass _ _ _

/-- `h_m(U) = ∑_w Θ([U^{(m)}_w]) T^{-mw}`. The coefficient of a weight is displayed as the
image under `θ` of the reduced RES class of its lattice fibre. -/
theorem hm_lattice_fibre_formula (m : ℕ+) {k : ℕ} (a : RVBoundedCharts.BoundedChart (G).BT k) :
    let a' := RealHm.promoteBounded P a
    hm θ m (RVBoundedRing.objectClass a) =
      ∑ w ∈ weights P a'.toChart a'.domain_bounded m,
        AddMonoidAlgebra.single (-(m : ℚ) * ratValue (uniformizerValue P) w)
          (θ (nativeRESChartClass (fibreChart P a'.toChart a'.domain_bounded m w))) :=
  hm_objectClass θ m a

end MotivicMilnor.Section3
