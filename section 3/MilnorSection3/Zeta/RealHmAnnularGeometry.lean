import MilnorSection3.Zeta.RealLattice
import «section 8».HmAnnular

/-! # Real RES pieces of an annular generator

An annular generator has source, endpoint and shell terms. Enlargement from real to complex
Laurent parameters preserves the lattice domain and the set decompositions of all three terms.
The source pieces, the endpoint graph identifications and the shell product identifications are
definable over the real base, so their classes can be taken in the real reduced RES ring.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicMilnor.Section3.RealHmAnnularGeometry

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts RVVolumeMaps FiniteTupleBlocks
open DiamondIntegral.Section8 DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.ValueMaps DiamondIntegral.Section8.RESPieces
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open AnnularBlowup BlowupChart BlowupRelation RelativeAnnularGenerators RVMeasuredProductProperties
open RVRealProducts MotivicMilnor.Section2 RealLattice
open Hm (qpow_le_iff qpow_lt_iff qpow_zero')

variable (P : PuiseuxAmbient)

local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

/-- Promote annular data by promoting the chart and the graph of its aperture. -/
def complexDatum {k : ℕ} (D : AnnularDatum (RealLattice.B P) k) : AnnularDatum (base P) k where
  chart := complexChart P D.chart
  coordinate := D.coordinate
  finite := D.finite
  bounded := D.bounded
  aperture :=
    { aperture := D.aperture.aperture
      graph_definable := toComplex P D.aperture.graph_definable
      nonzero := D.aperture.nonzero
      nonnegative := D.aperture.nonnegative
      bound := D.aperture.bound
      bounded := D.aperture.bounded }

variable {k : ℕ} (D : AnnularDatum (RealLattice.B P) k) (m : ℕ+)


/-- The corrected weights agree after extending the base. -/
theorem weights_complex :
    weights P D.chart D.bounded m = Hm.weights P (complexDatum P D).chart (complexDatum P D).bounded m := by
  apply Finset.ext
  intro w
  rw [mem_weights, Hm.mem_weights]
  rfl

/-- The finitely many aperture values on the lattice part of the source. -/
abbrev apValues : Finset Γ := Hm.apValues P (complexDatum P D) m

theorem mem_apValues (g : Γ) :
    g ∈ apValues P D m ↔
      ∃ x ∈ latticeDomain P D.chart m, codeValue (D.aperture.aperture x) = g :=
  Hm.mem_apValues P (complexDatum P D) m g

/-- The endpoint chart of the real annular datum. -/
abbrev endC : Chart (RealLattice.B P) (1 + k) := endpointChart D.chart D.coordinate D.finite D.aperture

theorem endC_bounded : RVMeasuredBounds.DomainBounded (endC P D) :=
  endpoint_domain_bounded D.chart D.coordinate D.finite D.aperture D.bounded

/-- The shell chart of the real annular datum. -/
abbrev shC : Chart (RealLattice.B P) (1 + k) := shellChart D.chart D.coordinate D.finite D.aperture

theorem shC_bounded : RVMeasuredBounds.DomainBounded (shC P D) :=
  shell_domain_bounded D.chart D.coordinate D.finite D.aperture D.bounded

/-- The source piece of weight `w` and aperture value `g`. -/
abbrev piece (w g : Γ) : Set (Fin D.chart.arity → P.N) := Hm.piece P (complexDatum P D) m w g

/-- The graph of the aperture over the source piece. -/
abbrev endPiece (w g : Γ) : Set (Fin (1 + D.chart.arity) → P.N) := Hm.endPiece P (complexDatum P D) m w g

/-- The slice over the source piece at the `i`-th positive lattice level. -/
abbrev shellPiece (w g : Γ) (i : ℕ) : Set (Fin (1 + (1 + D.chart.arity)) → P.N) :=
  Hm.shellPiece P (complexDatum P D) m w g i

abbrev apMap (x : Fin D.chart.arity → P.N) : Fin 1 → P.N := ![D.aperture.aperture x]

abbrev gam (x : Fin D.chart.arity → P.N) : Γ := codeValue (D.aperture.aperture x)

/-- The value of a coordinate of a definable map is a definable map. -/
theorem map_coord_volume {n n' : ℕ} {A : Set (Fin n → P.N)}
    (F : (Fin n → P.N) → (Fin n' → P.N))
    (hF : DefinableOverBase (RealLattice.B P) (fun _ : Fin (n' + n) => .rv) (graphOn A F)) (j : Fin n') :
    VolumeDefinable (RealLattice.B P) A (fun u => codeValue (F u j)) := by
  -- The value map on the graph, pulled back along `u ↦ join u (F u)`.
  have hG := coord_volume_definable (RealLattice.B P) hF (tailIndex n' n j)
  let ρ : Fin (n + 1) → Fin (n' + n + 1) := Fin.cases 0 (fun i => (headIndex n' n i).succ)
  have h : DefinableOverBase (RealLattice.B P) (fun _ : Fin (n + 1) => SortTag.rv) ((fun w => w ∘ ρ) ''
      volumeGraph (graphOn A F) (fun w => codeValue (w (tailIndex n' n j)))) :=
    DefinableOverBase.image_real hG ρ
  unfold VolumeDefinable
  convert h using 1
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨hwA, h0, hwv⟩
    refine ⟨Fin.cons (w 0) (join n' n (Fin.tail w) (F (Fin.tail w))), ⟨?_, h0, ?_⟩, ?_⟩
    · exact Hm.join_mem_graphOn P F hwA
    · simp only [Fin.tail, Fin.cons_zero, Fin.cons_succ, join_tail]
      exact hwv
    · funext i
      refine Fin.cases rfl (fun i => ?_) i
      change (Fin.cons (w 0) (join n' n (Fin.tail w) (F (Fin.tail w))) : Fin (n' + n + 1) → P.N)
        ((headIndex n' n i).succ) = w i.succ
      rw [Fin.cons_succ, join_head]
      rfl
  · rintro ⟨v, ⟨hv1, hv2, hv3⟩, rfl⟩
    have hhead : Fin.tail v ∘ headIndex n' n ∈ A := hv1.1
    refine ⟨?_, hv2, ?_⟩
    · convert hhead using 1
      funext i
      rfl
    · have hF' : F (Fin.tail v ∘ headIndex n' n) = Fin.tail v ∘ tailIndex n' n := hv1.2
      change codeValue (v 0) = codeValue (F (fun i => v (headIndex n' n i).succ) j)
      have : (fun i => v (headIndex n' n i).succ) = Fin.tail v ∘ headIndex n' n := rfl
      rw [this, hF']
      exact hv3

theorem gam_volume : VolumeDefinable (RealLattice.B P) D.chart.domain (gam P D) :=
  map_coord_volume P (apMap P D) D.aperture.graph_definable 0

theorem apValue_definable {g : Γ} (hg : g ∈ apValues P D m) :
    GammaDefinableClosureAtBase (RealLattice.B P) g := by
  have hL := latticeDomain_definable P (⟨D.chart, D.bounded⟩ : RVBoundedCharts.BoundedChart (RealLattice.B P) _) m.ne_zero
  have hfin := Hm.apValues_finite P (complexDatum P D) m
  apply gamma_finset_element_definable_base (RealLattice.B P) hfin.toFinset _ g hg
  rw [hfin.coe_toFinset]
  exact image_definable (RealLattice.B P) (volume_restrict (RealLattice.B P) (gam_volume P D) hL (fun _ h => h.1))

theorem piece_subset_fibre (w g : Γ) : piece P D m w g ⊆ latticeFibre P D.chart m w :=
  Hm.piece_subset_fibre P (complexDatum P D) m w g

theorem endPiece_subset {w g : Γ} :
    endPiece P D m w g ⊆ latticeFibre P (endC P D) m (w * g) :=
  Hm.endPiece_subset P (complexDatum P D) m

theorem shellPiece_subset {w g : Γ} (i : ℕ) :
    shellPiece P D m w g i ⊆ latticeFibre P (shC P D) m (w * qpow π ((i : ℚ) / (m : ℕ))) :=
  Hm.shellPiece_subset P (complexDatum P D) m i

theorem fibre_eq_pieces (w : Γ) :
    latticeFibre P D.chart m w = ⋃ g ∈ apValues P D m, piece P D m w g :=
  Hm.fibre_eq_pieces P (complexDatum P D) m w

theorem pieces_disjoint (w : Γ) :
    ((apValues P D m : Finset Γ) : Set Γ).PairwiseDisjoint (fun g => piece P D m w g) :=
  Hm.pieces_disjoint P (complexDatum P D) m w

theorem endpoint_fibre (w' : Γ) :
    latticeFibre P (endC P D) m w' =
      ⋃ p ∈ (weights P D.chart D.bounded m ×ˢ apValues P D m).filter (fun p => p.1 * p.2 = w'),
        endPiece P D m p.1 p.2 := by
  rw [weights_complex]
  exact Hm.endpoint_fibre P (complexDatum P D) m w'

theorem endPieces_disjoint (w' : Γ) :
    (((weights P D.chart D.bounded m ×ˢ apValues P D m).filter (fun p => p.1 * p.2 = w') :
      Finset (Γ × Γ)) : Set (Γ × Γ)).PairwiseDisjoint (fun p => endPiece P D m p.1 p.2) := by
  rw [weights_complex]
  exact Hm.endPieces_disjoint P (complexDatum P D) m w'

theorem piece_definable {g : Γ} (w : Γ) (hg : g ∈ apValues P D m) :
    DefinableOverBase (RealLattice.B P) (fun _ : Fin D.chart.arity => .rv) (piece P D m w g) := by
  have hF := latticeFibre_definable' P D.chart D.bounded m w
  have h := preimage_definable (RealLattice.B P) hF (volume_restrict (RealLattice.B P) (gam_volume P D) hF
    (fun _ h => h.1.1)) (apValue_definable P D m hg)
  convert h using 1
  exact Set.ext fun x => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The class of the piece, inside the lattice part of weight `w`. -/
def pieceClass (w g : Γ) : RESDimensionFreeReduction.Ring (RealLattice.B P) :=
  classOn (fibreChart P D.chart D.bounded m w) (piece P D m w g)

/-- **The source.** The class of the lattice part of weight `w` is the sum of the classes of its
pieces. -/
theorem class_source (w : Γ) :
    nativeRESChartClass (fibreChart P D.chart D.bounded m w) =
      ∑ g ∈ apValues P D m, pieceClass P D m w g := by
  rw [← classOn_domain (fibreChart P D.chart D.bounded m w), fibreChart_domain, fibre_eq_pieces]
  exact classOn_biUnion _ _ _ (fun g hg => piece_definable P D m w hg)
    (fun g _ => fun x hx => by rw [fibreChart_domain]; exact piece_subset_fibre P D m w g hx)
    (pieces_disjoint P D m w)

theorem endPiece_definable {g : Γ} (w : Γ) (hg : g ∈ apValues P D m) :
    DefinableOverBase (RealLattice.B P) (fun _ : Fin (1 + D.chart.arity) => .rv) (endPiece P D m w g) := by
  have h := DefinableOverBase.inter (endC P D).domain_definable
    ((piece_definable P D m w hg).preimage_real (fun _ : Fin (1 + D.chart.arity) => .rv)
      (headIndex 1 D.chart.arity))
  convert h using 1
  all_goals try rfl
  refine Set.ext fun u => ?_
  change (u ∈ (endC P D).domain ∧ u ∘ headIndex 1 D.chart.arity ∈ piece P D m w g) ↔
    (u ∈ (endC P D).domain ∧ (u ∘ headIndex 1 D.chart.arity ∈ piece P D m w g ∧
      u ∈ sortedUniverse (fun _ : Fin (1 + D.chart.arity) => SortTag.rv)))
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, (endC P D).domain_definable.proper u h1⟩,
    fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

/-- **The endpoint pieces.** The graph over a piece has the class of the piece. -/
theorem endpoint_pieceClass {w g : Γ} (hg : g ∈ apValues P D m) :
    classOn (fibreChart P (endC P D) (endC_bounded P D) m (w * g)) (endPiece P D m w g) =
      pieceClass P D m w g := by
  have hsubE : endPiece P D m w g ⊆ (fibreChart P (endC P D) (endC_bounded P D) m (w * g)).domain :=
    fun u hu => by rw [fibreChart_domain]; exact endPiece_subset P D m hu
  have hsubR : piece P D m w g ⊆ (fibreChart P D.chart D.bounded m w).domain :=
    fun x hx => by rw [fibreChart_domain]; exact piece_subset_fibre P D m w g hx
  rw [pieceClass, classOn_eq _ _ (endPiece_definable P D m w hg) hsubE,
    classOn_eq _ _ (piece_definable P D m w hg) hsubR]
  refine nativeRESChartClass_iso _ _ (RVUnderlyingIsomorphisms.ofMap _ _
    (fun u => u ∘ headIndex 1 D.chart.arity)
    (RVCoordinateMaps.coordinate_graph_definable (RealLattice.B P) _ (endPiece_definable P D m w hg) _)
    ⟨fun u hu => hu.2, fun u hu v hv h => ?_, fun x hx => ⟨join 1 D.chart.arity x (apMap P D x), ?_, ?_⟩⟩)
  · change u ∈ endPiece P D m w g at hu
    change v ∈ endPiece P D m w g at hv
    rw [graph_canonical D.chart D.aperture hu.1, graph_canonical D.chart D.aperture hv.1]
    change u ∘ headIndex 1 D.chart.arity = v ∘ headIndex 1 D.chart.arity at h
    rw [h]
  · change x ∈ piece P D m w g at hx
    have hh : join 1 D.chart.arity x (apMap P D x) ∘ headIndex 1 D.chart.arity = x :=
      funext fun i => join_head _ _ _ _ i
    refine ⟨Hm.join_mem_graphOn P (apMap P D) hx.1.1, ?_⟩
    change join 1 D.chart.arity x (apMap P D x) ∘ headIndex 1 D.chart.arity ∈ piece P D m w g
    rw [hh]; exact hx
  · exact funext fun i => join_head _ _ _ _ i

theorem shellPiece_definable {g : Γ} (w : Γ) (hg : g ∈ apValues P D m) (i : ℕ) :
    DefinableOverBase (RealLattice.B P) (fun _ : Fin (1 + (1 + D.chart.arity)) => .rv) (shellPiece P D m w g i) := by
  have h1 := DefinableOverBase.inter (shC P D).domain_definable
    ((piece_definable P D m w hg).preimage_real (fun _ : Fin (1 + (1 + D.chart.arity)) => .rv)
      (xIdx D.chart))
  have hU : DefinableOverBase (RealLattice.B P) (fun _ : Fin (1 + (1 + D.chart.arity)) => .rv)
      ((shC P D).domain ∩ {u | u ∘ xIdx D.chart ∈ piece P D m w g ∧
        u ∈ sortedUniverse (fun _ : Fin (1 + (1 + D.chart.arity)) => SortTag.rv)}) := h1
  have h := preimage_definable (RealLattice.B P) hU (coord_volume_definable (RealLattice.B P) hU (sIdx D.chart))
    (qpow_definable P ((i : ℚ) / (m : ℕ)))
  convert h using 1
  refine Set.ext fun u => ?_
  change (u ∈ (shC P D).domain ∧ u ∘ xIdx D.chart ∈ piece P D m w g ∧ _) ↔ ((_ ∧ _ ∧ _) ∧ _)
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, (shC P D).domain_definable.proper u h1⟩, h3⟩,
    fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The coordinate map `u ↦ (x, s)` of the shell. -/
abbrev shellProj : Fin (1 + D.chart.arity) → Fin (1 + (1 + D.chart.arity)) :=
  join 1 D.chart.arity (xIdx D.chart) ![sIdx D.chart]

theorem shellProj_head (u : Fin (1 + (1 + D.chart.arity)) → P.N) :
    (u ∘ shellProj P D) ∘ headIndex 1 D.chart.arity = u ∘ xIdx D.chart :=
  funext fun i => by simp [Function.comp, join_head]

theorem shellProj_tail (u : Fin (1 + (1 + D.chart.arity)) → P.N) :
    (u ∘ shellProj P D) ∘ tailIndex 1 D.chart.arity = ![u (sIdx D.chart)] := by
  funext l; fin_cases l; simp [Function.comp, join_tail]

theorem torus_fibre_domain (α : Γ) (hα : GammaDefinableClosureAtBase (RealLattice.B P) α) (z : Fin 1 → P.N) :
    z ∈ (RESFibreObjects.fibre (RealLattice.B P) α 1 hα (GammaGroupNames.one_definable_base _)).domain ↔
      Proper z ∧ codeValue (z 0) = α := Iff.rfl

/-- **The shell slices.** A slice has the class of the piece times the class of a torus fibre. -/
theorem shell_pieceClass {w g : Γ} (hg : g ∈ apValues P D m) {i : ℕ} (hi1 : 1 ≤ i)
    (hiM : i ≤ Hm.level P m g) :
    classOn (fibreChart P (shC P D) (shC_bounded P D) m (w * qpow π ((i : ℚ) / (m : ℕ))))
        (shellPiece P D m w g i) =
      pieceClass P D m w g *
        nativeRESChartClass (RESFibreObjects.fibre (RealLattice.B P) (qpow π ((i : ℚ) / (m : ℕ))) 1
          (qpow_definable P _) (GammaGroupNames.one_definable_base _)) := by
  have hsubS : shellPiece P D m w g i ⊆
      (fibreChart P (shC P D) (shC_bounded P D) m (w * qpow π ((i : ℚ) / (m : ℕ)))).domain :=
    fun u hu => by rw [fibreChart_domain]; exact shellPiece_subset P D m i hu
  have hsubR : piece P D m w g ⊆ (fibreChart P D.chart D.bounded m w).domain :=
    fun x hx => by rw [fibreChart_domain]; exact piece_subset_fibre P D m w g hx
  rw [pieceClass, classOn_eq _ _ (shellPiece_definable P D m w hg i) hsubS,
    classOn_eq _ _ (piece_definable P D m w hg) hsubR, ← nativeRESChartClass_product]
  refine nativeRESChartClass_iso _ _ (RVUnderlyingIsomorphisms.ofMap _ _
    (fun u => u ∘ shellProj P D)
    (RVCoordinateMaps.coordinate_graph_definable (RealLattice.B P) _ (shellPiece_definable P D m w hg i) _)
    ⟨fun u hu => ?_, fun u hu v hv h => ?_, fun z hz => ?_⟩)
  · change u ∈ shellPiece P D m w g i at hu
    change (u ∘ shellProj P D) ∘ headIndex 1 D.chart.arity ∈ piece P D m w g ∧
      (u ∘ shellProj P D) ∘ tailIndex 1 D.chart.arity ∈ (RESFibreObjects.fibre (RealLattice.B P) _ 1 _ _).domain
    rw [shellProj_head, shellProj_tail, torus_fibre_domain]
    exact ⟨hu.2.1, fun l => by fin_cases l; exact (shell_points D.chart D.aperture hu.1).2.1, hu.2.2⟩
  · change u ∈ shellPiece P D m w g i at hu
    change v ∈ shellPiece P D m w g i at hv
    change u ∘ shellProj P D = v ∘ shellProj P D at h
    have h1 : u ∘ xIdx D.chart = v ∘ xIdx D.chart := by
      funext l
      have := congrFun h (headIndex 1 D.chart.arity l)
      simpa [shellProj, join_head, xIdx] using this
    have h2 : u (sIdx D.chart) = v (sIdx D.chart) := by
      have := congrFun h (tailIndex 1 D.chart.arity 0)
      simpa [shellProj, join_tail] using this
    rw [shell_canonical D.chart D.aperture hu.1, shell_canonical D.chart D.aperture hv.1, h1, h2]
  · change z ∘ headIndex 1 D.chart.arity ∈ piece P D m w g ∧
      z ∘ tailIndex 1 D.chart.arity ∈ (RESFibreObjects.fibre (RealLattice.B P) _ 1 _ _).domain at hz
    rw [torus_fibre_domain] at hz
    obtain ⟨hx, hzp, hzv⟩ := hz
    set x := z ∘ headIndex 1 D.chart.arity
    let u : Fin (1 + (1 + D.chart.arity)) → P.N :=
      join 1 (1 + D.chart.arity) (join 1 D.chart.arity x (apMap P D x)) (z ∘ tailIndex 1 D.chart.arity)
    have hux : u ∘ xIdx D.chart = x := funext fun l => by simp [u, xIdx, join_head]
    have hus : u (sIdx D.chart) = z (tailIndex 1 D.chart.arity 0) := by simp [u, sIdx, join_tail]
    have hgx : gam P D x = g := hx.2.2
    have hgraph : join 1 D.chart.arity x (apMap P D x) ∈ (graphChart D.chart D.aperture).domain :=
      Hm.join_mem_graphOn P (apMap P D) hx.1.1
    have hdom : u ∈ (shC P D).domain := by
      refine (VariableApertureRayCancellation.annularChart_join_iff (graphChart D.chart D.aperture)
        (aIdx D.chart) (graph_aperture_nonzero D.chart D.aperture) _ _).mpr ⟨hgraph, hzp, ?_, ?_⟩
      · refine lt_of_lt_of_eq ?_ hzv.symm
        rw [← qpow_zero' P, qpow_lt_iff]
        have hm : (0 : ℚ) < (m : ℕ) := by exact_mod_cast m.pos
        exact div_pos (by exact_mod_cast hi1) hm
      · refine hzv.trans_le ?_
        have ha : (join 1 D.chart.arity x (apMap P D x)) (aIdx D.chart) = D.aperture.aperture x := by
          simp [aIdx, join_tail]
        change _ ≤ codeValue ((join 1 D.chart.arity x (apMap P D x)) (aIdx D.chart))
        rw [ha]
        change _ ≤ gam P D x
        rw [hgx, Hm.apValue_eq_level P (complexDatum P D) m hg, qpow_le_iff]
        have hm : (0 : ℚ) < (m : ℕ) := by exact_mod_cast m.pos
        exact div_le_div_of_nonneg_right (by exact_mod_cast hiM) hm.le
    refine ⟨u, ⟨hdom, ?_, ?_⟩, ?_⟩
    · change u ∘ xIdx D.chart ∈ piece P D m w g
      rw [hux]; exact hx
    · change codeValue (u (sIdx D.chart)) = _
      rw [hus]; exact hzv
    · change u ∘ shellProj P D = z
      have hh : (u ∘ shellProj P D) ∘ headIndex 1 D.chart.arity = z ∘ headIndex 1 D.chart.arity := by
        rw [shellProj_head, hux]
      have ht : (u ∘ shellProj P D) ∘ tailIndex 1 D.chart.arity = z ∘ tailIndex 1 D.chart.arity := by
        rw [shellProj_tail, hus]
        funext l; fin_cases l; rfl
      rw [← join_reconstruct 1 D.chart.arity (u ∘ shellProj P D), hh, ht, join_reconstruct]

end MotivicMilnor.Section3.RealHmAnnularGeometry
