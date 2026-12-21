import MilnorSection3.Zeta.RealRESm
import MilnorSection3.Zeta.RealTruncTransfer
import «section 8».TruncGood

/-!
# Section 3 · Classes of residue lines over the real ground

The literal line of value `q` is the disjoint union of its zero and the value fibre `q^♯`.
The value-fibre relation in `!K RES` identifies the second piece with the residue torus.
Consequently each line contributes the same affine-line factor in cutoff comparisons.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicMilnor.Section3.RealValueLines

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Truncation DiamondIntegral.Section8.RESPieces
open DiamondIntegral.Section8.GammaCells DiamondIntegral.Section8.PuiseuxValues
open MotivicMilnor.Section2

local notation "Amb" => Closed.ambient
local notation "K" => closedRealLaurentKummerGround
local notation "P" => closedRealLaurentKummerGround.toPaperGround
local notation "B" => closedRealLaurentKummerGround.B_Γ
local notation "Uₐ" => DiamondIntegral.Section8.Closed.ambient.N
local notation "RVSet" n => DefSet (rawRVSpace (M := Uₐ) n) (closedRealLaurentKummerGround.S : Set Uₐ)

def line (q : ℚ) : RVSet 1 :=
  Kummer.toRealDefSet P (RealRESm.valueLineDefSet q)

theorem line_finite (q : ℚ) : RealRESClasses.FiniteValues P (line q) := by
  refine (RealRESm.valueLine_finite q).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨u.val, u.property, rfl⟩

def zeroPoint : RVSet 1 :=
  ⟨{u | u 0 = 0}, Kummer.rawRV_coord_zero_definable _ 0⟩

def fibre (q : ℚ) : RVSet 1 :=
  ⟨{u | Values.vrv (u 0) = (rationalValue K q).val},
    Kummer.rawRV_coord_gamma_definable P 0 (rationalValue K q) (rationalValue_definable_rat K q)⟩

theorem finite_of_line_subset (q : ℚ) (D : RVSet 1) (hD : D.carrier ⊆ (line q).carrier) :
    RealRESClasses.FiniteValues P D := by
  refine (line_finite q).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨u.val, hD u.property⟩, rfl⟩

theorem point_finite : RealRESClasses.FiniteValues P zeroPoint :=
  finite_of_line_subset 0 _ (fun _ hu => Or.inl hu)

theorem fibre_finite (q : ℚ) : RealRESClasses.FiniteValues P (fibre q) :=
  finite_of_line_subset q _ (fun _ hu => Or.inr hu)

theorem reduced_zeroPoint : RealRESClasses.reducedClass P zeroPoint point_finite = 1 := by
  let C := DiamondEuler.resChartExt (DiamondEuler.transferBTToBGamma P)
    (Section3RVChartBridge.chartRES (nativeRESObjectOfSet (P).hc zeroPoint point_finite))
  rw [RealRESClasses.reducedClass_chart]
  change nativeRESChartClass C = 1
  have hunit : nativeRESChartClass (RESChartRing.unit B) = 1 := by
    unfold nativeRESChartClass
    rw [RESOrdinaryRing.objectClass_unit, map_one]
  rw [← hunit]
  refine nativeRESChartClass_iso C _ (RVUnderlyingIsomorphisms.ofMap _ _
    (fun x => x ∘ Fin.elim0) (RVCoordinateMaps.coordinate_graph_definable B _
      C.domain_definable Fin.elim0) ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _
    congr 1
    funext i
    change Fin 1 → CanonicalRV.RVSort Uₐ at u v
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    change u 0 = 0 at hu
    change v 0 = 0 at hv
    exact (congrArg u hi).trans (hu.trans (hv.symm.trans (congrArg v hi).symm))
  · intro y _
    refine ⟨rvValues (fun _ => 0), ⟨fun _ => 0, rfl, rfl⟩, ?_⟩
    funext i
    exact Fin.elim0 (show Fin 0 from i)

theorem reduced_fibre (q : ℚ) :
    RealRESClasses.reducedClass P (fibre q) (fibre_finite q) = Retraction.reducedRESTorusClass P := by
  let γ := rationalValue K q
  let hγ : GammaDefinableClosureAtBase B γ :=
    (gammaDefinable_B_Γ_iff_BT P _).mpr (rationalValue_definable_rat K q)
  let h1 := GammaGroupNames.one_definable_base B
  let C := RESFibreObjects.fibre B γ 1 hγ h1
  rw [RealRESClasses.reducedClass_chart]
  have hd : ∀ u : Fin 1 → Uₐ, u ∈ rvValues '' (fibre q).carrier ↔ u ∈ C.domain := by
    intro u
    change u ∈ rvValues '' (fibre q).carrier ↔
      GammaParameters.Proper u ∧ codeValue (u 0) = γ
    constructor
    · rintro ⟨v, hv, rfl⟩
      change Values.vrv (v 0) = γ.val at hv
      have hz : (v 0).val ≠ iRVZero := fun h =>
        γ.property (hv.symm.trans ((Values.vrv_eq_infinity_iff (v 0)).mpr h))
      refine ⟨fun i => ⟨(v i).property, ?_⟩, RealRESm.codeValue_eq_of_vrv (v 0) hv⟩
      rwa [Subsingleton.elim i 0]
    · rintro ⟨hu, hv⟩
      refine ⟨fun i => ⟨u i, (hu i).1⟩, ?_, rfl⟩
      change Values.vrv (⟨u 0, (hu 0).1⟩ : CanonicalRV.RVSort Uₐ) = γ.val
      let t : Code (M := Uₐ) := ⟨⟨u 0, (hu 0).1⟩, (hu 0).2⟩
      have ht : codeValue (u 0) = GammaParameters.value t := codeValue_raw t
      exact congrArg Subtype.val (ht.symm.trans hv)
  have hc := class_eq_of_domain
    (DiamondEuler.resChartExt (DiamondEuler.transferBTToBGamma P)
      (Section3RVChartBridge.chartRES (nativeRESObjectOfSet (P).hc (fibre q) (fibre_finite q))))
    C rfl (fun u => by simpa only [Fin.cast_refl, Function.comp_id, RealRESClasses.chart_domain] using hd u)
  rw [hc]
  exact congrArg (RESDimensionFreeReduction.fromGradedReduced B)
    (RESOrdinaryReduction.fibre_class B γ 1 hγ h1)

/-- The line `L_q = q^♯ ⊔ {0_q}` has class `[𝔸]` in `!K RES`, because the relation
`[q^♯] = [G_m]` in `!K RES` identifies its punctured part with the residue torus. -/
theorem reduced_line (q : ℚ) :
    RealRESClasses.reducedClass P (line q) (line_finite q) = Retraction.reducedRESAffineClass P := by
  let D : Bool → RVSet 1
    | false => zeroPoint
    | true => fibre q
  have hf : ∀ i, RealRESClasses.FiniteValues P (D i) := by
    intro i
    cases i
    · exact point_finite
    · exact fibre_finite q
  have hd : Disjoint zeroPoint.carrier (fibre q).carrier := by
    refine Set.disjoint_left.mpr fun u hz hq => ?_
    change u 0 = 0 at hz
    change Values.vrv (u 0) = (rationalValue K q).val at hq
    rw [hz, RVOperations.vrv_zero, ← Values.infinity_eq_zero] at hq
    exact (rationalValue K q).property hq.symm
  rw [RealRESClasses.reducedClass_partition P _ _ D hf, Fintype.sum_bool,
    Retraction.reducedRESAffineClass_eq]
  · change RealRESClasses.reducedClass P (fibre q) (fibre_finite q) +
      RealRESClasses.reducedClass P zeroPoint point_finite = _
    rw [reduced_zeroPoint, reduced_fibre]
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  · intro u
    change u 0 ∈ valueLineSet K q ↔ _
    constructor
    · rintro (hu | hu)
      · exact ⟨false, hu⟩
      · exact ⟨true, hu⟩
    · rintro ⟨i, hu⟩
      cases i
      · exact Or.inl hu
      · exact Or.inr hu

/-- A product of residue lines of specified value, in coordinate order. -/
def lines {n : ℕ} (q : Fin n → ℚ) : RVSet n := by
  refine ⟨{u | ∀ j, u j ∈ valueLineSet K (q j)}, ?_⟩
  have h (j : Fin n) : (rawRVSpace n).Definable (closedRealLaurentKummerGround.S : Set Uₐ)
      {u | u j ∈ valueLineSet K (q j)} :=
    Space.Definable.union (rawRVSpace n) (Kummer.rawRV_coord_zero_definable _ j)
      (Kummer.rawRV_coord_gamma_definable P j (rationalValue K (q j))
        (rationalValue_definable_rat K (q j)))
  convert Kummer.space_definable_iInter h using 1
  ext u
  simp

theorem mem_lines {n : ℕ} (q : Fin n → ℚ) (u : Fin n → CanonicalRV.RVSort Uₐ) :
    u ∈ (lines q).carrier ↔ ∀ j, u j ∈ valueLineSet K (q j) := Iff.rfl

theorem lines_finite {n : ℕ} (q : Fin n → ℚ) : RealRESClasses.FiniteValues P (lines q) := by
  let V : Fin n → Set (Values.GammaTop (M := Uₐ)) := fun j =>
    {Values.infinity, (rationalValue K (q j)).val}
  have hV : (Set.pi Set.univ V).Finite :=
    Set.Finite.pi (fun j => (Set.finite_singleton (rationalValue K (q j)).val).insert Values.infinity)
  refine hV.subset ?_
  rintro _ ⟨u, rfl⟩ j _
  rcases (mem_lines q u.val).mp u.property j with h | h
  · left
    change Values.vrv (u.val j) = Values.infinity
    rw [h, RVOperations.vrv_zero, Values.infinity_eq_zero]
  · exact Or.inr h

theorem reduced_lines {n : ℕ} (q : Fin n → ℚ) :
    RealRESClasses.reducedClass P (lines q) (lines_finite q) = Retraction.reducedRESAffineClass P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, ← reduced_zeroPoint]
    symm
    refine RealRESClasses.reducedClass_reindex P _ _ point_finite (lines_finite q)
      (Fin.elim0 : Fin 0 → Fin 1) ⟨?_, ?_, ?_⟩
    · exact fun _ _ => (mem_lines q _).mpr fun j => j.elim0
    · intro x hx y hy _
      funext i
      change x 0 = 0 at hx
      change y 0 = 0 at hy
      rw [Subsingleton.elim i 0, hx, hy]
    · intro y _
      exact ⟨fun _ => 0, rfl, Subsingleton.elim _ _⟩
  | succ n ih =>
    let r : Fin n → ℚ := q ∘ Fin.castSucc
    let A := resSetProduct (P).hc (lines r) (line (q (Fin.last n))) (lines_finite r)
      (line_finite (q (Fin.last n)))
    have hA := originalDomain_finite_values (P).hc
      ((nativeRESObjectOfSet (P).hc (lines r) (lines_finite r)).product
        (nativeRESObjectOfSet (P).hc (line (q (Fin.last n))) (line_finite (q (Fin.last n)))))
    have he : (lines q).carrier = A.carrier := by
      ext u
      rw [mem_lines, resSetProduct_mem]
      change (∀ j, u j ∈ valueLineSet K (q j)) ↔
        (∀ j : Fin n, u j.castSucc ∈ valueLineSet K (q j.castSucc)) ∧
          u (Fin.last n) ∈ valueLineSet K (q (Fin.last n))
      exact ⟨fun h => ⟨fun j => h j.castSucc, h (Fin.last n)⟩, fun ⟨ha, hb⟩ =>
        Fin.lastCases hb ha⟩
    rw [RealRESClasses.reducedClass_congr P _ A (lines_finite q) hA he]
    rw [RealRESClasses.reducedClass_product P, ih r, reduced_line, pow_succ]

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

theorem mem_valueLine (q : ℚ) (r : RV) :
    eRV Amb r ∈ valueLineSet K q ↔ r ∈ Line q := by
  cases r with
  | none =>
    have hz : eRV Amb none = 0 := by
      apply Subtype.ext
      rw [RVOperations.zero_val, ← e_iRVZero]
      rfl
    simp only [hz]
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  | some u =>
    have hn : (eRV Amb (some u)).val ≠ iRVZero := by
      rw [← e_iRVZero]
      intro h
      have hbad : some u = none := Sum.inr_injective ((Amb).e.injective h)
      cases hbad
    have hz : eRV Amb (some u) ≠ 0 := by
      intro h
      exact hn (congrArg Subtype.val h |>.trans (RVOperations.zero_val))
    have hv : Values.vrv (eRV Amb (some u)) = (qpow (uniformizerValue Amb) u.1.toAdd).val := by
      have h := Galois.codeValue_rv_some Amb u
      change codeValue (eRV Amb (some u)).val = _ at h
      rw [codeValue, dite_eq_left ⟨(eRV Amb (some u)).property, hn⟩] at h
      exact congrArg Subtype.val h
    change (eRV Amb (some u) = 0 ∨ Values.vrv (eRV Amb (some u)) = (rationalValue K q).val) ↔
      (some u = none ∨ ∃ c : ℂˣ, some u = some (Multiplicative.ofAdd q, c))
    rw [hv, show rationalValue K q = qpow (uniformizerValue Amb) q from
      RealLattice.rationalValue_eq_qpow Amb q]
    simp only [hz, false_or, reduceCtorEq, Option.some.injEq]
    constructor
    · intro h
      have he := qpow_injective (one_lt_uniformizerValue Amb) (Subtype.ext h)
      exact ⟨u.2, Prod.ext (by rw [← he]; rfl) rfl⟩
    · rintro ⟨c, rfl⟩
      rfl

/-- On the concrete trace, the ambient lines are the corresponding Puiseux residue lines. -/
theorem mem_lines_trace {n : ℕ} (q : Fin n → ℚ)
    (r : Fin n → CanonicalRV.RVSort Carrier) :
    r ∈ RealTruncTransfer.Trace (lines q) ↔ ∀ i, taggedRVEquiv (r i) ∈ Line (q i) := by
  change (elementaryRVMap (Amb).e ∘ r) ∈ (lines q).carrier ↔ _
  rw [mem_lines]
  refine forall_congr' fun i => ?_
  have h : elementaryRVMap (Amb).e (r i) = eRV Amb (taggedRVEquiv (r i)) := by
    have he : eRV Amb (taggedRVEquiv (r i)) =
        elementaryRVMap (Amb).e (rvTag (taggedRVEquiv (r i))) := rfl
    rw [he, show rvTag (taggedRVEquiv (r i)) = r i from taggedRVEquiv.symm_apply_apply _]
  simpa only [Function.comp_apply, h] using mem_valueLine (q i) (taggedRVEquiv (r i))

end MotivicMilnor.Section3.RealValueLines
