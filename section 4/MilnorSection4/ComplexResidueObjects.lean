import MilnorSection4.ComplexPairs
import MilnorSection4.TConvexIntegral
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxValuePresentation

/-!
# Interpreting complex residue objects

The coordinatewise RV embedding turns the Puiseux points of a finite-valued complex residue
object into a finite-valued real residue object.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

namespace ComplexResidue

/-- Apply the coordinatewise real RV embedding to the Puiseux points of an ambient RV set. -/
def interpRVSet (P : PuiseuxAmbient) {n : ℕ}
    (A : Set (Fin n → CanonicalRV.RVSort P.N)) : Set (Fin (2 * n) → RealPuiseuxRV0) :=
  rvTupleEmbed n '' ((fun t i => ComplexPairs.ambientRVOfNormal P (t i)) ⁻¹' A)

/-- The real image of a definable complex RV set is definable. -/
theorem interpRVSet_definable (P : PuiseuxAmbient) {n : ℕ}
    (A : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      (rawRVSpace (M := P.N) n)) :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase (interpRVSet P A.carrier) := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  have hA := Trace.gammaGroundDefinable_to_real (puiseuxPaperGround P) A.definable
  have hpre := ComplexPairs.definable_preimage_elementary P.e
    (ComplexPairs.puiseuxPaperGround_S_subset_range P) hA
  have hdef := complexDefinable_to_realDefinable_carrier (n := 0) (r := n) _
    (hpre.preimage_comp (Fin.natAdd (m := n) 0))
  let rename : ∀ s, MixedVariables (2 * 0) (Fin (2 * n)) s → RVVariables (Fin (2 * n)) s
    | .vf => Fin.elim0
    | .rv => id
  unfold isRVSet
  convert hdef.pullback_relabel rename using 1
  ext a
  have happ (c : Fin 0 → ComplexPuiseux) (t : Fin n → PuiseuxOriginal.RV) :
      Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) ∘ Fin.natAdd 0 = Sum.inr ∘ t := by
    funext i
    exact Fin.append_right _ _ _
  have hval (t : Fin n → PuiseuxOriginal.RV) :
      P.e ∘ Sum.inr ∘ t = rvValues (fun i => ComplexPairs.ambientRVOfNormal P (t i)) := by
    funext i
    exact (ComplexPairs.ambientRVOfNormal_val P (t i)).symm
  change (∃ t, (fun i => ComplexPairs.ambientRVOfNormal P (t i)) ∈ A.carrier ∧
      rvTupleEmbed n t = a .rv) ↔
    ∃ (c : Fin 0 → ComplexPuiseux) (t : Fin n → PuiseuxOriginal.RV), _ ∧
      a .rv = rvTupleEmbed n t ∧
        P.e ∘ (Fin.append (Sum.inl ∘ c) (Sum.inr ∘ t) ∘ Fin.natAdd 0) ∈
        (rawRVSpace (M := P.N) n).preimage A.carrier
  simp only [happ, hval]
  constructor
  · rintro ⟨t, ht, he⟩
    let z := (fun i => ComplexPairs.ambientRVOfNormal P (t i))
    have hz : rvValues z ∈ (rawRVSpace (M := P.N) n).domain := ⟨z, rfl⟩
    have hdecode : (rawRVSpace (M := P.N) n).decode ⟨rvValues z, hz⟩ = z :=
      rvValues_injective (rvValues_decode _)
    exact ⟨Fin.elim0, t, funext (fun i => i.elim0), he.symm, ⟨hz, hdecode.symm ▸ ht⟩⟩
  · rintro ⟨_, t, _, he, hz, hmem⟩
    have hdecode : (rawRVSpace (M := P.N) n).decode ⟨_, hz⟩ =
        (fun i => ComplexPairs.ambientRVOfNormal P (t i)) :=
      rvValues_injective (rvValues_decode _)
    exact ⟨t, hdecode ▸ hmem, he.symm⟩

/-- The ambient value of a Puiseux RV point remembers exactly its rational value. -/
theorem ambientRVOfNormal_vrv_eq_iff (P : PuiseuxAmbient) (r s : PuiseuxOriginal.RV) :
    Values.vrv (ComplexPairs.ambientRVOfNormal P r) =
        Values.vrv (ComplexPairs.ambientRVOfNormal P s) ↔
      PuiseuxOriginal.value r = PuiseuxOriginal.value s := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  letI : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  have hLe (r s : PuiseuxOriginal.RV) :
      iLe (ComplexPairs.ambientRVOfNormal P r).val (ComplexPairs.ambientRVOfNormal P s).val ↔
        PuiseuxOriginal.value r ≤ PuiseuxOriginal.value s := by
    rw [ComplexPairs.ambientRVOfNormal_val, ComplexPairs.ambientRVOfNormal_val]
    change Structure.RelMap (L := LRV) Rel.rvLe ![P.e (Sum.inr r), P.e (Sum.inr s)] ↔ _
    rw [show (![P.e (Sum.inr r), P.e (Sum.inr s)] : Fin 2 → P.N) =
      P.e ∘ ![Sum.inr r, Sum.inr s] from funext (fun i => by fin_cases i <;> rfl)]
    exact (P.e.map_rel Rel.rvLe _).trans (rv_order_value (rvTag r) (rvTag s))
  rw [le_antisymm_iff, Values.vrv_le_iff, Values.vrv_le_iff, hLe, hLe]
  exact le_antisymm_iff.symm

private abbrev O := realPuiseuxValuationRing

private def valueOfOrder (q : WithTop ℚ) : O.ValueGroup :=
  q.recTopCoe 0 (fun a => O.valuation (puiseuxMonomial a (1 : ℝ)))

private theorem unsignedValue_iota (r : PuiseuxOriginal.RV) :
    let u := valueOfOrder (PuiseuxOriginal.value r)
    (unsignedValue O (rvComplexToRealPair r).1 ∈ ({0, u} : Set O.ValueGroup)) ∧
      (unsignedValue O (rvComplexToRealPair r).2 ∈ ({0, u} : Set O.ValueGroup)) := by
  have hcomp (q : Multiplicative ℚ) (c : ℝˣ) :
      unsignedValue O (realPuiseuxRVEquiv.symm (q, c) : RealPuiseuxRV0) =
        O.valuation (puiseuxMonomial q.toAdd (1 : ℝ)) := by
    rw [show q = Multiplicative.ofAdd q.toAdd from rfl, realPuiseuxRVEquiv_symm_apply,
      ← rv_coe_unit, unsignedValue_rv]
    apply le_antisymm
    all_goals
      apply (ComplexPairs.realPuiseux_orderTop_le_iff_valuation_le _ _).mp
      change (HahnSeries.single q.toAdd _).orderTop ≤ (HahnSeries.single q.toAdd _).orderTop
      rw [HahnSeries.orderTop_single (one_ne_zero : (1 : ℝ) ≠ 0),
        HahnSeries.orderTop_single c.ne_zero]
  cases r with
  | none => simp [PuiseuxOriginal.value, valueOfOrder, rvComplexToRealPair]
  | some x =>
    obtain ⟨q, a⟩ := x
    simp only [PuiseuxOriginal.value, valueOfOrder, WithTop.recTopCoe_coe, rvComplexToRealPair]
    constructor
    all_goals
      split
      · simp
      · simp only [hcomp, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]

/-- Finiteness of the unsigned complex value support implies finiteness of the signed real
value support, including coordinates mapped to the RV zero element. -/
theorem interpRVSet_finiteValues (P : PuiseuxAmbient) {n : ℕ}
    {A : Set (Fin n → CanonicalRV.RVSort P.N)}
    (hA : ((fun t i => Values.vrv (t i)) '' A).Finite) :
    (Set.range fun x : interpRVSet P A => realPuiseuxSignedLabel ∘ x.val).Finite := by
  let B (i : Fin n) : Set (WithTop ℚ) :=
    (fun t : Fin n → PuiseuxOriginal.RV => PuiseuxOriginal.value (t i)) ''
      ((fun t i => ComplexPairs.ambientRVOfNormal P (t i)) ⁻¹' A)
  have hB (i : Fin n) : (B i).Finite := by
    let f : WithTop ℚ → Values.GammaTop (M := P.N) :=
      fun q => Values.vrv (ComplexPairs.ambientRVOfNormal P
        (q.recTopCoe none fun r => some (Multiplicative.ofAdd r, 1)))
    have hq (q : WithTop ℚ) :
        PuiseuxOriginal.value
          (q.recTopCoe none (fun r => some (Multiplicative.ofAdd r, 1))) = q := by
      cases q <;> rfl
    have hf : Function.Injective f := by
      intro q r h
      exact (hq q).symm.trans (((ambientRVOfNormal_vrv_eq_iff P _ _).mp h).trans (hq r))
    apply ((hA.image (fun a => a i)).preimage hf.injOn).subset
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨fun j => Values.vrv (ComplexPairs.ambientRVOfNormal P (t j)), ⟨_, ht, rfl⟩,
      ((ambientRVOfNormal_vrv_eq_iff P _ _).mpr (hq _)).symm⟩
  let D (j : Fin (2 * n)) : Set O.ValueGroup :=
    insert 0 (valueOfOrder '' B ⟨j.val / 2, by omega⟩)
  have hD (j : Fin (2 * n)) : (D j).Finite := ((hB _).image _).insert _
  have hmem (t : Fin n → PuiseuxOriginal.RV)
      (ht : (fun i => ComplexPairs.ambientRVOfNormal P (t i)) ∈ A) (j : Fin (2 * n)) :
      unsignedValue O (rvTupleEmbed n t j) ∈ D j := by
    let i : Fin n := ⟨j.val / 2, by omega⟩
    have huv := unsignedValue_iota (t i)
    have hsub : ({0, valueOfOrder (PuiseuxOriginal.value (t i))} : Set O.ValueGroup) ⊆ D j :=
      Set.insert_subset_insert (Set.singleton_subset_iff.mpr ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    by_cases h : j.val % 2 = 0
    · have hj : j = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      refine hsub ?_
      rw [hj, rvTupleEmbed_fst]
      exact huv.1
    · have hj : j = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      refine hsub ?_
      rw [hj, rvTupleEmbed_snd]
      exact huv.2
  let E (j : Fin (2 * n)) : Set (SignedValueGroup O) :=
    insert 1 (Set.univ ×ˢ (((↑) : O.ValueGroupˣ → O.ValueGroup) ⁻¹' D j))
  have hE (j : Fin (2 * n)) : (E j).Finite :=
    (Set.finite_univ.prod ((hD j).preimage Units.val_injective.injOn)).insert 1
  refine (Set.Finite.pi' hE).subset ?_
  rintro _ ⟨⟨x, t, ht, rfl⟩, rfl⟩ j
  by_cases hzero : rvTupleEmbed n t j = 0
  · left
    change realPuiseuxSignedLabel (rvTupleEmbed n t j) = 1
    simp [hzero, signedLabel]
  · right
    refine ⟨Set.mem_univ _, ?_⟩
    change ((realPuiseuxSignedLabel (rvTupleEmbed n t j)).2 : O.ValueGroup) ∈ D j
    rw [← unsignedValue_of_signedLabel O realPuiseuxValuationRing_isOrderConvex _ hzero]
    exact hmem t ht j

private def packRVProduct (P : PuiseuxAmbient) {n m : ℕ}
    (A : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      ((rawRVSpace (M := P.N) n).prod (rawRVSpace m))) :
    GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ (rawRVSpace (n + m)) :=
  (GammaGroundMap.ofGlobal A (GammaGroundDefSet.univ _ _ _)
    (rvAppendMap (puiseuxPaperGround P).B_Γ.real n m) (fun _ => Set.mem_univ _)).image

private theorem mem_packRVProduct (P : PuiseuxAmbient) {n m : ℕ}
    (A : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      ((rawRVSpace (M := P.N) n).prod (rawRVSpace m)))
    (t : Fin (n + m) → CanonicalRV.RVSort P.N) :
    t ∈ (packRVProduct P A).carrier ↔
      (t ∘ Fin.castAdd m, t ∘ Fin.natAdd n) ∈ A.carrier := by
  change (∃ a : A, Fin.append a.val.1 a.val.2 = t) ↔ _
  constructor
  · rintro ⟨a, rfl⟩
    rw [show Fin.append a.val.1 a.val.2 ∘ Fin.castAdd m = a.val.1 from
        funext (Fin.append_left _ _),
      show Fin.append a.val.1 a.val.2 ∘ Fin.natAdd n = a.val.2 from funext (Fin.append_right _ _)]
    exact a.property
  · intro h
    exact ⟨⟨_, h⟩, Fin.append_castAdd_natAdd⟩

private theorem mem_interpRVSet_packed (P : PuiseuxAmbient) {n m : ℕ}
    (A : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      ((rawRVSpace (M := P.N) n).prod (rawRVSpace m)))
    (w : Fin (2 * n) ⊕ Fin (2 * m) → RealPuiseuxRV0) :
    w ∘ (ComplexPairs.finTwoAddEquiv n m).symm ∈ interpRVSet P (packRVProduct P A).carrier ↔
      ∃ a b, (fun i => ComplexPairs.ambientRVOfNormal P (a i),
             fun i => ComplexPairs.ambientRVOfNormal P (b i)) ∈ A.carrier ∧
        rvTupleEmbed n a = w ∘ Sum.inl ∧ rvTupleEmbed m b = w ∘ Sum.inr := by
  constructor
  · rintro ⟨t, ht, hw⟩
    refine ⟨t ∘ Fin.castAdd m, t ∘ Fin.natAdd n, (mem_packRVProduct P A _).mp ht, ?_, ?_⟩
    · funext i
      rw [← ComplexPairs.rvTupleEmbed_append_inl t i, hw]
      exact congrArg w ((ComplexPairs.finTwoAddEquiv n m).symm_apply_apply _)
    · funext i
      rw [← ComplexPairs.rvTupleEmbed_append_inr t i, hw]
      exact congrArg w ((ComplexPairs.finTwoAddEquiv n m).symm_apply_apply _)
  · rintro ⟨a, b, hmem, ha, hb⟩
    refine ⟨Fin.append a b, (mem_packRVProduct P A _).mpr ?_, ?_⟩
    · simpa only [Function.comp_def, Fin.append_left, Fin.append_right] using hmem
    · funext j
      obtain ⟨i, rfl⟩ := (ComplexPairs.finTwoAddEquiv n m).surjective j
      cases i with
      | inl i =>
        rw [ComplexPairs.rvTupleEmbed_append_inl]
        simpa only [Function.comp_def, Fin.append_left, Equiv.symm_apply_apply] using congrFun ha i
      | inr i =>
        rw [ComplexPairs.rvTupleEmbed_append_inr]
        simpa only [Function.comp_def, Fin.append_right, Equiv.symm_apply_apply] using congrFun hb i

/-- The interpretation of a relation in two RV tuples is definable. -/
theorem interpRVSet_packed_definable (P : PuiseuxAmbient) {n m : ℕ}
    (A : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      ((rawRVSpace (M := P.N) n).prod (rawRVSpace m))) :
    isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase
      {w | ∃ a b, (fun i => ComplexPairs.ambientRVOfNormal P (a i),
                   fun i => ComplexPairs.ambientRVOfNormal P (b i)) ∈ A.carrier ∧
          rvTupleEmbed n a = w ∘ Sum.inl ∧ rvTupleEmbed m b = w ∘ Sum.inr} := by
  have h := isRVSet_precomp (ComplexPairs.finTwoAddEquiv n m).symm
    (interpRVSet_definable P (packRVProduct P A))
  convert h using 1
  ext w
  exact (mem_interpRVSet_packed P A w).symm

/-- Ambient RV tuples in the Puiseux trace are precisely coordinatewise images. -/
theorem puiseuxRVTrace_iff (P : PuiseuxAmbient) {n : ℕ}
    (t : Fin n → CanonicalRV.RVSort P.N) :
    t ∈ (ComplexPairs.ambientComplexPuiseuxTraceSubstructure P).rvPoints n ↔
      ∃ r : Fin n → PuiseuxOriginal.RV,
        (fun i => ComplexPairs.ambientRVOfNormal P (r i)) = t := by
  have h := ComplexPairs.mem_complexPuiseuxMixedPoints_iff P (n := 0) (r := n) (Fin.elim0, t)
  constructor
  · intro ht
    obtain ⟨_, r, hr⟩ := h.mp ⟨fun i => i.elim0, ht⟩
    exact ⟨r, congrArg Prod.snd hr⟩
  · rintro ⟨r, rfl⟩
    exact (h.mpr ⟨Fin.elim0, r, Prod.ext (funext fun i => i.elim0) rfl⟩).2

private def interpRVEquivTrace (P : PuiseuxAmbient) {n : ℕ}
    (A : Set (Fin n → CanonicalRV.RVSort P.N)) :
    interpRVSet P A ≃ (ComplexPairs.ambientComplexPuiseuxTraceSubstructure P).rvTrace A :=
  (Equiv.Set.image _ _ (rvTupleEmbed_injective n)).symm.trans
    ((Equiv.Set.image _ _ (fun _ _ e => funext fun i =>
      ComplexPairs.ambientRVOfNormal_injective P (congrFun e i))).trans
      (Set.equivOfEq (by
        ext t
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact ⟨hr, (puiseuxRVTrace_iff P _).mpr ⟨r, rfl⟩⟩
        · rintro ⟨ht, htrace⟩
          obtain ⟨r, rfl⟩ := (puiseuxRVTrace_iff P _).mp htrace
          exact ⟨r, ht, rfl⟩)))

private theorem interpRVEquivTrace_apply (P : PuiseuxAmbient) {n : ℕ}
    (A : Set (Fin n → CanonicalRV.RVSort P.N)) (a : Fin n → PuiseuxOriginal.RV)
    (ha : (fun i => ComplexPairs.ambientRVOfNormal P (a i)) ∈ A) :
    (interpRVEquivTrace P A ⟨rvTupleEmbed n a, ⟨a, ha, rfl⟩⟩).val =
      fun i => ComplexPairs.ambientRVOfNormal P (a i) := by
  let e := Equiv.Set.image (rvTupleEmbed n)
    ((fun t i => ComplexPairs.ambientRVOfNormal P (t i)) ⁻¹' A) (rvTupleEmbed_injective n)
  have h := e.symm_apply_apply ⟨a, ha⟩
  exact congrArg (fun x i => ComplexPairs.ambientRVOfNormal P (x.val i)) h

/-- A complex definable RV bijection induces a real definable bijection on Puiseux points. -/
theorem interpRVBijection (P : PuiseuxAmbient) {n m : ℕ}
    {A : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      (rawRVSpace (M := P.N) n)}
    {B : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      (rawRVSpace (M := P.N) m)}
    (f : GammaGroundBijection A B) :
    RVDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (interpRVSet P A.carrier) (interpRVSet P B.carrier) := by
  let e := (interpRVEquivTrace P A.carrier).trans
    (((ComplexPairs.ambientComplexPuiseuxHenselianSubstructure P).traceEquivOfRVBijection f).trans
      (interpRVEquivTrace P B.carrier).symm)
  refine ⟨e, ?_⟩
  have hgraph := interpRVSet_packed_definable P f.map.graphSet
  unfold isRVSet at hgraph
  convert hgraph using 1
  ext w
  constructor
  · rintro ⟨⟨_, a, ha, rfl⟩, hleft, hright⟩
    let u : interpRVSet P A.carrier := ⟨rvTupleEmbed n a, ⟨a, ha, rfl⟩⟩
    rcases (e u).property with ⟨b, hb, hbeq⟩
    let v : interpRVSet P B.carrier := ⟨rvTupleEmbed m b, ⟨b, hb, rfl⟩⟩
    have he : e u = v := Subtype.ext hbeq.symm
    refine ⟨a, b, ?_, hleft, hbeq.trans hright⟩
    refine ⟨⟨_, ha⟩, rfl, ?_⟩
    have hh := congrArg (interpRVEquivTrace P B.carrier) he
    change (interpRVEquivTrace P B.carrier) ((interpRVEquivTrace P B.carrier).symm _) = _ at hh
    rw [Equiv.apply_symm_apply] at hh
    have hh' := congrArg Subtype.val hh
    change (f.map ⟨(interpRVEquivTrace P A.carrier u).val, _⟩).val =
      (interpRVEquivTrace P B.carrier v).val at hh'
    have hu : (⟨(interpRVEquivTrace P A.carrier u).val,
        (interpRVEquivTrace P A.carrier u).property.1⟩ : A) = ⟨_, ha⟩ :=
      Subtype.ext (interpRVEquivTrace_apply P A.carrier a ha)
    rw [hu] at hh'
    exact hh'.trans (interpRVEquivTrace_apply P B.carrier b hb)
  · rintro ⟨a, b, ⟨c, hc, hab⟩, hleft, hright⟩
    change c.val = (fun i => ComplexPairs.ambientRVOfNormal P (a i)) at hc
    change (f.map c).val = (fun i => ComplexPairs.ambientRVOfNormal P (b i)) at hab
    have ha : (fun i => ComplexPairs.ambientRVOfNormal P (a i)) ∈ A.carrier := hc ▸ c.property
    have hb : (fun i => ComplexPairs.ambientRVOfNormal P (b i)) ∈ B.carrier :=
      hab ▸ (f.map c).property
    let u : interpRVSet P A.carrier := ⟨rvTupleEmbed n a, ⟨a, ha, rfl⟩⟩
    let v : interpRVSet P B.carrier := ⟨rvTupleEmbed m b, ⟨b, hb, rfl⟩⟩
    refine ⟨u, hleft, ?_⟩
    have he : e u = v := by
      apply (interpRVEquivTrace P B.carrier).injective
      change (interpRVEquivTrace P B.carrier) ((interpRVEquivTrace P B.carrier).symm _) = _
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change (f.map ⟨(interpRVEquivTrace P A.carrier u).val, _⟩).val =
        (interpRVEquivTrace P B.carrier v).val
      have hu : (⟨(interpRVEquivTrace P A.carrier u).val,
          (interpRVEquivTrace P A.carrier u).property.1⟩ : A) = c :=
        Subtype.ext ((interpRVEquivTrace_apply P A.carrier a ha).trans hc.symm)
      rw [hu]
      exact hab.trans (interpRVEquivTrace_apply P B.carrier b hb).symm
    exact (congrArg Subtype.val he).trans hright

/-- A finite-valued definable RV set as a one-piece object of the ungraded residue category. -/
def tresSingle {J : Type} [Finite J] (A : Set (J → RealPuiseuxRV0))
    (hA : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase A)
    (hfin : (Set.range fun x : A => realPuiseuxSignedLabel ∘ x.val).Finite) : TRES :=
  ⟨RVFamily.single A hA, fun _ => hfin⟩

/-- The positive class of a real residue object. -/
def positiveClass (A : TRES) : KPlusTRES :=
  ⟨RVFamily.cls A.obj, ⟨A.obj, A.hasFiniteValues, rfl⟩⟩

/-- The Grothendieck class of a real residue object. -/
def classOf (A : TRES) : KTRES := SemiringGroupification.of KPlusTRES (positiveClass A)

/-- The empty complex set has empty real interpretation. -/
theorem interpRVSet_empty (P : PuiseuxAmbient) {n : ℕ} :
    interpRVSet P (∅ : Set (Fin n → CanonicalRV.RVSort P.N)) = ∅ := by
  simp [interpRVSet]

/-- Real interpretation preserves set difference. -/
theorem interpRVSet_sdiff (P : PuiseuxAmbient) {n : ℕ}
    (A B : Set (Fin n → CanonicalRV.RVSort P.N)) :
    interpRVSet P (A \ B) = interpRVSet P A \ interpRVSet P B :=
  Set.image_sdiff (rvTupleEmbed_injective n) _ _

/-- Real interpretation commutes with Cartesian products up to coordinate reindexing. -/
theorem interpRVSet_product (P : PuiseuxAmbient) {n m : ℕ}
    (A : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      (rawRVSpace (M := P.N) n))
    (B : GammaGroundDefSet (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ
      (rawRVSpace (M := P.N) m)) :
    RVDefinablyEquivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase.carrier
      (interpRVSet P (gammaGroundRVProductDomain A B).carrier)
      (productSet (interpRVSet P A.carrier) (interpRVSet P B.carrier)) := by
  have h := rv_reindex_equivalent realPuiseuxTCVFStructure realPuiseuxOrdFullBase
    (ComplexPairs.finTwoAddEquiv n m) _ (interpRVSet_definable P (gammaGroundRVProductDomain A B))
  convert h using 1
  ext w
  change (w ∘ Sum.inl ∈ interpRVSet P A.carrier ∧
      w ∘ Sum.inr ∈ interpRVSet P B.carrier) ↔
    w ∘ (ComplexPairs.finTwoAddEquiv n m).symm ∈
      interpRVSet P (packRVProduct P (A.prod B)).carrier
  rw [mem_interpRVSet_packed]
  constructor
  · rintro ⟨⟨a, ha, hwa⟩, b, hb, hwb⟩
    exact ⟨a, b, ⟨ha, hb⟩, hwa, hwb⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, hwa, hwb⟩
    exact ⟨⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩⟩

end ComplexResidue

open ComplexResidue

/-- The real residue object associated to a complex residue object. -/
def complexRESObject (P : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (puiseuxPaperGround P).hc (puiseuxPaperGround P).B_Γ k) : TRES :=
  tresSingle (interpRVSet P U.obj.domain.carrier) (interpRVSet_definable P U.obj.domain)
    (interpRVSet_finiteValues P U.property)

end MotivicMilnor.Section4
