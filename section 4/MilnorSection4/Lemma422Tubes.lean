import MilnorSection4.ComplexPairs
import MilnorSection4.TConvexIntegral

/-! Euler characteristics of real residue tubes. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section3
open scoped TensorProduct

namespace MotivicMilnor.Section4

/-- The two Euler characteristics take opposite values on the real maximal ideal. -/
theorem chiT_maximalIdeal (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) :
    chiTb I T (kTVFClass maximalIdealTVF) = 1 ∧
      chiTg I T (kTVFClass maximalIdealTVF) = -1 := by
  letI := Preorder.topology RealPuiseux
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue realPuiseuxValuationRing) :=
    residueLinearOrder realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue realPuiseuxValuationRing) :=
    standardStructure (Residue realPuiseuxValuationRing)
  let ptObj := residuePointObject realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex
    realPuiseuxRVPow realPuiseuxOrdFullBase
  have hM : ringIntegralT I (kTVFClass maximalIdealTVF) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar)) tcvfPointClass := by
    rw [kTVFClass, maximalIdealTVF, TConvexIntegral.fieldClass_maximalIdeal_eq_lift_point,
      ← liftClassHom_class I.liftsRV ⟨1, ptObj⟩, ringIntegralT_lift]
    rfl
  constructor
  · exact (congrArg T.ETbQuot hM).trans ((T.ETbQuot_mk _).trans T.ETb_point)
  · exact (congrArg T.ETgQuot hM).trans ((T.ETgQuot_mk _).trans T.ETg_point)

namespace Lemma422Tubes

private abbrev O := realPuiseuxValuationRing
private abbrev M := realPuiseuxTCVFStructure
private abbrev B := realPuiseuxOrdFullBase
private abbrev RV := RealPuiseuxRV0

/-- The class of an RV object with finitely many signed values, with its degree forgotten. -/
def ungradedClass {m : ℕ} (U : RVObject M B m) (hU : U.IsResidue M B realPuiseuxSignedLabel) :
    KTRES :=
  forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar (residueClass U hU))

/-- Forgetting the label and degree leaves the class of the definable carrier. -/
theorem ungradedClass_eq_single {m : ℕ} (U : RVObject M B m)
    (hU : U.IsResidue M B realPuiseuxSignedLabel) :
    ungradedClass U hU = SemiringGroupification.of KPlusTRES
      ⟨RVFamily.cls (RVFamily.single U.carrier U.definable),
        RVFamily.single U.carrier U.definable, fun _ => hU, rfl⟩ := by
  rw [ungradedClass, forgetDegreeRingHom, SemiringGroupification.map_of]
  apply congrArg (SemiringGroupification.of KPlusTRES)
  apply Subtype.ext
  exact forgetDegree_class M B realPuiseuxSignedLabel U hU

/-- On the lift of a residue object, the bounded retraction forgets the degree and the geometric
retraction also applies the sign of the degree. -/
theorem chiT_lift_residue (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) {m : ℕ} (U : RVObject M B m)
    (hU : U.IsResidue M B realPuiseuxSignedLabel) :
    letI := Preorder.topology RealPuiseux
    let a := SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨m, U⟩)
    chiTb I T a = ungradedClass U hU ∧
      chiTg I T a = ((-1 : ℤ) ^ m) • ungradedClass U hU := by
  letI := Preorder.topology RealPuiseux
  let x := SemiringGroupification.of KPlusTRESStar (residueClass U hU)
  have hx : x ∈ KTRESGraded m := AddSubgroup.subset_closure ⟨U, hU, rfl⟩
  have h1 : (1 : KTGammaStar) ∈ KTGamma 0 := by
    let V := tGammaSingle ({Fin.elim0} : Set (Fin 0 → RealPuiseuxGamma))
      (TConvexIntegral.tGammaDefinable_singleton _)
    have hV : tGammaClass V = 1 := by
      apply Quotient.sound
      exact RingConGen.Rel.of _ _ (TGammaRelation.one V ⟨{
        default := ⟨PUnit.unit, ⟨Fin.elim0, Set.mem_singleton _⟩⟩
        uniq := fun ⟨⟨⟩, ⟨z, _⟩⟩ => by
          congr 1
          apply Subtype.ext
          exact Subsingleton.elim z Fin.elim0 }⟩)
    exact AddSubgroup.subset_closure ⟨V, by rw [hV, map_one]⟩
  have hpsi : T.psiT (x ⊗ₜ[KTGammaFinStar] (1 : KTGammaStar)) =
      SemiringGroupification.of KPlusTRVStar (objectClass M B ⟨m, U⟩) := by
    rw [T.psiT_tmul, map_one, mul_one, includeResidueRingHom, SemiringGroupification.map_of,
      includeResidue_class]
  have hint : ringIntegralT I (SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨m, U⟩)) =
      Ideal.Quotient.mk (Ideal.span ({tcvfClassP - 1} : Set KTRVStar))
        (T.psiT (x ⊗ₜ[KTGammaFinStar] (1 : KTGammaStar))) := by
    rw [hpsi, ← liftClassHom_class I.liftsRV ⟨m, U⟩, ringIntegralT_lift]
  dsimp only
  constructor
  · rw [chiTb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hint,
      T.ETbQuot_mk, T.ETb_psiT hx h1, map_one, pow_zero, mul_one, one_zsmul]
    rfl
  · rw [chiTg, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hint,
      T.ETgQuot_mk, T.ETg_psiT hx h1, map_one, mul_one]
    rfl

private abbrev X := CanonicalSort O

/-- The mixed carrier of a lift pulled back by a translation that depends on its RV tags. -/
def tubeCarrier {m : ℕ} (U : RVObject M B m) (shift : (Fin U.arity → RV) → Fin m → RealPuiseux) :
    Set (SortedAssignment X (ObjectLift.Vars U)) :=
  {a | ∃ r : U.carrier, r.val = a .rv ∧
    ∀ i, rv O (a .vf i + shift (a .rv) i) = U.label r i}

/-- Translating each VF fiber of a tagged tube gives the lift of its nonzero RV label. -/
theorem tubeCarrier_equiv_lift {m : ℕ} (U : RVObject M B m)
    (shift : (Fin U.arity → RV) → Fin m → RealPuiseux)
    (hshift : DefinableRelation M B.carrier (U := ObjectLift.Vars U) (V := ObjectLift.Vars U)
      (fun a b => a .rv = b .rv ∧ ∀ i, b .vf i = a .vf i + shift (a .rv) i)) :
    MixedDefinablyEquivalent M B (tubeCarrier U shift) (ObjectLift.carrier U) := by
  let e : SortedAssignment X (ObjectLift.Vars U) ≃ SortedAssignment X (ObjectLift.Vars U) :=
    { toFun a := fun s => match s with
        | .vf => fun i => a .vf i + shift (a .rv) i
        | .rv => a .rv
      invFun a := fun s => match s with
        | .vf => fun i => a .vf i - shift (a .rv) i
        | .rv => a .rv
      left_inv a := by
        funext s i
        cases s with
        | vf => exact add_sub_cancel_right _ _
        | rv => rfl
      right_inv a := by
        funext s i
        cases s with
        | vf => exact sub_add_cancel _ _
        | rv => rfl }
  have he (a : SortedAssignment X (ObjectLift.Vars U)) :
      a ∈ tubeCarrier U shift ↔ e a ∈ ObjectLift.carrier U := by
    change (∃ r : U.carrier, r.val = a .rv ∧
      ∀ i, rv O (a .vf i + shift (a .rv) i) = U.label r i) ↔
      ∃ r : U.carrier, r.val = a .rv ∧
        U.label r = (fun i => rv O (a .vf i + shift (a .rv) i))
    exact ⟨fun ⟨r, hr, hv⟩ => ⟨r, hr, funext fun i => (hv i).symm⟩,
      fun ⟨r, hr, hv⟩ => ⟨r, hr, fun i => (congrFun hv i).symm⟩⟩
  refine ⟨e.subtypeEquiv he, ?_⟩
  have hgraph := hshift.transpose.inter_left (ObjectLift.definable U) |>.transpose
  apply hgraph.congr
  intro a b
  have hab : (a .rv = b .rv ∧ ∀ i, b .vf i = a .vf i + shift (a .rv) i) ↔ e a = b := by
    constructor
    · rintro ⟨hr, hv⟩
      funext s i
      cases s with
      | vf => exact (hv i).symm
      | rv => exact congrFun hr i
    · intro h
      exact ⟨congrFun h .rv, fun i => (congrFun (congrFun h .vf) i).symm⟩
  change ((a .rv = b .rv ∧ ∀ i, b .vf i = a .vf i + shift (a .rv) i) ∧
    b ∈ ObjectLift.carrier U) ↔ ∃ _ : a ∈ tubeCarrier U shift, e a = b
  rw [hab]
  exact ⟨fun ⟨h, hb⟩ => ⟨(he a).mpr (h.symm ▸ hb), h⟩,
    fun ⟨ha, h⟩ => ⟨h, h ▸ (he a).mp ha⟩⟩

/-- A tagged residue tube has the ungraded residue Euler characteristic, with a degree sign for
geometric integration. -/
theorem chiT_residueTube (I : RealPuiseuxIntegrationAndEulerData)
    (T : RealPuiseuxTGammaAndPsiData) {m : ℕ} (U : RVObject M B m)
    (hU : U.IsResidue M B realPuiseuxSignedLabel) :
    letI := Preorder.topology RealPuiseux
    ∀ (A : VFObject M B) (shift : (Fin U.arity → RV) → Fin m → RealPuiseux),
    DefinableRelation M B.carrier (U := ObjectLift.Vars U) (V := ObjectLift.Vars U)
      (fun a b => a .rv = b .rv ∧ ∀ i, b .vf i = a .vf i + shift (a .rv) i) →
    MixedDefinablyEquivalent M B A.2.carrier (tubeCarrier U shift) →
      chiTb I T (kTVFClass A) = ungradedClass U hU ∧
        chiTg I T (kTVFClass A) = ((-1 : ℤ) ^ m) • ungradedClass U hU := by
  letI := Preorder.topology RealPuiseux
  intro A shift hshift hA
  have hclass : kTVFClass A =
      SemiringGroupification.of KPlusTVFStar (liftObjectClass ⟨m, U⟩) := by
    apply congrArg (SemiringGroupification.of KPlusTVFStar)
    exact fieldClass_of_iso M B (hA.trans (tubeCarrier_equiv_lift U shift hshift))
  rw [hclass]
  exact chiT_lift_residue I T U hU

/-- Tags for which a specified coordinate of the residue label is zero. -/
def zeroGuard {m n : ℕ} {W : Set (Fin n → RV)} (p : W → Fin m → RV) (i : Fin m) :
    Set (Fin n → RV) := {r | ∃ x : W, x.val = r ∧ p x i = 0}

/-- The vanishing condition on an RV label is definable on the tag space. -/
theorem zeroGuard_definable {m n : ℕ} {W : Set (Fin n → RV)} (p : W → Fin m → RV)
    (hp : SortedDefinableOver M B.carrier (rvGraph p)) (i : Fin m) :
    isRVSet M B (zeroGuard p i) := by
  have hg : DefinableRelation M B.carrier (U := RVVariables (Fin n)) (V := RVVariables (Fin m))
      (fun a b => ∃ r : W, r.val = a .rv ∧ p r = b .rv) := by
    let f : ∀ s, RVVariables (Fin n ⊕ Fin m) s →
        SumVariables (RVVariables (Fin n)) (RVVariables (Fin m)) s
      | .vf => PEmpty.elim
      | .rv => id
    exact hp.pullback_relabel f
  have hzero := SortedDefinableOver.coordinate_eq_parameter (M := M) (A := B.carrier)
    (Var := RVVariables (Fin m)) .rv i ⟨(0 : RV), Set.mem_univ _⟩
  have h := hg.preimage hzero
  change SortedDefinableOver M B.carrier {a : SortedAssignment X (RVVariables (Fin n)) |
    a .rv ∈ zeroGuard p i}
  convert h using 1
  ext a
  constructor
  · rintro ⟨r, hr, hi⟩
    exact ⟨(fun s => match s with | .vf => PEmpty.elim | .rv => p r), hi, r, hr, rfl⟩
  · rintro ⟨b, hi, r, hr, h⟩
    exact ⟨r, hr, (congrFun h i).trans hi⟩

/-- A tube translation adds a chosen representative at each zero coordinate. -/
def tubeShift {m n : ℕ} {W : Set (Fin n → RV)} (p : W → Fin m → RV)
    (b : W → Fin m → RealPuiseux) (r : Fin n → RV) (i : Fin m) : RealPuiseux :=
  if h : r ∈ W then if p ⟨r, h⟩ i = 0 then b ⟨r, h⟩ i else 0 else 0

/-- Replacing the zero coordinates of a finite-to-one label by nonzero RV values gives an RV
object with the original tag space. -/
def tubeRVObject {m n : ℕ} (W : Set (Fin n → RV)) (hW : isRVSet M B W)
    (p : W → Fin m → RV) (hp : SortedDefinableOver M B.carrier (rvGraph p))
    (hf : ∀ y, (p ⁻¹' {y}).Finite) (b : W → Fin m → RealPuiseux) (hb : ∀ x i, b x i ≠ 0)
    (hbrv : SortedDefinableOver M B.carrier (rvGraph (fun x : W => rv O ∘ b x))) :
    RVObject M B m where
  arity := n
  carrier := W
  definable := hW
  label x i := if p x i = 0 then rv O (b x i) else p x i
  graph := by
    let A := RVVariables (Fin n)
    let V := RVVariables (Fin m)
    let VV := RVVariables (Fin m ⊕ Fin m)
    let fp : ∀ s, RVVariables (Fin n ⊕ Fin m) s → SumVariables A VV s
      | .vf => PEmpty.elim
      | .rv => Sum.map id Sum.inl
    let fb : ∀ s, RVVariables (Fin n ⊕ Fin m) s → SumVariables A VV s
      | .vf => PEmpty.elim
      | .rv => Sum.map id Sum.inr
    have hg : DefinableRelation M B.carrier (U := A) (V := VV)
        (fun a y => ∃ x : W, x.val = a .rv ∧ p x = y .rv ∘ Sum.inl ∧
          rv O ∘ b x = y .rv ∘ Sum.inr) := by
      let h : DefinableRelation M B.carrier (U := A) (V := VV)
          (fun a y => (∃ x : W, x.val = a .rv ∧ p x = y .rv ∘ Sum.inl) ∧
            ∃ x : W, x.val = a .rv ∧ rv O ∘ b x = y .rv ∘ Sum.inr) :=
        (hp.pullback_relabel fp).inter (hbrv.pullback_relabel fb)
      apply h.congr
      intro a y
      refine ⟨?_, fun ⟨x, hx, hp', hb'⟩ => ⟨⟨x, hx, hp'⟩, x, hx, hb'⟩⟩
      rintro ⟨⟨x, hx, hp'⟩, z, hz, hb'⟩
      have he : z = x := Subtype.ext (hz.trans hx.symm)
      exact ⟨x, hx, hp', he ▸ hb'⟩
    let Var := SumVariables VV V
    have hreplace (i : Fin m) : SortedDefinableOver M B.carrier
        {w : SortedAssignment X Var | w .rv (.inr i) =
          if w .rv (.inl (.inl i)) = 0 then w .rv (.inl (.inr i)) else w .rv (.inl (.inl i))} := by
      have hzero := SortedDefinableOver.coordinate_eq_parameter (M := M) (A := B.carrier)
        (Var := Var) .rv (.inl (.inl i)) ⟨(0 : RV), Set.mem_univ _⟩
      have hrepl := SortedDefinableOver.coordinate_eq (M := M) (A := B.carrier)
        (Var := Var) .rv (.inr i) (.inl (.inr i))
      have heq := SortedDefinableOver.coordinate_eq (M := M) (A := B.carrier)
        (Var := Var) .rv (.inr i) (.inl (.inl i))
      convert (hzero.inter hrepl).union (hzero.compl.inter heq) using 1
      ext w
      by_cases hw : w .rv (.inl (.inl i)) = 0 <;> simp [hw]
    have hrel : DefinableRelation M B.carrier (U := VV) (V := V)
        (fun y z => ∀ i, z .rv i = if y .rv (.inl i) = 0 then y .rv (.inr i) else y .rv (.inl i)) := by
      unfold DefinableRelation
      convert SortedDefinableOver.iInter hreplace using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Function.comp_apply]
      rfl
    have hcomp := hg.comp hrel
    change SortedDefinableOver M B.carrier (rvGraph (fun x : W => fun i =>
      if p x i = 0 then rv O (b x i) else p x i))
    let f : ∀ s, SumVariables A V s → RVVariables (Fin n ⊕ Fin m) s
      | .vf => Sum.elim PEmpty.elim PEmpty.elim
      | .rv => id
    have hcomp' := hcomp.pullback_relabel f
    convert hcomp' using 1
    ext w
    change (∃ x : W, x.val = w .rv ∘ Sum.inl ∧
      (fun i => if p x i = 0 then rv O (b x i) else p x i) = w .rv ∘ Sum.inr) ↔
      ∃ y : SortedAssignment X VV,
        (∃ x : W, x.val = w .rv ∘ Sum.inl ∧ p x = y .rv ∘ Sum.inl ∧ rv O ∘ b x = y .rv ∘ Sum.inr) ∧
        ∀ i, w .rv (.inr i) = if y .rv (.inl i) = 0 then y .rv (.inr i) else y .rv (.inl i)
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨(fun s => match s with | .vf => PEmpty.elim | .rv => Sum.elim (p x) (rv O ∘ b x)),
        ⟨x, hx, rfl, rfl⟩, fun i => (congrFun h i).symm⟩
    · rintro ⟨y, ⟨x, hx, hp', hb'⟩, h⟩
      refine ⟨x, hx, funext fun i => ?_⟩
      rw [congrFun hp' i, show rv O (b x i) = y .rv (.inr i) from congrFun hb' i]
      exact (h i).symm
  nonzero x i := by
    change (if p x i = 0 then rv O (b x i) else p x i) ≠ 0
    by_cases h : p x i = 0
    · rw [ite_eq_left h]
      exact (rv_eq_zero_iff O).not.mpr (hb x i)
    · rwa [ite_eq_right h]
  finiteFibers y := by
    let S := {f : Fin m → RV | ∀ i, f i = 0 ∨ f i = y i}
    have hS : S.Finite := by
      simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using
        Set.Finite.pi' (fun i : Fin m => (Set.finite_singleton (y i)).insert (0 : RV))
    refine (hS.biUnion (fun f _ => hf f)).subset ?_
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨p x, ?_, rfl⟩
    intro i
    by_cases hi : p x i = 0
    · exact Or.inl hi
    · exact Or.inr (by simpa [hi] using congrFun (Set.mem_singleton_iff.mp hx) i)

/-- The translated lift describes a strict valuation ball at a zero label and the usual RV fiber
at a nonzero label. -/
theorem mem_tubeRVObject_carrier {m n : ℕ} {W : Set (Fin n → RV)} (hW : isRVSet M B W)
    {p : W → Fin m → RV} (hp : SortedDefinableOver M B.carrier (rvGraph p))
    (hf : ∀ y, (p ⁻¹' {y}).Finite) (b : W → Fin m → RealPuiseux) (hb : ∀ x i, b x i ≠ 0)
    (hbrv : SortedDefinableOver M B.carrier (rvGraph (fun x : W => rv O ∘ b x)))
    (a : SortedAssignment X (MixedVariables m (Fin n))) :
    a ∈ tubeCarrier (tubeRVObject W hW p hp hf b hb hbrv) (tubeShift p b) ↔
      ∃ x : W, x.val = a .rv ∧ ∀ i,
        if p x i = 0 then O.valuation (a .vf i) < O.valuation (b x i) else rv O (a .vf i) = p x i := by
  unfold tubeCarrier
  refine exists_congr (fun x => and_congr_right (fun hx => forall_congr' fun i => ?_))
  have hshift : tubeShift p b (a .rv) i = if p x i = 0 then b x i else 0 := by
    have ha : a .rv ∈ W := hx ▸ x.property
    rw [tubeShift, dite_eq_left ha]
    rw [show (⟨a .rv, ha⟩ : W) = x from Subtype.ext hx.symm]
  change (rv O (a .vf i + tubeShift p b (a .rv) i) = if p x i = 0 then rv O (b x i) else p x i) ↔ _
  rw [hshift]
  by_cases hi : p x i = 0
  · simp only [hi, ite_true]
    rw [rv_eq_rv_iff_valuation O (hb x i), add_sub_cancel_right]
  · simp only [ite_eq_right hi, add_zero]

/-- The tags at which one coordinate of a chosen center has a specified value. -/
def centerFiber {m n : ℕ} {W : Set (Fin n → RV)} (b : W → Fin m → RealPuiseux)
    (i : Fin m) (c : RealPuiseux) : Set (Fin n → RV) :=
  {r | ∃ x : W, x.val = r ∧ b x i = c}

/-- A finite collection of definable tests for each center coordinate defines the graph of
its leading term. -/
theorem rvGraph_centers_definable {m n : ℕ} {W : Set (Fin n → RV)} (hW : isRVSet M B W)
    (b : W → Fin m → RealPuiseux) (hfin : ∀ i, (Set.range fun x => b x i).Finite)
    (hdef : ∀ i c, isRVSet M B (centerFiber b i c)) :
    SortedDefinableOver M B.carrier (rvGraph (fun x : W => rv O ∘ b x)) := by
  let Var := RVVariables (Fin n ⊕ Fin m)
  let read : ∀ s, RVVariables (Fin n) s → Var s
    | .vf => PEmpty.elim
    | .rv => Sum.inl
  have hW' : SortedDefinableOver M B.carrier
      {w : SortedAssignment X Var | w .rv ∘ Sum.inl ∈ W} := hW.pullback_relabel read
  let P (i : Fin m) (c : Set.range (fun x => b x i)) : Set (SortedAssignment X Var) :=
    {w | w .rv ∘ Sum.inl ∈ centerFiber b i c.val ∧ w .rv (.inr i) = rv O c.val}
  have hc (i : Fin m) : SortedDefinableOver M B.carrier (⋃ c, P i c) := by
    letI := (hfin i).fintype
    exact SortedDefinableOver.iUnion (fun c =>
      ((hdef i c.val).pullback_relabel read).inter
        (SortedDefinableOver.coordinate_eq_parameter (M := M) (A := B.carrier) (Var := Var)
          .rv (.inr i) ⟨rv O c.val, Set.mem_univ _⟩))
  convert hW'.inter (SortedDefinableOver.iInter hc) using 1
  ext w
  change (∃ x : W, x.val = w .rv ∘ Sum.inl ∧ rv O ∘ b x = w .rv ∘ Sum.inr) ↔
    (w .rv ∘ Sum.inl ∈ W ∧ w ∈ ⋂ i, ⋃ c, P i c)
  simp only [Set.mem_iInter, Set.mem_iUnion]
  constructor
  · rintro ⟨x, hx, hb⟩
    exact ⟨hx ▸ x.property, fun i => ⟨⟨b x i, ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, (congrFun hb i).symm⟩⟩
  · rintro ⟨hw, hall⟩
    refine ⟨⟨_, hw⟩, rfl, funext fun i => ?_⟩
    obtain ⟨c, ⟨x, hx, hb⟩, hv⟩ := hall i
    have eq : x = ⟨_, hw⟩ := Subtype.ext hx
    exact (congrArg (rv O) (eq ▸ hb)).trans hv.symm

/-- A finite collection of definable tests for each center coordinate defines the corresponding
translation of the VF fibers. -/
theorem tubeShift_definable {m n : ℕ} {W : Set (Fin n → RV)} (p : W → Fin m → RV)
    (hp : SortedDefinableOver M B.carrier (rvGraph p)) (b : W → Fin m → RealPuiseux)
    (hfin : ∀ i, (Set.range fun x => b x i).Finite)
    (hdef : ∀ i c, isRVSet M B (centerFiber b i c)) :
    DefinableRelation M B.carrier (U := MixedVariables m (Fin n)) (V := MixedVariables m (Fin n))
      (fun a a' => a .rv = a' .rv ∧ ∀ i, a' .vf i = a .vf i + tubeShift p b (a .rv) i) := by
  let Var := SumVariables (MixedVariables m (Fin n)) (MixedVariables m (Fin n))
  let read : ∀ s, RVVariables (Fin n) s → Var s
    | .vf => PEmpty.elim
    | .rv => Sum.inl
  have hR : SortedDefinableOver M B.carrier
      {w : SortedAssignment X Var | w .rv ∘ Sum.inl = w .rv ∘ Sum.inr} := by
    have h := SortedDefinableOver.iInter (fun j : Fin n =>
      SortedDefinableOver.coordinate_eq (M := M) (A := B.carrier) (Var := Var) .rv (.inl j) (.inr j))
    convert h using 1
    ext w
    exact ⟨fun e => Set.mem_iInter.mpr (congrFun e), fun e => funext (Set.mem_iInter.mp e)⟩
  have hcoord (i : Fin m) : SortedDefinableOver M B.carrier
      {w : SortedAssignment X Var | w .vf (.inr i) = w .vf (.inl i) + tubeShift p b (w .rv ∘ Sum.inl) i} := by
    let D : Set (SortedAssignment X Var) := {w | w .rv ∘ Sum.inl ∈ zeroGuard p i}
    have hD : SortedDefinableOver M B.carrier D := (zeroGuard_definable p hp i).pullback_relabel read
    let P (c : Set.range (fun x => b x i)) : Set (SortedAssignment X Var) :=
      {w | w .rv ∘ Sum.inl ∈ centerFiber b i c.val ∧ w .vf (.inr i) = w .vf (.inl i) + c.val}
    have hP : SortedDefinableOver M B.carrier (⋃ c, P c) := by
      letI := (hfin i).fintype
      apply SortedDefinableOver.iUnion
      intro c
      refine ((hdef i c.val).pullback_relabel read).inter ?_
      let t := ComplexPairs.vfAddTerm (Var := fun s => (B.carrier s : Type) ⊕ Var s)
        (.var (.inr (.inl i))) (.var (.inl ⟨c.val, Set.mem_univ _⟩))
      refine ⟨.equal (.var (.inr (.inr i))) t, fun w => ?_⟩
      simp only [t, SortedFormula.realize, ComplexPairs.realize_vfAddTerm, SortedTerm.realize]
      rfl
    have hI := SortedDefinableOver.coordinate_eq (M := M) (A := B.carrier) (Var := Var)
      .vf (.inr i) (.inl i)
    convert (hD.inter hP).union (hD.compl.inter hI) using 1
    ext w
    change (w .vf (.inr i) = w .vf (.inl i) + tubeShift p b (w .rv ∘ Sum.inl) i) ↔
      (w ∈ D ∧ w ∈ ⋃ c, P c) ∨ (w ∉ D ∧ w .vf (.inr i) = w .vf (.inl i))
    by_cases hd : w ∈ D
    · have hd' := hd
      obtain ⟨x, hx, hp0⟩ := hd'
      have hw : w .rv ∘ Sum.inl ∈ W := hx ▸ x.property
      have ex : (⟨w .rv ∘ Sum.inl, hw⟩ : W) = x := Subtype.ext hx.symm
      rw [tubeShift, dite_eq_left hw, ex, ite_eq_left hp0]
      simp only [hd, true_and, not_true_eq_false, false_and, or_false, Set.mem_iUnion]
      constructor
      · exact fun h => ⟨⟨b x i, ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, h⟩
      · rintro ⟨c, ⟨y, hy, hb⟩, h⟩
        have e : y = x := Subtype.ext (hy.trans hx.symm)
        rw [show b x i = c.val from e ▸ hb]
        exact h
    · have hs : tubeShift p b (w .rv ∘ Sum.inl) i = 0 := by
        by_cases hw : w .rv ∘ Sum.inl ∈ W
        · rw [tubeShift, dite_eq_left hw, ite_eq_right]
          exact fun e => hd ⟨⟨_, hw⟩, rfl, e⟩
        · exact dite_eq_right hw
      simp [hd, hs]
  unfold DefinableRelation
  convert hR.inter (SortedDefinableOver.iInter hcoord) using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Function.comp_apply]
  rfl

end Lemma422Tubes

end MotivicMilnor.Section4
