import MilnorSection4.ComplexResidueObjects
import MilnorSection2.Retraction
import Section4.UnitFiberNormalization

/-!
# Complex residue classes in the real Puiseux model

Coordinatewise real interpretation of complex residue sets induces a map to the ungraded
real residue ring. The complex multiplicative torus has Euler characteristic zero, so the
map followed by Euler characteristic also extends across affine-line localization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

noncomputable section

open Classical FirstOrder FirstOrder.Language CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4
open SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open GeneralizedEuler.Section2 GeneralizedEuler.Section4
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

open ComplexResidue

namespace ComplexResidue

private abbrev O := realPuiseuxValuationRing

private abbrev PG (P : PuiseuxAmbient) := puiseuxPaperGround P

/-- Definably isomorphic complex domains have the same positive real residue class. -/
theorem complexRESClass_iso (P : PuiseuxAmbient) {k l : ℕ}
    {U : GammaGroundRESObject (PG P).hc (PG P).B_Γ k}
    {V : GammaGroundRESObject (PG P).hc (PG P).B_Γ l}
    (f : GammaGroundBijection U.obj.domain V.obj.domain) :
    positiveClass (complexRESObject P U) = positiveClass (complexRESObject P V) := by
  apply Subtype.ext
  exact (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_iso _ _ (interpRVBijection P f))

/-- The empty complex residue object has positive class zero. -/
theorem complexRESClass_empty (P : PuiseuxAmbient) (k : ℕ) :
    positiveClass (complexRESObject P (GammaGroundRESObject.empty _ _ k)) = 0 := by
  apply Subtype.ext
  exact (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_empty _ (interpRVSet_empty P))

/-- The degree-zero singleton has positive class one. -/
theorem complexRESClass_unit (P : PuiseuxAmbient) :
    positiveClass (complexRESObject P (GammaGroundRESObject.unit _ _)) = 1 := by
  apply Subtype.ext
  apply (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_unit _ ?_)
  refine ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · refine ⟨Fin.elim0, ?_, funext fun i => i.elim0⟩
    exact Set.mem_univ _
  · intro a _
    exact funext fun i => i.elim0

private theorem single_eq_set {J : Type} [Finite J] {A B : Set (J → RealPuiseuxRV0)}
    (hA : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase A)
    (hB : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase B) (h : A = B) :
    RVFamily.single (M := realPuiseuxTCVFStructure) A hA =
      RVFamily.single (M := realPuiseuxTCVFStructure) B hB := by
  subst B
  rfl

/-- Cutting a residue object into two disjoint definable pieces adds their real residue classes. -/
theorem complexRESClass_cut (P : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (PG P).hc (PG P).B_Γ k)
    (A : GammaGroundDefSet (PG P).hc (PG P).B_Γ (rawRVSpace (M := P.N) U.obj.arity))
    (hA : A.carrier ⊆ U.obj.domain.carrier) :
    positiveClass (complexRESObject P (U.restrict A hA)) +
      positiveClass (complexRESObject P (U.restrict (U.obj.domain.sdiff A) (fun _ h => h.1))) =
        positiveClass (complexRESObject P U) := by
  apply Subtype.ext
  have hsub : interpRVSet P A.carrier ⊆ interpRVSet P U.obj.domain.carrier :=
    Set.image_mono (Set.preimage_mono hA)
  have hdiff : interpRVSet P (U.obj.domain.sdiff A).carrier =
      interpRVSet P U.obj.domain.carrier \ interpRVSet P A.carrier :=
    interpRVSet_sdiff P _ _
  let h₁ := interpRVSet_definable P A
  let h₂ := interpRVSet_definable P (U.obj.domain.sdiff A)
  have hdisj :
      Disjoint (interpRVSet P A.carrier) (interpRVSet P (U.obj.domain.sdiff A).carrier) := by
    rw [hdiff]
    exact disjoint_sdiff_self_right
  have hunion : interpRVSet P A.carrier ∪ interpRVSet P (U.obj.domain.sdiff A).carrier =
      interpRVSet P U.obj.domain.carrier := by
    rw [hdiff, Set.union_sdiff_cancel hsub]
  change RVFamily.cls ((RVFamily.single _ h₁).append (RVFamily.single _ h₂)) = RVFamily.cls _
  apply (RVFamily.cls_eq_iff _ _).mpr
  refine RVFamily.iso_trans _ _ _ (RVFamily.single_cut h₁ h₂ hdisj) ?_
  change (RVFamily.single _ _).Iso
    (RVFamily.single (M := realPuiseuxTCVFStructure) (S := realPuiseuxOrdFullBase)
      (interpRVSet P U.obj.domain.carrier) (interpRVSet_definable P U.obj.domain))
  rw [single_eq_set _ _ hunion]
  exact RVFamily.iso_refl _

private def unitProductEquiv : Unit ≃ Unit × Unit where
  toFun _ := ((), ())
  invFun _ := ()
  left_inv := fun ⟨⟩ => rfl
  right_inv := fun ⟨⟨⟩, ⟨⟩⟩ => rfl

/-- Interpreting a product of complex residue objects multiplies their real residue classes. -/
theorem complexRESClass_product (P : PuiseuxAmbient) {k l : ℕ}
    (U : GammaGroundRESObject (PG P).hc (PG P).B_Γ k)
    (V : GammaGroundRESObject (PG P).hc (PG P).B_Γ l) :
    positiveClass (complexRESObject P (U.product V)) =
      positiveClass (complexRESObject P U) * positiveClass (complexRESObject P V) := by
  apply Subtype.ext
  apply (RVFamily.cls_eq_iff _ _).mpr
  refine RVFamily.iso_retag _ _ unitProductEquiv (fun _ => ?_)
  exact interpRVSet_product P U.obj.domain V.obj.domain

private def gradedPositiveHom (P : PuiseuxAmbient) (k : ℕ) :
    GammaGroundRESKPlus (PG P).hc (PG P).B_Γ k →+ KPlusTRES :=
  PositiveAdditiveGrothendieck.lift (gammaGroundRESPresentation (PG P).hc (PG P).B_Γ k)
    { toFun := fun U => positiveClass (complexRESObject P U)
      iso := fun ⟨f⟩ => complexRESClass_iso P f.hom.hom
      empty := complexRESClass_empty P k
      scissor := by
        intro U V D E h
        obtain ⟨F, A, hA, hU, hV, hD, hE⟩ := h
        subst F
        have hU' : U = D.restrict A hA := by cases U; cases hU; rfl
        have hV' : V = D.restrict (D.obj.domain.sdiff A) (fun _ h => h.1) := by
          cases V
          cases hV
          rfl
        have hE' : E = GammaGroundRESObject.empty _ _ k := by cases E; cases hE; rfl
        subst U
        subst V
        subst E
        rw [complexRESClass_empty, add_zero]
        exact complexRESClass_cut P D A _ }

private theorem gradedPositiveHom_class (P : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (PG P).hc (PG P).B_Γ k) :
    gradedPositiveHom P k (gammaGroundRESClass U) = positiveClass (complexRESObject P U) :=
  PositiveAdditiveGrothendieck.lift_of _ _ U

private def resPositiveHom (P : PuiseuxAmbient) :
    GammaGroundRESDirectSum (PG P).hc (PG P).B_Γ →+* KPlusTRES := by
  let G := GammaGroundRESKPlus (PG P).hc (PG P).B_Γ
  let f : GammaGroundRESDirectSum (PG P).hc (PG P).B_Γ →+ KPlusTRES :=
    DirectSum.toAddMonoid (gradedPositiveHom P)
  have hf (k : ℕ) (a : G k) : f (DirectSum.of G k a) = gradedPositiveHom P k a :=
    DirectSum.toAddMonoid_of _ _ _
  refine { f with map_one' := ?_, map_mul' := ?_ }
  · change f (DirectSum.of G 0 (gammaGroundRESClass (GammaGroundRESObject.unit _ _))) = 1
    rw [hf, gradedPositiveHom_class, complexRESClass_unit]
  · intro a b
    change f (a * b) = f a * f b
    induction a using DirectSum.induction_on with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add a c ha hc => rw [add_mul, map_add, map_add, ha, hc, add_mul]
    | of k a =>
      induction b using DirectSum.induction_on with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add b c hb hc => rw [mul_add, map_add, map_add, hb, hc, mul_add]
      | of l b =>
        obtain ⟨U, rfl⟩ := gammaGroundRESClass_surjective a
        obtain ⟨V, rfl⟩ := gammaGroundRESClass_surjective b
        change f (gammaGroundRESDirectSumClass U * gammaGroundRESDirectSumClass V) =
          f (DirectSum.of G k (gammaGroundRESClass U)) *
            f (DirectSum.of G l (gammaGroundRESClass V))
        rw [← gammaGroundRESDirectSumClass_product]
        change f (DirectSum.of G (k + l) (gammaGroundRESClass (U.product V))) = _
        rw [hf, hf, hf, gradedPositiveHom_class, gradedPositiveHom_class,
          gradedPositiveHom_class, complexRESClass_product]

/-- Before imposing the value-fibre and point relations, real interpretation gives a
homomorphism on graded complex residue classes. -/
def gradedRingHom (P : PuiseuxAmbient) :
    RingCompletion (GammaGroundRESDirectSum (PG P).hc (PG P).B_Γ) →+* KTRES :=
  Algebra.GrothendieckAddGroup.liftRingHom (R := KTRES)
    ((SemiringGroupification.of KPlusTRES).comp (resPositiveHom P))

/-- The graded real interpretation sends a residue class to the class of its real image. -/
theorem gradedRingHom_class (P : PuiseuxAmbient) {k : ℕ}
    (U : GammaGroundRESObject (PG P).hc (PG P).B_Γ k) :
    gradedRingHom P (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass U)) =
      classOf (complexRESObject P U) := by
  rw [gradedRingHom, Algebra.GrothendieckAddGroup.liftRingHom_apply_of, RingHom.comp_apply]
  change SemiringGroupification.of KPlusTRES
    (DirectSum.toAddMonoid (gradedPositiveHom P) (DirectSum.of _ k (gammaGroundRESClass U))) = _
  rw [DirectSum.toAddMonoid_of, gradedPositiveHom_class]
  rfl

private theorem ambientRVOfNormal_one (P : PuiseuxAmbient) :
    ComplexPairs.ambientRVOfNormal P (some 1) = 1 := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  apply Subtype.ext
  rw [ComplexPairs.ambientRVOfNormal_val, RVOperations.one_val]
  have h := P.e.map_fun Fn.rvOne Fin.elim0
  change P.e (Sum.inr (some (1 : Multiplicative ℚ × ℂˣ))) =
    Structure.funMap (L := LRV) Fn.rvOne (P.e ∘ Fin.elim0) at h
  exact h.trans (congrArg _ (funext fun i : Fin 0 => i.elim0))

private theorem nativeFibre_mem (P : PuiseuxAmbient) (γ : Values.Gamma (M := P.N))
    (hγ : GammaDefinableClosureAtBase (PG P).B_Γ γ) (t : Fin 1 → CanonicalRV.RVSort P.N) :
    t ∈ (Retraction.nativeGammaFibreRESObject (PG P) γ hγ).obj.domain.carrier ↔
      Values.vrv (t 0) = γ.val := by
  change ((∀ i, NonzeroRV ((t i).val)) ∧ GammaParameters.codeValue (t 0).val = γ) ↔ _
  constructor
  · rintro ⟨ht, he⟩
    rw [← RVDefinableGraphRES.codeValue_vrv ((t 0).val) (ht 0), he]
  · intro ht
    have hn (i : Fin 1) : NonzeroRV (t i).val := by
      rw [Subsingleton.elim i 0]
      refine ⟨(t 0).property, fun hz => γ.property ?_⟩
      exact ht.symm.trans ((Values.vrv_eq_infinity_iff _).mpr hz)
    refine ⟨hn, Subtype.ext ?_⟩
    rw [RVDefinableGraphRES.codeValue_vrv _ (hn 0), ht]

private theorem nativePoint_image (P : PuiseuxAmbient) :
    interpRVSet P (Retraction.nativePointRESObject (PG P)).obj.domain.carrier =
      {rvTupleEmbed 1 (fun _ => some 1)} := by
  ext x
  have hm (t : Fin 1 → CanonicalRV.RVSort P.N) :
      t ∈ (Retraction.nativePointRESObject (PG P)).obj.domain.carrier ↔
        rvValues t = ![(1 : CanonicalRV.RVSort P.N).val] := Iff.rfl
  change (∃ t : Fin 1 → PuiseuxOriginal.RV,
    (fun i => ComplexPairs.ambientRVOfNormal P (t i)) ∈
      (Retraction.nativePointRESObject (PG P)).obj.domain.carrier ∧
        rvTupleEmbed 1 t = x) ↔ _
  simp only [hm, RVOperations.one_val, Set.mem_singleton_iff]
  have h1 : rvValues (fun _ : Fin 1 => (1 : CanonicalRV.RVSort P.N)) = ![iRVOne] := by
    funext i
    fin_cases i
    exact RVOperations.one_val
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [← h1] at ht
    have he := rvValues_injective ht
    congr 1
    funext i
    apply ComplexPairs.ambientRVOfNormal_injective P
    exact (congrFun he i).trans (ambientRVOfNormal_one P).symm
  · rintro rfl
    exact ⟨fun _ => some 1, (by simp only [ambientRVOfNormal_one, h1]), rfl⟩

private theorem nativeFibre_exists_order (P : PuiseuxAmbient) (γ : Values.Gamma (M := P.N))
    (hγ : GammaDefinableClosureAtBase (PG P).B_Γ γ) :
    ∃ q : Multiplicative ℚ, ∀ r : PuiseuxOriginal.RV,
      Values.vrv (ComplexPairs.ambientRVOfNormal P r) = γ.val ↔
        ∃ z : ℂˣ, r = some (q, z) := by
  letI : LRV.Structure PuiseuxOriginal.Carrier := PuiseuxOriginal.canonicalInterpret
  let A : GammaGroundDefSet (PG P).hc (PG P).B_Γ (rawRVSpace (M := P.N) 1) :=
    (Retraction.nativeGammaFibreRESObject (PG P) γ hγ).obj.domain
  obtain ⟨r, _, hr⟩ := Values.gamma_has_nonzero_representative γ
  have hmem : (fun _ : Fin 1 => r) ∈ A.carrier := (nativeFibre_mem P γ hγ _).mpr hr
  let z := rvValues (fun _ : Fin 1 => r)
  have hz : z ∈ (rawRVSpace (M := P.N) 1).preimage A.carrier := by
    have hdom : z ∈ (rawRVSpace (M := P.N) 1).domain := ⟨_, rfl⟩
    have hdec : (rawRVSpace (M := P.N) 1).decode ⟨z, hdom⟩ = (fun _ => r) :=
      rvValues_injective (rvValues_decode _)
    exact ⟨hdom, hdec.symm ▸ hmem⟩
  obtain ⟨xs, hx⟩ := ComplexPairs.exists_in_range_of_nonempty_definable P.e
    (ComplexPairs.puiseuxPaperGround_S_subset_range P)
    (Trace.gammaGroundDefinable_to_real (PG P) A.definable) ⟨z, hz⟩
  obtain ⟨hdom, hdec⟩ := hx
  let a := (rawRVSpace (M := P.N) 1).decode ⟨P.e ∘ xs, hdom⟩
  have ha : a ∈ A.carrier := hdec
  have hrv : iRV (P.e (xs 0)) := by
    rw [← show (a 0).val = P.e (xs 0) from congrFun (rvValues_decode _) 0]
    exact (a 0).property
  have hxs : ∃ r : PuiseuxOriginal.RV, xs 0 = Sum.inr r := by
    cases hx0 : xs 0 with
    | inl f =>
      have hVF : iVF (P.e (Sum.inl f)) := (ambientPuiseuxFieldHom P.e f).property
      exact False.elim ((TypedModelMap.not_rv_of_vf hVF) (hx0 ▸ hrv))
    | inr r => exact ⟨r, rfl⟩
  obtain ⟨r, hxs⟩ := hxs
  have har : a 0 = ComplexPairs.ambientRVOfNormal P r := by
    apply Subtype.ext
    exact (congrFun (rvValues_decode _) 0).trans
      ((congrArg P.e hxs).trans (ComplexPairs.ambientRVOfNormal_val P r).symm)
  have hrval : Values.vrv (ComplexPairs.ambientRVOfNormal P r) = γ.val :=
    har ▸ (nativeFibre_mem P γ hγ a).mp ha
  have hnone : ComplexPairs.ambientRVOfNormal P none = 0 := by
    apply Subtype.ext
    rw [ComplexPairs.ambientRVOfNormal_val, RVOperations.zero_val]
    have h := P.e.map_fun Fn.rvZero Fin.elim0
    change P.e (Sum.inr none) = Structure.funMap (L := LRV) Fn.rvZero (P.e ∘ Fin.elim0) at h
    exact h.trans (congrArg _ (funext fun i : Fin 0 => i.elim0))
  cases r with
  | none =>
    rw [hnone] at hrval
    exact False.elim (γ.property
      (hrval.symm.trans ((Values.vrv_eq_infinity_iff _).mpr RVOperations.zero_val)))
  | some p =>
    refine ⟨p.1, fun r => ?_⟩
    rw [← hrval, ambientRVOfNormal_vrv_eq_iff]
    cases r with
    | none => simp [PuiseuxOriginal.value]
    | some p' =>
      change ((p'.1.toAdd : WithTop ℚ) = p.1.toAdd) ↔ ∃ z : ℂˣ, some p' = some (p.1, z)
      rw [WithTop.coe_eq_coe]
      constructor
      · intro he
        exact ⟨p'.2, congrArg some (Prod.ext (congrArg Multiplicative.ofAdd he) rfl)⟩
      · rintro ⟨u, he⟩
        have h : p' = (p.1, u) := Option.some.inj he
        rw [h]

private theorem nativeFibre_image (P : PuiseuxAmbient) (γ : Values.Gamma (M := P.N))
    (hγ : GammaDefinableClosureAtBase (PG P).B_Γ γ) (q : Multiplicative ℚ)
    (hq : ∀ r : PuiseuxOriginal.RV,
      Values.vrv (ComplexPairs.ambientRVOfNormal P r) = γ.val ↔ ∃ z : ℂˣ, r = some (q, z)) :
    interpRVSet P (Retraction.nativeGammaFibreRESObject (PG P) γ hγ).obj.domain.carrier =
      Set.range (fun z : ℂˣ => rvTupleEmbed 1 (fun _ => some (q, z))) := by
  ext x
  constructor
  · rintro ⟨(t : Fin 1 → PuiseuxOriginal.RV), ht, rfl⟩
    have h := (nativeFibre_mem P γ hγ _).mp ht
    obtain ⟨z, hz⟩ := (hq (t 0)).mp h
    have he : t = fun _ => some (q, z) := funext fun i => (Subsingleton.elim i 0) ▸ hz
    exact ⟨z, congrArg (rvTupleEmbed 1) he.symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun _ => some (q, z),
      (nativeFibre_mem P γ hγ _).mpr ((hq _).mpr ⟨z, rfl⟩), rfl⟩

private def nativeTorus (P : PuiseuxAmbient) : GammaGroundRESObject (PG P).hc (PG P).B_Γ 1 :=
  Retraction.nativeGammaFibreRESObject (PG P) 1 (GammaGroupNames.one_definable_base _)

private theorem nativeTorus_image (P : PuiseuxAmbient) :
    interpRVSet P (nativeTorus P).obj.domain.carrier =
      Set.range (fun z : ℂˣ => rvTupleEmbed 1 (fun _ => some (1, z))) := by
  apply nativeFibre_image
  intro r
  have h1 : Values.vrv (ComplexPairs.ambientRVOfNormal P (some 1)) =
      (1 : Values.Gamma (M := P.N)).val := by
    rw [ambientRVOfNormal_one, RVOperations.vrv_one]
    rfl
  rw [← h1, ambientRVOfNormal_vrv_eq_iff]
  cases r with
  | none => simp [PuiseuxOriginal.value]
  | some p =>
    change ((p.1.toAdd : WithTop ℚ) = ((1 : Multiplicative ℚ).toAdd : ℚ)) ↔
      ∃ z : ℂˣ, some p = some (1, z)
    rw [WithTop.coe_eq_coe]
    constructor
    · intro h
      exact ⟨p.2, congrArg some (Prod.ext (congrArg Multiplicative.ofAdd h) rfl)⟩
    · rintro ⟨_, h⟩
      exact congrArg (fun p : Multiplicative ℚ × ℂˣ => p.1.toAdd) (Option.some.inj h)

private theorem divide_iota_torus (q : Multiplicative ℚ) (z : ℂˣ) :
    rvTupleEmbed 1 (fun _ => some (q, z)) /
        (fun _ => (realPuiseuxRVEquiv.symm (q, 1) : RealPuiseuxRV0)) =
      rvTupleEmbed 1 (fun _ => some (1, z)) := by
  have h (a : ℝ) :
      (if ha : a = 0 then (0 : RealPuiseuxRV0) else
          (realPuiseuxRVEquiv.symm (q, Units.mk0 a ha) : RealPuiseuxRV0)) /
        (realPuiseuxRVEquiv.symm (q, 1) : RealPuiseuxRV0) =
      if ha : a = 0 then 0 else (realPuiseuxRVEquiv.symm (1, Units.mk0 a ha) : RealPuiseuxRV0) := by
    by_cases ha : a = 0
    · rw [dite_eq_left ha, dite_eq_left ha]
      rfl
    · rw [dite_eq_right ha, dite_eq_right ha, ← WithZero.coe_div]
      apply congrArg ((↑) : RealPuiseuxRV → RealPuiseuxRV0)
      rw [← map_div realPuiseuxRVEquiv.symm, Prod.mk_div_mk, div_self', div_one]
  funext i
  fin_cases i
  · exact h (z : ℂ).re
  · exact h (z : ℂ).im

private theorem complexRESClass_fibre (P : PuiseuxAmbient) (γ : Values.Gamma (M := P.N))
    (hγ : GammaDefinableClosureAtBase (PG P).B_Γ γ) :
    positiveClass (complexRESObject P (Retraction.nativeGammaFibreRESObject (PG P) γ hγ)) =
      positiveClass (complexRESObject P (nativeTorus P)) := by
  letI : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  letI : LinearOrder (Residue O) := residueLinearOrder O realPuiseuxValuationRing_isOrderConvex
  letI : orderedFieldLanguage.Structure (Residue O) := standardStructure (Residue O)
  obtain ⟨q, hq⟩ := nativeFibre_exists_order P γ hγ
  let A := (Retraction.nativeGammaFibreRESObject (PG P) γ hγ).obj.domain
  let y : Fin 2 → RealPuiseuxRV0 := fun _ => realPuiseuxRVEquiv.symm (q, 1)
  have he := divide_fiber_equivalent (J := orderedFieldLanguage) O
    realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase
    _ (interpRVSet_definable P A) y (fun _ => Set.mem_univ _) (fun _ => WithZero.coe_ne_zero)
  have hscale : ((fun x : Fin 2 → RealPuiseuxRV0 => x / y) '' interpRVSet P A.carrier) =
      interpRVSet P (nativeTorus P).obj.domain.carrier := by
    rw [show interpRVSet P A.carrier = _ from nativeFibre_image P γ hγ q hq, nativeTorus_image]
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (divide_iota_torus q z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, rfl⟩, divide_iota_torus q z⟩
  apply Subtype.ext
  exact (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_iso _ _ (hscale ▸ he))

private def ordinaryRingHom (P : PuiseuxAmbient) : RESOrdinaryRing.Ring (PG P).B_Γ →+* KTRES :=
  (gradedRingHom P).comp (Section3RESRingEquivalences.ordinary (PG P).hc (PG P).B_Γ).toRingHom

private theorem ordinaryRingHom_class (P : PuiseuxAmbient) {k : ℕ}
    (U : RVMeasuredCharts.RESChart (PG P).B_Γ k) :
    ordinaryRingHom P (RESOrdinaryRing.objectClass U) =
      classOf (complexRESObject P (Section3RVChartBridge.nativeRES (PG P).hc U)) := by
  have h := Section3RESRingEquivalences.ordinary_class (PG P).hc (PG P).B_Γ U
  exact (congrArg (gradedRingHom P) h).trans (gradedRingHom_class P _)

private theorem kills_relations (P : PuiseuxAmbient) :
    RESDimensionFreeRing.degreeIdeal (PG P).B_Γ ⊔ RESOrdinaryReduction.fibreIdeal (PG P).B_Γ ≤
      RingHom.ker (ordinaryRingHom P) := by
  apply sup_le
  · rw [RESDimensionFreeRing.degreeIdeal_eq_pointIdeal,
      RESDimensionFreeRing.pointIdeal_eq_manuscript]
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _ - 1)
    change ordinaryRingHom P (_ - 1) = 0
    rw [map_sub, map_one, ordinaryRingHom_class]
    change classOf (complexRESObject P (Retraction.nativePointRESObject (PG P))) - 1 = 0
    have h : positiveClass (complexRESObject P (Retraction.nativePointRESObject (PG P))) = 1 := by
      apply Subtype.ext
      exact (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_unit _ ⟨_, nativePoint_image P⟩)
    simp [classOf, h]
  · apply Ideal.span_le.mpr
    rintro _ ⟨γ, hγ, rfl⟩
    change ordinaryRingHom P (_ - _) = 0
    rw [map_sub, ordinaryRingHom_class, ordinaryRingHom_class, sub_eq_zero]
    exact congrArg (SemiringGroupification.of KPlusTRES) (complexRESClass_fibre P γ hγ)

private def reducedRingHom (P : PuiseuxAmbient) : ReducedRESRing (PG P) →+* KTRES :=
  (Ideal.Quotient.lift _ (ordinaryRingHom P) (kills_relations P)).comp
    (DoubleQuot.quotQuotEquivQuotSup
      (RESDimensionFreeRing.degreeIdeal (PG P).B_Γ)
      (RESOrdinaryReduction.fibreIdeal (PG P).B_Γ)).toRingHom

private theorem reducedRingHom_ordinary (P : PuiseuxAmbient)
    (x : RESOrdinaryRing.Ring (PG P).B_Γ) :
    reducedRingHom P (RESDimensionFreeReduction.fromOrdinary (PG P).B_Γ x) =
      ordinaryRingHom P x := by
  change Ideal.Quotient.lift _ (ordinaryRingHom P) (kills_relations P)
    (DoubleQuot.quotQuotEquivQuotSup _ _ (DoubleQuot.quotQuotMk _ _ x)) = _
  rw [DoubleQuot.quotQuotEquivQuotSup_quotQuotMk, Ideal.Quotient.lift_mk]

private theorem reducedRingHom_res (P : PuiseuxAmbient) (x : RingCompletion
    (GammaGroundRESDirectSum (PG P).hc (PG P).B_Γ)) :
    reducedRingHom P (Retraction.resToReducedRES (PG P) x) = gradedRingHom P x := by
  let e := Section3RESRingEquivalences.ordinary (PG P).hc (PG P).B_Γ
  exact (reducedRingHom_ordinary P (e.symm x)).trans
    (congrArg (gradedRingHom P) (e.apply_symm_apply x))

end ComplexResidue

private abbrev CP := DiamondIntegral.Section8.Closed.ambient

/-- Real interpretation of complex residue objects, with the degree-one point identified with
the unit and all nonzero value fibres identified with the multiplicative torus. -/
def D_RES : ReducedRESRing closedPuiseuxPaperGround →+* KTRES :=
  reducedRingHom CP

/-- The class of a complex residue object maps to the class of the coordinatewise real
interpretation of its Puiseux points. -/
theorem D_RES_class {k : ℕ} (U : GammaGroundRESObject closedPuiseuxPaperGround.hc
    closedPuiseuxPaperGround.B_Γ k) :
    D_RES (Retraction.resToReducedRES closedPuiseuxPaperGround
      (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass U))) =
      classOf (complexRESObject CP U) := by
  exact (reducedRingHom_res CP _).trans (gradedRingHom_class CP U)

namespace ComplexResidue

private theorem nativeTorus_pair_iff (p : RealPuiseuxRV0 × RealPuiseuxRV0) :
    (∃ z : ℂˣ, rvComplexToRealPair (some (1, z)) = p) ↔
      (unsignedValue O p.1 = 1 ∧ p.2 = 0) ∨
      (p.1 = 0 ∧ unsignedValue O p.2 = 1) ∨
      (unsignedValue O p.1 = 1 ∧ unsignedValue O p.2 = 1) := by
  constructor
  · rintro ⟨z, rfl⟩
    have hval := (ComplexPairs.value_eq_zero_iff_rvComplexToRealPair (some (1, z))).mp rfl
    have hres := (ComplexPairs.inResidue_iff_rvComplexToRealPair (some (1, z))).mp rfl
    rcases hval with h | h
    · rcases hres.2 with hzero | hunit
      · exact Or.inl ⟨h, hzero⟩
      · exact Or.inr (Or.inr ⟨h, hunit⟩)
    · rcases hres.1 with hzero | hunit
      · exact Or.inr (Or.inl ⟨hzero, h⟩)
      · exact Or.inr (Or.inr ⟨hunit, h⟩)
  · intro h
    have hRange : p ∈ Set.range rvComplexToRealPair :=
      (mem_range_rvComplexToRealPair_iff p).mpr
        (h.elim (fun h => Or.inr (Or.inl h.2))
          (fun h => h.elim (fun h => Or.inl h.1) (fun h => Or.inr (Or.inr (h.1.trans h.2.symm)))))
    obtain ⟨r, rfl⟩ := hRange
    have hval : PuiseuxOriginal.value r = 0 :=
      (ComplexPairs.value_eq_zero_iff_rvComplexToRealPair r).mpr
        (h.elim (fun h => Or.inl h.1) (fun h => h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)))
    cases r with
    | none => simp [PuiseuxOriginal.value] at hval
    | some t =>
      have ht : t.1 = 1 := by
        change (t.1.toAdd : WithTop ℚ) = (0 : ℚ) at hval
        exact congrArg Multiplicative.ofAdd (WithTop.coe_eq_coe.mp hval)
      exact ⟨t.2, congrArg rvComplexToRealPair (congrArg some (Prod.ext ht.symm rfl))⟩

private theorem nativeTorus_tuple_iff (P : PuiseuxAmbient) (x : Fin 2 → RealPuiseuxRV0) :
    x ∈ interpRVSet P (nativeTorus P).obj.domain.carrier ↔
      (unsignedValue O (x 0) = 1 ∧ x 1 = 0) ∨
      (x 0 = 0 ∧ unsignedValue O (x 1) = 1) ∨
      (unsignedValue O (x 0) = 1 ∧ unsignedValue O (x 1) = 1) := by
  rw [nativeTorus_image]
  refine Iff.trans ?_ (nativeTorus_pair_iff (x 0, x 1))
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, Prod.ext rfl rfl⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, funext fun i => ?_⟩
    fin_cases i
    · exact congrArg Prod.fst hz
    · exact congrArg Prod.snd hz

private abbrev M := realPuiseuxTCVFStructure
private abbrev S := realPuiseuxOrdFullBase

private theorem finite_restrict {J : Type} {A B : Set (J → RealPuiseuxRV0)} (h : A ⊆ B)
    (fin : (Set.range fun x : B => realPuiseuxSignedLabel ∘ x.val).Finite) :
    (Set.range fun x : A => realPuiseuxSignedLabel ∘ x.val).Finite :=
  fin.subset (fun _ ⟨x, hx⟩ => ⟨⟨x.val, h x.property⟩, hx⟩)

private theorem singletonCut {J : Type} [Finite J] (A B : Set (J → RealPuiseuxRV0))
    (hA : isRVSet M S A) (hB : isRVSet M S B) (h : Disjoint A B)
    (fin : (Set.range fun x : ↥(A ∪ B) => realPuiseuxSignedLabel ∘ x.val).Finite) :
    classOf (tresSingle (A ∪ B) (hA.union hB) fin) =
      classOf (tresSingle A hA (finite_restrict Set.subset_union_left fin)) +
      classOf (tresSingle B hB (finite_restrict Set.subset_union_right fin)) := by
  unfold classOf
  rw [← map_add]
  apply congrArg (SemiringGroupification.of KPlusTRES)
  apply Subtype.ext
  exact (RVFamily.cls_eq_iff _ _).mpr (RVFamily.iso_symm _ _ (RVFamily.single_cut hA hB h))

private theorem singletonProduct {J K L : Type} [Finite J] [Finite K] [Finite L]
    (A : Set (J → RealPuiseuxRV0)) (B : Set (K → RealPuiseuxRV0))
    (hA : isRVSet M S A) (hB : isRVSet M S B)
    (finA : (Set.range fun x : A => realPuiseuxSignedLabel ∘ x.val).Finite)
    (finB : (Set.range fun x : B => realPuiseuxSignedLabel ∘ x.val).Finite)
    (p : L ≃ J ⊕ K) (C : Set (L → RealPuiseuxRV0))
    (hC : isRVSet M S C)
    (finC : (Set.range fun x : C => realPuiseuxSignedLabel ∘ x.val).Finite)
    (heq : C = {x | x ∘ p.symm ∈ productSet A B}) :
    classOf (tresSingle C hC finC) =
      classOf (tresSingle A hA finA) * classOf (tresSingle B hB finB) := by
  subst C
  unfold classOf
  rw [← map_mul]
  apply congrArg (SemiringGroupification.of KPlusTRES)
  apply Subtype.ext
  apply (RVFamily.cls_eq_iff _ _).mpr
  refine RVFamily.iso_retag _ _ unitProductEquiv (fun _ => ?_)
  exact (rv_reindex_equivalent M S p _ (rv_product_definable hA hB)).symm

private theorem nativeTorus_class (P : PuiseuxAmbient)
    (U : Set (Fin 1 → RealPuiseuxRV0)) (hU : U = {x | unsignedValue O (x 0) = 1})
    (dU : isRVSet M S U)
    (fU : (Set.range fun x : U => realPuiseuxSignedLabel ∘ x.val).Finite) :
    let u := classOf (tresSingle U dU fU)
    classOf (complexRESObject P (nativeTorus P)) = u + u + u ^ 2 := by
  intro u
  let Z : Set (Fin 1 → RealPuiseuxRV0) := {fun _ => 0}
  have dZ : isRVSet M S Z := by
    have h := SortedDefinableOver.coordinate_eq_parameter
      (M := M) (A := S.carrier) (Var := RVVariables (Fin 1)) .rv (0 : Fin 1)
      ⟨0, Set.mem_univ _⟩
    unfold isRVSet
    convert h using 1
    ext w
    exact ⟨fun hw => congrFun hw 0, fun hw => funext fun i => (Subsingleton.elim i 0) ▸ hw⟩
  have fZ : (Set.range fun x : Z => realPuiseuxSignedLabel ∘ x.val).Finite := by
    refine (Set.finite_singleton (fun _ : Fin 1 => realPuiseuxSignedLabel 0)).subset ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hx' : x = fun _ => 0 := hx
    subst x
    rfl
  have cZ : classOf (tresSingle Z dZ fZ) = 1 := by
    have h : positiveClass (tresSingle Z dZ fZ) = 1 := by
      apply Subtype.ext
      exact (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_unit _ ⟨_, rfl⟩)
    simp [classOf, h]
  let p : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  let mk (A B : Set (Fin 1 → RealPuiseuxRV0)) : Set (Fin 2 → RealPuiseuxRV0) :=
    {x | x ∘ p.symm ∈ productSet A B}
  have def_mk (A B : Set (Fin 1 → RealPuiseuxRV0)) (dA : isRVSet M S A) (dB : isRVSet M S B) :
      isRVSet M S (mk A B) := isRVSet_precomp p.symm (rv_product_definable dA dB)
  have zero_iff (x : Fin 1 → RealPuiseuxRV0) : x ∈ Z ↔ x 0 = 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => (Subsingleton.elim i 0) ▸ h⟩
  have hleft (x : Fin 2 → RealPuiseuxRV0) :
      x ∈ mk U Z ↔ unsignedValue O (x 0) = 1 ∧ x 1 = 0 := by
    change (x ∘ p.symm ∘ Sum.inl ∈ U ∧ x ∘ p.symm ∘ Sum.inr ∈ Z) ↔ _
    rw [hU, zero_iff]
    rfl
  have hright (x : Fin 2 → RealPuiseuxRV0) :
      x ∈ mk Z U ↔ x 0 = 0 ∧ unsignedValue O (x 1) = 1 := by
    change (x ∘ p.symm ∘ Sum.inl ∈ Z ∧ x ∘ p.symm ∘ Sum.inr ∈ U) ↔ _
    rw [hU, zero_iff]
    rfl
  have hboth (x : Fin 2 → RealPuiseuxRV0) :
      x ∈ mk U U ↔ unsignedValue O (x 0) = 1 ∧ unsignedValue O (x 1) = 1 := by
    change (x ∘ p.symm ∘ Sum.inl ∈ U ∧ x ∘ p.symm ∘ Sum.inr ∈ U) ↔ _
    rw [hU]
    rfl
  have hdisj₁ : Disjoint (mk U Z) (mk Z U) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hzero := (hright x).mp hy |>.1
    have hone := (hleft x).mp hx |>.1
    rw [hzero, map_zero] at hone
    exact zero_ne_one hone
  have hdisj₂ : Disjoint (mk U Z ∪ mk Z U) (mk U U) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases hx with hx | hx
    · have hzero := (hleft x).mp hx |>.2
      have hone := (hboth x).mp hy |>.2
      rw [hzero, map_zero] at hone
      exact zero_ne_one hone
    · have hzero := (hright x).mp hx |>.1
      have hone := (hboth x).mp hy |>.1
      rw [hzero, map_zero] at hone
      exact zero_ne_one hone
  have htotal :
      (mk U Z ∪ mk Z U) ∪ mk U U = interpRVSet P (nativeTorus P).obj.domain.carrier := by
    ext x
    rw [nativeTorus_tuple_iff]
    simp only [Set.mem_union, hleft, hright, hboth, or_assoc]
  have ftotal : (Set.range fun x : ↥((mk U Z ∪ mk Z U) ∪ mk U U) =>
      realPuiseuxSignedLabel ∘ x.val).Finite :=
    htotal.symm ▸ interpRVSet_finiteValues P (nativeTorus P).property
  let g₁ := def_mk U Z dU dZ
  let g₂ := def_mk Z U dZ dU
  let g₃ := def_mk U U dU dU
  have gu : isRVSet M S (mk U Z ∪ mk Z U) := g₁.union g₂
  have gt : isRVSet M S ((mk U Z ∪ mk Z U) ∪ mk U U) := gu.union g₃
  have htotalClass : classOf (complexRESObject P (nativeTorus P)) =
      classOf (tresSingle _ gt ftotal) := by
    change SemiringGroupification.of KPlusTRES (positiveClass (tresSingle _ _ _)) =
      SemiringGroupification.of KPlusTRES _
    apply congrArg (SemiringGroupification.of KPlusTRES)
    apply Subtype.ext
    exact congrArg RVFamily.cls (single_eq_set _ _ htotal.symm)
  rw [htotalClass, singletonCut _ _ gu g₃ hdisj₂, singletonCut _ _ g₁ g₂ hdisj₁]
  rw [singletonProduct U Z dU dZ fU fZ p _ g₁ _ rfl,
    singletonProduct Z U dZ dU fZ fU p _ g₂ _ rfl,
    singletonProduct U U dU dU fU fU p _ g₃ _ rfl]
  rw [cZ, mul_one, one_mul, pow_two]

end ComplexResidue

/-- The complex torus is the disjoint union of its two nonzero residue axes and the
product of the punctured real residue lines. -/
theorem D_RES_torus_class
    (U : Set (Fin 1 → RealPuiseuxRV0))
    (hU : U = {x | unsignedValue realPuiseuxValuationRing (x 0) = 1})
    (dU : isRVSet realPuiseuxTCVFStructure realPuiseuxOrdFullBase U)
    (fU : (Set.range fun x : U => realPuiseuxSignedLabel ∘ x.val).Finite) :
    let u := classOf (tresSingle U dU fU)
    D_RES (Retraction.reducedRESTorusClass closedPuiseuxPaperGround) = u + u + u ^ 2 := by
  intro u
  let B := (puiseuxPaperGround CP).B_Γ
  let a := RESOrdinaryRing.objectClass (RESFibreObjects.torus B)
  change reducedRingHom CP (RESDimensionFreeReduction.fromOrdinary B a) = _
  exact (reducedRingHom_ordinary CP a).trans
    ((ordinaryRingHom_class CP (RESFibreObjects.torus B)).trans (nativeTorus_class CP U hU dU fU))

end MotivicMilnor.Section4
