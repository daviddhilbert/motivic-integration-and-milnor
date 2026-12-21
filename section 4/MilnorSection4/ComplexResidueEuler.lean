import MilnorSection4.ComplexResidueObjects
import MilnorSection4.Lemma422RealTube

/-! The Euler characteristic of the punctured real residue line. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2500000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section3

namespace MotivicMilnor.Section4.ComplexResidue

private abbrev O := realPuiseuxValuationRing
private abbrev convex := realPuiseuxValuationRing_isOrderConvex
private abbrev M := realPuiseuxTCVFStructure
private abbrev B := realPuiseuxOrdFullBase
private abbrev RV := RealPuiseuxRV0
private abbrev X := CanonicalSort O

/-- The nonzero part of the real residue field in the RV sort. -/
def realResidueTorus : Set (Fin 1 → RV) := {x | unsignedValue O (x 0) = 1}

/-- The punctured real residue line is definable. -/
theorem realResidueTorus_definable : isRVSet M B realResidueTorus :=
  ⟨ComplexPairs.residueNonzeroForm (.var (.inr 0)), fun _ => Iff.rfl⟩

/-- The punctured real residue line has finitely many signed values. -/
theorem realResidueTorus_finite :
    (Set.range fun x : realResidueTorus => realPuiseuxSignedLabel ∘ x.val).Finite :=
  Lemma422Tubes.realResidueTuple_finite _ (fun x hx i => by
    rw [Fin.fin_one_eq_zero i]
    exact Or.inr hx)

private abbrev A := realPuiseuxAffineLineObject.carrier
private abbrev Pos := realPuiseuxPosRayObject.carrier

private def constRV (r : ℝ) : RV := residueRV O (realPuiseuxResidueEquiv.symm r)

private theorem constRV_injective : Function.Injective constRV :=
  (residueRV_injective O).comp realPuiseuxResidueEquiv.symm.injective

private theorem constRV_zero : constRV 0 = 0 := by simp [constRV]
private theorem constRV_one : constRV 1 = 1 := by simp [constRV]

private theorem constRV_le_iff (r s : ℝ) :
    letI := rvLinearOrder O convex
    constRV r ≤ constRV s ↔ r ≤ s := by
  letI := rvLinearOrder O convex
  letI := residueLinearOrder O convex
  refine (residueRV_strictMono O convex).le_iff_le.trans ?_
  simpa using (realPuiseuxResidueEquiv_le_iff (realPuiseuxResidueEquiv.symm r)
    (realPuiseuxResidueEquiv.symm s)).symm

private theorem mem_affine_iff (x : Fin 1 → RV) : x ∈ A ↔ x 0 = 0 ∨ unsignedValue O (x 0) = 1 := by
  change x ∈ embeddedResidueSet O Set.univ ↔ _
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨r, _, rfl⟩
    exact (Set.ext_iff.mp (range_residueRV O) _).mp ⟨r 0, rfl⟩
  · intro hx
    obtain ⟨r, hr⟩ := (Set.ext_iff.mp (range_residueRV O) _).mpr hx
    exact ⟨fun _ => r, Set.mem_univ _, funext (fun i => (Fin.fin_one_eq_zero i).symm ▸ hr)⟩

private theorem mem_affine_const (x : Fin 1 → RV) : x ∈ A ↔ ∃ r : ℝ, constRV r = x 0 := by
  rw [mem_affine_iff]
  change x 0 ∈ {t | t = 0 ∨ unsignedValue O t = 1} ↔ _
  rw [← range_residueRV]
  exact ⟨fun ⟨r, hr⟩ => ⟨realPuiseuxResidueEquiv r,
    (congrArg (residueRV O) (realPuiseuxResidueEquiv.symm_apply_apply r)).trans hr⟩,
    fun ⟨r, hr⟩ => ⟨realPuiseuxResidueEquiv.symm r, hr⟩⟩

private theorem const_mem_pos (r : ℝ) : (fun _ : Fin 1 => constRV r) ∈ Pos ↔ 0 < r := by
  letI := rvLinearOrder O convex
  have hpos : IsPositiveRV O (constRV r) ↔ 0 < r := by
    rw [isPositiveRV_iff_pos O convex, ← constRV_zero, lt_iff_not_ge, constRV_le_iff, not_le]
  change (fun _ : Fin 1 => constRV r) ∈ sharp M realPuiseuxSignedLabel {1} ↔ _
  constructor
  · rintro ⟨hnz, h⟩
    exact hpos.mp ((signedLabel_pos O convex (hnz 0)).mp
      (congrArg Prod.fst (congrFun (Set.mem_singleton_iff.mp h) 0)))
  · intro h
    have hn := ((hpos.mpr h).ne_zero O)
    refine ⟨fun _ => hn, Set.mem_singleton_iff.mpr (funext fun _ => Prod.ext ?_ ?_)⟩
    · exact (signedLabel_pos O convex hn).mpr (hpos.mpr h)
    · apply Units.ext
      change ((realPuiseuxSignedLabel (constRV r)).2 : O.ValueGroup) = 1
      rw [← unsignedValue_of_signedLabel O convex _ hn]
      exact unsignedValue_residueRV_of_ne_zero O (fun hr => hn (by simp [constRV, hr]))

private theorem pos_subset_affine : Pos ⊆ A := by
  intro x hx
  have hnz : x (0 : Fin 1) ≠ 0 := hx.1 (0 : Fin 1)
  have hl : realPuiseuxSignedLabel (x (0 : Fin 1)) = 1 :=
    congrFun (Set.mem_singleton_iff.mp hx.2) (0 : Fin 1)
  apply (mem_affine_iff x).mpr
  right
  exact (unsignedValue_of_signedLabel O convex _ hnz).trans
    (congrArg (fun a : SignedValueGroup O => (a.2 : O.ValueGroup)) hl)

private def affineEquiv : ℝ ≃ A :=
  Equiv.ofBijective (fun r => ⟨fun _ => constRV r, (mem_affine_const _).mpr ⟨r, rfl⟩⟩)
    ⟨fun _ _ h => constRV_injective (congrFun (congrArg Subtype.val h) (0 : Fin 1)), fun x => by
      obtain ⟨r, hr⟩ := (mem_affine_const x.val).mp x.property
      exact ⟨r, Subtype.ext (funext fun i => (Fin.fin_one_eq_zero i).symm ▸ hr)⟩⟩

private def rayEquiv : Set.Ioi (0 : ℝ) ≃ Pos :=
  Equiv.ofBijective (fun r => ⟨fun _ => constRV r.val, (const_mem_pos _).mpr r.property⟩)
    ⟨fun _ _ h => Subtype.ext (constRV_injective (congrFun (congrArg Subtype.val h) (0 : Fin 1))),
      fun x => by
        obtain ⟨r, hr⟩ := (mem_affine_const x.val).mp (pos_subset_affine x.property)
        have he : (fun _ : Fin 1 => constRV r) = x.val := funext fun i => (Fin.fin_one_eq_zero i).symm ▸ hr
        exact ⟨⟨r, (const_mem_pos _).mp (he.symm ▸ x.property)⟩, Subtype.ext he⟩⟩

private def lineRayMap (r : ℝ) : ℝ := if 0 ≤ r then r + 1 else (1 - r)⁻¹

private theorem lineRayMap_pos (r : ℝ) : 0 < lineRayMap r := by
  by_cases h : 0 ≤ r
  · rw [lineRayMap, ite_eq_left h]
    linarith
  · rw [lineRayMap, ite_eq_right h]
    exact inv_pos.mpr (by linarith [lt_of_not_ge h])

private def lineRayEquiv : ℝ ≃ Set.Ioi (0 : ℝ) where
  toFun r := ⟨lineRayMap r, lineRayMap_pos r⟩
  invFun r := if 1 ≤ r.val then r.val - 1 else 1 - r.val⁻¹
  left_inv r := by
    change (if 1 ≤ lineRayMap r then lineRayMap r - 1 else 1 - (lineRayMap r)⁻¹) = r
    by_cases h : 0 ≤ r
    · rw [lineRayMap, ite_eq_left h, ite_eq_left (by linarith : 1 ≤ r + 1), add_sub_cancel_right]
    · have hr : 1 < 1 - r := by linarith [lt_of_not_ge h]
      have hi : (1 - r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
      rw [lineRayMap, ite_eq_right h, ite_eq_right (not_le.mpr hi), inv_inv]
      ring
  right_inv := by
    intro ⟨r, hr⟩
    apply Subtype.ext
    change lineRayMap (if 1 ≤ r then r - 1 else 1 - r⁻¹) = r
    by_cases h : 1 ≤ r
    · rw [ite_eq_left h, lineRayMap, ite_eq_left (sub_nonneg.mpr h), sub_add_cancel]
    · have hi : 1 < r⁻¹ := one_lt_inv₀ hr |>.mpr (lt_of_not_ge h)
      rw [ite_eq_right h, lineRayMap, ite_eq_right (not_le.mpr (sub_neg.mpr hi)), sub_sub_cancel, inv_inv]

private def affineRayEquiv : A ≃ Pos := affineEquiv.symm.trans (lineRayEquiv.trans rayEquiv)

private def rvSub {V : TCsort → Type} (a b : SortedTerm orderedFieldLanguage ℚ V .rv) :
    SortedTerm orderedFieldLanguage ℚ V .rv :=
  .app (.residue Func.sub) (expandHomogeneousArgs ![a, b])

private theorem realize_rvSub_const {V : TCsort → Type} (v : SortedAssignment X V)
    (a b : SortedTerm orderedFieldLanguage ℚ V .rv) (r s : ℝ)
    (ha : a.realize M v = constRV r) (hb : b.realize M v = constRV s) :
    (rvSub a b).realize M v = constRV (r - s) := by
  dsimp only [rvSub, SortedTerm.realize]
  change extendResidueOperation O (fun x : Fin 2 → Residue O => x 0 - x 1)
    (homogeneousArgs (X := X) (s := .rv) (n := 2) _) = _
  rw [homogeneousArgs_map, homogeneousArgs_expand]
  have hv : (fun t => t.realize M v) ∘ (![a, b] : Fin 2 → SortedTerm orderedFieldLanguage ℚ V .rv) =
      ![constRV r, constRV s] := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
  rw [hv, show (![constRV r, constRV s] : Fin 2 → RV) =
      residueRV O ∘ ![realPuiseuxResidueEquiv.symm r, realPuiseuxResidueEquiv.symm s] from
        funext (by intro i; fin_cases i <;> rfl), extendResidueOperation_on_residue]
  simp [constRV]

private theorem constRV_inv (s : ℝ) : (constRV s)⁻¹ = constRV s⁻¹ := by
  simp only [constRV, map_inv₀, residueRV_inv]

private theorem affineRay_iso : RVDefinablyEquivalent M B.carrier A Pos := by
  letI := rvLinearOrder O convex
  refine ⟨affineRayEquiv, ?_⟩
  let V := RVVariables (Fin 1 ⊕ Fin 1)
  let T := fun s => (B.carrier s : Type) ⊕ V s
  let u : SortedTerm orderedFieldLanguage ℚ T .rv := .var (.inr (.inl 0))
  let v : SortedTerm orderedFieldLanguage ℚ T .rv := .var (.inr (.inr 0))
  let f := rvSub u (rvSub ComplexPairs.rvZeroTerm ComplexPairs.rvOneTerm)
  let g := ComplexPairs.rvInvTerm (rvSub ComplexPairs.rvOneTerm u)
  have hle : SortedDefinableOver M B.carrier
      {w : SortedAssignment X V | 0 ≤ w .rv (.inl 0)} := by
    exact ⟨.rel .rvLE (expandHomogeneousArgs ![ComplexPairs.rvZeroTerm, u]), fun _ => Iff.rfl⟩
  have hf : SortedDefinableOver M B.carrier
      {w : SortedAssignment X V | w .rv (.inr 0) = f.realize M (fun s => Sum.elim Subtype.val (w s))} :=
    ⟨.equal v f, fun _ => Iff.rfl⟩
  have hg : SortedDefinableOver M B.carrier
      {w : SortedAssignment X V | w .rv (.inr 0) = g.realize M (fun s => Sum.elim Subtype.val (w s))} :=
    ⟨.equal v g, fun _ => Iff.rfl⟩
  let read : ∀ s, RVVariables (Fin 1) s → V s
    | .vf => PEmpty.elim
    | .rv => Sum.inl
  have ha : SortedDefinableOver M B.carrier {w : SortedAssignment X V | w .rv ∘ Sum.inl ∈ A} :=
    realPuiseuxAffineLineObject.definable.pullback_relabel read
  change SortedDefinableOver M B.carrier {w : SortedAssignment X V |
    ∃ x : A, x.val = w .rv ∘ Sum.inl ∧ (affineRayEquiv x).val = w .rv ∘ Sum.inr}
  convert ha.inter ((hle.inter hf).union (hle.compl.inter hg)) using 1
  ext w
  change (∃ x : A, x.val = w .rv ∘ Sum.inl ∧ (affineRayEquiv x).val = w .rv ∘ Sum.inr) ↔
    (w .rv ∘ Sum.inl ∈ A ∧
      ((0 ≤ w .rv (.inl 0) ∧ w .rv (.inr 0) = f.realize M (fun s => Sum.elim Subtype.val (w s))) ∨
      (¬ 0 ≤ w .rv (.inl 0) ∧ w .rv (.inr 0) = g.realize M (fun s => Sum.elim Subtype.val (w s)))))
  by_cases hw : w .rv ∘ Sum.inl ∈ A
  · let x : A := ⟨_, hw⟩
    let r := affineEquiv.symm x
    let env : SortedAssignment X T := fun s => Sum.elim Subtype.val (w s)
    have hxr : constRV r = w .rv (.inl 0) :=
      congrFun (congrArg Subtype.val (affineEquiv.apply_symm_apply x)) (0 : Fin 1)
    have hfr : f.realize M env = constRV (r + 1) := by
      have hf' := realize_rvSub_const env ComplexPairs.rvZeroTerm ComplexPairs.rvOneTerm 0 1
        constRV_zero.symm constRV_one.symm
      simpa only [f, zero_sub, sub_neg_eq_add] using
        realize_rvSub_const env u (rvSub ComplexPairs.rvZeroTerm ComplexPairs.rvOneTerm)
          r (0 - 1) hxr.symm hf'
    have hgr : g.realize M env = constRV ((1 - r)⁻¹) := by
      have hg' := realize_rvSub_const env ComplexPairs.rvOneTerm u 1 r constRV_one.symm hxr.symm
      simp only [g, ComplexPairs.realize_rvInvTerm, hg', constRV_inv]
    have hry : (affineRayEquiv x).val = fun _ => constRV (lineRayMap r) := rfl
    have horder : 0 ≤ w .rv (.inl 0) ↔ 0 ≤ r := by
      rw [← hxr, ← constRV_zero, constRV_le_iff]
    have heq : (∃ y : A, y.val = w .rv ∘ Sum.inl ∧ (affineRayEquiv y).val = w .rv ∘ Sum.inr) ↔
        constRV (lineRayMap r) = w .rv (.inr 0) := by
      constructor
      · rintro ⟨y, hy, he⟩
        have : y = x := Subtype.ext hy
        rw [this, hry] at he
        exact congrFun he (0 : Fin 1)
      · intro h
        exact ⟨x, rfl, hry.trans (funext fun i => (Fin.fin_one_eq_zero i).symm ▸ h)⟩
    change _ ↔ (_ ∧ ((0 ≤ w .rv (.inl 0) ∧ w .rv (.inr 0) = f.realize M env) ∨
      (¬ 0 ≤ w .rv (.inl 0) ∧ w .rv (.inr 0) = g.realize M env)))
    rw [heq, hfr, hgr, horder, lineRayMap]
    by_cases hr : 0 ≤ r <;> simp [hw, hr, eq_comm]
  · exact ⟨fun ⟨x, hx, _⟩ => (hw (hx ▸ x.property)).elim, fun ⟨h, _⟩ => (hw h).elim⟩

private theorem affineClass_eq_ray : forgetDegreeRingHom kTRESStarAffineClass =
    forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay) := by
  have hp : realPuiseuxPosRayObject.IsResidue M B realPuiseuxSignedLabel := by
    change (Set.range fun x : Pos => realPuiseuxSignedLabel ∘ x.val).Finite
    exact (Set.finite_singleton (1 : Fin 1 → SignedValueGroup O)).subset
      (fun _ ⟨x, hx⟩ => hx ▸ x.2.2)
  change Lemma422Tubes.ungradedClass realPuiseuxAffineLineObject realPuiseuxAffineLineObject_isResidue =
    Lemma422Tubes.ungradedClass realPuiseuxPosRayObject hp
  rw [Lemma422Tubes.ungradedClass_eq_single, Lemma422Tubes.ungradedClass_eq_single]
  apply congrArg (SemiringGroupification.of KPlusTRES)
  apply Subtype.ext
  exact (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_iso _ _ affineRay_iso)

/-- The real residue line has Euler characteristic minus one. -/
theorem realResidueAffine_euler (eK : KTRES ≃+* ℤ) :
    eK (forgetDegreeRingHom kTRESStarAffineClass) = -1 := by
  let e := eK.toRingHom.comp (forgetDegreeRingHom.comp (SemiringGroupification.of KPlusTRESStar))
  have h := congrArg e kPlusTRESStarAffineClass_eq_point_add_two_posRay
  rw [e.map_add, e.map_add] at h
  change eK (forgetDegreeRingHom kTRESStarAffineClass) =
    eK (forgetDegreeRingHom kTRESStarPointClass) + _ + _ at h
  rw [forgetDegreeRingHom_point, eK.map_one] at h
  change eK (forgetDegreeRingHom kTRESStarAffineClass) =
    1 + eK (forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay)) +
      eK (forgetDegreeRingHom (SemiringGroupification.of KPlusTRESStar kPlusTRESStarPosRay)) at h
  rw [← affineClass_eq_ray] at h
  omega

private theorem single_eq_of_set_eq {D E : Set (Fin 1 → RV)} (h : D = E)
    (hD : isRVSet M B D) (hE : isRVSet M B E) :
    RVFamily.single (M := M) (S := B) D hD = RVFamily.single E hE := by
  subst E
  rfl

/-- The nonzero real residue line has Euler characteristic minus two. -/
theorem realResidueTorus_euler (eK : KTRES ≃+* ℤ) :
    eK (classOf (tresSingle realResidueTorus realResidueTorus_definable realResidueTorus_finite)) = -2 := by
  let Z : Set (Fin 1 → RV) := {x | x 0 = 0}
  have hZ : isRVSet M B Z :=
    ⟨.equal (.var (.inr 0)) ComplexPairs.rvZeroTerm, fun _ => Iff.rfl⟩
  have hZf := Lemma422Tubes.realResidueTuple_finite Z (fun x hx i => by
    rw [Fin.fin_one_eq_zero i]; exact Or.inl hx)
  have hdisj : Disjoint Z realResidueTorus := Set.disjoint_left.mpr (by
    intro x hx hz
    change x 0 = 0 at hx
    change unsignedValue O (x 0) = 1 at hz
    simp [hx] at hz)
  have hcov : Z ∪ realResidueTorus = A := Set.ext (fun x => (mem_affine_iff x).symm)
  have hcut : forgetDegreeRingHom kTRESStarAffineClass = classOf (tresSingle Z hZ hZf) +
      classOf (tresSingle realResidueTorus realResidueTorus_definable realResidueTorus_finite) := by
    change Lemma422Tubes.ungradedClass realPuiseuxAffineLineObject realPuiseuxAffineLineObject_isResidue = _
    rw [Lemma422Tubes.ungradedClass_eq_single, classOf, classOf, ← map_add]
    apply congrArg (SemiringGroupification.of KPlusTRES)
    apply Subtype.ext
    change RVFamily.cls (RVFamily.single A realPuiseuxAffineLineObject.definable) = _
    rw [single_eq_of_set_eq hcov.symm realPuiseuxAffineLineObject.definable
      (hZ.union realResidueTorus_definable)]
    exact (RVFamily.cls_eq_iff _ _).mpr
      (RVFamily.iso_symm _ _ (RVFamily.single_cut hZ realResidueTorus_definable hdisj))
  have hpoint : classOf (tresSingle Z hZ hZf) = 1 := by
    rw [classOf, ← map_one (SemiringGroupification.of KPlusTRES)]
    apply congrArg (SemiringGroupification.of KPlusTRES)
    apply Subtype.ext
    apply (RVFamily.cls_eq_iff _ _).mpr
    refine RVFamily.single_unit hZ ⟨fun _ => 0, ?_⟩
    ext x
    exact ⟨fun hx => Set.mem_singleton_iff.mpr (funext fun i => Fin.fin_one_eq_zero i ▸ hx), by
      rintro rfl; rfl⟩
  rw [hpoint] at hcut
  have h := congrArg eK hcut
  rw [eK.map_add, eK.map_one, realResidueAffine_euler] at h
  omega

end MotivicMilnor.Section4.ComplexResidue
