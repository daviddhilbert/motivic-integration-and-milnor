import MilnorSection4.RealVarietyEuler
import MilnorSection3.Milnor.Proposition316

/-!
# Proposition 4.20 · The topological zeta function

The unit and positive truncated arcs are semialgebraic sets in jet coefficient coordinates.
Rescaling the arc parameter identifies the positive arcs with the product of the unit arcs
and the positive half-line. The Euler specialization of the motivic zeta series then gives
the coefficients of the topological series.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry TopologicalSpace
open MotivicMilnor.Section3

namespace MotivicMilnor.Section4

/-- Truncated real arcs at the origin on which the coefficient of degree `m` is one
and the lower coefficients of the chart function vanish. -/
def unitArcs (C : GermChart) (m : ℕ+) : Set (Fin (jetCoordDim C m) → ℝ) :=
  {x | IsJetAt C m 1 ((jetTupleEquivFun ℝ C m).symm x)}

/-- Truncated real arcs at the origin on which the chart function has order `m`
and positive leading coefficient. -/
def positiveArcs (C : GermChart) (m : ℕ+) : Set (Fin (jetCoordDim C m) → ℝ) :=
  {x | ∃ a : ℝ, 0 < a ∧ IsJetAt C m a ((jetTupleEquivFun ℝ C m).symm x)}

private theorem eval_jetCoeffPoly (C : GermChart) (m : ℕ+)
    (p : MvPolynomial (Fin C.ambient) ℝ) (l : ℕ) (x : Fin (jetCoordDim C m) → ℝ) :
    MvPolynomial.eval x (jetCoeffPoly C m p l) =
      (evalJetPoly p ((jetTupleEquivFun ℝ C m).symm x)).coeff l := by
  have h := Jets.aeval_jetCoeffPoly C m p l ((jetTupleEquivFun ℝ C m).symm x)
  simpa only [Equiv.apply_symm_apply, MvPolynomial.aeval_eq_eval] using h

/-- The equations and the positive leading-coefficient condition on arcs are semialgebraic. -/
theorem isSemialgebraic_positiveArcs (C : GermChart) (m : ℕ+) :
    Semialgebraic.IsSemialgebraic (positiveArcs C m) := by
  let A : Set (Fin (jetCoordDim C m) → ℝ) :=
    ⋂ i : Fin C.ambient, {x | MvPolynomial.eval x (MvPolynomial.X (jetCoordEquiv C m (i, 0))) = 0}
  let B : Set (Fin (jetCoordDim C m) → ℝ) :=
    ⋂ j : Fin C.equations, ⋂ l : Fin ((m : ℕ) + 1),
      {x | MvPolynomial.eval x (jetCoeffPoly C m (C.F j) l) = 0}
  let D : Set (Fin (jetCoordDim C m) → ℝ) :=
    ⋂ l : Fin (m : ℕ), {x | MvPolynomial.eval x (jetCoeffPoly C m C.f l) = 0}
  let E : Set (Fin (jetCoordDim C m) → ℝ) :=
    {x | 0 < MvPolynomial.eval x (jetCoeffPoly C m C.f (m : ℕ))}
  have heq : positiveArcs C m = A ∩ (B ∩ (D ∩ E)) := by
    ext x
    simp only [positiveArcs, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, A, B, D, E,
      MvPolynomial.eval_X, eval_jetCoeffPoly, IsJetAt, Algebra.algebraMap_self, RingHom.id_apply]
    constructor
    · rintro ⟨a, ha, h0, hF, hf, rfl⟩
      exact ⟨h0, hF, hf, ha⟩
    · rintro ⟨h0, hF, hf, ha⟩
      exact ⟨_, ha, h0, hF, hf, rfl⟩
  rw [heq]
  exact (Semialgebraic.isSemialgebraic_iInter fun _ =>
    Semialgebraic.isSemialgebraic_eq_zero _).inter
      ((Semialgebraic.isSemialgebraic_iInter fun _ =>
        Semialgebraic.isSemialgebraic_iInter fun _ => Semialgebraic.isSemialgebraic_eq_zero _).inter
        ((Semialgebraic.isSemialgebraic_iInter fun _ =>
          Semialgebraic.isSemialgebraic_eq_zero _).inter (Semialgebraic.isSemialgebraic_pos _)))

private def positiveJetAffine (C : GermChart) (m : ℕ+) : Variety.AffineObject ℝ :=
  ⟨positiveJetVarietyReal C m, jetVarietyReal_isAffine C m 1⟩

attribute [local instance] Variety.RealPointComparison.coordinateAlgebra

private def positiveJetCoordEquiv (C : GermChart) (m : ℕ+) :
    jetCoordRingReal C m 1 ≃ₐ[ℝ] Γ((positiveJetAffine C m).val.scheme, ⊤) := by
  let A : CommRingCat := .of (jetCoordRingReal C m 1)
  let e := Variety.AffineRealDescent.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso A).symm
  refine { e with commutes' := fun c => ?_ }
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap ℝ (jetCoordRingReal C m 1)))
  exact congrArg (fun f : CommRingCat.of ℝ ⟶ Γ(Spec A, ⊤) => f c) hnat

private def positiveJetPresentation (C : GermChart) (m : ℕ+) :
    Variety.RealPointComparison.AffineCoordPresentation (positiveJetAffine C m) := by
  let I := (jetIdealReal C m 1).radical
  let hfg := I.fg_of_isNoetherianRing
  let e := positiveJetCoordEquiv C m
  exact
    { arity := jetCoordDim C m
      quotient := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℝ I)
      surjective := e.surjective.comp Ideal.Quotient.mk_surjective
      equations := Classical.choose hfg
      kernel := by
        rw [Classical.choose_spec hfg]
        ext p
        change e (Ideal.Quotient.mkₐ ℝ I p) = 0 ↔ p ∈ I
        rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem] }

private theorem positiveJetPresentation_locus (C : GermChart) (m : ℕ+) :
    (positiveJetPresentation C m).object.domain = unitArcs C m := by
  ext x
  change Fin (jetCoordDim C m) → ℝ at x
  let I := (jetIdealReal C m 1).radical
  let hfg : ∃ s : Finset (MvPolynomial (Fin (jetCoordDim C m)) ℝ),
      Ideal.span (s : Set _) = I := I.fg_of_isNoetherianRing
  let s := Classical.choose hfg
  have hs : Ideal.span (s : Set _) = I := Classical.choose_spec hfg
  change (∀ p ∈ s, MvPolynomial.eval x p = 0) ↔
    IsJetAt C m 1 ((jetTupleEquivFun ℝ C m).symm x)
  have h := Jets.aeval_jetIdealReal_radical_eq_zero_iff C m 1
    ((jetTupleEquivFun ℝ C m).symm x)
  rw [(jetTupleEquivFun ℝ C m).apply_symm_apply x] at h
  have hspan : (∀ p ∈ s, MvPolynomial.eval x p = 0) ↔
      x ∈ MvPolynomial.zeroLocus ℝ
        (Ideal.span (s : Set (MvPolynomial (Fin (jetCoordDim C m)) ℝ))) := by
    rw [MvPolynomial.zeroLocus_span]
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, MvPolynomial.aeval_eq_eval]
  rw [← h, hspan, hs]
  exact MvPolynomial.mem_zeroLocus_iff

/-- Unit-leading-coefficient arcs form the algebraically constructible real locus
of the affine jet variety in jet coefficient coordinates. -/
theorem isAlgConstructible_unitArcs (C : GermChart) (m : ℕ+) :
    RealConstructible.IsAlgConstructible (unitArcs C m) := by
  rw [← positiveJetPresentation_locus]
  exact (positiveJetPresentation C m).object.constructible

/-- The unit-leading-coefficient arcs form a semialgebraic set. -/
theorem isSemialgebraic_unitArcs (C : GermChart) (m : ℕ+) :
    Semialgebraic.IsSemialgebraic (unitArcs C m) :=
  Semialgebraic.IsSemialgebraic.of_isAlgConstructible (isAlgConstructible_unitArcs C m)

/-- Taking real points of the affine jet variety gives the constructible class of the
unit-leading-coefficient arcs. -/
theorem pointsBCR_positiveJetVarietyReal (C : GermChart) (m : ℕ+) :
    pointsBCR (Variety.cls (positiveJetVarietyReal C m)) =
      RealConstructible.cls ⟨_, unitArcs C m, isAlgConstructible_unitArcs C m⟩ := by
  change pointsBCR (Variety.cls (positiveJetAffine C m).val) = _
  rw [pointsBCR_cls_affine (positiveJetAffine C m) (positiveJetPresentation C m)]
  exact RealConstructible.cls_biregular
    (RealConstructible.BiregularIso.ofEqDomain _ _ (positiveJetPresentation_locus C m))

/-- Euler specialization of the jet variety class is the Euler characteristic of
unit-leading-coefficient arcs in the jet coordinates. -/
theorem kRVarEuler_positiveJetVarietyReal (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (C : GermChart) (m : ℕ+) :
    kRVarEuler hcell heuler (XiR (Variety.cls (positiveJetVarietyReal C m))) =
      ominimalEuler hcell heuler ℝ
        (KDef.clsSet (unitArcs C m) (isSemialgebraic_unitArcs C m)) := by
  change ominimalEuler hcell heuler ℝ
    (constructibleToKDef (pointsBCR (Variety.cls (positiveJetVarietyReal C m)))) = _
  rw [pointsBCR_positiveJetVarietyReal, constructibleToKDef_cls]

private theorem isJetAt_scale_real {C : GermChart} {m : ℕ+} {a lam : ℝ}
    {x : JetTuple ℝ C.ambient m} (hx : IsJetAt C m a x) :
    IsJetAt C m (lam ^ (m : ℕ) * a) (scaleJet lam x) := by
  rcases hx with ⟨hzero, heq, hlow, htop⟩
  refine ⟨fun i => ?_, fun j k => ?_, fun k => ?_, ?_⟩
  · simp [scaleJet, hzero i]
  · rw [Jets.evalJetPoly_coeff_scale, heq j k, mul_zero]
  · rw [Jets.evalJetPoly_coeff_scale, hlow k, mul_zero]
  · rw [Jets.evalJetPoly_coeff_scale, htop]
    rfl

private theorem exists_pos_pow_eq {a : ℝ} (ha : 0 < a) (m : ℕ+) :
    ∃ lam : ℝ, 0 < lam ∧ lam ^ (m : ℕ) = a := by
  obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_nonneg ha.le m.ne_zero
  have hpow : |r| ^ (m : ℕ) = a := by
    rw [← abs_pow, ← hr, abs_of_pos ha]
  have hrne : r ≠ 0 := by
    intro h
    rw [h, zero_pow m.ne_zero] at hr
    exact ha.ne' hr
  exact ⟨|r|, abs_pos.mpr hrne, hpow⟩

private def scalePositiveArc (C : GermChart) (m : ℕ+)
    (z : semialgebraicProd positiveHalfline (unitArcs C m)) : positiveArcs C m := by
  let lam := z.val (Fin.castAdd (jetCoordDim C m) 0)
  let x := (jetTupleEquivFun ℝ C m).symm (z.val ∘ Fin.natAdd 1)
  have hlam : 0 < lam := z.property.1
  have hx : IsJetAt C m 1 x := z.property.2
  refine ⟨jetTupleEquivFun ℝ C m (scaleJet lam x), lam ^ (m : ℕ), pow_pos hlam _, ?_⟩
  simpa only [Equiv.symm_apply_apply, mul_one] using isJetAt_scale_real (lam := lam) hx

private theorem scalePositiveArc_coeff (C : GermChart) (m : ℕ+)
    (z : semialgebraicProd positiveHalfline (unitArcs C m)) (u : Fin (jetCoordDim C m)) :
    (scalePositiveArc C m z).val u =
      z.val (Fin.castAdd (jetCoordDim C m) 0) ^ (((jetCoordEquiv C m).symm u).2 : ℕ) *
        z.val (Fin.natAdd 1 u) := by
  change _ * z.val (Fin.natAdd 1 (jetCoordEquiv C m ((jetCoordEquiv C m).symm u))) = _
  rw [Equiv.apply_symm_apply]

private theorem scalePositiveArc_bijective (C : GermChart) (m : ℕ+) :
    Function.Bijective (scalePositiveArc C m) := by
  let coord := jetTupleEquivFun ℝ C m
  constructor
  · intro z w heq
    let lam := z.val (Fin.castAdd (jetCoordDim C m) 0)
    let mu := w.val (Fin.castAdd (jetCoordDim C m) 0)
    let x := coord.symm (z.val ∘ Fin.natAdd 1)
    let y := coord.symm (w.val ∘ Fin.natAdd 1)
    have hlam : 0 < lam := z.property.1
    have hmu : 0 < mu := w.property.1
    have hx : IsJetAt C m 1 x := z.property.2
    have hy : IsJetAt C m 1 y := w.property.2
    have hscaled : scaleJet lam x = scaleJet mu y :=
      coord.injective (congrArg Subtype.val heq)
    have hp : lam ^ (m : ℕ) = mu ^ (m : ℕ) := by
      have htop := congrArg (fun a => (evalJetPoly C.f a).coeff (m : ℕ)) hscaled
      rw [Jets.evalJetPoly_coeff_scale, Jets.evalJetPoly_coeff_scale, hx.2.2.2, hy.2.2.2,
        map_one, mul_one, mul_one] at htop
      exact htop
    have hlm : lam = mu := (pow_left_inj₀ hlam.le hmu.le m.ne_zero).mp hp
    have hxy : x = y := by
      rw [← hlm] at hscaled
      funext i k
      exact mul_left_cancel₀ (pow_ne_zero _ hlam.ne') (congrFun (congrFun hscaled i) k)
    have hright : z.val ∘ Fin.natAdd 1 = w.val ∘ Fin.natAdd 1 :=
      coord.symm.injective hxy
    apply Subtype.ext
    funext u
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · have hi : i = 0 := Subsingleton.elim _ _
      simpa only [hi] using hlm
    · exact congrFun hright i
  · intro y
    obtain ⟨a, ha, hy⟩ := y.property
    obtain ⟨lam, hlam, hpow⟩ := exists_pos_pow_eq ha m
    let x := scaleJet lam⁻¹ (coord.symm y.val)
    have hx : IsJetAt C m 1 x := by
      have hprod : (lam⁻¹) ^ (m : ℕ) * a = 1 := by
        rw [inv_pow, hpow, inv_mul_cancel₀ ha.ne']
      simpa only [hprod] using isJetAt_scale_real (lam := lam⁻¹) hy
    have hxu : coord x ∈ unitArcs C m := by
      change IsJetAt C m 1 (coord.symm (coord x))
      rwa [Equiv.symm_apply_apply]
    let z : semialgebraicProd positiveHalfline (unitArcs C m) :=
      ⟨Fin.append (fun _ : Fin 1 => lam) (coord x), (append_mem_semialgebraicProd _ _).2
        ⟨hlam, hxu⟩⟩
    refine ⟨z, Subtype.ext ?_⟩
    have hz : (z.val ∘ Fin.natAdd 1) = coord x :=
      funext (Fin.append_right (fun _ : Fin 1 => lam) (coord x))
    change coord (scaleJet (z.val (Fin.castAdd (jetCoordDim C m) 0))
      (coord.symm (z.val ∘ Fin.natAdd 1))) = y.val
    have hz0 : z.val (Fin.castAdd (jetCoordDim C m) 0) = lam :=
      Fin.append_left (fun _ : Fin 1 => lam) (coord x) 0
    rw [hz0, hz, Equiv.symm_apply_apply]
    dsimp only [x]
    rw [← Jets.scaleJet_mul, mul_inv_cancel₀ hlam.ne', Jets.scaleJet_one,
      Equiv.apply_symm_apply]

/-- Rescaling gives a semialgebraic bijection from the product of the positive half-line and
the unit arcs to the positive arcs. -/
def positiveArcScalingBij (C : GermChart) (m : ℕ+) :
    SemialgebraicBij (semialgebraicProd positiveHalfline (unitArcs C m)) (positiveArcs C m) := by
  let d := jetCoordDim C m
  let A := semialgebraicProd positiveHalfline (unitArcs C m)
  let e : A ≃ positiveArcs C m :=
    Equiv.ofBijective (scalePositiveArc C m) (scalePositiveArc_bijective C m)
  let p (u : Fin d) : MvPolynomial (Fin ((1 + d) + d)) ℝ :=
    MvPolynomial.X (Fin.castAdd d (Fin.castAdd d 0)) ^
        (((jetCoordEquiv C m).symm u).2 : ℕ) *
        MvPolynomial.X (Fin.castAdd d (Fin.natAdd 1 u)) -
      MvPolynomial.X (Fin.natAdd (1 + d) u)
  refine ⟨e, ?_⟩
  have hgraph : semialgebraicGraph e = (fun w => w ∘ Fin.castAdd d) ⁻¹' A ∩
      ⋂ u : Fin d, {w | MvPolynomial.eval w (p u) = 0} := by
    ext w
    simp only [semialgebraicGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, p, map_sub, map_mul, map_pow, MvPolynomial.eval_X, sub_eq_zero]
    constructor
    · rintro ⟨hw, he⟩
      refine ⟨hw, fun u => ?_⟩
      exact (scalePositiveArc_coeff C m ⟨_, hw⟩ u).symm.trans (congrFun he u)
    · rintro ⟨hw, he⟩
      refine ⟨hw, funext fun u => ?_⟩
      exact (scalePositiveArc_coeff C m ⟨_, hw⟩ u).trans (he u)
  rw [hgraph]
  have hA := isSemialgebraic_prod isSemialgebraic_positiveHalfline (isSemialgebraic_unitArcs C m)
  exact (hA.preimage_coordinates (Fin.castAdd d)).inter
    (Semialgebraic.isSemialgebraic_iInter fun u => Semialgebraic.isSemialgebraic_eq_zero (p u))

/-- The bijection multiplies each jet coefficient by the scaling parameter raised to the degree
of that coefficient. -/
theorem positiveArcScalingBij_apply (C : GermChart) (m : ℕ+)
    (z : semialgebraicProd positiveHalfline (unitArcs C m)) (u : Fin (jetCoordDim C m)) :
    ((positiveArcScalingBij C m).equiv z).val u =
      z.val (Fin.castAdd (jetCoordDim C m) 0) ^ (((jetCoordEquiv C m).symm u).2 : ℕ) *
        z.val (Fin.natAdd 1 u) :=
  scalePositiveArc_coeff C m z u

variable (hcell : SemialgebraicCellDecomposition) (heuler : SemialgebraicEulerExistence)

/-- Positive-leading-coefficient arcs have Euler characteristic opposite to that of
unit-leading-coefficient arcs. -/
theorem ominimalEuler_positiveArcs (C : GermChart) (m : ℕ+) :
    ominimalEuler hcell heuler ℝ
        (KDef.clsSet (positiveArcs C m) (isSemialgebraic_positiveArcs C m)) =
      -(ominimalEuler hcell heuler ℝ
        (KDef.clsSet (unitArcs C m) (isSemialgebraic_unitArcs C m))) := by
  have hprod := isSemialgebraic_prod isSemialgebraic_positiveHalfline (isSemialgebraic_unitArcs C m)
  have hclass := KDef.clsSet_bij hprod (isSemialgebraic_positiveArcs C m)
    ⟨positiveArcScalingBij C m⟩
  rw [← hclass, KDef.clsSet_prod isSemialgebraic_positiveHalfline (isSemialgebraic_unitArcs C m),
    map_mul, ominimalEuler_positiveHalfline, neg_one_mul]

/-- The topological zeta series applies the localized Euler characteristic to each
coefficient of the positive motivic zeta series. -/
def zetaTop (C : GermChart) (hC : C.EtaleAtOrigin) : PowerSeries ℤ :=
  PowerSeries.map (kRVarEulerLoc hcell heuler) (positiveZetaTheta C hC)

private theorem kRVarEulerLoc_affineInvPow (n : ℕ) :
    kRVarEulerLoc hcell heuler ((realAffineUnit ^ (-(n : ℤ)) : RealAffineLocalizationˣ) :
      RealAffineLocalization) = (-1 : ℤ) ^ n := by
  have hmul : kRVarEulerLoc hcell heuler
      ((↑realAffineUnit⁻¹ : RealAffineLocalization) * ↑realAffineUnit) = 1 := by
    rw [realAffineUnit.inv_mul, map_one]
  rw [map_mul, kRVarEulerLoc_realAffineUnit, mul_neg_one] at hmul
  have hinv :
      kRVarEulerLoc hcell heuler (↑realAffineUnit⁻¹ : RealAffineLocalization) = -1 := by
    simpa only [neg_neg] using congrArg Neg.neg hmul
  rw [zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, hinv]

/-- The topological zeta series has zero constant coefficient. In degree `n > 0` its
coefficient is the Euler characteristic of positive truncated arcs times `-(-1)^(n * C.dim)`. -/
theorem proposition_4_20 (C : GermChart) (hC : C.EtaleAtOrigin) :
    zetaTop hcell heuler C hC = PowerSeries.mk (fun n =>
      if h : 0 < n then
        -((-1 : ℤ) ^ (n * C.dim) * ominimalEuler hcell heuler ℝ
          (KDef.clsSet (positiveArcs C ⟨n, h⟩) (isSemialgebraic_positiveArcs C ⟨n, h⟩)))
      else 0) := by
  ext n
  rw [zetaTop, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  by_cases hn : 0 < n
  · let m : ℕ+ := ⟨n, hn⟩
    rw [dite_eq_left hn]
    change kRVarEulerLoc hcell heuler (PowerSeries.coeff (m : ℕ) (positiveZetaTheta C hC)) =
      -((-1 : ℤ) ^ ((m : ℕ) * C.dim) * ominimalEuler hcell heuler ℝ
        (KDef.clsSet (positiveArcs C m) (isSemialgebraic_positiveArcs C m)))
    rw [proposition_3_16_coeff C hC m, map_mul, kRVarEulerLoc_algebraMap,
      kRVarEuler_positiveJetVarietyReal, ← Nat.cast_mul, kRVarEulerLoc_affineInvPow,
      ominimalEuler_positiveArcs, mul_neg, neg_neg]
    exact mul_comm _ _
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    rw [dite_eq_right hn, positiveZetaTheta_coeff_zero, map_zero]

end MotivicMilnor.Section4
