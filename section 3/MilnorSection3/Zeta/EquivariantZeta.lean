import MilnorSection3.Milnor.JetRemark317
import MilnorSection3.Milnor.Proposition316
import MilnorSection3.Variety.InvolutionRing

/-!
# The positive real jet zeta function with involutions

The positive real jets carry the parameter involution `t ↦ -t` in even order and the identity
in odd order. Their classes define a zeta series for every additive realization that
sends multiplication by the affine line to multiplication by a distinguished unit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicMilnor.Section3.EquivariantZeta

open RealConstructible.Involutive
open PowerSeries

section JetObjects

open Classical AlgebraicGeometry CategoryTheory
open Variety.RealPointComparison

attribute [local instance] coordinateAlgebra

private def jetAffine (C : GermChart) (m : ℕ+) : Variety.AffineObject ℝ :=
  ⟨positiveJetVarietyReal C m, jetVarietyReal_isAffine C m 1⟩

private def jetGlobalSectionsEquiv (C : GermChart) (m : ℕ+) :
    jetCoordRingReal C m 1 ≃ₐ[ℝ] Γ((jetAffine C m).val.scheme, ⊤) :=
  let R := jetCoordRingReal C m 1
  let e := Variety.AffineRealDescent.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (.of R)).symm
  { e with
    commutes' := fun c => by
      have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℝ R))
      exact congrArg (fun f : CommRingCat.of ℝ ⟶ Γ((jetAffine C m).val.scheme, ⊤) => f c) h }

private def jetQuotient (C : GermChart) (m : ℕ+) :
    MvPolynomial (Fin (jetCoordDim C m)) ℝ →ₐ[ℝ] Γ((jetAffine C m).val.scheme, ⊤) :=
  (jetGlobalSectionsEquiv C m).toAlgHom.comp (Ideal.Quotient.mkₐ ℝ (jetIdealReal C m 1).radical)

private theorem jetQuotient_kernel (C : GermChart) (m : ℕ+) :
    RingHom.ker (jetQuotient C m).toRingHom = (jetIdealReal C m 1).radical := by
  ext p
  change (jetGlobalSectionsEquiv C m) (Ideal.Quotient.mk _ p) = 0 ↔ _
  exact (map_eq_zero_iff (jetGlobalSectionsEquiv C m)
    (jetGlobalSectionsEquiv C m).injective).trans Ideal.Quotient.eq_zero_iff_mem

private def jetEquations (C : GermChart) (m : ℕ+) :
    Finset (MvPolynomial (Fin (jetCoordDim C m)) ℝ) :=
  ((jetIdealReal C m 1).radical.fg_of_isNoetherianRing).choose

private theorem jetEquations_span (C : GermChart) (m : ℕ+) :
    Ideal.span ↑(jetEquations C m) = (jetIdealReal C m 1).radical :=
  ((jetIdealReal C m 1).radical.fg_of_isNoetherianRing).choose_spec

private def jetPresentation (C : GermChart) (m : ℕ+) :
    AffineCoordPresentation (jetAffine C m) where
  arity := jetCoordDim C m
  quotient := jetQuotient C m
  surjective := (jetGlobalSectionsEquiv C m).surjective.comp
    (Ideal.Quotient.mkₐ_surjective ℝ _)
  equations := jetEquations C m
  kernel := (jetQuotient_kernel C m).trans (jetEquations_span C m).symm

private abbrev jetLocus (C : GermChart) (m : ℕ+) : RealConstructible.Object ℝ :=
  (jetPresentation C m).object

private theorem mem_jetLocus_iff (C : GermChart) (m : ℕ+) (x : Fin (jetCoordDim C m) → ℝ) :
    x ∈ (jetLocus C m).domain ↔ IsRealJet C m 1 ((jetTupleEquivFun ℝ C m).symm x) := by
  let ev : MvPolynomial (Fin (jetCoordDim C m)) ℝ →ₐ[ℝ] ℝ := MvPolynomial.aeval x
  have hmem : x ∈ (jetLocus C m).domain ↔ (jetIdealReal C m 1).radical ≤
      RingHom.ker ev.toRingHom := by
    rw [← jetEquations_span, Ideal.span_le]
    rfl
  have hj := Jets.aeval_jetIdealReal_radical_eq_zero_iff C m 1
    ((jetTupleEquivFun ℝ C m).symm x)
  rw [Equiv.apply_symm_apply] at hj
  exact hmem.trans hj

private def jetObjectTupleEquiv (C : GermChart) (m : ℕ+) :
    (jetLocus C m).domain ≃ {a : JetTuple ℝ C.ambient m // IsRealJet C m 1 a} where
  toFun x := ⟨(jetTupleEquivFun ℝ C m).symm x.val, (mem_jetLocus_iff C m x.val).mp x.property⟩
  invFun a := ⟨jetTupleEquivFun ℝ C m a.val, (mem_jetLocus_iff C m _).mpr
    (by simpa only [Equiv.symm_apply_apply] using a.property)⟩
  left_inv x := Subtype.ext ((jetTupleEquivFun ℝ C m).apply_symm_apply x.val)
  right_inv a := Subtype.ext ((jetTupleEquivFun ℝ C m).symm_apply_apply a.val)

private def jetObjectMap (C : GermChart) (m : ℕ+) :
    (jetLocus C m).domain → (jetLocus C m).domain :=
  fun a => if hm : Even (m : ℕ) then
    (jetObjectTupleEquiv C m).symm (realJetNegInvolution C m hm 1 (jetObjectTupleEquiv C m a))
  else a

private theorem jetObjectMap_involutive (C : GermChart) (m : ℕ+) :
    Function.Involutive (jetObjectMap C m) := by
  intro a
  by_cases hm : Even (m : ℕ)
  · simp only [jetObjectMap, dite_eq_left hm, Equiv.apply_symm_apply]
    let e := realJetNegInvolution C m hm 1
    have h : e (e (jetObjectTupleEquiv C m a)) = jetObjectTupleEquiv C m a :=
      e.left_inv _
    rw [h, Equiv.symm_apply_apply]
  · simp only [jetObjectMap, dite_eq_right hm]

private theorem jetObjectMap_regular (C : GermChart) (m : ℕ+) :
    RealConstructible.Regular (jetLocus C m).domain (fun a => (jetObjectMap C m a).val) := by
  by_cases hm : Even (m : ℕ)
  · apply RealConstructible.regular_of_poly _ (fun i =>
      ((-1 : ℝ) ^ (((jetCoordEquiv C m).symm i).2 : ℕ)) • MvPolynomial.X i)
    intro a i
    simp only [jetObjectMap, dite_eq_left hm, MvPolynomial.smul_eval, MvPolynomial.eval_X]
    change (realJetNegInvolution C m hm 1 (jetObjectTupleEquiv C m a)).val
      ((jetCoordEquiv C m).symm i).1 ((jetCoordEquiv C m).symm i).2 = _
    rw [realJetNegInvolution_apply]
    congr 1
    change a.val (jetCoordEquiv C m (((jetCoordEquiv C m).symm i).1,
      ((jetCoordEquiv C m).symm i).2)) = a.val i
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  · simpa only [jetObjectMap, dite_eq_right hm] using
      RealConstructible.regular_val (jetLocus C m).domain

/-- The positive real jets with parameter negation in even order and the identity in odd order. -/
def jetObject (C : GermChart) (m : ℕ+) : InvObject ℝ :=
  InvObject.ofInvolution (jetLocus C m) (jetObjectMap C m)
    (jetObjectMap_involutive C m) (jetObjectMap_regular C m)

private theorem jetObjectTupleEquiv_apply_val (C : GermChart) (m : ℕ+)
    (a : (jetObject C m).domain) :
    (jetObjectTupleEquiv C m a).val = (jetTupleEquivFun ℝ C m).symm a.val :=
  rfl

private theorem jetObjectTupleEquiv_symm_apply_val (C : GermChart) (m : ℕ+)
    (a : {a : JetTuple ℝ C.ambient m // IsRealJet C m 1 a}) :
    ((jetObjectTupleEquiv C m).symm a).val = jetTupleEquivFun ℝ C m a.val :=
  rfl

private theorem jetObjectTupleEquiv_inv_even (C : GermChart) (m : ℕ+)
    (hm : Even (m : ℕ)) (a : (jetObject C m).domain) :
    jetObjectTupleEquiv C m ((jetObject C m).inv.equiv a) =
      realJetNegInvolution C m hm 1 (jetObjectTupleEquiv C m a) := by
  change jetObjectTupleEquiv C m (jetObjectMap C m a) = _
  simp only [jetObjectMap, dite_eq_left hm, Equiv.apply_symm_apply]

/-- Forgetting the involution gives the constructible class of the positive jet variety's real points. -/
theorem forget_jetObject (C : GermChart) (m : ℕ+) :
    forget ℝ (cls (jetObject C m)) =
      RealVariety.pointsBCRQuotGen ℝ (RealVariety.cls (positiveJetVarietyReal C m)) := by
  rw [forget_cls, RealVariety.pointsBCRQuotGen_cls]
  exact (RealVariety.pointsBCRGen_cls_affine (jetAffine C m) (jetPresentation C m)).symm

end JetObjects

variable {A B : Type*} [CommRing A] [CommRing B]

/-- An additive invariant of involutive sets for which the affine line acts by a unit. -/
structure Realization (A : Type*) [CommRing A] where
  /-- The unit giving the action of the affine line. -/
  u : Aˣ
  /-- The additive invariant of classes of involutive constructible sets. -/
  β : KInv ℝ →+ A
  /-- Multiplying a class by the affine line multiplies its invariant by the distinguished unit. -/
  map_mul_affine : ∀ x, β (x * affine ℝ) = β x * (u : A)

/-- Applying a ring homomorphism to the values and affine unit gives a new realization. -/
def Realization.map (β : Realization A) (φ : A →+* B) : Realization B where
  u := Units.map φ.toMonoidHom β.u
  β := φ.toAddMonoidHom.comp β.β
  map_mul_affine x := by
    change φ (β.β (x * affine ℝ)) = φ (β.β x) * φ (β.u : A)
    rw [β.map_mul_affine, map_mul]

/-- The algebra map into the localization that inverts the equivariant affine-line class. -/
def tautological : Realization (Localization.Away (affine ℝ)) where
  u := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (affine ℝ)) (affine ℝ)).unit
  β := (algebraMap (KInv ℝ) (Localization.Away (affine ℝ))).toAddMonoidHom
  map_mul_affine x := by
    rw [IsUnit.unit_spec]
    exact map_mul (algebraMap (KInv ℝ) (Localization.Away (affine ℝ))) x (affine ℝ)

/-- The realization that forgets the involution and inverts the ordinary affine-line class. -/
def forgetful : Realization (Localization.Away (forget ℝ (affine ℝ))) where
  u := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (forget ℝ (affine ℝ))) (forget ℝ (affine ℝ))).unit
  β := ((algebraMap (RealConstructible.K ℝ) (Localization.Away (forget ℝ (affine ℝ)))).comp
    (forget ℝ)).toAddMonoidHom
  map_mul_affine x := by
    rw [IsUnit.unit_spec]
    exact map_mul ((algebraMap (RealConstructible.K ℝ)
      (Localization.Away (forget ℝ (affine ℝ)))).comp (forget ℝ)) x (affine ℝ)

private theorem pointsBCRQuotGen_realAffineClass :
    RealVariety.pointsBCRQuotGen ℝ realAffineClass = forget ℝ (affine ℝ) := by
  rw [realAffineClass, forget_affine]
  exact Variety.RealPointComparison.pointsBCR_affineLine

/-- Taking real points extends to the localizations at the affine-line classes. -/
def comparison : RealAffineLocalization →+* Localization.Away (forget ℝ (affine ℝ)) :=
  IsLocalization.Away.lift realAffineClass
    (g := (algebraMap (RealConstructible.K ℝ) (Localization.Away (forget ℝ (affine ℝ)))).comp
      (RealVariety.pointsBCRQuotGen ℝ)) (by
    rw [RingHom.comp_apply, pointsBCRQuotGen_realAffineClass]
    exact IsLocalization.Away.algebraMap_isUnit (forget ℝ (affine ℝ)))

private theorem comparison_algebraMap (x : KRVar) :
    comparison (algebraMap KRVar RealAffineLocalization x) =
      ((algebraMap (RealConstructible.K ℝ) (Localization.Away (forget ℝ (affine ℝ)))).comp
        (RealVariety.pointsBCRQuotGen ℝ)) x :=
  IsLocalization.Away.lift_eq _ _ _

private theorem comparison_realAffineUnit :
    Units.map comparison.toMonoidHom realAffineUnit = forgetful.u := by
  apply Units.ext
  change comparison (realAffineUnit : RealAffineLocalization) = ↑forgetful.u
  rw [realAffineUnit_val, comparison_algebraMap, RingHom.comp_apply, pointsBCRQuotGen_realAffineClass]
  exact (IsUnit.unit_spec _).symm

/-- The series of realized positive real jet classes, weighted in degree `m` by the inverse
affine unit to the power `m` times the chart dimension. -/
def series (β : Realization A) (C : GermChart) : PowerSeries A :=
  PowerSeries.mk fun n =>
    if hn : 0 < n then
      β.β (cls (jetObject C ⟨n, hn⟩)) * ↑(β.u ^ (-(n * C.dim : ℕ) : ℤ))
    else 0

/-- The constant term of the realized zeta series is zero. -/
@[simp] theorem series_coeff_zero (β : Realization A) (C : GermChart) :
    PowerSeries.constantCoeff (series β C) = 0 := by
  simp [series]

/-- The coefficient in degree `m` is the realized jet class times the affine normalization. -/
theorem series_coeff_pos (β : Realization A) (C : GermChart) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (series β C) =
      β.β (cls (jetObject C m)) * ↑(β.u ^ (-((m : ℕ) * C.dim : ℕ) : ℤ)) := by
  rcases m with ⟨n, hn⟩
  simp [series, hn]

/-- Realizing after a change of coefficients applies the ring homomorphism to the series. -/
theorem series_map (β : Realization A) (φ : A →+* B) (C : GermChart) :
    series (β.map φ) C = PowerSeries.map φ (series β C) := by
  ext n
  rw [PowerSeries.coeff_map]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, series_coeff_zero, map_zero]
  | succ n =>
    let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    change PowerSeries.coeff (m : ℕ) _ = φ (PowerSeries.coeff (m : ℕ) _)
    rw [series_coeff_pos, series_coeff_pos, map_mul]
    change φ (β.β _) * ↑((Units.map φ.toMonoidHom β.u) ^ _) =
      φ (β.β _) * ↑(Units.map φ.toMonoidHom (β.u ^ _))
    rw [map_zpow]

/-- The equivariant positive zeta series in the affine-line localization. -/
def equivariantZeta (C : GermChart) : PowerSeries (Localization.Away (affine ℝ)) :=
  series tautological C

/-- Forgetting the involutions gives the real-point image of the positive zeta function. -/
theorem series_forgetful (C : GermChart) (hC : C.EtaleAtOrigin) :
    series forgetful C = PowerSeries.map comparison (positiveZetaTheta C hC) := by
  ext n
  rw [PowerSeries.coeff_map]
  cases n with
  | zero =>
    rw [positiveZetaTheta_coeff_zero, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      series_coeff_zero]
  | succ n =>
    let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    change PowerSeries.coeff (m : ℕ) _ = comparison (PowerSeries.coeff (m : ℕ) _)
    rw [series_coeff_pos, proposition_3_16_coeff C hC m, map_mul, comparison_algebraMap]
    apply congrArg₂ (· * ·)
    · let f : RealConstructible.K ℝ →+* Localization.Away (forget ℝ (affine ℝ)) :=
        algebraMap _ _
      exact congrArg (fun x => f x) (forget_jetObject C m)
    · change (↑(forgetful.u ^ (-((m : ℕ) * C.dim : ℕ) : ℤ)) :
        Localization.Away (forget ℝ (affine ℝ))) =
        ↑(Units.map comparison.toMonoidHom (realAffineUnit ^ (-((m : ℕ) * C.dim : ℤ))))
      rw [map_zpow, comparison_realAffineUnit, Nat.cast_mul]

/-! ## The quadratic chart -/

section SquareGeometry

open RealConstructible (affineSpaceObject productDomainEquiv regular_of_poly)
open Variety.RealAlgebraicSets (tupleProdEquiv_apply_castAdd tupleProdEquiv_apply_natAdd)

private theorem negOnePow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm n 2, pow_mul]
  norm_num

private def signedPointEquiv (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (twoPoints ℝ ε hε).domain ≃ {s : ℝ // s = 1 ∨ s = -1} where
  toFun x := ⟨x.val (0 : Fin 1), by
    have hx : x.val ∈ ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) ∪ {fun _ => -1} :=
      x.property
    rcases Set.mem_or_mem_of_mem_union hx with hp | hn
    · exact Or.inl (congrFun (Set.mem_singleton_iff.mp hp) (0 : Fin 1))
    · exact Or.inr (congrFun (Set.mem_singleton_iff.mp hn) (0 : Fin 1))⟩
  invFun s := ⟨fun _ => s.val, by
    change (fun _ => s.val) ∈ ({fun _ : Fin 1 => (1 : ℝ)} : Set (Fin 1 → ℝ)) ∪ {fun _ => -1}
    rcases s.property with hp | hn
    · exact Set.mem_union_left _
        (Set.mem_singleton_iff.mpr (congrArg (fun c : ℝ => fun _ : Fin 1 => c) hp))
    · exact Set.mem_union_right _
        (Set.mem_singleton_iff.mpr (congrArg (fun c : ℝ => fun _ : Fin 1 => c) hn))⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (Subsingleton.elim (0 : Fin 1) i))
  right_inv s := rfl

private def squareBase (k : ℕ+) : InvObject ℝ :=
  twoPoints ℝ ((-1 : ℝ) ^ (k : ℕ)) (neg_one_pow_eq_or ℝ k)

private def squareFiberSign (k : ℕ+) (j : Fin (k : ℕ)) : ℝ :=
  (-1 : ℝ) ^ ((k : ℕ) + 1 + (j : ℕ))

private def squareSignBundle (k : ℕ+) : InvObject ℝ :=
  signBundle (squareBase k) (squareFiberSign k) (fun j => negOnePow_sq ((k : ℕ) + 1 + (j : ℕ)))

private def squareJetProductEquiv (k : ℕ+) :
    (squareSignBundle k).domain ≃ (squareBase k).domain × (affineSpaceObject ℝ (k : ℕ)).domain :=
  productDomainEquiv _ _

private def squareJetFactorEquiv (k : ℕ+) :
    (jetObject squareChart (2 * k)).domain ≃
      (squareBase k).domain × (affineSpaceObject ℝ (k : ℕ)).domain :=
  (jetObjectTupleEquiv squareChart (2 * k)).trans
    ((squareRealJetsEvenEquiv k).trans (Equiv.prodCongr
      (signedPointEquiv _ _).symm ((Equiv.Set.univ (Fin (k : ℕ) → ℝ)).symm)))

private def squareJetBundleEquiv (k : ℕ+) :
    (jetObject squareChart (2 * k)).domain ≃ (squareSignBundle k).domain :=
  (squareJetFactorEquiv k).trans (squareJetProductEquiv k).symm

private def squareJetIndex (k : ℕ+) (j : ℕ) (hj : j < 2 * (k : ℕ) + 1) :
    Fin (jetCoordDim squareChart (2 * k)) :=
  jetCoordEquiv squareChart (2 * k) ((0 : Fin 1), ⟨j, hj⟩)

private theorem squareJetBundleEquiv_regular (k : ℕ+) :
    RealConstructible.Regular (jetObject squareChart (2 * k)).domain
      (fun x => (squareJetBundleEquiv k x).val) := by
  let p : Fin (1 + (k : ℕ)) → MvPolynomial (Fin (jetCoordDim squareChart (2 * k))) ℝ :=
    Fin.append
      (fun _ : Fin 1 => MvPolynomial.X (squareJetIndex k k (by omega)))
      (fun j : Fin (k : ℕ) => MvPolynomial.X (squareJetIndex k ((k : ℕ) + 1 + j) (by omega)))
  refine regular_of_poly _ p _ (fun x i => ?_)
  let a := jetObjectTupleEquiv squareChart (2 * k) x
  refine Fin.addCases ?_ ?_ i
  · intro j
    change Variety.RealAlgebraicSets.tupleProdEquiv 1 (k : ℕ) ℝ
        ((fun _ => (squareRealJetsEvenEquiv k a).1.val), (squareRealJetsEvenEquiv k a).2)
        (Fin.castAdd (k : ℕ) j) = _
    rw [tupleProdEquiv_apply_castAdd]
    change a.val (0 : Fin 1) ⟨k, _⟩ = _
    simp only [a, jetObjectTupleEquiv_apply_val, p, Fin.append_left, MvPolynomial.eval_X]
    rfl
  · intro j
    change Variety.RealAlgebraicSets.tupleProdEquiv 1 (k : ℕ) ℝ
        ((fun _ => (squareRealJetsEvenEquiv k a).1.val), (squareRealJetsEvenEquiv k a).2)
        (Fin.natAdd 1 j) = _
    rw [tupleProdEquiv_apply_natAdd]
    change a.val (0 : Fin 1) ⟨(k : ℕ) + 1 + j, _⟩ = _
    simp only [a, jetObjectTupleEquiv_apply_val, p, Fin.append_right, MvPolynomial.eval_X]
    rfl

private theorem squareJetBundleEquiv_symm_regular (k : ℕ+) :
    RealConstructible.Regular (squareSignBundle k).domain
      (fun x => ((squareJetBundleEquiv k).symm x).val) := by
  have hk := k.pos
  let p : Fin (jetCoordDim squareChart (2 * k)) → MvPolynomial (Fin (1 + (k : ℕ))) ℝ := fun i =>
    let j := ((jetCoordEquiv squareChart (2 * k)).symm i).2
    if (j : ℕ) < (k : ℕ) then 0
    else if (j : ℕ) = (k : ℕ) then MvPolynomial.X (Fin.castAdd (k : ℕ) (0 : Fin 1))
    else MvPolynomial.X (Fin.natAdd 1 ⟨(j : ℕ) - ((k : ℕ) + 1), by
      have hj := j.isLt
      change (j : ℕ) < 2 * (k : ℕ) + 1 at hj
      omega⟩)
  refine regular_of_poly _ p _ (fun x i => ?_)
  let j := ((jetCoordEquiv squareChart (2 * k)).symm i).2
  let a := (squareRealJetsEvenEquiv k).symm
      (signedPointEquiv _ _ (squareJetProductEquiv k x).1, (squareJetProductEquiv k x).2.val)
  change ((jetObjectTupleEquiv squareChart (2 * k)).symm a).val i = _
  rw [jetObjectTupleEquiv_symm_apply_val]
  let tail : Fin (k : ℕ) := ⟨(j : ℕ) - ((k : ℕ) + 1), by
    have hj := j.isLt
    change (j : ℕ) < 2 * (k : ℕ) + 1 at hj
    omega⟩
  change (if hlt : (j : ℕ) < (k : ℕ) then 0
      else if heq : (j : ℕ) = (k : ℕ) then x.val (Fin.castAdd (k : ℕ) (0 : Fin 1))
      else x.val (Fin.natAdd 1 tail)) =
    MvPolynomial.eval x.val (if (j : ℕ) < (k : ℕ) then 0
      else if (j : ℕ) = (k : ℕ) then MvPolynomial.X (Fin.castAdd (k : ℕ) (0 : Fin 1))
      else MvPolynomial.X (Fin.natAdd 1 tail))
  split_ifs <;> simp only [map_zero, MvPolynomial.eval_X]

private theorem squareJetBundleEquiv_commutes (k : ℕ+) (x : (jetObject squareChart (2 * k)).domain) :
    squareJetBundleEquiv k ((jetObject squareChart (2 * k)).inv.equiv x) =
      (squareSignBundle k).inv.equiv (squareJetBundleEquiv k x) := by
  have hm : Even ((2 * k : ℕ+) : ℕ) := ⟨(k : ℕ), by change 2 * (k : ℕ) = _; omega⟩
  let a := jetObjectTupleEquiv squareChart (2 * k) x
  let f := squareJetFactorEquiv k
  have h : squareJetProductEquiv k
      ((squareSignBundle k).inv.equiv (squareJetBundleEquiv k x)) =
        ((squareBase k).inv.equiv (f x).1,
          ⟨fun j => squareFiberSign k j * (f x).2.val j, Set.mem_univ _⟩) :=
    signBundle_inv _ _ _ _ _
  apply (squareJetProductEquiv k).injective
  rw [h]
  change squareJetProductEquiv k ((squareJetProductEquiv k).symm
    (f ((jetObject squareChart (2 * k)).inv.equiv x))) = _
  rw [Equiv.apply_symm_apply]
  rcases squareRealJetsEvenEquiv_negInvolution k a with ⟨hb, hv⟩
  apply Prod.ext
  · apply Subtype.ext
    funext i
    rw [show (((squareBase k).inv.equiv (f x).1).val i) =
      (-1 : ℝ) ^ (k : ℕ) * (f x).1.val i from twoPoints_inv_apply _ _ _ _ _]
    change (squareRealJetsEvenEquiv k (jetObjectTupleEquiv squareChart (2 * k)
      ((jetObject squareChart (2 * k)).inv.equiv x))).1.val =
      (-1 : ℝ) ^ (k : ℕ) * (squareRealJetsEvenEquiv k a).1.val
    rw [jetObjectTupleEquiv_inv_even _ _ hm]
    exact hb
  · apply Subtype.ext
    funext j
    change (squareRealJetsEvenEquiv k (jetObjectTupleEquiv squareChart (2 * k)
      ((jetObject squareChart (2 * k)).inv.equiv x))).2 j =
      squareFiberSign k j * (squareRealJetsEvenEquiv k a).2 j
    rw [jetObjectTupleEquiv_inv_even _ _ hm]
    exact hv j

/-- The positive square jets of order `2k` have the class of the signed leading coefficient
times the class of affine `k`-space. -/
theorem cls_jetObject_square_even (k : ℕ+) :
    cls (jetObject squareChart (2 * k)) =
      cls (twoPoints ℝ ((-1 : ℝ) ^ (k : ℕ)) (neg_one_pow_eq_or ℝ k)) * affine ℝ ^ (k : ℕ) := by
  let e : EquivariantIso (jetObject squareChart (2 * k)) (squareSignBundle k) :=
    ⟨⟨squareJetBundleEquiv k, squareJetBundleEquiv_regular k,
      squareJetBundleEquiv_symm_regular k⟩, squareJetBundleEquiv_commutes k⟩
  exact (cls_equivariantIso e).trans (cls_signBundle _ _ _)

/-- The positive square jets of odd order have zero equivariant class. -/
theorem cls_jetObject_square_odd (m : ℕ+) (hm : Odd (m : ℕ)) :
    cls (jetObject squareChart m) = 0 := by
  apply cls_empty
  exact Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
    (squareChart_jets_odd_isEmpty (K := ℝ) m hm).false
      (jetObjectTupleEquiv squareChart m ⟨x, hx⟩)

end SquareGeometry

section SquareSeries

private theorem realization_mul_affine_pow (β : Realization A) (x : KInv ℝ) (n : ℕ) :
    β.β (x * affine ℝ ^ n) = β.β x * (β.u : A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, β.map_mul_affine, ih, pow_succ, mul_assoc]

/-- At order twice a positive integer, the square series has the class of the signed pair
of points multiplied by the inverse affine unit to that integer's power. -/
theorem series_coeff_square_even (β : Realization A) (k : ℕ+) :
    coeff (2 * (k : ℕ)) (series β squareChart) =
      β.β (cls (twoPoints ℝ ((-1 : ℝ) ^ (k : ℕ)) (neg_one_pow_eq_or ℝ _))) *
        ↑(β.u ^ (-(k : ℕ) : ℤ)) := by
  have hk := series_coeff_pos β squareChart (2 * k)
  change coeff (2 * (k : ℕ)) (series β squareChart) =
    β.β (cls (jetObject squareChart (2 * k))) * ↑(β.u ^ (-(2 * (k : ℕ) * 1 : ℕ) : ℤ)) at hk
  have hexp : (↑(k : ℕ) : ℤ) - ↑(2 * (k : ℕ) * 1) = -(k : ℕ) := by omega
  have hpow : β.u ^ (k : ℕ) * β.u ^ (-(2 * (k : ℕ) * 1 : ℕ) : ℤ) =
      β.u ^ (-(k : ℕ) : ℤ) := by
    rw [← zpow_natCast, ← zpow_add, ← sub_eq_add_neg, hexp]
  rw [hk, cls_jetObject_square_even, realization_mul_affine_pow, mul_assoc,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, hpow]

/-- Every odd coefficient of the square series vanishes. -/
theorem series_coeff_square_odd (β : Realization A) {n : ℕ} (hn : Odd n) :
    coeff n (series β squareChart) = 0 := by
  have hpos : 0 < n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  let m : ℕ+ := ⟨n, hpos⟩
  change coeff (m : ℕ) (series β squareChart) = 0
  rw [series_coeff_pos, cls_jetObject_square_odd m hn, map_zero, zero_mul]

private theorem signedPoints_congr {s t : ℝ} (h : s = t)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    twoPoints ℝ s hs = twoPoints ℝ t ht := by
  subst t
  rfl

private theorem series_square_coeff_shift (β : Realization A) {n : ℕ} (hn : 0 < n) :
    coeff (n + 4) (series β squareChart) =
      coeff n (series β squareChart) * ↑(β.u ^ (-2 : ℤ)) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, hk⟩ := he
    have hkpos : 0 < k := by omega
    let kPos : ℕ+ := ⟨k, hkpos⟩
    let kNext : ℕ+ := ⟨k + 2, by omega⟩
    have hn₁ : n = 2 * (kPos : ℕ) := by change n = 2 * k; omega
    have hn₂ : n + 4 = 2 * (kNext : ℕ) := by change n + 4 = 2 * (k + 2); omega
    rw [hn₂, hn₁, series_coeff_square_even, series_coeff_square_even]
    change β.β (cls (twoPoints ℝ ((-1 : ℝ) ^ (k + 2)) _)) *
        ↑(β.u ^ (-(k + 2 : ℕ) : ℤ)) =
      β.β (cls (twoPoints ℝ ((-1 : ℝ) ^ k) _)) *
        ↑(β.u ^ (-(k : ℕ) : ℤ)) * ↑(β.u ^ (-2 : ℤ))
    have hsign : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
      rw [pow_add]
      norm_num
    have hpoints : twoPoints ℝ ((-1 : ℝ) ^ (k + 2)) (neg_one_pow_eq_or ℝ _) =
        twoPoints ℝ ((-1 : ℝ) ^ k) (neg_one_pow_eq_or ℝ _) :=
      signedPoints_congr hsign _ _
    rw [hpoints, mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    omega
  · have ho' : Odd (n + 4) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k + 2, by omega⟩
    rw [series_coeff_square_odd β ho', series_coeff_square_odd β ho, zero_mul]

/-- The square series has denominator 1 − u⁻² X⁴, with the exchanged pair in degree two
and the fixed pair in degree four of its numerator. -/
theorem series_square_mul (β : Realization A) :
    series β squareChart * (1 - C (↑(β.u ^ (-2 : ℤ)) : A) * X ^ 4) =
      C (β.β (cls (twoPoints ℝ (-1))) * ↑(β.u ^ (-1 : ℤ))) * X ^ 2 +
        C (β.β 2 * ↑(β.u ^ (-2 : ℤ))) * X ^ 4 := by
  ext n
  have hzero : coeff 0 (series β squareChart) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, series_coeff_zero]
  have htwo : coeff 2 (series β squareChart) =
      β.β (cls (twoPoints ℝ (-1))) * ↑(β.u ^ (-1 : ℤ)) := by
    simpa using series_coeff_square_even β 1
  have hfour : coeff 4 (series β squareChart) = β.β 2 * ↑(β.u ^ (-2 : ℤ)) := by
    have hpoints : twoPoints ℝ ((-1 : ℝ) ^ (2 : ℕ)) (neg_one_pow_eq_or ℝ _) = twoPoints ℝ 1 := by
      have hsign : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
      exact signedPoints_congr hsign _ _
    have he := series_coeff_square_even β 2
    change coeff 4 (series β squareChart) =
      β.β (cls (twoPoints ℝ ((-1 : ℝ) ^ (2 : ℕ)) (neg_one_pow_eq_or ℝ _))) *
        ↑(β.u ^ (-2 : ℤ)) at he
    rwa [hpoints, cls_twoPoints_one ℝ (by norm_num)] at he
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, map_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  by_cases hn : n < 4
  · have hshift : coeff n ((series β squareChart * C (↑(β.u ^ (-2 : ℤ)) : A)) * X ^ 4) = 0 := by
      rw [coeff_mul_X_pow']
      simp [Nat.not_le.mpr hn]
    rw [hshift, sub_zero]
    interval_cases n
    · simp
    · simpa using series_coeff_square_odd β (show Odd 1 by decide)
    · simpa using htwo
    · simpa using series_coeff_square_odd β (show Odd 3 by decide)
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 4 := ⟨n - 4, by omega⟩
    rw [coeff_mul_X_pow, coeff_mul_C]
    cases d with
    | zero => simpa [hzero] using hfour
    | succ d =>
      rw [series_square_coeff_shift β (Nat.succ_pos d), sub_self]
      have h₂ : d.succ + 4 ≠ 2 := by omega
      have h₄ : d.succ + 4 ≠ 4 := by omega
      simp only [h₂, h₄, ite_false, add_zero]

open DiamondIntegral.Section8.RationalSeries in
private theorem series_square_hasLimit (β : Realization A) :
    HasLimit β.u (series β squareChart) (-β.β 2) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact hasLimit_of_subsingleton β.u _ _
  let a : A := β.β (cls (twoPoints ℝ (-1))) * ↑(β.u ^ (-1 : ℤ))
  let b : A := β.β 2 * ↑(β.u ^ (-2 : ℤ))
  let p : Polynomial A := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X ^ 4
  let q := daggerFactor β.u (-2) 4
  refine ⟨p, q, daggerFactor_mem β.u (-2) (by decide), ?_, ?_, ?_⟩
  · simpa [p, q, a, b, daggerFactor, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_pow, mul_comm (series β squareChart)] using series_square_mul β
  · rw [natDegree_daggerFactor β.u (-2) (by decide : 0 < 4)]
    exact Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_X_pow_le a 2).trans (by decide))
      (Polynomial.natDegree_C_mul_X_pow_le b 4)
  · rw [natDegree_daggerFactor β.u (-2) (by decide : 0 < 4),
      leadingCoeff_daggerFactor β.u (-2) (by decide : 0 < 4)]
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num [b]

/-- The square series has a finite dagger representative whose negated limit is the
realization of two points fixed by the involution. -/
theorem series_square_dagger (β : Realization A) :
    ∃ z : DaggerFinite β.u, daggerExpansion β.u z = series β squareChart ∧
      -limitAtInfinity β.u z = β.β 2 := by
  let h := series_square_hasLimit β
  exact ⟨RealDagger.daggerOfHasLimit β.u h, RealDagger.expansion_daggerOfHasLimit β.u h, by simp⟩

/-- Every finite dagger representative of the square series has the same negated limit. -/
theorem series_square_neg_limitAtInfinity (β : Realization A) (z : DaggerFinite β.u)
    (hz : daggerExpansion β.u z = series β squareChart) :
    -limitAtInfinity β.u z = β.β 2 := by
  have h := RealDagger.limitAtInfinity_eq β.u z (hz.symm ▸ series_square_hasLimit β)
  rw [h, neg_neg]

end SquareSeries

/-- The coefficient in degree two is the localized class of the exchanged pair
times the inverse affine-line unit. -/
theorem equivariantZeta_square_coeff_two :
    PowerSeries.coeff 2 (equivariantZeta squareChart) =
      (algebraMap (KInv ℝ) (Localization.Away (affine ℝ))).toFun (cls (twoPoints ℝ (-1))) *
        (↑(tautological.u⁻¹) : Localization.Away (affine ℝ)) := by
  change PowerSeries.coeff 2 (series tautological squareChart) =
    tautological.β (cls (twoPoints ℝ (-1))) * ↑tautological.u⁻¹
  rw [← zpow_neg_one tautological.u]
  simpa using series_coeff_square_even tautological 1

/-- The negated limit of the equivariant square series is the localized class of
two fixed points. -/
theorem equivariantZeta_square_neg_limitAtInfinity (z : DaggerFinite tautological.u)
    (hz : daggerExpansion tautological.u z = equivariantZeta squareChart) :
    -limitAtInfinity tautological.u z =
      (algebraMap (KInv ℝ) (Localization.Away (affine ℝ))).toFun (cls (twoPoints ℝ 1)) := by
  rw [cls_twoPoints_one ℝ (by norm_num)]
  exact series_square_neg_limitAtInfinity tautological z hz

/-- The property that, for every étale chart, the realized zeta series is rational with a finite limit
at infinity. For the equivariant virtual Poincaré series, G. Fichou, *Equivariant virtual Betti numbers*,
Ann. Inst. Fourier 58 (2008), Proposition 5.2, proves rationality by a formula of Denef–Loeser type. The
property is not claimed for other realizations, and it is not used in any proof here. -/
def RationalWithLimit {A : Type*} [CommRing A] (β : Realization A) : Prop :=
  ∀ C : GermChart, C.EtaleAtOrigin →
    ∃ z : DaggerFinite β.u, daggerExpansion β.u z = series β C

/-- The square chart satisfies the conclusion of rationality with a finite limit for every
realization. -/
theorem rationalWithLimit_square {A : Type*} [CommRing A] (β : Realization A) :
    ∃ z : DaggerFinite β.u, daggerExpansion β.u z = series β squareChart := by
  obtain ⟨z, hz, _⟩ := series_square_dagger β
  exact ⟨z, hz⟩

end MotivicMilnor.Section3.EquivariantZeta
