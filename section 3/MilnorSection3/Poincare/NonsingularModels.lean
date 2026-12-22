import MilnorSection3.Poincare.RealPointDensity
import MilnorSection3.Poincare.BaseChangeCompact

/-!
# Smooth points of real affine models

The real points of a prime affine model with a smooth real point determine its
vanishing ideal. At a smooth real point the gradients span a space of dimension
equal to the codimension, and the local ring has the dimension of the model.
Closed bounded nonsingular sets decompose into disjoint real zero loci of prime ideals.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3.NonsingularModels

open AlgebraicSets

variable {R : Type} [Field R] {n : ℕ}

/-- The common zeros over the ground field of all polynomials in an ideal. -/
abbrev zeros (J : Ideal (MvPolynomial (Fin n) R)) : Set (Fin n → R) :=
  {p | ∀ q ∈ J, MvPolynomial.eval p q = 0}

attribute [local instance] RingHom.ker_isPrime

/-- The coordinate ring is smooth over the ground field at the given rational point. -/
abbrev SmoothAt (J : Ideal (MvPolynomial (Fin n) R)) (p : Fin n → R)
    (hp : p ∈ zeros J) : Prop :=
  Algebra.IsSmoothAt R (RingHom.ker (RealPointDensity.evalQuotient J p hp))

private theorem height_maximal_mvPolynomial {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) R)) [P.IsMaximal] : P.height = n := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv
    have hP : (P.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    rw [← e.height_map, (eq_bot_or_eq_top (P.map e)).resolve_right hP.ne_top, Ideal.height_bot]
    rfl
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv R n).toRingEquiv
    let Q := P.map e
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : (Q.under (MvPolynomial (Fin n) R)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have : Q.LiesOver (Q.under (MvPolynomial (Fin n) R)) := ⟨rfl⟩
    rw [← e.height_map P, Polynomial.height_eq_height_add_one (Q.under _) Q, ih]
    norm_cast

private theorem ringKrullDim_atMaximal_of_finiteType {A : Type} [CommRing A] [IsDomain A]
    [Algebra R A] [Algebra.FiniteType R A] (P : Ideal A) [P.IsMaximal] :
    ringKrullDim (Localization.AtPrime P) = ringKrullDim A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨d, f, hf, hint⟩ := exists_integral_inj_algHom_of_fg R A
  let B := MvPolynomial (Fin d) R
  let : Algebra B A := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral B A := ⟨hint⟩
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).2 hf
  let p := P.under B
  have : P.LiesOver p := ⟨rfl⟩
  have hp : p.height = d := height_maximal_mvPolynomial p
  have hdim : ringKrullDim A = d := by
    simpa using (hint.ringKrullDim_eq_of_injective hf).symm
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P]
  apply le_antisymm
  · exact Ideal.height_le_ringKrullDim_of_ne_top ‹P.IsMaximal›.ne_top
  · rw [hdim, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P, hp,
      show (d : WithBot ℕ∞) = ((d : ℕ∞) : WithBot ℕ∞) from rfl, WithBot.coe_le_coe]
    exact le_self_add

/-- The coordinate domain of a prime ideal has finite natural-number Krull dimension. -/
theorem exists_dim (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime] :
    ∃ d : ℕ, ringKrullDim (MvPolynomial (Fin n) R ⧸ J) = d := by
  let A := MvPolynomial (Fin n) R ⧸ J
  have : Algebra.FiniteType R A :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin n) R) inferInstance inferInstance
  obtain ⟨d, hd, _⟩ :=
    SpecialTransformations.Section4.AffineKrullDimension.exists_dimension_and_trdeg R A
  exact ⟨d, hd⟩

private theorem ringKrullDim_localization_eq (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (p : Fin n → R) (hp : p ∈ zeros J) :
    ringKrullDim (Localization.AtPrime (RingHom.ker (RealPointDensity.evalQuotient J p hp))) =
      ringKrullDim (MvPolynomial (Fin n) R ⧸ J) := by
  let A := MvPolynomial (Fin n) R ⧸ J
  have : Algebra.FiniteType R A :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin n) R) inferInstance inferInstance
  let f := RealPointDensity.evalQuotient J p hp
  have : (RingHom.ker f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f fun r => ⟨algebraMap R A r, f.commutes r⟩
  change ringKrullDim (Localization.AtPrime (RingHom.ker f)) = ringKrullDim A
  exact ringKrullDim_atMaximal_of_finiteType (R := R) (RingHom.ker f)

/-- At a smooth rational point of an affine domain, the local ring has the dimension of the
domain. -/
theorem ringKrullDim_localization (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (p : Fin n → R) (hp : p ∈ zeros J) (_hsm : SmoothAt J p hp) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial (Fin n) R ⧸ J) = d) :
    ringKrullDim (Localization.AtPrime (RingHom.ker (RealPointDensity.evalQuotient J p hp))) =
      d :=
  (ringKrullDim_localization_eq J p hp).trans hd

private theorem isAlgebraicSet_zeros (J : Ideal (MvPolynomial (Fin n) R)) :
    IsAlgebraicSet (zeros J) := by
  refine Set.Subset.antisymm (fun x hx q hq => ?_) (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  rw [← MvPolynomial.aeval_eq_eval]
  exact hx q (MvPolynomial.mem_vanishingIdeal_iff.mpr fun _ hy => hy q hq)

private theorem ringKrullDim_quotient_lt (J I : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (hJI : J < I) :
    ringKrullDim (MvPolynomial (Fin n) R ⧸ I) < ringKrullDim (MvPolynomial (Fin n) R ⧸ J) := by
  obtain ⟨q, hqI, hqJ⟩ := IsConcreteLE.not_le_iff_exists.mp hJI.not_ge
  let f := Ideal.Quotient.factor hJI.le
  have hq0 : Ideal.Quotient.mk J q ≠ 0 := fun h => hqJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hfq : f (Ideal.Quotient.mk J q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqI
  have h := ringKrullDim_succ_le_of_surjective f (Ideal.Quotient.factor_surjective hJI.le)
    (mem_nonZeroDivisors_of_ne_zero hq0) hfq
  have hfinite : ringKrullDim (MvPolynomial (Fin n) R ⧸ I) < ⊤ :=
    (ringKrullDim_quotient_le I).trans_lt (by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
      simpa using (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (n := n))))
  rcases eq_or_ne (ringKrullDim (MvPolynomial (Fin n) R ⧸ I)) ⊥ with hb | hb
  · rw [hb]
    exact (show (⊥ : WithBot ℕ∞) < 0 by simp).trans_le ringKrullDim_nonneg_of_nontrivial
  · lift ringKrullDim (MvPolynomial (Fin n) R ⧸ I) to ℕ∞ using hb with m hm
    lift m to ℕ using (WithBot.coe_lt_coe.mp hfinite).ne
    exact (show (m : WithBot ℕ∞) < (m : WithBot ℕ∞) + 1 by
      rw [show (m : WithBot ℕ∞) = ((m : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_one,
        ← WithBot.coe_add, WithBot.coe_lt_coe, ← Nat.cast_one, ← Nat.cast_add]
      exact_mod_cast Nat.lt_succ_self m).trans_le h

private theorem smoothAt_span_of_linearIndependent_gradient {r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) R) (p : Fin n → R)
    (hp : p ∈ zeros (Ideal.span (Set.range f)))
    (hli : LinearIndependent R (fun i => gradient (f i) p)) :
    SmoothAt (Ideal.span (Set.range f)) p hp := by
  classical
  let M : Matrix (Fin r) (Fin n) R := Matrix.of fun i => gradient (f i) p
  have hr : Module.finrank R (Submodule.span R (Set.range M.col)) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    simpa using LinearIndependent.rank_matrix (M := M) hli
  obtain ⟨g, hg, _, hgli⟩ := Submodule.exists_fun_fin_finrank_span_eq R (Set.range M.col)
  choose v hv using hg
  let e := finCongr hr.symm
  let c := v ∘ e
  have hc : LinearIndependent R (M.col ∘ c) := by
    convert hgli.comp e e.injective using 1
    funext j
    exact hv (e j)
  have hc_inj : Function.Injective c := fun _ _ h => hc.injective (congrArg M.col h)
  let J := Ideal.span (Set.range f)
  let B := MvPolynomial (Fin n) R ⧸ J
  let P : Algebra.PreSubmersivePresentation R B (Fin n) (Fin r) :=
    ⟨Algebra.Presentation.naive (v := f), c, hc_inj⟩
  let ψ := RealPointDensity.evalQuotient J p hp
  have hψ : ψ.toRingHom.comp (algebraMap P.Ring B) = MvPolynomial.eval p := by
    apply RingHom.ext
    intro q
    change ψ (Ideal.Quotient.mkₐ R J q) = MvPolynomial.eval p q
    rw [← MvPolynomial.aeval_eq_eval]
    exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval p) hp) q
  have hdet : ψ P.jacobian ≠ 0 := by
    rw [P.jacobian_eq_jacobiMatrix_det]
    change (ψ.toRingHom.comp (algebraMap P.Ring B)) P.jacobiMatrix.det ≠ 0
    rw [hψ, RingHom.map_det]
    have hm : (MvPolynomial.eval p).mapMatrix P.jacobiMatrix = Matrix.of (M.col ∘ c) := by
      ext i j : 1
      change MvPolynomial.eval p (P.jacobiMatrix i j) =
        MvPolynomial.eval p (MvPolynomial.pderiv (c i) (f j))
      exact congrArg (MvPolynomial.eval p) (P.jacobiMatrix_apply i j)
    rw [hm]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hc)).ne_zero
  let a := P.jacobian
  let L := Localization.Away a
  let Q := Algebra.PreSubmersivePresentation.localizationAway L a
  let T : Algebra.SubmersivePresentation R L (Unit ⊕ Fin n) (Unit ⊕ Fin r) :=
    ⟨Q.comp P, by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
      exact (IsLocalization.Away.algebraMap_isUnit (S := L) a).mul
        (IsLocalization.Away.algebraMap_isUnit (S := L) a)⟩
  let : Algebra.IsStandardSmooth R L := T.isStandardSmooth
  have : Algebra.FinitePresentation R B := P.toPresentation.finitePresentation_of_isFinite
  have hs : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum B)) ⊆ Algebra.smoothLocus R B :=
    Algebra.basicOpen_subset_smoothLocus_iff.mpr inferInstance
  exact hs (show (⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ : PrimeSpectrum B) ∈
    PrimeSpectrum.basicOpen a from hdet)

private theorem exists_prime_factor_at_simple_root {B K : Type}
    [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B] [Field K]
    (ψ : Polynomial B →+* K) {f : Polynomial B} (hf : f ≠ 0) (hroot : ψ f = 0)
    (hderiv : ψ f.derivative ≠ 0) :
    ∃ a b : Polynomial B, Prime a ∧ f = a * b ∧ ψ a = 0 ∧ ψ b ≠ 0 := by
  classical
  obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf
  have hprod : s.prod ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker]
    apply (mul_eq_zero.mp _).resolve_right (show ψ (↑u : Polynomial B) ≠ 0 from
      (u.isUnit.map ψ).ne_zero)
    rw [← map_mul, hu, hroot]
  obtain ⟨a, ha, haz⟩ := (RingHom.ker_isPrime ψ).multiset_prod_mem_iff_exists_mem s |>.mp hprod
  let b := (s.erase a).prod * ↑u
  have hf' : f = a * b := by
    change f = a * ((s.erase a).prod * ↑u)
    rw [← mul_assoc, Multiset.prod_erase ha, hu]
  refine ⟨a, b, hs a ha, hf', haz, ?_⟩
  intro hb
  apply hderiv
  have h₁ : ψ (a.derivative * b) = 0 := by rw [map_mul, hb, mul_zero]
  have h₂ : ψ (a * b.derivative) = 0 := by rw [map_mul, RingHom.mem_ker.mp haz, zero_mul]
  rw [hf', Polynomial.derivative_mul, map_add, h₁, h₂, add_zero]

private theorem isDomain_localization_adjoinRoot {B K : Type}
    [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B] [Field K]
    {f : Polynomial B} (hf : f ≠ 0)
    (r : AdjoinRoot f →+* K) (hderiv : r (AdjoinRoot.mk f f.derivative) ≠ 0) :
    IsDomain (Localization.AtPrime (RingHom.ker r)) := by
  let ψ := r.comp (AdjoinRoot.mk f)
  have hroot : ψ f = 0 := by
    change r (AdjoinRoot.mk f f) = 0
    rw [AdjoinRoot.mk_self, map_zero]
  obtain ⟨a, b, ha, hfab, haz, hbz⟩ :=
    exists_prime_factor_at_simple_root ψ hf hroot hderiv
  let S := AdjoinRoot f
  let T := AdjoinRoot a
  have : (Ideal.span {a}).IsPrime := Ideal.isPrime_span_singleton_of_prime ha
  have : IsDomain T := Ideal.Quotient.isDomain (Ideal.span {a})
  have hspan : Ideal.span {a} ≤ RingHom.ker ψ :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haz)
  let r' : T →+* K := Ideal.Quotient.lift (Ideal.span {a}) ψ (fun _ hx => hspan hx)
  let q : S →+* T := Ideal.Quotient.factor (S := Ideal.span {f}) (T := Ideal.span {a}) <| by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change f ∈ Ideal.span {a}
    rw [Ideal.mem_span_singleton, hfab]
    exact dvd_mul_right a b
  have hcomp : RingHom.ker r = (RingHom.ker r').comap q := by
    ext x
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rfl
  let ℓ := Localization.localRingHom (RingHom.ker r) (RingHom.ker r') q hcomp
  have hℓ : Function.Injective ℓ := by
    apply (RingHom.injective_iff_ker_eq_bot ℓ).mpr
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨v, s, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker r).primeCompl x
    change ℓ (IsLocalization.mk' _ v s) = 0 at hx
    rw [Localization.localRingHom_mk'] at hx
    obtain ⟨t, ht⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp hx
    have hv : q v = 0 := (mul_eq_zero.mp ht).resolve_left fun h =>
      t.property (show r' t = 0 by rw [h, map_zero])
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective v
    have hv' : a ∣ v := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv)
    have hb' : AdjoinRoot.mk f b ∈ (RingHom.ker r).primeCompl := hbz
    change IsLocalization.mk' _ (AdjoinRoot.mk f v) s = 0
    apply (IsLocalization.mk'_eq_zero_iff _ _).mpr
    refine ⟨⟨_, hb'⟩, ?_⟩
    change AdjoinRoot.mk f b * AdjoinRoot.mk f v = 0
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Ideal.mem_span_singleton, hfab, mul_comm a b]
    exact mul_dvd_mul_left b hv'
  exact hℓ.isDomain ℓ

private theorem isDomain_localization_standardEtale {B K : Type}
    [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B] [Field K]
    (P : StandardEtalePair B)
    (r : Localization.Away (AdjoinRoot.mk P.f P.g) →+* K) :
    IsDomain (Localization.AtPrime (RingHom.ker r)) := by
  let S := AdjoinRoot P.f
  let T := Localization.Away (AdjoinRoot.mk P.f P.g)
  let r₀ := r.comp (algebraMap S T)
  have hderiv : r₀ (AdjoinRoot.mk P.f P.f.derivative) ≠ 0 := by
    obtain ⟨u, v, m, huv⟩ := P.cond
    let ψ := r₀.comp (AdjoinRoot.mk P.f)
    have hf : ψ P.f = 0 := by
      change r₀ (AdjoinRoot.mk P.f P.f) = 0
      rw [AdjoinRoot.mk_self, map_zero]
    have hg : ψ P.g ≠ 0 :=
      ((IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk P.f P.g)).map r).ne_zero
    intro h
    change ψ P.f.derivative = 0 at h
    have hz := congrArg ψ huv
    simp only [map_add, map_mul, map_pow, hf, h, zero_mul, add_zero] at hz
    exact (pow_ne_zero m hg) hz.symm
  have : IsDomain (Localization.AtPrime ((RingHom.ker r).comap (algebraMap S T))) :=
    isDomain_localization_adjoinRoot P.monic_f.ne_zero r₀ hderiv
  let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Submonoid.powers (AdjoinRoot.mk P.f P.g)) (RingHom.ker r)
  exact e.symm.injective.isDomain e.symm

private theorem isDomain_localization_at_smooth {R A : Type}
    [Field R] [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A]
    (φ : A →ₐ[R] R) (hsm : Algebra.IsSmoothAt R (RingHom.ker φ)) :
    IsDomain (Localization.AtPrime (RingHom.ker φ)) := by
  have : Algebra.IsSmoothAt R (RingHom.ker φ) := hsm
  obtain ⟨f, hf, d, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := RingHom.ker φ)
  let L := Localization.Away f
  let B := MvPolynomial (Fin d) R
  let P : StandardEtalePresentation B L :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let e := (P.equivRing.trans P.P.equivAwayAdjoinRoot).toRingEquiv
  let ρ : L →ₐ[R] R := IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.mpr hf)
  let r := ρ.toRingHom.comp e.symm.toRingHom
  have : IsDomain (Localization.AtPrime (RingHom.ker r)) :=
    isDomain_localization_standardEtale P.P r
  have he : RingHom.ker ρ = (RingHom.ker r).comap e := by
    ext a
    change ρ a = 0 ↔ ρ (e.symm (e a)) = 0
    rw [e.symm_apply_apply]
  let e₁ := Localization.localRingEquiv (RingHom.ker ρ) (RingHom.ker r) e he
  have : IsDomain (Localization.AtPrime (RingHom.ker ρ)) := e₁.injective.isDomain e₁
  have he₂ : (RingHom.ker ρ).comap (algebraMap A L) = RingHom.ker φ := by
    ext a
    change ρ (algebraMap A L a) = 0 ↔ φ a = 0
    exact Iff.of_eq (congrArg (· = 0)
      (IsLocalization.Away.lift_eq (S := L) f (g := φ.toRingHom) (isUnit_iff_ne_zero.mpr hf) a))
  let e₂ := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers f) (RingHom.ker ρ)
  have hd : IsDomain (Localization.AtPrime ((RingHom.ker ρ).comap (algebraMap A L))) :=
    e₂.injective.isDomain e₂
  let P₁ : PrimeSpectrum A := ⟨(RingHom.ker ρ).comap (algebraMap A L), inferInstance⟩
  let P₂ : PrimeSpectrum A := ⟨RingHom.ker φ, inferInstance⟩
  have hP : P₁ = P₂ := PrimeSpectrum.ext he₂
  exact (congrArg (fun q : PrimeSpectrum A => IsDomain (Localization.AtPrime q.asIdeal)) hP).mp hd

section Gradient

open scoped TensorProduct
open TensorProduct KaehlerDifferential

private theorem finrank_fraction_differentials [CharZero R] (A : Type) [CommRing A]
    [IsDomain A] [Algebra R A] [Algebra.FiniteType R A] {d : ℕ}
    (hd : ringKrullDim A = d) : Module.finrank (FractionRing A) Ω[FractionRing A⁄R] = d := by
  obtain ⟨m, f, hf, hfinite⟩ := exists_finite_inj_algHom_of_fg R A
  have hm : m = d := by
    have he := hfinite.to_isIntegral.ringKrullDim_eq_of_injective hf
    simpa [hd] using he
  subst m
  let P := MvPolynomial (Fin d) R
  let F := FractionRing P
  let K := FractionRing A
  let : Algebra P A := f.toAlgebra
  have : IsScalarTower P A A := IsScalarTower.right
  have : IsScalarTower P A K := inferInstance
  let j : F →ₐ[P] K := IsFractionRing.liftAlgHom
    (g := Algebra.ofId P K) ((IsFractionRing.injective A K).comp hf)
  let : Algebra F K := j.toAlgebra
  have : IsScalarTower P F K := .of_algebraMap_eq' j.comp_algebraMap.symm
  have : IsScalarTower R P A := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower R P K := IsScalarTower.to₁₂₄ R P A K
  have : IsScalarTower R F K := IsScalarTower.to₁₃₄ R P F K
  have : Algebra.IsIntegral P A := ⟨hfinite.to_isIntegral⟩
  have : Algebra.IsAlgebraic F K := isAlgebraic_of_isFractionRing P A F K
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale P F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K := Algebra.FormallyEtale.comp P F K
  let e := tensorKaehlerEquivOfFormallyEtale R P K
  let b := (mvPolynomialBasis R (Fin d)).baseChange K |>.map e
  simpa [K] using Module.finrank_eq_card_basis b

private theorem finrank_differentials_at [CharZero R] (A : Type) [CommRing A]
    [IsDomain A] [Algebra R A] [Algebra.FiniteType R A] (φ : A →ₐ[R] R)
    (hsm : Algebra.IsSmoothAt R (RingHom.ker φ)) {d : ℕ} (hd : ringKrullDim A = d) :
    letI : Algebra A R := φ.toAlgebra
    Module.finrank R (R ⊗[A] Ω[A⁄R]) = d := by
  let : Algebra A R := φ.toAlgebra
  let : IsScalarTower R A R := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.IsSmoothAt R (RingHom.ker φ) := hsm
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R (RingHom.ker φ)
  have hf' : φ f ≠ 0 := hf
  have hf₀ : f ≠ 0 := fun h => hf' (h ▸ map_zero φ)
  let L := Localization.Away f
  let K := FractionRing A
  have : IsDomain L := Localization.Away.isDomain hf₀
  let F : L →ₐ[A] R := IsLocalization.Away.liftAlgHom f
    (f := Algebra.ofId A R) (isUnit_iff_ne_zero.mpr hf')
  let : Algebra L R := F.toAlgebra
  have : IsScalarTower A L R := .of_algebraMap_eq' F.comp_algebraMap.symm
  have hfK : algebraMap A K f ≠ 0 := fun h => hf₀
    ((IsFractionRing.injective A K) (h.trans (map_zero (algebraMap A K)).symm))
  let i : L →ₐ[A] K := IsLocalization.Away.liftAlgHom f (f := Algebra.ofId A K)
    (isUnit_iff_ne_zero.mpr hfK)
  let : Algebra L K := i.toAlgebra
  have : IsScalarTower A L K := .of_algebraMap_eq' i.comp_algebraMap.symm
  have : IsFractionRing L K :=
    IsFractionRing.isFractionRing_of_isLocalization (.powers f) L K
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀)
  have : Algebra.FormallyEtale A L := Algebra.FormallyEtale.of_isLocalization (.powers f)
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors L)
  have : IsScalarTower R L K := IsScalarTower.to₁₃₄ R A L K
  let b := Module.finBasis L Ω[L⁄R]
  let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange A L R R Ω[A⁄R]).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
      (tensorKaehlerEquivOfFormallyEtale R A L))
  let bR := (b.baseChange R).map e.symm
  let bK := (b.baseChange K).map (tensorKaehlerEquivOfFormallyEtale R L K)
  have hR := Module.finrank_eq_card_basis bR
  have hK := Module.finrank_eq_card_basis bK
  change Module.finrank R (R ⊗[A] Ω[A⁄R]) = d
  rw [hR, ← hK]
  exact finrank_fraction_differentials A hd

private theorem finrank_gradient_add_finrank_fiber (J : Ideal (MvPolynomial (Fin n) R))
    (p : Fin n → R) (hp : p ∈ zeros J) :
    letI : Algebra (MvPolynomial (Fin n) R ⧸ J) R :=
      (RealPointDensity.evalQuotient J p hp).toAlgebra
    Module.finrank R (Submodule.span R ((fun q => AlgebraicSets.gradient q p) '' (J : Set _))) +
      Module.finrank R (R ⊗[MvPolynomial (Fin n) R ⧸ J] Ω[MvPolynomial (Fin n) R ⧸ J⁄R]) = n := by
  classical
  let P := MvPolynomial (Fin n) R
  let A := P ⧸ J
  let φ := RealPointDensity.evalQuotient J p hp
  let : Algebra A R := φ.toAlgebra
  let : Algebra P R := (MvPolynomial.aeval p).toAlgebra
  let E : Algebra.Extension R A :=
    { Ring := P
      σ := Function.surjInv Ideal.Quotient.mk_surjective
      algebraMap_σ := Function.surjInv_eq Ideal.Quotient.mk_surjective }
  have hkerJ : E.ker = J := Ideal.Quotient.mkₐ_ker R J
  have hmem (q : P) : q ∈ E.ker ↔ q ∈ J := SetLike.ext_iff.mp hkerJ q
  let : Algebra E.Ring R := (MvPolynomial.aeval p).toAlgebra
  have : IsScalarTower E.Ring A R := IsScalarTower.of_algebraMap_eq
    (R := E.Ring) (S := A) (fun q =>
      AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval p) hp).symm q)
  let c := AlgebraTensorModule.cancelBaseChange E.Ring A R R Ω[E.Ring⁄R]
  let b := (mvPolynomialBasis R (Fin n)).baseChange R
  let e : R ⊗[A] E.CotangentSpace ≃ₗ[R] (Fin n → R) :=
    c.trans (b.repr.trans (Finsupp.linearEquivFunOnFinite R R (Fin n)))
  let f := E.cotangentComplex.baseChange R
  let g := E.toKaehler.baseChange R
  have hex : Function.Exact f g := by
    exact lTensor_exact R E.exact_cotangentComplex_toKaehler E.toKaehler_surjective
  have hgrad (a : R) (q : E.ker) :
      e (f (a ⊗ₜ .mk q)) = a • AlgebraicSets.gradient q.1 p := by
    ext i
    simp only [f, LinearMap.baseChange_tmul, Algebra.Extension.cotangentComplex_mk, e,
      LinearEquiv.trans_apply, c, AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      Finsupp.linearEquivFunOnFinite_apply, Pi.smul_apply, smul_eq_mul, AlgebraicSets.gradient]
    change (Module.Basis.baseChange R (mvPolynomialBasis R (Fin n))).repr
      (a ⊗ₜ[P] D R P q.1) i = _
    rw [Module.Basis.baseChange_repr_tmul, mvPolynomialBasis_repr_apply]
    exact mul_comm (MvPolynomial.eval p (MvPolynomial.pderiv i q.1)) a
  have hrange : LinearMap.range (e.toLinearMap.comp f) =
      Submodule.span R ((fun q => AlgebraicSets.gradient q p) '' (J : Set P)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x using TensorProduct.inductionOn with
      | tmul a q =>
        obtain ⟨q, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective q
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hgrad]
        exact Submodule.smul_mem _ a (Submodule.subset_span ⟨q.1, (hmem q.1).mp q.2, rfl⟩)
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    · rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      use 1 ⊗ₜ .mk ⟨q, (hmem q).mpr hq⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hgrad, one_smul]
  let g' := g.comp e.symm.toLinearMap
  have hker : g'.ker = LinearMap.range (e.toLinearMap.comp f) := by
    ext x
    change g (e.symm x) = 0 ↔ ∃ y, e (f y) = x
    rw [hex]
    exact exists_congr (fun y => e.eq_symm_apply)
  have hsurj : Function.Surjective g' :=
    (LinearMap.baseChange_surjective R E.toKaehler_surjective).comp e.symm.surjective
  have hdim := g'.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, hrange] at hdim
  simpa [A, P, add_comm] using hdim

/-- At a smooth rational point of a prime affine variety, the dimension of the gradient span
plus the dimension of the variety equals the ambient dimension. -/
theorem finrank_gradient [CharZero R] (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (p : Fin n → R) (hp : p ∈ zeros J) (hsm : SmoothAt J p hp) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial (Fin n) R ⧸ J) = d) :
    Module.finrank R (Submodule.span R ((fun q => AlgebraicSets.gradient q p) '' (J : Set _))) + d = n := by
  have h := finrank_gradient_add_finrank_fiber J p hp
  rw [finrank_differentials_at _ (RealPointDensity.evalQuotient J p hp) hsm hd] at h
  exact h

end Gradient

section RealClosed

variable [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- One smooth real point on a prime affine model suffices for the real zeros to determine
its defining ideal. -/
theorem vanishingIdeal_zeros (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (p : Fin n → R) (hp : p ∈ zeros J) (hsm : SmoothAt J p hp) :
    vanishingIdeal (zeros J) = J := by
  refine le_antisymm (fun q hq => ?_) (fun q hq => ?_)
  · by_contra hqJ
    obtain ⟨x, hx, _, hqx⟩ := RealPointDensity.exists_point_near J p hp hsm q hqJ 1 zero_lt_one
    exact hqx (MvPolynomial.mem_vanishingIdeal_iff.mp hq x hx)
  · exact MvPolynomial.mem_vanishingIdeal_iff.mpr fun x hx => hx q hq

/-- A set contained in a prime real zero locus has strictly smaller dimension if an additional
polynomial vanishes on it and the zero locus has a smooth real point. -/
theorem dim_lt (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (p : Fin n → R) (hp : p ∈ zeros J) (hsm : SmoothAt J p hp)
    (K : Ideal (MvPolynomial (Fin n) R)) (hK : ¬ K ≤ J)
    {S : Set (Fin n → R)} (hS : S ⊆ zeros J)
    (hvan : ∀ q ∈ K, ∀ x ∈ S, MvPolynomial.eval x q = 0) :
    dim S < dim (zeros J) := by
  have hJS : J ≤ vanishingIdeal S := fun q hq =>
    MvPolynomial.mem_vanishingIdeal_iff.mpr fun x hx => hS hx q hq
  obtain ⟨q, hqK, hqJ⟩ := IsConcreteLE.not_le_iff_exists.mp hK
  have hqS : q ∈ vanishingIdeal S := MvPolynomial.mem_vanishingIdeal_iff.mpr (hvan q hqK)
  change ringKrullDim (coordinateRing S) < ringKrullDim
    (MvPolynomial (Fin n) R ⧸ vanishingIdeal (zeros J))
  rw [vanishingIdeal_zeros J p hp hsm]
  exact ringKrullDim_quotient_lt J (vanishingIdeal S) (lt_of_le_not_ge hJS fun h => hqJ (h hqS))

variable [TopologicalSpace R] [OrderTopology R]

/-- A nonempty, coordinate-bounded prime real zero locus smooth at each point is a closed
bounded nonsingular algebraic set of the dimension of its coordinate domain. -/
theorem isClosedBoundedNonsingular_zeros (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (hne : (zeros J).Nonempty) (hb : IsCoordinateBounded (zeros J))
    (hsm : ∀ p (hp : p ∈ zeros J), SmoothAt J p hp) :
    IsClosedBoundedNonsingularAlgebraicSet (zeros J) ∧
      dim (zeros J) = ringKrullDim (MvPolynomial (Fin n) R ⧸ J) := by
  obtain ⟨p, hp⟩ := hne
  have hJ := vanishingIdeal_zeros J p hp (hsm p hp)
  have hdim : dim (zeros J) = ringKrullDim (MvPolynomial (Fin n) R ⧸ J) := by
    change ringKrullDim (MvPolynomial (Fin n) R ⧸ vanishingIdeal (zeros J)) = _
    rw [hJ]
  obtain ⟨d, hd⟩ := exists_dim J
  have halg := isAlgebraicSet_zeros J
  refine ⟨⟨halg, halg.isClosed, hb, ⟨d, hdim.trans hd, ?_⟩⟩, hdim⟩
  intro x hx
  rw [jacobianRank, hJ]
  exact finrank_gradient J x hx (hsm x hx) hd

/-- On a prime model smooth at all its real points, nonvanishing of at least one equation
of an ideal not contained in the defining ideal is dense in the real zero locus. -/
theorem dense_nonvanishing (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime]
    (hsm : ∀ p (hp : p ∈ zeros J), SmoothAt J p hp)
    (K : Ideal (MvPolynomial (Fin n) R)) (hK : ¬ K ≤ J) :
    zeros J ⊆ closure {x ∈ zeros J | ∃ q ∈ K, MvPolynomial.eval x q ≠ 0} := by
  obtain ⟨q, hqK, hqJ⟩ := IsConcreteLE.not_le_iff_exists.mp hK
  intro p hp
  refine mem_closure_iff.mpr fun U hU hpU => ?_
  obtain ⟨s, hs, hsU⟩ := isOpen_pi_iff'.mp hU p hpU
  choose l r hi hsub using fun i =>
    mem_nhds_iff_exists_Ioo_subset.mp ((hs i).1.mem_nhds (hs i).2)
  let bounds : Option (Fin n) → R := fun i => i.elim 1 fun j => min (p j - l j) (r j - p j)
  let ε := Finset.univ.inf' Finset.univ_nonempty bounds
  have hε : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    rintro (_ | i) _
    · exact zero_lt_one
    · exact lt_min (sub_pos.mpr (hi i).1) (sub_pos.mpr (hi i).2)
  obtain ⟨x, hx, hxp, hqx⟩ := RealPointDensity.exists_point_near J p hp (hsm p hp) q hqJ ε hε
  refine ⟨x, hsU ?_, hx, q, hqK, hqx⟩
  intro i _
  have he : ε ≤ min (p i - l i) (r i - p i) :=
    Finset.inf'_le bounds (Finset.mem_univ (some i))
  have hleft := (abs_lt.mp (hxp i)).1
  have hright := (abs_lt.mp (hxp i)).2
  exact hsub i ⟨by linarith only [he.trans (min_le_left _ _), hleft],
    by linarith only [he.trans (min_le_right _ _), hright]⟩

end RealClosed

private theorem zeros_vanishingIdeal {V : Set (Fin n → R)} (hV : IsAlgebraicSet V) :
    zeros (vanishingIdeal V) = V := by
  unfold IsAlgebraicSet at hV
  simpa only [zeros, MvPolynomial.zeroLocus, SetLike.mem_coe, MvPolynomial.aeval_eq_eval]
    using hV

private theorem exists_radical_separator {A : Type} [CommRing A] [IsNoetherianRing A]
    {I P : Ideal A} (hI : I.IsRadical) (hP : I.IsMinimalPrime P) :
    ∃ s ∉ P, ∀ g ∈ P, s * g ∈ I := by
  classical
  let : P.IsPrime := hP.isPrime
  have hfinite := I.finite_minimalPrimes_of_isNoetherianRing
  let S := hfinite.toFinset.erase P
  have hsep (Q : Ideal A) (hQ : Q ∈ S) : ∃ q ∈ Q, q ∉ P := by
    have hQP := (Finset.mem_erase.mp hQ).1
    have hQ' : I.IsMinimalPrime Q := (Set.Finite.mem_toFinset hfinite).mp (Finset.mem_erase.mp hQ).2
    by_contra! h
    exact hQP (le_antisymm (show Q ≤ P from h) (hP.le_of_le hQ'.1 h))
  choose q hq hqP using hsep
  let f : S → A := fun Q => q Q Q.property
  let s := ∏ Q : S, f Q
  refine ⟨s, ?_, fun g hg => ?_⟩
  · exact fun hs => Ideal.IsPrime.prod_mem_iff.mp hs |>.elim (fun Q hQ => hqP Q Q.property hQ.2)
  · rw [← hI.radical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    by_cases hQP : Q = P
    · exact hQP.symm ▸ P.mul_mem_left _ hg
    · have hQS : Q ∈ S :=
        Finset.mem_erase.mpr ⟨hQP, (Set.Finite.mem_toFinset hfinite).mpr hQ⟩
      exact Q.mul_mem_right _ (Q.prod_mem (Finset.mem_univ (⟨Q, hQS⟩ : S)) (hq Q hQS))

private theorem vanishingIdeal_minimalPrime_zeros {V : Set (Fin n → R)}
    {P : Ideal (MvPolynomial (Fin n) R)}
    (hP : (vanishingIdeal V).IsMinimalPrime P) : vanishingIdeal (zeros P) = P := by
  obtain ⟨s, hs, hmul⟩ := exists_radical_separator (vanishingIdeal_isRadical V) hP
  let : P.IsPrime := hP.isPrime
  apply le_antisymm _ (fun g hg => MvPolynomial.mem_vanishingIdeal_iff.mpr fun x hx =>
    by rw [MvPolynomial.aeval_eq_eval]; exact hx g hg)
  intro g hg
  have hsg : s * g ∈ vanishingIdeal V := MvPolynomial.mem_vanishingIdeal_iff.mpr fun x hx => by
    rw [MvPolynomial.aeval_eq_eval, map_mul]
    by_cases hsx : MvPolynomial.eval x s = 0
    · rw [hsx, zero_mul]
    · have hxP : x ∈ zeros P := fun q hq =>
        (mul_eq_zero.mp (by simpa only [MvPolynomial.aeval_eq_eval, map_mul] using
          MvPolynomial.mem_vanishingIdeal_iff.mp (hmul q hq) x hx)).resolve_left hsx
      have hgx := MvPolynomial.mem_vanishingIdeal_iff.mp hg x hxP
      rw [MvPolynomial.aeval_eq_eval] at hgx
      rw [hgx, mul_zero]
  exact (hP.isPrime.mem_or_mem (hP.le hsg)).resolve_left hs

private theorem cover_minimalPrime_zeros {V : Set (Fin n → R)} (hV : IsAlgebraicSet V) :
    (⋃ P : (vanishingIdeal V).minimalPrimes, zeros P.val) = V := by
  conv_rhs => rw [← zeros_vanishingIdeal hV]
  ext x
  constructor
  · rintro hx
    obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hx
    exact fun q hq => hxP q (P.property.le hq)
  · intro hx
    have hx' : vanishingIdeal V ≤ RingHom.ker (MvPolynomial.eval x) := hx
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hx'
    exact Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hPx⟩

private theorem span_gradient_eq_of_separator {I P : Ideal (MvPolynomial (Fin n) R)}
    (hle : I ≤ P) {x : Fin n → R} (hx : x ∈ zeros P)
    (hmul : ∀ g ∈ P, ∃ s, MvPolynomial.eval x s ≠ 0 ∧ s * g ∈ I) :
    Submodule.span R ((fun q => AlgebraicSets.gradient q x) '' (I : Set (MvPolynomial (Fin n) R))) =
      Submodule.span R ((fun q => AlgebraicSets.gradient q x) '' (P : Set (MvPolynomial (Fin n) R))) := by
  refine le_antisymm (Submodule.span_mono (Set.image_mono hle)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨s, hs, hsg⟩ := hmul g hg
  have h : AlgebraicSets.gradient (s * g) x = MvPolynomial.eval x s • AlgebraicSets.gradient g x := by
    ext j
    simp [AlgebraicSets.gradient, hx g hg]
  have hm := Submodule.subset_span (R := R) (show AlgebraicSets.gradient (s * g) x ∈
    (fun q => AlgebraicSets.gradient q x) '' (I : Set (MvPolynomial (Fin n) R)) from
    ⟨s * g, hsg, rfl⟩)
  rw [h] at hm
  change AlgebraicSets.gradient g x ∈ Submodule.span R _
  simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using
    Submodule.smul_mem _ (MvPolynomial.eval x s)⁻¹ hm

private theorem exists_smoothPoint_minimalPrime_zeros [CharZero R]
    {V : Set (Fin n → R)} {P : Ideal (MvPolynomial (Fin n) R)}
    (hP : (vanishingIdeal V).IsMinimalPrime P) :
    ∃ (x : Fin n → R) (hx : x ∈ zeros P), SmoothAt P x hx ∧
      Submodule.span R ((fun q => AlgebraicSets.gradient q x) '' (vanishingIdeal V : Set (MvPolynomial (Fin n) R))) =
        Submodule.span R ((fun q => AlgebraicSets.gradient q x) '' (P : Set (MvPolynomial (Fin n) R))) := by
  let : P.IsPrime := hP.isPrime
  let A := MvPolynomial (Fin n) R ⧸ P
  have : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hsmooth : Algebra.IsSmoothAt R (⊥ : Ideal A) := by
    let L := Localization.AtPrime (⊥ : Ideal A)
    let : IsFractionRing A L := by
      simpa only [Ideal.primeCompl_bot] using
        (inferInstance : IsLocalization (⊥ : Ideal A).primeCompl L)
    let : Field L := IsFractionRing.toField A
    change Algebra.FormallySmooth R L
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨a, ha, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R (⊥ : Ideal A)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hg : g ∉ P := fun h => ha (by simp [Ideal.Quotient.eq_zero_iff_mem.mpr h])
  obtain ⟨s, hs, hmul⟩ := exists_radical_separator (vanishingIdeal_isRadical V) hP
  have hsg : s * g ∉ vanishingIdeal (zeros P) := by
    rw [vanishingIdeal_minimalPrime_zeros hP]
    exact fun h => (hP.isPrime.mem_or_mem h).elim hs hg
  obtain ⟨x, hx, hnonzero⟩ : ∃ x ∈ zeros P, MvPolynomial.eval x (s * g) ≠ 0 := by
    simpa only [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_eq_eval, not_forall, exists_prop] using hsg
  rw [map_mul] at hnonzero
  refine ⟨x, hx, ?_, span_gradient_eq_of_separator hP.le hx (fun g hg =>
    ⟨s, left_ne_zero_of_mul hnonzero, hmul g hg⟩)⟩
  let m : PrimeSpectrum A := ⟨RingHom.ker (RealPointDensity.evalQuotient P x hx), inferInstance⟩
  change m ∈ Algebra.smoothLocus R A
  apply (Algebra.basicOpen_subset_smoothLocus_iff_smooth (R := R) (A := A)).mpr hsm
  exact right_ne_zero_of_mul hnonzero

private theorem evaluation_quotient_comp {I J : Ideal (MvPolynomial (Fin n) R)}
    (hle : I ≤ J) (p : Fin n → R) (hpJ : p ∈ zeros J) (hpI : p ∈ zeros I) :
    (RealPointDensity.evalQuotient J p hpJ).comp
      (Ideal.quotientMapₐ J (AlgHom.id R _) hle) =
        RealPointDensity.evalQuotient I p hpI := by
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem localAlgHom_bijective_of_surjective {A B : Type} [CommRing A] [CommRing B]
    [IsDomain B] [Algebra R A] [Algebra R B] {m : Ideal A} {p : Ideal B}
    [m.IsPrime] [p.IsPrime] (f : A →ₐ[R] B) (hm : m = p.comap f.toRingHom)
    (hf : Function.Surjective f)
    (hk : ∀ a, f a = 0 → algebraMap A (Localization.AtPrime m) a = 0) :
    Function.Bijective (Localization.localAlgHom m p f hm) := by
  let j := Localization.localAlgHom m p f hm
  constructor
  · apply (RingHom.injective_iff_ker_eq_bot j.toRingHom).mpr
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl x
    change Localization.localRingHom m p f.toRingHom hm
      (IsLocalization.mk' (Localization.AtPrime m) a b) = 0 at hx
    rw [Localization.localRingHom_mk'] at hx
    obtain ⟨c, hc⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp hx
    have hfa : f a = 0 :=
      (mul_eq_zero.mp hc).resolve_left fun h => c.property (h.symm ▸ p.zero_mem)
    exact (IsLocalization.mk'_eq_zero_iff (S := Localization.AtPrime m) a b).mpr
      ((IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) _).mp (hk a hfa))
  · intro x
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    obtain ⟨a', rfl⟩ := hf a
    obtain ⟨b', hb'⟩ := hf b
    have hb'm : b' ∈ m.primeCompl := by
      intro hb
      apply b.property
      rw [← hb']
      change b' ∈ p.comap f.toRingHom
      rwa [← hm]
    refine ⟨IsLocalization.mk' (Localization.AtPrime m) a' ⟨b', hb'm⟩, ?_⟩
    change Localization.localRingHom m p f.toRingHom hm
      (IsLocalization.mk' (Localization.AtPrime m) a' ⟨b', hb'm⟩) = _
    rw [Localization.localRingHom_mk']
    exact congrArg (IsLocalization.mk' (Localization.AtPrime p) (f a')) (Subtype.ext hb')

set_option maxHeartbeats 450000 in
private theorem quotient_saturation_at_point (I : Ideal (MvPolynomial (Fin n) R))
    (x : Fin n → R) (hx : x ∈ zeros I) (hsm : SmoothAt I x hx)
    (hdom : IsDomain (Localization.AtPrime (RingHom.ker (RealPointDensity.evalQuotient I x hx)))) :
    ∃ (Q : Ideal (MvPolynomial (Fin n) R)) (hxQ : x ∈ zeros Q),
      Q.IsPrime ∧ SmoothAt Q x hxQ ∧
      (∀ P : Ideal (MvPolynomial (Fin n) R), P.IsPrime → I ≤ P → x ∈ zeros P → Q ≤ P) ∧
      Submodule.span R ((fun q => AlgebraicSets.gradient q x) '' (I : Set (MvPolynomial (Fin n) R))) =
        Submodule.span R ((fun q => AlgebraicSets.gradient q x) '' (Q : Set (MvPolynomial (Fin n) R))) := by
  let A := MvPolynomial (Fin n) R
  let B := A ⧸ I
  let φ := RealPointDensity.evalQuotient I x hx
  let m := RingHom.ker φ
  let L := Localization.AtPrime m
  let : IsDomain L := hdom
  let Q := RingHom.ker ((algebraMap B L).comp (Ideal.Quotient.mk I))
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have hIQ : I ≤ Q := by
    intro g hg
    change algebraMap B L (Ideal.Quotient.mk I g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
  have hmul : ∀ g ∈ Q, ∃ s : A, MvPolynomial.eval x s ≠ 0 ∧ s * g ∈ I := by
    intro g hg
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl L
      (Ideal.Quotient.mk I g)).mp hg
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective s.val
    refine ⟨b, ?_, ?_⟩
    · have hval : φ s.val ≠ 0 := s.property
      exact fun h => hval (hb ▸ h)
    · rw [← hb, ← map_mul] at hs
      exact Ideal.Quotient.eq_zero_iff_mem.mp hs
  have hle : ∀ P : Ideal A, P.IsPrime → I ≤ P → x ∈ zeros P → Q ≤ P := by
    intro P hP hIP hxP g hg
    obtain ⟨s, hs, hsg⟩ := hmul g hg
    exact (hP.mem_or_mem (hIP hsg)).resolve_left (fun h => hs (hxP s h))
  have hxQ : x ∈ zeros Q := hle _ (RingHom.ker_isPrime (MvPolynomial.eval x)) hx (fun _ h => h)
  refine ⟨Q, hxQ, hQ, ?_, hle, span_gradient_eq_of_separator hIQ hxQ hmul⟩
  let ψ := RealPointDensity.evalQuotient Q x hxQ
  let m' := RingHom.ker ψ
  let L' := Localization.AtPrime m'
  let f : B →ₐ[R] (A ⧸ Q) := Ideal.quotientMapₐ Q (AlgHom.id R A) hIQ
  have hf : Function.Surjective f := Ideal.quotientMap_surjective (H := hIQ) Function.surjective_id
  have hker : m = m'.comap f.toRingHom := by
    change RingHom.ker φ = RingHom.ker (ψ.comp f)
    rw [evaluation_quotient_comp hIQ x hxQ hx]
  have hk (a : B) (ha : f a = 0) : algebraMap B L a = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  let j := Localization.localAlgHom m m' f hker
  have hj : Function.Bijective j := localAlgHom_bijective_of_surjective f hker hf hk
  let : Algebra.FormallySmooth R (Localization.AtPrime m) := hsm
  let e : Localization.AtPrime m ≃ₐ[R] Localization.AtPrime m' := AlgEquiv.ofBijective j hj
  change Algebra.FormallySmooth R (Localization.AtPrime m')
  exact Algebra.FormallySmooth.of_equiv (A := Localization.AtPrime m) e

private theorem dim_minimalPrime_eq [CharZero R] {V : Set (Fin n → R)}
    {d : ℕ} (hr : ∀ x ∈ V, jacobianRank V x + d = n)
    {P : Ideal (MvPolynomial (Fin n) R)} (hP : (vanishingIdeal V).IsMinimalPrime P)
    (hV : IsAlgebraicSet V) : ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = d := by
  let : P.IsPrime := hP.isPrime
  obtain ⟨x, hx, hxsm, hgrad⟩ := exists_smoothPoint_minimalPrime_zeros hP
  obtain ⟨e, he⟩ := exists_dim P
  have h := finrank_gradient P x hx hxsm he
  rw [← hgrad] at h
  have hxV : x ∈ V := (zeros_vanishingIdeal hV) ▸ (show x ∈ zeros (vanishingIdeal V) from
    fun q hq => hx q (hP.le hq))
  have hrx := hr x hxV
  change jacobianRank V x + e = n at h
  have : e = d := by omega
  simpa only [this] using he

private theorem unique_smooth_minimalPrime_at_point [CharZero R] {V : Set (Fin n → R)} {d : ℕ}
    (x : Fin n → R) (hx : x ∈ V) (hrank : jacobianRank V x + d = n)
    (hdim : ∀ P : (vanishingIdeal V).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin n) R ⧸ P.val) = d) :
    ∃ Q : Ideal (MvPolynomial (Fin n) R), ∀ (P : (vanishingIdeal V).minimalPrimes)
      (hp : x ∈ zeros P.val), Q = P.val ∧ SmoothAt P.val x hp := by
  classical
  let g := fun q : MvPolynomial (Fin n) R => AlgebraicSets.gradient q x
  obtain ⟨v, hv, hvspan, hvind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq R (g '' (vanishingIdeal V : Set _))
  choose f hf hfgrad using hv
  let I := Ideal.span (Set.range f)
  have hI : I ≤ vanishingIdeal V := Ideal.span_le.mpr (Set.range_subset_iff.mpr hf)
  have hxI : x ∈ zeros I := fun q hq => by
    simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.mem_vanishingIdeal_iff.mp (hI hq) x hx
  have hgradf : (fun i => AlgebraicSets.gradient (f i) x) = v := funext hfgrad
  have hsm := smoothAt_span_of_linearIndependent_gradient f x hxI (hgradf ▸ hvind)
  have : Algebra.FinitePresentation R (MvPolynomial (Fin n) R ⧸ I) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hdom := isDomain_localization_at_smooth (RealPointDensity.evalQuotient I x hxI) hsm
  obtain ⟨Q, hxQ, hQ, hsmQ, hQP, hgradQ⟩ := quotient_saturation_at_point I x hxI hsm hdom
  have hQspan : Submodule.span R (g '' (Q : Set _)) =
      Submodule.span R (g '' (vanishingIdeal V : Set _)) := by
    rw [← hgradQ, BaseChangeCompact.span_gradient_ideal_span]
    · have hrange : g '' Set.range f = Set.range v := by
        rw [← Set.range_comp]
        exact congrArg Set.range hgradf
      rwa [hrange]
    · exact fun q hq => by rw [MvPolynomial.aeval_eq_eval]; exact hxI q hq
  obtain ⟨e, he⟩ := exists_dim Q
  have hQrank := finrank_gradient Q x hxQ hsmQ he
  rw [hQspan] at hQrank
  change jacobianRank V x + e = n at hQrank
  have heq : e = d := by omega
  have hQdim : ringKrullDim (MvPolynomial (Fin n) R ⧸ Q) = d := by
    simpa only [heq] using he
  refine ⟨Q, fun P hp => ?_⟩
  have hle : Q ≤ P.val := hQP P.val P.property.isPrime (hI.trans P.property.le) hp
  have hEq : Q = P.val := by
    by_contra hne
    have hstrict := ringKrullDim_quotient_lt Q P.val (lt_of_le_of_ne hle hne)
    rw [hdim P, hQdim] at hstrict
    exact lt_irrefl _ hstrict
  exact ⟨hEq, hEq ▸ hsmQ⟩

section Components

variable [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [TopologicalSpace R] [OrderTopology R]

open scoped Function

/-- A closed bounded nonsingular algebraic set is a finite disjoint union of smooth prime
algebraic sets of the same dimension. -/
theorem components {V : Set (Fin n → R)} (hV : IsClosedBoundedNonsingularAlgebraicSet V)
    {d : ℕ} (hd : dim V = d) :
    ∃ (s : ℕ) (C : Fin s → Set (Fin n → R)),
      Pairwise (Disjoint on C) ∧ (⋃ j, C j) = V ∧ ∀ j,
        (C j).Nonempty ∧ IsClosedBoundedNonsingularAlgebraicSet (C j) ∧ dim (C j) = d ∧
        (vanishingIdeal (C j)).IsPrime ∧ ∀ (x : Fin n → R) (hx : x ∈ C j),
          SmoothAt (vanishingIdeal (C j)) x (fun q hq => by
            simpa only [MvPolynomial.aeval_eq_eval] using
              MvPolynomial.mem_vanishingIdeal_iff.mp hq x hx) := by
  classical
  obtain ⟨e, he, hr⟩ := hV.pureDim
  have hed : e = d := by simpa using he.symm.trans hd
  subst e
  let I := vanishingIdeal V
  let T := I.minimalPrimes
  have : Finite T := I.finite_minimalPrimes_of_isNoetherianRing
  let : Fintype T := Fintype.ofFinite T
  let b : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let C : Fin (Fintype.card T) → Set (Fin n → R) := fun j => zeros (b j).val
  have hdim (P : T) := dim_minimalPrime_eq hr P.property hV.algebraic
  have hxU (x : Fin n → R) (hx : x ∈ V) :=
    unique_smooth_minimalPrime_at_point x hx (hr x hx) hdim
  have hsub (P : T) : zeros P.val ⊆ V := by
    intro x hx
    rw [← zeros_vanishingIdeal hV.algebraic]
    exact fun q hq => hx q (P.property.le hq)
  refine ⟨Fintype.card T, C, ?_, ?_, ?_⟩
  · intro j k hjk
    refine Set.disjoint_left.mpr fun x hxj hxk => hjk ?_
    obtain ⟨Q, hQ⟩ := hxU x (hsub (b j) hxj)
    exact b.injective (Subtype.ext ((hQ (b j) hxj).1.symm.trans (hQ (b k) hxk).1))
  · change (⋃ j, zeros (b j).val) = V
    rw [b.surjective.iUnion_comp (g := fun P : T => zeros P.val)]
    exact cover_minimalPrime_zeros hV.algebraic
  · intro j
    let P := b j
    have hprime : P.val.IsPrime := P.property.isPrime
    have hideal : vanishingIdeal (C j) = P.val := vanishingIdeal_minimalPrime_zeros P.property
    have hne : (C j).Nonempty := by
      obtain ⟨x, hx, _, _⟩ := exists_smoothPoint_minimalPrime_zeros P.property
      exact ⟨x, hx⟩
    have hbound : IsCoordinateBounded (C j) := by
      obtain ⟨B, hB, hb⟩ := hV.isBounded
      exact ⟨B, hB, fun x hx => hb x (hsub P hx)⟩
    have hsm (x : Fin n → R) (hx : x ∈ C j) : SmoothAt P.val x hx := by
      obtain ⟨Q, hQ⟩ := hxU x (hsub P hx)
      exact (hQ P hx).2
    obtain ⟨hns, hdc⟩ := isClosedBoundedNonsingular_zeros P.val hne hbound hsm
    refine ⟨hne, hns, hdc.trans (hdim P), hideal ▸ hprime, fun x hx => ?_⟩
    have htransport {J : Ideal (MvPolynomial (Fin n) R)} (hJ : J = P.val)
        (hxJ : x ∈ zeros J) : SmoothAt J x hxJ := by
      subst J
      exact hsm x hx
    exact htransport hideal _

end Components

end MotivicMilnor.Section3.NonsingularModels
