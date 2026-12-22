import MilnorSection3.Poincare.RealSignChange

/-!
# Real points near smooth affine points

A standard étale chart lifts nearby real parameters by the intermediate value property
for polynomials. A nonzero function in the coordinate domain divides a nonzero polynomial
in the chart parameters, so the lift can be chosen where that function is nonzero.
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace MotivicMilnor.Section3.RealPointDensity

/-- Evaluation of the coordinate ring at a common zero of the ideal. -/
def evalQuotient {R : Type} [Field R] {n : ℕ} (J : Ideal (MvPolynomial (Fin n) R))
    (p : Fin n → R) (hp : ∀ q ∈ J, MvPolynomial.eval p q = 0) :
    (MvPolynomial (Fin n) R ⧸ J) →ₐ[R] R :=
  Ideal.Quotient.liftₐ J (MvPolynomial.aeval p) hp

private theorem exists_eval_ne_zero_of_mem_nhds {R : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R]
    {d : ℕ} (a : MvPolynomial (Fin d) R) (ha : a ≠ 0) (t : Fin d → R)
    {U : Set (Fin d → R)} (hU : U ∈ 𝓝 t) :
    ∃ x ∈ U, MvPolynomial.eval x a ≠ 0 := by
  obtain ⟨V, hVU, hV, htV⟩ := mem_nhds_iff.mp hU
  obtain ⟨s, hs, hsV⟩ := isOpen_pi_iff'.mp hV t htV
  choose l r hi hsub using fun i ↦
    mem_nhds_iff_exists_Ioo_subset.mp ((hs i).1.mem_nhds (hs i).2)
  have hbox : Set.pi Set.univ (fun i ↦ Set.Ioo (l i) (r i)) ⊆ U :=
    (Set.pi_mono fun i _ ↦ hsub i).trans (hsV.trans hVU)
  by_contra! h
  exact ha (MvPolynomial.funext_set _ (fun i ↦ Set.Ioo_infinite ((hi i).1.trans (hi i).2))
    fun x hx ↦ by simpa only [map_zero] using h x (hbox hx))

private theorem standardEtale_exists_base_multiple {B : Type} [CommRing B] [IsDomain B]
    (P : StandardEtalePair B) [IsDomain P.Ring] {s : P.Ring} (hs : s ≠ 0) :
    ∃ a : B, a ≠ 0 ∧ s ∣ algebraMap B P.Ring a := by
  let S := AdjoinRoot P.f
  let T := Localization.Away (AdjoinRoot.mk P.f P.g)
  have : Algebra.IsIntegral B S := AdjoinRoot.isIntegral_of_monic P.monic_f
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.mk P.f P.g))
    (P.equivAwayAdjoinRoot s)
  have halg (v : S) : IsAlgebraic B (algebraMap S T v) :=
    (Algebra.IsIntegral.isIntegral (R := B) v).isAlgebraic.algebraMap
  have hm := (IsLocalization.map_units T m).mem_nonZeroDivisors
  have hmul : IsAlgebraic B (algebraMap S T m * P.equivAwayAdjoinRoot s) := by
    rw [mul_comm, h]
    exact halg a
  have hsa : IsAlgebraic B s := by
    simpa using (IsAlgebraic.of_mul hm (halg m) hmul).algHom
      P.equivAwayAdjoinRoot.symm.toAlgHom
  exact hsa.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hs)

variable {R : Type} [Field R]

variable {d : ℕ}

private local instance (P : StandardEtalePair (MvPolynomial (Fin d) R)) : Algebra R P.Ring :=
  ((algebraMap (MvPolynomial (Fin d) R) P.Ring).comp (algebraMap R (MvPolynomial (Fin d) R))).toAlgebra

private local instance (P : StandardEtalePair (MvPolynomial (Fin d) R)) :
    IsScalarTower R (MvPolynomial (Fin d) R) P.Ring :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem exists_standardEtale_chart {R A : Type} [Field R] [CommRing A] [IsDomain A]
    [Algebra R A] [Algebra.FinitePresentation R A] (φ : A →ₐ[R] R)
    (hsm : @Algebra.IsSmoothAt R A _ _ _ (RingHom.ker φ) (RingHom.ker_isPrime φ)) :
    ∃ (d : ℕ) (P : StandardEtalePair (MvPolynomial (Fin d) R))
      (j : A →ₐ[R] P.Ring) (r : P.Ring →ₐ[R] R),
      Function.Injective j ∧ r.comp j = φ ∧ IsDomain P.Ring := by
  let : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let : Algebra.IsSmoothAt R (RingHom.ker φ) := hsm
  obtain ⟨f, hf, d, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := RingHom.ker φ)
  have hφf : φ f ≠ 0 := hf
  have hf0 : f ≠ 0 := fun h => hφf (h ▸ map_zero φ)
  let L := Localization.Away f
  let Q : StandardEtalePresentation (MvPolynomial (Fin d) R) L :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let e : L ≃ₐ[R] Q.P.Ring := Q.equivRing.restrictScalars R
  let j := e.toAlgHom.comp (IsScalarTower.toAlgHom R A L)
  have hunit : IsUnit (φ f) := isUnit_iff_ne_zero.mpr hφf
  let r : L →ₐ[R] R := IsLocalization.Away.liftAlgHom f hunit
  have : IsDomain L := Localization.Away.isDomain hf0
  refine ⟨d, Q.P, j, r.comp e.symm.toAlgHom, ?_, ?_, ?_⟩
  · exact e.injective.comp (IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf0))
  · ext a
    change r (e.symm (e (algebraMap A L a))) = φ a
    rw [e.symm_apply_apply]
    exact IsLocalization.Away.lift_eq f hunit a
  · exact e.symm.injective.isDomain e.symm.toRingEquiv

private abbrev specializeEval (q : Polynomial (MvPolynomial (Fin d) R))
    (z : (Fin d → R) × R) : R :=
  (q.map (MvPolynomial.eval z.1)).eval z.2

section Chart

variable (P : StandardEtalePair (MvPolynomial (Fin d) R))

private abbrev chartBase (r : P.Ring →ₐ[R] R) : Fin d → R :=
  fun i => r (algebraMap (MvPolynomial (Fin d) R) P.Ring (MvPolynomial.X i))

private theorem chartBase_eval (r : P.Ring →ₐ[R] R) (q : MvPolynomial (Fin d) R) :
    MvPolynomial.eval (chartBase P r) q = r (algebraMap (MvPolynomial (Fin d) R) P.Ring q) := by
  let f := r.comp (IsScalarTower.toAlgHom R (MvPolynomial (Fin d) R) P.Ring)
  have h := congrArg (fun h : MvPolynomial (Fin d) R →ₐ[R] R => h q) (MvPolynomial.aeval_unique f)
  change r (algebraMap (MvPolynomial (Fin d) R) P.Ring q) = MvPolynomial.aeval (chartBase P r) q at h
  rw [MvPolynomial.aeval_eq_eval] at h
  exact h.symm

private theorem chartEval (r : P.Ring →ₐ[R] R) (q : Polynomial (MvPolynomial (Fin d) R)) :
    specializeEval q (chartBase P r, r P.X) = r (q.aeval P.X) := by
  change (q.map (MvPolynomial.eval (chartBase P r))).eval (r P.X) = r.toRingHom (q.aeval P.X)
  rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (chartBase_eval P r)

private theorem exists_chart_point {t : Fin d → R} {y : R}
    (hf : specializeEval P.f (t, y) = 0) (hg : specializeEval P.g (t, y) ≠ 0) :
    ∃ r : P.Ring →ₐ[R] R, chartBase P r = t ∧ r P.X = y := by
  let : Algebra (MvPolynomial (Fin d) R) R := (MvPolynomial.eval t).toAlgebra
  let : IsScalarTower R (MvPolynomial (Fin d) R) R := IsScalarTower.of_algebraMap_eq' <| by
    ext a
    exact (MvPolynomial.eval_C (f := t) (a := a)).symm
  have hf' : P.HasMap y := by
    refine ⟨?_, isUnit_iff_ne_zero.mpr ?_⟩
    · simpa only [specializeEval, Polynomial.eval_map, Polynomial.aeval_def,
        RingHom.algebraMap_toAlgebra] using hf
    · simpa only [specializeEval, Polynomial.eval_map, Polynomial.aeval_def,
        RingHom.algebraMap_toAlgebra] using hg
  let r := (P.lift y hf').restrictScalars R
  refine ⟨r, ?_, P.lift_X y hf'⟩
  funext i
  change P.lift y hf' (algebraMap _ _ (MvPolynomial.X i)) = t i
  rw [AlgHom.commutes]
  exact MvPolynomial.eval_X i

end Chart

section Topology

variable [LinearOrder R] [IsStrictOrderedRing R]

private theorem root_between [IsRealClosed R] {p : Polynomial R} {a b : R} (hab : a ≤ b)
    (hs : p.eval a * p.eval b < 0) :
    ∃ x ∈ Icc a b, p.eval x = 0 := by
  rcases mul_neg_iff.mp hs with h | h
  · obtain ⟨x, hax, hxb, hx⟩ := exists_root_of_sign_change (-p) hab
      (by simpa using h.1.le) (by simpa using h.2.le)
    exact ⟨x, ⟨hax, hxb⟩, by simpa using hx⟩
  · obtain ⟨x, hax, hxb, hx⟩ := exists_root_of_sign_change p hab h.1.le h.2.le
    exact ⟨x, ⟨hax, hxb⟩, hx⟩

variable [TopologicalSpace R] [OrderTopology R]

private theorem continuous_specializeEval (q : Polynomial (MvPolynomial (Fin d) R)) :
    Continuous (specializeEval q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
      change Continuous (fun z => specializeEval (p + q) z)
      simp only [specializeEval, Polynomial.map_add, Polynomial.eval_add]
      exact hp.add hq
  | monomial n a =>
      change Continuous (fun z => specializeEval (Polynomial.monomial n a) z)
      simp only [specializeEval, Polynomial.map_monomial, Polynomial.eval_monomial]
      exact (a.continuous_eval.comp continuous_fst).mul (continuous_snd.pow n)

private theorem signs_near_simple_root (p : Polynomial R) {y : R}
    (hy : p.eval y = 0) (hd : p.derivative.eval y ≠ 0)
    {V : Set R} (hV : V ∈ 𝓝 y) :
    ∃ a b, y ∈ Ioo a b ∧ Icc a b ⊆ V ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hy
  have hdq : q.eval y ≠ 0 := by
    simpa [hq, Polynomial.derivative_mul] using hd
  have hs : {x | 0 < q.eval x * q.eval y} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (q.continuous.mul continuous_const)).mem_nhds
      (by exact mul_self_pos.mpr hdq)
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV hs)
  obtain ⟨a, hla, hay⟩ := exists_between hlu.1
  obtain ⟨b, hyb, hbu⟩ := exists_between hlu.2
  have hinc : Icc a b ⊆ Ioo l u := fun _ hx =>
    ⟨hla.trans_le hx.1, hx.2.trans_lt hbu⟩
  have ha := (hsub (hinc (left_mem_Icc.mpr (hay.trans hyb).le))).2
  have hb := (hsub (hinc (right_mem_Icc.mpr (hay.trans hyb).le))).2
  change 0 < q.eval a * q.eval y at ha
  change 0 < q.eval b * q.eval y at hb
  have hpos : 0 < q.eval a * q.eval b := by
    have h := mul_pos ha hb
    rw [mul_mul_mul_comm] at h
    exact pos_of_mul_pos_left h (mul_self_nonneg _)
  refine ⟨a, b, ⟨hay, hyb⟩, fun _ hx => (hsub (hinc hx)).1, ?_⟩
  simp only [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hay) (sub_pos.mpr hyb)) hpos

private theorem eventually_exists_simple_root [IsRealClosed R]
    (F : Polynomial (MvPolynomial (Fin d) R)) {t₀ : Fin d → R} {y₀ : R}
    (hf : specializeEval F (t₀, y₀) = 0)
    (hd : specializeEval F.derivative (t₀, y₀) ≠ 0)
    {W : Set ((Fin d → R) × R)} (hW : W ∈ 𝓝 (t₀, y₀)) :
    ∀ᶠ t in 𝓝 t₀, ∃ y, (t, y) ∈ W ∧ specializeEval F (t, y) = 0 := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  have hd' : (F.map (MvPolynomial.eval t₀)).derivative.eval y₀ ≠ 0 := by
    rwa [Polynomial.derivative_map]
  obtain ⟨a, b, hab, hsub, hsign⟩ := signs_near_simple_root _ hf hd' hV
  have hc (c : R) : Continuous (fun t : Fin d → R => specializeEval F (t, c)) :=
    (continuous_specializeEval F).comp (continuous_id.prodMk continuous_const)
  have hsign' : {t | specializeEval F (t, a) * specializeEval F (t, b) < 0} ∈ 𝓝 t₀ :=
    (isOpen_lt ((hc a).mul (hc b)) continuous_const).mem_nhds hsign
  filter_upwards [hU, hsign'] with t ht hs
  obtain ⟨y, hy, hroot⟩ := root_between (p := F.map (MvPolynomial.eval t))
    (hab.1.trans hab.2).le hs
  exact ⟨y, hUV ⟨ht, hsub hy⟩, hroot⟩

private theorem exists_chart_point_near [IsRealClosed R]
    (P : StandardEtalePair (MvPolynomial (Fin d) R)) [IsDomain P.Ring]
    (r₀ : P.Ring →ₐ[R] R) {n : ℕ} (c : Fin n → P.Ring) {s : P.Ring} (hs : s ≠ 0)
    {ε : R} (hε : 0 < ε) :
    ∃ r : P.Ring →ₐ[R] R, (∀ i, |r (c i) - r₀ (c i)| < ε) ∧ r s ≠ 0 := by
  let z₀ := (chartBase P r₀, r₀ P.X)
  have hf : specializeEval P.f z₀ = 0 := by
    rw [chartEval, P.hasMap_X.1, map_zero]
  have hg : specializeEval P.g z₀ ≠ 0 := by
    rw [chartEval]
    exact isUnit_iff_ne_zero.mp (P.hasMap_X.2.map r₀)
  have hd : specializeEval P.f.derivative z₀ ≠ 0 := by
    rw [chartEval]
    exact isUnit_iff_ne_zero.mp (P.hasMap_X.isUnit_derivative_f.map r₀)
  -- Write each coordinate as a polynomial divided by a power of the inverted element.
  let pres : StandardEtalePresentation (MvPolynomial (Fin d) R) P.Ring :=
    ⟨P, P.X, P.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
  have hnum (i : Fin n) :
      ∃ q m, c i * P.g.aeval P.X ^ m = Polynomial.aeval P.X q :=
    pres.exists_mul_aeval_x_g_pow_eq_aeval_x (c i)
  choose q m hq using hnum
  let coord (i : Fin n) (z : (Fin d → R) × R) :=
    specializeEval (q i) z / specializeEval P.g z ^ m i
  have hcoord (r : P.Ring →ₐ[R] R)
      (hr : specializeEval P.g (chartBase P r, r P.X) ≠ 0) (i : Fin n) :
      coord i (chartBase P r, r P.X) = r (c i) := by
    apply (div_eq_iff (pow_ne_zero _ hr)).mpr
    simpa only [map_mul, map_pow, chartEval] using (congrArg r (hq i)).symm
  have hc (i : Fin n) : ContinuousAt (coord i) z₀ :=
    (continuous_specializeEval (q i)).continuousAt.div
      ((continuous_specializeEval P.g).pow (m i)).continuousAt (pow_ne_zero _ hg)
  let W := {z | specializeEval P.g z ≠ 0 ∧ ∀ i, |coord i z - r₀ (c i)| < ε}
  have hW : W ∈ 𝓝 z₀ := by
    have hg' : ∀ᶠ z in 𝓝 z₀, specializeEval P.g z ≠ 0 :=
      (continuous_specializeEval P.g).continuousAt.eventually_ne hg
    have hc' (i : Fin n) : ∀ᶠ z in 𝓝 z₀, |coord i z - r₀ (c i)| < ε := by
      apply ((hc i).sub continuousAt_const).abs.eventually_lt continuousAt_const
      change |coord i z₀ - r₀ (c i)| < ε
      rwa [show coord i z₀ = r₀ (c i) from hcoord r₀ hg i, sub_self, abs_zero]
    exact hg'.and (Filter.eventually_all.mpr hc')
  -- Any lift of parameters with a nonzero value of this multiple has a nonzero value of s.
  obtain ⟨a, ha, b, hab⟩ := standardEtale_exists_base_multiple P hs
  have hU := eventually_exists_simple_root P.f hf hd hW
  obtain ⟨t, ht, hta⟩ := exists_eval_ne_zero_of_mem_nhds a ha (chartBase P r₀) hU
  obtain ⟨y, hy, hyf⟩ := ht
  obtain ⟨r, hrt, hry⟩ := exists_chart_point P hyf hy.1
  have hcoords (i : Fin n) : coord i (t, y) = r (c i) := by
    rw [← hrt, ← hry] at hy ⊢
    exact hcoord r hy.1 i
  refine ⟨r, fun i => hcoords i ▸ hy.2 i, fun hzero => hta ?_⟩
  rw [← hrt, chartBase_eval, hab, map_mul, hzero, zero_mul]

end Topology

attribute [local instance] RingHom.ker_isPrime

/-- Every coordinate neighborhood of a smooth point on a prime affine algebraic set contains
a point where the given polynomial outside the prime ideal is nonzero. -/
theorem exists_point_near [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n : ℕ} (J : Ideal (MvPolynomial (Fin n) R)) [J.IsPrime] (p : Fin n → R)
    (hp : ∀ q ∈ J, MvPolynomial.eval p q = 0)
    (hsm : Algebra.IsSmoothAt R (RingHom.ker (evalQuotient J p hp)))
    (g : MvPolynomial (Fin n) R) (hg : g ∉ J) (ε : R) (hε : 0 < ε) :
    ∃ x : Fin n → R, (∀ q ∈ J, MvPolynomial.eval x q = 0) ∧ (∀ i, |x i - p i| < ε) ∧
      MvPolynomial.eval x g ≠ 0 := by
  let : TopologicalSpace R := Preorder.topology R
  let : OrderTopology R := ⟨rfl⟩
  have : Algebra.FinitePresentation R (MvPolynomial (Fin n) R ⧸ J) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨d, P, j, r₀, hj, hfactor, hdom⟩ :=
    exists_standardEtale_chart (evalQuotient J p hp) hsm
  let q := Ideal.Quotient.mkₐ R J
  have hqg : q g ≠ 0 := by
    exact fun he => hg (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨r, hr, hrg⟩ :=
    exists_chart_point_near P r₀ (fun i => j (q (MvPolynomial.X i)))
      (show j (q g) ≠ 0 from fun he => hqg (hj (he.trans (map_zero j).symm))) hε
  let f := r.comp (j.comp q)
  let x := fun i => f (MvPolynomial.X i)
  have heval (a : MvPolynomial (Fin n) R) : MvPolynomial.eval x a = f a := by
    rw [← MvPolynomial.aeval_eq_eval]
    exact congrArg (fun k : MvPolynomial (Fin n) R →ₐ[R] R => k a)
      (MvPolynomial.aeval_unique f).symm
  refine ⟨x, ?_, ?_, heval g ▸ hrg⟩
  · intro a ha
    have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [heval, show f a = r (j (q a)) from rfl, hqa, map_zero, map_zero]
  · intro i
    have hcenter : r₀ (j (q (MvPolynomial.X i))) = p i := calc
      _ = evalQuotient J p hp (q (MvPolynomial.X i)) := AlgHom.congr_fun hfactor _
      _ = MvPolynomial.aeval p (MvPolynomial.X i) :=
        AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J (MvPolynomial.aeval p) hp) _
      _ = _ := MvPolynomial.aeval_X _ _
    rw [← hcenter]
    exact hr i

end MotivicMilnor.Section3.RealPointDensity
