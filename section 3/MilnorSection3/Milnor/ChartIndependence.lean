import MilnorSection3.Milnor.Proposition316

/-!
# Section 3 · Chart independence of the truncated-arc varieties and motivic zeta functions

Formalization of the chart-independence assertion in Section 3.4 of the paper:
given a smooth real germ `g : SmoothGerm` and two certified étale charts
`hP₁ : PresentsGerm g C₁` and `hP₂ : PresentsGerm g C₂`, the real truncated-arc varieties
`jetVarietyReal C₁ m ε` and `jetVarietyReal C₂ m ε` are isomorphic over `ℝ`, the complex
dihedral truncated-arc varieties `jetDihedralVariety C₁ m ε` and `jetDihedralVariety C₂ m ε` are
isomorphic as `δ̂`-varieties, and the motivic zeta functions `Z^1(T)`, `Z^{-1}(T)`, and their
dihedral lift (along with all their coefficients) do not depend on the choice of chart.

## Method

For an arbitrary commutative `ℝ`-algebra `R`, every prime ideal of the truncated polynomial ring
`R[t]/(t^{m+1})` contains the nilpotent indeterminate `t`, so the closed point of `Spec R[t]/(t^{m+1})`
above any prime ideal of `R` coincides with that prime ideal. Consequently, every scheme morphism
`φ : Spec (R[t]/(t^{m+1})) ⟶ X` over `ℝ` whose evaluation at `t = 0` factors through `z ∈ X(ℝ)`
has its entire topological image equal to `{z}`, hence lifts uniquely into every Zariski open
neighborhood of `z` (`ChartIndependence.truncatedArcR_range_subset_open`).

This yields a functorial bijection between `R`-valued scheme truncated arcs
`SchemeTruncatedArcsR g R m ε` and chart jet tuples `{a : JetTuple R C.ambient m // IsJetAt C m ε a}`,
natural in `ℝ`-algebra homomorphisms `R →ₐ[ℝ] S` and equivariant under parameter scaling
`t ↦ λ t` (`λ^m = 1`). Applying Yoneda to the reduced coordinate rings `jetCoordRingReal C m ε`
and `jetCoordRingComplex C m ε` produces canonical scheme-theoretic isomorphisms:

* `jetVarietyRealChartIso hP₁ hP₂ m ε : Variety.Iso (jetVarietyReal C₁ m ε) (jetVarietyReal C₂ m ε)`;
* `jetDihedralVarietyChartIso hP₁ hP₂ m ε : DihedralVariety.Iso (jetDihedralVariety C₁ m ε) (jetDihedralVariety C₂ m ε)`.

Combined with Proposition 3.16 (`Proposition316.lean`), this proves that the coefficients and series
for `dihedralZeta`, `positiveZetaTheta` (`Z^1(T)`), and `negativeZetaTheta` (`Z^{-1}(T)`) are
independent of the certified chart, and yields intrinsic smooth-germ zeta functions
`SmoothGerm.dihedralZeta`, `SmoothGerm.positiveZeta`, and `SmoothGerm.negativeZeta`.

## Conventions and encodings

* **Working category and `K RVar`**: `K^{δ̂} Var_ℝ` is built on the affine-orbit category and
  `K RVar` is presented as the quotient `K Var_ℝ ⧸ ⟨[X] | X(ℝ) = ∅⟩`.
* **Auxiliary namespace**: helper constructions live in `MotivicMilnor.Section3.ChartIndependence`;
  paper-level definitions and theorems live in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

open Classical AlgebraicGeometry CategoryTheory
open MotivicMilnor.Section2
open MotivicMilnor.Section3.EtaleChart
open MotivicMilnor.Section3.Variety.AffineRealDescent

namespace MotivicMilnor.Section3

attribute [local instance] Jets.jetCoordRingReal_isReduced Jets.jetCoordRingReal_finiteType
  Jets.jetCoordRingComplex_isReduced
  Variety.RealPointComparison.affineSpace_isAffine
  Variety.RealPointComparison.coordinateAlgebra

/-! ### Auxiliary constructions (`MotivicMilnor.Section3.ChartIndependence`) -/

namespace ChartIndependence

/-! #### 1. `R`-valued scheme truncated arcs for an arbitrary commutative `ℝ`-algebra `R` -/

/-- An `R`-valued point of an `ℝ`-variety `X` for an arbitrary commutative `ℝ`-algebra `R`. -/
abbrev RingPoint (X : Variety.Object ℝ) (R : Type) [CommRing R] [Algebra ℝ R] : Type :=
  {x : Spec (.of R) ⟶ X.scheme //
    x ≫ X.toBase = Spec.map (CommRingCat.ofHom (algebraMap ℝ R))}

/-- Push a real rational point `z : Variety.Point X` forward to an `R`-valued point. -/
def realPointToRingPoint {X : Variety.Object ℝ} (R : Type) [CommRing R] [Algebra ℝ R]
    (z : Variety.Point X) : RingPoint X R :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap ℝ R)) ≫ z.val, by
    rw [Category.assoc, z.property, Category.comp_id]⟩

/-- An `R`-valued truncated arc `Spec (R[t]/t^{m+1}) ⟶ X` over `ℝ`. -/
abbrev TruncatedArcR (X : Variety.Object ℝ) (R : Type) [CommRing R] [Algebra ℝ R]
    (m : ℕ+) : Type :=
  RingPoint X (TruncArcRing R m)

/-- Functorial pushforward of an `R`-valued truncated arc along a morphism of `ℝ`-varieties. -/
def truncatedArcRMap {X Y : Variety.Object ℝ} {R : Type} [CommRing R] [Algebra ℝ R] {m : ℕ+}
    (f : Variety.Morphism X Y) (φ : TruncatedArcR X R m) : TruncatedArcR Y R m :=
  ⟨φ.val ≫ f.hom, by rw [Category.assoc, f.overBase, φ.property]⟩

/-- Evaluation of an `R`-valued truncated arc at `t = 0`. -/
def truncatedArcROrigin {X : Variety.Object ℝ} {R : Type} [CommRing R] [Algebra ℝ R] {m : ℕ+}
    (φ : TruncatedArcR X R m) : RingPoint X R :=
  ⟨Spec.map (CommRingCat.ofHom (truncArcEvalZero R m).toRingHom) ≫ φ.val, by
    rw [Category.assoc, φ.property, ← Spec.map_comp]
    congr 1
    ext r
    change (truncArcEvalZero R m) (algebraMap R (TruncArcRing R m) (algebraMap ℝ R r)) =
      algebraMap ℝ R r
    exact (truncArcEvalZero R m).commutes (algebraMap ℝ R r)⟩

/-- Value `f(φ) ∈ R[t]/t^{m+1}` of `g.f` on an `R`-valued truncated arc `φ`. -/
def evalTruncatedArcR (g : SmoothGerm) {R : Type} [CommRing R] [Algebra ℝ R] {m : ℕ+}
    (φ : TruncatedArcR g.X R m) : TruncArcRing R m :=
  affineRingPointEquiv (affineLine ℝ) (TruncArcRing R m) (truncatedArcRMap g.f φ)
    (Variety.RealPointComparison.affineSpaceCoordEquiv ℝ 1 (MvPolynomial.X 0))

/-- `R`-valued scheme-theoretic truncated arcs on a smooth real germ `g` with
`f(φ) ≡ ε t^m mod t^{m+1}` and `φ(0) = z`. -/
def SchemeTruncatedArcsR (g : SmoothGerm) (R : Type) [CommRing R] [Algebra ℝ R]
    (m : ℕ+) (ε : ℝ) : Type :=
  {φ : TruncatedArcR g.X R m //
    evalTruncatedArcR g φ = algebraMap ℝ (TruncArcRing R m) ε * (truncArcVar R m) ^ (m : ℕ) ∧
    truncatedArcROrigin φ = realPointToRingPoint R g.z}

/-- Every prime ideal of `R[t]/t^{m+1}` is the pullback of a prime ideal of `R` along `t ↦ 0`,
so the entire topological range of any `R`-valued truncated arc centered at `z` lies in every
Zariski open neighborhood `V` of `z`. -/
theorem truncatedArcR_range_subset_open {X : Variety.Object ℝ} {z : Variety.Point X}
    {V : X.scheme.Opens} (hzV : z.val.base (default : PrimeSpectrum ℝ) ∈ V)
    {R : Type} [CommRing R] [Algebra ℝ R] {m : ℕ+}
    (φ : TruncatedArcR X R m) (h0 : truncatedArcROrigin φ = realPointToRingPoint R z) :
    Set.range φ.val.base ⊆ (V : Set X.scheme) := by
  rintro _ ⟨𝔭, rfl⟩
  let ι : R →+* TruncArcRing R m := algebraMap R (TruncArcRing R m)
  let ev0 : TruncArcRing R m →+* R := (truncArcEvalZero R m).toRingHom
  let 𝔮 : PrimeSpectrum R := ⟨Ideal.comap ι 𝔭.asIdeal, Ideal.comap_isPrime ι 𝔭.asIdeal⟩
  have ht_mem : truncArcVar R m ∈ 𝔭.asIdeal := by
    apply 𝔭.isPrime.mem_of_pow_mem ((m : ℕ) + 1)
    rw [Jets.truncArcVar_pow_succ]
    exact 𝔭.asIdeal.zero_mem
  have hspec_eq : (Spec.map (CommRingCat.ofHom ev0)).base 𝔮 = 𝔭 := by
    apply PrimeSpectrum.ext
    ext x
    change ι (ev0 x) ∈ 𝔭.asIdeal ↔ x ∈ 𝔭.asIdeal
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hdiff : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ ((m : ℕ) + 1)}) p -
        ι (ev0 (Ideal.Quotient.mk _ p)) =
        truncArcVar R m * Ideal.Quotient.mk _ (Polynomial.divX p) := by
      have hdiv : Polynomial.X * Polynomial.divX p + Polynomial.C (p.coeff 0) = p :=
        Polynomial.X_mul_divX_add p
      have hsub : p - Polynomial.C (p.coeff 0) = Polynomial.X * Polynomial.divX p :=
        sub_eq_of_eq_add hdiv.symm
      have hev : ev0 (Ideal.Quotient.mk _ p) = p.coeff 0 := Jets.truncArcEvalZero_mk R m p
      rw [hev]
      change Ideal.Quotient.mk _ p - Ideal.Quotient.mk _ (Polynomial.C (p.coeff 0)) =
        Ideal.Quotient.mk _ Polynomial.X * Ideal.Quotient.mk _ (Polynomial.divX p)
      rw [← map_sub, ← map_mul, hsub]
    have hdiff_mem :
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ ((m : ℕ) + 1)}) p -
          ι (ev0 (Ideal.Quotient.mk _ p)) ∈ 𝔭.asIdeal := by
      rw [hdiff]
      exact 𝔭.asIdeal.mul_mem_right _ ht_mem
    constructor
    · intro hι
      have hadd := 𝔭.asIdeal.add_mem hdiff_mem hι
      simpa only [sub_add_cancel] using hadd
    · intro hx
      have hsub := 𝔭.asIdeal.sub_mem hx hdiff_mem
      simpa only [sub_sub_cancel] using hsub
  rw [← hspec_eq]
  have hcomp : φ.val.base ((Spec.map (CommRingCat.ofHom ev0)).base 𝔮) =
      (truncatedArcROrigin φ).val.base 𝔮 := rfl
  rw [hcomp, h0]
  change z.val.base ((Spec.map (CommRingCat.ofHom (algebraMap ℝ R))).base 𝔮) ∈ V
  have huniq :
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ R))).base 𝔮 = (default : PrimeSpectrum ℝ) :=
    Subsingleton.elim _ _
  rw [huniq]
  exact hzV

/-- Lift an `R`-valued truncated arc centered at `z` into the affine neighborhood `W` of a
certified chart `PresentsGerm g C`. -/
def liftTruncatedArcRToOpen {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {R : Type} [CommRing R] [Algebra ℝ R] {m : ℕ+} {ε : ℝ}
    (φ : SchemeTruncatedArcsR g R m ε) :
    TruncatedArcR (Variety.openObject g.X hP.openNeigh) R m :=
  letI : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let hsub : Set.range φ.val.val.base ⊆
      Set.range (Variety.openInclusion g.X hP.openNeigh).hom := by
    rw [Variety.openInclusion_range]
    exact truncatedArcR_range_subset_open hP.mem_open φ.val φ.property.2
  ⟨IsOpenImmersion.lift (Variety.openInclusion g.X hP.openNeigh).hom φ.val.val hsub, by
    change IsOpenImmersion.lift (Variety.openInclusion g.X hP.openNeigh).hom φ.val.val hsub ≫
        (Variety.openInclusion g.X hP.openNeigh).hom ≫ g.X.toBase = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact φ.val.property⟩

theorem liftTruncatedArcRToOpen_fac {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {R : Type} [CommRing R] [Algebra ℝ R] {m : ℕ+} {ε : ℝ}
    (φ : SchemeTruncatedArcsR g R m ε) :
    (liftTruncatedArcRToOpen hP φ).val ≫ (Variety.openInclusion g.X hP.openNeigh).hom =
      φ.val.val := by
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  exact IsOpenImmersion.lift_fac _ _ _

/-- Construct the `ℝ`-algebra homomorphism `Γ(W, ⊤) →ₐ[ℝ] R[t]/(t^{m+1})` associated to a jet
tuple `a` over an arbitrary commutative `ℝ`-algebra `R`. -/
def jetToAlgHomR {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {R : Type} [CommRing R] [Algebra ℝ R] {m : ℕ+} {ε : ℝ}
    (a : {a : JetTuple R C.ambient m // IsJetAt C m ε a}) :
    Γ((Variety.openObject g.X hP.openNeigh).scheme, ⊤) →ₐ[ℝ] TruncArcRing R m :=
  let yT : Fin C.ambient → TruncArcRing R m :=
    fun i => Ideal.Quotient.mk _ (jetArcPoly a.val i)
  have hF_T : ∀ j, MvPolynomial.aeval (R := ℝ) yT (C.F j) = 0 := by
    intro j
    rw [Jets.aeval_truncArc_eq]
    apply Jets.truncArcRing_ext
    intro l
    rw [Jets.truncArcCoeff_mk, show (0 : TruncArcRing R m) = Ideal.Quotient.mk _ 0 from rfl,
      Jets.truncArcCoeff_mk, Polynomial.coeff_zero]
    exact a.property.2.1 j l
  have hker_le : RingHom.ker hP.coordMap.toRingHom ≤
      RingHom.ker (MvPolynomial.aeval (R := ℝ) yT).toRingHom := by
    rw [hP.coordMap_ker, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hF_T j
  { toRingHom :=
      hP.coordMap.toRingHom.liftOfSurjective hP.coordMap_surjective
        ⟨(MvPolynomial.aeval (R := ℝ) yT).toRingHom, hker_le⟩
    commutes' := fun r => by
      have h1 : hP.coordMap.toRingHom (MvPolynomial.C r) =
          algebraMap ℝ Γ((Variety.openObject g.X hP.openNeigh).scheme, ⊤) r :=
        hP.coordMap.commutes r
      rw [← h1]
      change (hP.coordMap.toRingHom.liftOfSurjective hP.coordMap_surjective
          ⟨(MvPolynomial.aeval (R := ℝ) yT).toRingHom, hker_le⟩)
        (hP.coordMap.toRingHom (MvPolynomial.C r)) = algebraMap ℝ (TruncArcRing R m) r
      rw [RingHom.liftOfSurjective_comp_apply]
      exact MvPolynomial.aeval_C yT r }

theorem jetToAlgHomR_coord {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {R : Type} [CommRing R] [Algebra ℝ R] {m : ℕ+} {ε : ℝ}
    (a : {a : JetTuple R C.ambient m // IsJetAt C m ε a})
    (p : MvPolynomial (Fin C.ambient) ℝ) :
    jetToAlgHomR hP a (hP.coordMap p) = Ideal.Quotient.mk _ (evalJetPoly p a.val) := by
  change (hP.coordMap.toRingHom.liftOfSurjective hP.coordMap_surjective _)
      (hP.coordMap.toRingHom p) = _
  rw [RingHom.liftOfSurjective_comp_apply]
  exact Jets.aeval_truncArc_eq p a.val

/-- Canonical bijection between `R`-valued scheme truncated arcs on `g` and chart jet tuples over
any commutative `ℝ`-algebra `R`. -/
def schemeTruncatedArcsREquiv {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (ε : ℝ) :
    SchemeTruncatedArcsR g R m ε ≃ {a : JetTuple R C.ambient m // IsJetAt C m ε a} :=
  let W := Variety.openObject g.X hP.openNeigh
  letI : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  letI : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let ev0Alg : TruncArcRing R m →ₐ[ℝ] R := (truncArcEvalZero R m).restrictScalars ℝ
  let zWR : RingPoint W ℝ :=
    ⟨hP.pointInOpen.val, by rw [hP.pointInOpen.property]; exact (Spec.map_id _).symm⟩
  let toJet (φ : SchemeTruncatedArcsR g R m ε) :
      {a : JetTuple R C.ambient m // IsJetAt C m ε a} :=
    let α : Γ(W.scheme, ⊤) →ₐ[ℝ] TruncArcRing R m :=
      affineRingPointEquiv W (TruncArcRing R m) (liftTruncatedArcRToOpen hP φ)
    let a : JetTuple R C.ambient m :=
      fun i k => Jets.truncArcCoeff R m k (α (hP.coordMap (MvPolynomial.X i)))
    have hcomp_eval : ∀ p : MvPolynomial (Fin C.ambient) ℝ,
        α (hP.coordMap p) = Ideal.Quotient.mk _ (evalJetPoly p a) := by
      intro p
      have hα_eq : α.comp hP.coordMap =
          MvPolynomial.aeval (R := ℝ) (fun i => Ideal.Quotient.mk _ (jetArcPoly a i)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        exact Jets.truncArcRing_eq_mk_sum R m (α (hP.coordMap (MvPolynomial.X i)))
      rw [← AlgHom.comp_apply, hα_eq, Jets.aeval_truncArc_eq]
    have ha0 : ∀ i : Fin C.ambient, a i 0 = 0 := by
      intro i
      dsimp only [a]
      rw [Jets.truncArcCoeff_zero]
      have hredW : truncatedArcROrigin (liftTruncatedArcRToOpen hP φ) =
          realPointToRingPoint R hP.pointInOpen := by
        apply Subtype.ext
        apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
        change (Spec.map (CommRingCat.ofHom (truncArcEvalZero R m).toRingHom) ≫
            (liftTruncatedArcRToOpen hP φ).val) ≫ (Variety.openInclusion g.X hP.openNeigh).hom =
          (Spec.map (CommRingCat.ofHom (algebraMap ℝ R)) ≫ hP.pointInOpen.val) ≫
            (Variety.openInclusion g.X hP.openNeigh).hom
        have hpt : hP.pointInOpen.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom = g.z.val :=
          congrArg Subtype.val hP.pointInOpen_map
        rw [Category.assoc, liftTruncatedArcRToOpen_fac, Category.assoc, hpt]
        exact congrArg Subtype.val φ.property.2
      have hbc := affineRingPointEquiv_baseChange W ev0Alg (liftTruncatedArcRToOpen hP φ)
      have hbc_z := affineRingPointEquiv_baseChange W (Algebra.ofId ℝ R) zWR
      have heq_alg : ev0Alg.comp α =
          (Algebra.ofId ℝ R).comp (Variety.RealPointComparison.affinePointEquiv W hP.pointInOpen) := by
        rw [← hbc]
        have hl :
            (⟨Spec.map (CommRingCat.ofHom ev0Alg.toRingHom) ≫
                (liftTruncatedArcRToOpen hP φ).val, _⟩ : RingPoint W R) =
            (⟨Spec.map (CommRingCat.ofHom (Algebra.ofId ℝ R).toRingHom) ≫ zWR.val, _⟩ :
              RingPoint W R) := hredW
        rw [hl, hbc_z]
        rfl
      have hval := AlgHom.congr_fun heq_alg (hP.coordMap (MvPolynomial.X i))
      simp only [AlgHom.comp_apply, Algebra.ofId_apply] at hval
      rw [hP.point_at_origin, MvPolynomial.constantCoeff_X, map_zero] at hval
      exact hval
    have haF : ∀ j (l : Fin ((m : ℕ) + 1)), (evalJetPoly (C.F j) a).coeff (l : ℕ) = 0 := by
      intro j l
      have h0 : hP.coordMap (C.F j) = 0 := by
        have hmem : C.F j ∈ RingHom.ker hP.coordMap.toRingHom := by
          rw [hP.coordMap_ker]
          exact Ideal.subset_span ⟨j, rfl⟩
        exact hmem
      have hmk : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ ((m : ℕ) + 1)})
          (evalJetPoly (C.F j) a) = 0 := by
        rw [← hcomp_eval (C.F j), h0, map_zero]
      have hc := congrArg (Jets.truncArcCoeff R m l) hmk
      rw [Jets.truncArcCoeff_mk, show (0 : TruncArcRing R m) = Ideal.Quotient.mk _ 0 from rfl,
        Jets.truncArcCoeff_mk, Polynomial.coeff_zero] at hc
      exact hc
    have haf : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ ((m : ℕ) + 1)})
        (evalJetPoly C.f a) =
        algebraMap ℝ (TruncArcRing R m) ε * (truncArcVar R m) ^ (m : ℕ) := by
      rw [← hcomp_eval C.f, hP.f_presented]
      have hfac : truncatedArcRMap g.f φ.val =
          truncatedArcRMap (g.f.comp (Variety.openInclusion g.X hP.openNeigh))
            (liftTruncatedArcRToOpen hP φ) := by
        apply Subtype.ext
        change φ.val.val ≫ g.f.hom =
          (liftTruncatedArcRToOpen hP φ).val ≫
            (Variety.openInclusion g.X hP.openNeigh).hom ≫ g.f.hom
        rw [← Category.assoc, liftTruncatedArcRToOpen_fac]
      have heval := φ.property.1
      rw [evalTruncatedArcR, hfac] at heval
      rw [show truncatedArcRMap (g.f.comp (Variety.openInclusion g.X hP.openNeigh))
            (liftTruncatedArcRToOpen hP φ) =
          ⟨(liftTruncatedArcRToOpen hP φ).val ≫
            (g.f.comp (Variety.openInclusion g.X hP.openNeigh)).hom, _⟩ from rfl,
        affineRingPointEquiv_map (TruncArcRing R m)
          (g.f.comp (Variety.openInclusion g.X hP.openNeigh))
          (liftTruncatedArcRToOpen hP φ)] at heval
      exact heval
    have haf_rhs : algebraMap ℝ (TruncArcRing R m) ε * (truncArcVar R m) ^ (m : ℕ) =
        Ideal.Quotient.mk _ (Polynomial.C (algebraMap ℝ R ε) * Polynomial.X ^ (m : ℕ)) := by
      rw [map_mul, map_pow]
      rfl
    have haf_low : ∀ l : Fin (m : ℕ), (evalJetPoly C.f a).coeff (l : ℕ) = 0 := by
      intro l
      let l' : Fin ((m : ℕ) + 1) := ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩
      have hc := congrArg (Jets.truncArcCoeff R m l') (haf.trans haf_rhs)
      simp only [Jets.truncArcCoeff_mk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      have hne : (l' : ℕ) ≠ (m : ℕ) := Nat.ne_of_lt l.isLt
      simpa [hne] using hc
    have haf_top : (evalJetPoly C.f a).coeff (m : ℕ) = algebraMap ℝ R ε := by
      let m' : Fin ((m : ℕ) + 1) := ⟨m.val, Nat.lt_succ_self (m : ℕ)⟩
      have hc := congrArg (Jets.truncArcCoeff R m m') (haf.trans haf_rhs)
      simp only [Jets.truncArcCoeff_mk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        m', ↓reduceIte, mul_one] at hc
      exact hc
    ⟨a, ha0, haF, haf_low, haf_top⟩
  let fromJet (a : {a : JetTuple R C.ambient m // IsJetAt C m ε a}) :
      SchemeTruncatedArcsR g R m ε :=
    let α : Γ(W.scheme, ⊤) →ₐ[ℝ] TruncArcRing R m := jetToAlgHomR hP a
    let φW : TruncatedArcR W R m := (affineRingPointEquiv W (TruncArcRing R m)).symm α
    let φX : TruncatedArcR g.X R m :=
      truncatedArcRMap (Variety.openInclusion g.X hP.openNeigh) φW
    have hφX_f : evalTruncatedArcR g φX =
        algebraMap ℝ (TruncArcRing R m) ε * (truncArcVar R m) ^ (m : ℕ) := by
      have hfac : truncatedArcRMap g.f φX =
          truncatedArcRMap (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) φW := by
        apply Subtype.ext
        change (φW.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom) ≫ g.f.hom =
          φW.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom ≫ g.f.hom
        rw [Category.assoc]
      rw [evalTruncatedArcR, hfac]
      rw [show truncatedArcRMap (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) φW =
          ⟨φW.val ≫ (g.f.comp (Variety.openInclusion g.X hP.openNeigh)).hom, _⟩ from rfl,
        affineRingPointEquiv_map (TruncArcRing R m)
          (g.f.comp (Variety.openInclusion g.X hP.openNeigh)) φW,
        AlgHom.comp_apply, ← hP.f_presented,
        (affineRingPointEquiv W (TruncArcRing R m)).apply_symm_apply,
        jetToAlgHomR_coord hP a C.f]
      apply Jets.truncArcRing_ext
      intro l
      have hrhs : algebraMap ℝ (TruncArcRing R m) ε * (truncArcVar R m) ^ (m : ℕ) =
          Ideal.Quotient.mk _ (Polynomial.C (algebraMap ℝ R ε) * Polynomial.X ^ (m : ℕ)) := by
        rw [map_mul, map_pow]
        rfl
      rw [hrhs, Jets.truncArcCoeff_mk, Jets.truncArcCoeff_mk, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hlm : (l : ℕ) = (m : ℕ)
      · simp only [hlm, ↓reduceIte, mul_one]
        exact a.property.2.2.2
      · simp only [hlm, ↓reduceIte, mul_zero]
        have hlt : (l : ℕ) < (m : ℕ) := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp l.isLt) hlm
        exact a.property.2.2.1 ⟨l.val, hlt⟩
    have hφX_0 : truncatedArcROrigin φX = realPointToRingPoint R g.z := by
      have hredW : truncatedArcROrigin φW = realPointToRingPoint R hP.pointInOpen := by
        apply (affineRingPointEquiv W R).injective
        have hbc := affineRingPointEquiv_baseChange W ev0Alg φW
        have hbc_z := affineRingPointEquiv_baseChange W (Algebra.ofId ℝ R) zWR
        have hφW_eq : affineRingPointEquiv W (TruncArcRing R m) φW = α :=
          (affineRingPointEquiv W (TruncArcRing R m)).apply_symm_apply α
        apply AlgHom.ext
        intro s
        obtain ⟨p, rfl⟩ := hP.coordMap_surjective s
        have hL := AlgHom.congr_fun hbc (hP.coordMap p)
        have hR := AlgHom.congr_fun hbc_z (hP.coordMap p)
        change affineRingPointEquiv W R
            ⟨Spec.map (CommRingCat.ofHom ev0Alg.toRingHom) ≫ φW.val, _⟩ (hP.coordMap p) =
          affineRingPointEquiv W R
            ⟨Spec.map (CommRingCat.ofHom (Algebra.ofId ℝ R).toRingHom) ≫ zWR.val, _⟩ (hP.coordMap p)
        rw [hL, hR, AlgHom.comp_apply, AlgHom.comp_apply, hφW_eq, jetToAlgHomR_coord hP a p]
        change truncArcEvalZero R m (Ideal.Quotient.mk _ (evalJetPoly p a.val)) =
          algebraMap ℝ R
            (Variety.RealPointComparison.affinePointEquiv W hP.pointInOpen (hP.coordMap p))
        rw [Jets.truncArcEvalZero_mk, hP.point_at_origin]
        have hzero : (evalJetPoly p a.val).coeff 0 = algebraMap ℝ R (MvPolynomial.constantCoeff p) := by
          rw [Polynomial.coeff_zero_eq_eval_zero, evalJetPoly]
          have hev := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (0 : R))
            (Polynomial.C.comp (algebraMap ℝ R)) (jetArcPoly a.val) p
          change Polynomial.evalRingHom (0 : R)
            (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ R)) (jetArcPoly a.val) p) = _
          rw [hev]
          have h0 : Polynomial.evalRingHom (0 : R) ∘ jetArcPoly a.val = 0 := by
            funext i
            change (jetArcPoly a.val i).eval 0 = 0
            rw [← Polynomial.coeff_zero_eq_eval_zero, Jets.jetArcPoly_coeff]
            simp [a.property.1 i]
          have hc : (Polynomial.evalRingHom (0 : R)).comp (Polynomial.C.comp (algebraMap ℝ R)) =
              algebraMap ℝ R := by
            ext r
            simp
          rw [h0, hc, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_zero_apply]
        exact hzero
      apply Subtype.ext
      change (Spec.map (CommRingCat.ofHom (truncArcEvalZero R m).toRingHom) ≫
          (φW.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℝ R)) ≫ g.z.val
      have hpt : hP.pointInOpen.val ≫ (Variety.openInclusion g.X hP.openNeigh).hom = g.z.val :=
        congrArg Subtype.val hP.pointInOpen_map
      rw [← Category.assoc, ← hpt, ← Category.assoc]
      exact congrArg (fun x => x ≫ (Variety.openInclusion g.X hP.openNeigh).hom)
        (congrArg Subtype.val hredW)
    ⟨φX, hφX_f, hφX_0⟩
  { toFun := toJet
    invFun := fromJet
    left_inv := fun φ => by
      apply Subtype.ext
      apply Subtype.ext
      have hlift : (affineRingPointEquiv W (TruncArcRing R m)).symm (jetToAlgHomR hP (toJet φ)) =
          liftTruncatedArcRToOpen hP φ := by
        apply (affineRingPointEquiv W (TruncArcRing R m)).injective
        rw [(affineRingPointEquiv W (TruncArcRing R m)).apply_symm_apply]
        apply AlgHom.ext
        intro s
        obtain ⟨p, rfl⟩ := hP.coordMap_surjective s
        rw [jetToAlgHomR_coord hP (toJet φ) p]
        symm
        let α := affineRingPointEquiv W (TruncArcRing R m) (liftTruncatedArcRToOpen hP φ)
        have hα_eq : α.comp hP.coordMap =
            MvPolynomial.aeval (R := ℝ) (fun i => Ideal.Quotient.mk _ (jetArcPoly (toJet φ).val i)) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
          exact Jets.truncArcRing_eq_mk_sum R m (α (hP.coordMap (MvPolynomial.X i)))
        change α (hP.coordMap p) = _
        rw [← AlgHom.comp_apply, hα_eq, Jets.aeval_truncArc_eq]
      change ((affineRingPointEquiv W (TruncArcRing R m)).symm (jetToAlgHomR hP (toJet φ))).val ≫
          (Variety.openInclusion g.X hP.openNeigh).hom = φ.val.val
      rw [hlift, liftTruncatedArcRToOpen_fac]
    right_inv := fun a => by
      apply Subtype.ext
      funext i k
      let φW : TruncatedArcR W R m :=
        (affineRingPointEquiv W (TruncArcRing R m)).symm (jetToAlgHomR hP a)
      have hlift : liftTruncatedArcRToOpen hP (fromJet a) = φW := by
        apply Subtype.ext
        apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
        rw [liftTruncatedArcRToOpen_fac]
        rfl
      change Jets.truncArcCoeff R m k
          (affineRingPointEquiv W (TruncArcRing R m)
            (liftTruncatedArcRToOpen hP (fromJet a)) (hP.coordMap (MvPolynomial.X i))) = a.val i k
      rw [hlift, (affineRingPointEquiv W (TruncArcRing R m)).apply_symm_apply,
        jetToAlgHomR_coord hP a (MvPolynomial.X i)]
      have hX : evalJetPoly (MvPolynomial.X i) a.val = jetArcPoly a.val i := by
        simp [evalJetPoly]
      rw [hX, Jets.truncArcCoeff_mk, Jets.jetArcPoly_coeff_fin] }

/-! #### 2. Base-change and scaling functoriality of `SchemeTruncatedArcsR` -/

/-- Functorial map `R[t]/t^{m+1} →ₐ[ℝ] S[t]/t^{m+1}` induced by an `ℝ`-algebra hom `α : R →ₐ[ℝ] S`. -/
def truncArcRingMap {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (m : ℕ+) (α : R →ₐ[ℝ] S) : TruncArcRing R m →ₐ[ℝ] TruncArcRing S m :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial R) ^ ((m : ℕ) + 1)})
    ((Ideal.Quotient.mkₐ ℝ (Ideal.span {(Polynomial.X : Polynomial S) ^ ((m : ℕ) + 1)})).comp
      (Polynomial.mapAlgHom α))
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      change Ideal.Quotient.mk _ (Polynomial.map α.toRingHom (Polynomial.X ^ ((m : ℕ) + 1) * q)) = 0
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

theorem truncArcRingMap_mk {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (m : ℕ+) (α : R →ₐ[ℝ] S) (p : Polynomial R) :
    truncArcRingMap m α (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (Polynomial.map α.toRingHom p) :=
  rfl

theorem truncArcCoeff_map {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (m : ℕ+) (α : R →ₐ[ℝ] S) (r : TruncArcRing R m) (k : Fin ((m : ℕ) + 1)) :
    Jets.truncArcCoeff S m k (truncArcRingMap m α r) = α (Jets.truncArcCoeff R m k r) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [truncArcRingMap_mk, Jets.truncArcCoeff_mk, Jets.truncArcCoeff_mk, Polynomial.coeff_map]
  rfl

theorem truncArcEvalZero_map {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (m : ℕ+) (α : R →ₐ[ℝ] S) (r : TruncArcRing R m) :
    truncArcEvalZero S m (truncArcRingMap m α r) = α (truncArcEvalZero R m r) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [truncArcRingMap_mk, Jets.truncArcEvalZero_mk, Jets.truncArcEvalZero_mk, Polynomial.coeff_map]
  rfl

theorem truncArcRingMap_var {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (m : ℕ+) (α : R →ₐ[ℝ] S) :
    truncArcRingMap m α (truncArcVar R m) = truncArcVar S m := by
  change Ideal.Quotient.mk _ (Polynomial.map α.toRingHom Polynomial.X) = _
  rw [Polynomial.map_X]
  rfl

/-- Base-change pushforward of `R`-valued scheme truncated arcs along `α : R →ₐ[ℝ] S`. -/
def schemeTruncatedArcRMap (g : SmoothGerm) {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℝ R] [Algebra ℝ S] (m : ℕ+) (ε : ℝ) (α : R →ₐ[ℝ] S)
    (φ : SchemeTruncatedArcsR g R m ε) : SchemeTruncatedArcsR g S m ε :=
  let mAlg := truncArcRingMap m α
  let ψ : TruncatedArcR g.X S m :=
    ⟨Spec.map (CommRingCat.ofHom mAlg.toRingHom) ≫ φ.val.val, by
      rw [Category.assoc, φ.val.property, ← Spec.map_comp]
      congr 1
      ext r
      exact mAlg.commutes r⟩
  ⟨ψ, by
    constructor
    · rw [evalTruncatedArcR]
      have hmap : truncatedArcRMap g.f ψ =
          ⟨Spec.map (CommRingCat.ofHom mAlg.toRingHom) ≫ (truncatedArcRMap g.f φ.val).val, by
            rw [Category.assoc, (truncatedArcRMap g.f φ.val).property, ← Spec.map_comp]
            congr 1
            ext r
            exact mAlg.commutes r⟩ := by
        apply Subtype.ext
        change (Spec.map (CommRingCat.ofHom mAlg.toRingHom) ≫ φ.val.val) ≫ g.f.hom =
          Spec.map (CommRingCat.ofHom mAlg.toRingHom) ≫ φ.val.val ≫ g.f.hom
        rw [Category.assoc]
      rw [hmap, affineRingPointEquiv_baseChange (affineLine ℝ) mAlg (truncatedArcRMap g.f φ.val),
        AlgHom.comp_apply]
      change mAlg (evalTruncatedArcR g φ.val) = _
      rw [φ.property.1, map_mul, map_pow, mAlg.commutes ε, truncArcRingMap_var]
    · apply Subtype.ext
      change Spec.map (CommRingCat.ofHom (truncArcEvalZero S m).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom mAlg.toRingHom) ≫ φ.val.val) =
        Spec.map (CommRingCat.ofHom (algebraMap ℝ S)) ≫ g.z.val
      have hcomm :
          CommRingCat.ofHom mAlg.toRingHom ≫
              CommRingCat.ofHom (truncArcEvalZero S m).toRingHom =
            CommRingCat.ofHom (truncArcEvalZero R m).toRingHom ≫
              CommRingCat.ofHom α.toRingHom := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        exact truncArcEvalZero_map m α r
      rw [← Category.assoc, ← Spec.map_comp, hcomm, Spec.map_comp, Category.assoc]
      have h0 : Spec.map (CommRingCat.ofHom (truncArcEvalZero R m).toRingHom) ≫ φ.val.val =
          Spec.map (CommRingCat.ofHom (algebraMap ℝ R)) ≫ g.z.val :=
        congrArg Subtype.val φ.property.2
      rw [h0, ← Category.assoc, ← Spec.map_comp]
      congr 1
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact α.commutes r⟩

/-- Naturality of `schemeTruncatedArcsREquiv` with respect to `α : R →ₐ[ℝ] S`. -/
theorem schemeTruncatedArcsREquiv_map {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (m : ℕ+) (ε : ℝ) (α : R →ₐ[ℝ] S) (φ : SchemeTruncatedArcsR g R m ε) :
    (schemeTruncatedArcsREquiv hP S m ε (schemeTruncatedArcRMap g m ε α φ)).val =
      fun i k => α ((schemeTruncatedArcsREquiv hP R m ε φ).val i k) := by
  let W := Variety.openObject g.X hP.openNeigh
  let _ : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let mAlg := truncArcRingMap m α
  have hlift : liftTruncatedArcRToOpen hP (schemeTruncatedArcRMap g m ε α φ) =
      ⟨Spec.map (CommRingCat.ofHom mAlg.toRingHom) ≫ (liftTruncatedArcRToOpen hP φ).val, by
        rw [Category.assoc, (liftTruncatedArcRToOpen hP φ).property, ← Spec.map_comp]
        congr 1
        ext r
        exact mAlg.commutes r⟩ := by
    apply Subtype.ext
    apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
    rw [liftTruncatedArcRToOpen_fac, Category.assoc, liftTruncatedArcRToOpen_fac]
    rfl
  funext i k
  change Jets.truncArcCoeff S m k
      (affineRingPointEquiv W (TruncArcRing S m)
        (liftTruncatedArcRToOpen hP (schemeTruncatedArcRMap g m ε α φ))
        (hP.coordMap (MvPolynomial.X i))) =
    α (Jets.truncArcCoeff R m k
      (affineRingPointEquiv W (TruncArcRing R m)
        (liftTruncatedArcRToOpen hP φ)
        (hP.coordMap (MvPolynomial.X i))))
  rw [hlift, affineRingPointEquiv_baseChange W mAlg (liftTruncatedArcRToOpen hP φ),
    AlgHom.comp_apply]
  exact truncArcCoeff_map m α _ k

/-- Scaling `ℝ`-algebra endomorphism `t ↦ lam * t` of `R[t]/t^{m+1}` for any `lam : R`. -/
def truncArcScaleHomR (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (lam : R) :
    TruncArcRing R m →ₐ[ℝ] TruncArcRing R m :=
  let sPoly : Polynomial R →ₐ[R] Polynomial R :=
    Polynomial.aeval (Polynomial.C lam * Polynomial.X)
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial R) ^ ((m : ℕ) + 1)})
    ((Ideal.Quotient.mkₐ ℝ (Ideal.span {(Polynomial.X : Polynomial R) ^ ((m : ℕ) + 1)})).comp
      (sPoly.restrictScalars ℝ))
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      change Ideal.Quotient.mk _ (sPoly (Polynomial.X ^ ((m : ℕ) + 1) * q)) = 0
      rw [map_mul, map_pow]
      have hX : sPoly Polynomial.X = Polynomial.C lam * Polynomial.X := by simp [sPoly]
      rw [hX, mul_pow, mul_assoc, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

theorem truncArcScaleHomR_mk (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (lam : R)
    (p : Polynomial R) :
    truncArcScaleHomR R m lam (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (Polynomial.aeval (Polynomial.C lam * Polynomial.X) p) :=
  rfl

theorem truncArcScaleHomR_var (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (lam : R) :
    truncArcScaleHomR R m lam (truncArcVar R m) =
      algebraMap R (TruncArcRing R m) lam * truncArcVar R m := by
  change Ideal.Quotient.mk _ (Polynomial.aeval (Polynomial.C lam * Polynomial.X) Polynomial.X) = _
  rw [Polynomial.aeval_X, map_mul]
  rfl

theorem truncArcCoeff_scaleR (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (lam : R)
    (r : TruncArcRing R m) (k : Fin ((m : ℕ) + 1)) :
    Jets.truncArcCoeff R m k (truncArcScaleHomR R m lam r) =
      lam ^ (k : ℕ) * Jets.truncArcCoeff R m k r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [truncArcScaleHomR_mk, Jets.truncArcCoeff_mk, Jets.truncArcCoeff_mk]
  have hcomp : Polynomial.aeval (Polynomial.C lam * Polynomial.X) p =
      p.comp (Polynomial.C lam * Polynomial.X) := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.aeval_C, Polynomial.C_comp]
      rfl
    | add p q hp hq =>
      rw [map_add, Polynomial.add_comp, hp, hq]
    | monomial n a _ =>
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      rfl
  rw [hcomp]
  exact Jets.coeff_comp_C_mul_X p lam (k : ℕ)

theorem truncArcEvalZero_scaleR (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (lam : R)
    (r : TruncArcRing R m) :
    truncArcEvalZero R m (truncArcScaleHomR R m lam r) = truncArcEvalZero R m r := by
  have h := truncArcCoeff_scaleR R m lam r 0
  rw [Jets.truncArcCoeff_zero, Jets.truncArcCoeff_zero] at h
  simpa using h

/-- Parameter scaling `t ↦ lam * t` (with `lam^m = 1`) on `SchemeTruncatedArcsR g R m ε`. -/
def schemeTruncatedArcRScale (g : SmoothGerm) (R : Type) [CommRing R] [Algebra ℝ R]
    (m : ℕ+) (ε : ℝ) (lam : R) (hlam : lam ^ (m : ℕ) = 1)
    (φ : SchemeTruncatedArcsR g R m ε) : SchemeTruncatedArcsR g R m ε :=
  let sAlg := truncArcScaleHomR R m lam
  let ψ : TruncatedArcR g.X R m :=
    ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val, by
      rw [Category.assoc, φ.val.property, ← Spec.map_comp]
      congr 1
      ext r
      exact sAlg.commutes r⟩
  ⟨ψ, by
    constructor
    · rw [evalTruncatedArcR]
      have hmap : truncatedArcRMap g.f ψ =
          ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ (truncatedArcRMap g.f φ.val).val, by
            rw [Category.assoc, (truncatedArcRMap g.f φ.val).property, ← Spec.map_comp]
            congr 1
            ext r
            exact sAlg.commutes r⟩ := by
        apply Subtype.ext
        change (Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val) ≫ g.f.hom =
          Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val ≫ g.f.hom
        rw [Category.assoc]
      rw [hmap, affineRingPointEquiv_baseChange (affineLine ℝ) sAlg (truncatedArcRMap g.f φ.val),
        AlgHom.comp_apply]
      change sAlg (evalTruncatedArcR g φ.val) = _
      rw [φ.property.1, map_mul, map_pow, sAlg.commutes ε, truncArcScaleHomR_var, mul_pow,
        ← map_pow, hlam, map_one, one_mul]
    · apply Subtype.ext
      change Spec.map (CommRingCat.ofHom (truncArcEvalZero R m).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ φ.val.val) =
        (realPointToRingPoint R g.z).val
      rw [← Category.assoc, ← Spec.map_comp]
      have hev : CommRingCat.ofHom sAlg.toRingHom ≫
          CommRingCat.ofHom (truncArcEvalZero R m).toRingHom =
          CommRingCat.ofHom (truncArcEvalZero R m).toRingHom := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        exact truncArcEvalZero_scaleR R m lam r
      rw [hev]
      exact congrArg Subtype.val φ.property.2⟩

/-- Scaling equivariance of `schemeTruncatedArcsREquiv`. -/
theorem schemeTruncatedArcsREquiv_scaleR {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) (R : Type) [CommRing R] [Algebra ℝ R]
    (m : ℕ+) (ε : ℝ) (lam : R) (hlam : lam ^ (m : ℕ) = 1)
    (φ : SchemeTruncatedArcsR g R m ε) :
    (schemeTruncatedArcsREquiv hP R m ε (schemeTruncatedArcRScale g R m ε lam hlam φ)).val =
      scaleJet lam (schemeTruncatedArcsREquiv hP R m ε φ).val := by
  let W := Variety.openObject g.X hP.openNeigh
  let _ : IsAffine W.scheme := Variety.openObject_isAffine g.X hP.openNeigh hP.isAffineOpen
  let _ : IsOpenImmersion (Variety.openInclusion g.X hP.openNeigh).hom :=
    Variety.openInclusion_isOpenImmersion g.X hP.openNeigh
  let sAlg := truncArcScaleHomR R m lam
  have hlift : liftTruncatedArcRToOpen hP (schemeTruncatedArcRScale g R m ε lam hlam φ) =
      ⟨Spec.map (CommRingCat.ofHom sAlg.toRingHom) ≫ (liftTruncatedArcRToOpen hP φ).val, by
        rw [Category.assoc, (liftTruncatedArcRToOpen hP φ).property, ← Spec.map_comp]
        congr 1
        ext r
        exact sAlg.commutes r⟩ := by
    apply Subtype.ext
    apply (IsOpenImmersion.mono (Variety.openInclusion g.X hP.openNeigh).hom).right_cancellation
    rw [liftTruncatedArcRToOpen_fac, Category.assoc, liftTruncatedArcRToOpen_fac]
    rfl
  funext i k
  change Jets.truncArcCoeff R m k
      (affineRingPointEquiv W (TruncArcRing R m)
        (liftTruncatedArcRToOpen hP (schemeTruncatedArcRScale g R m ε lam hlam φ))
        (hP.coordMap (MvPolynomial.X i))) =
    lam ^ (k : ℕ) * Jets.truncArcCoeff R m k
      (affineRingPointEquiv W (TruncArcRing R m)
        (liftTruncatedArcRToOpen hP φ)
        (hP.coordMap (MvPolynomial.X i)))
  rw [hlift, affineRingPointEquiv_baseChange W sAlg (liftTruncatedArcRToOpen hP φ),
    AlgHom.comp_apply]
  exact truncArcCoeff_scaleR R m lam _ k

/-! #### 3. Functorial chart-change bijection on jet tuples -/

/-- For two certified charts presenting the same smooth germ `g`, the induced bijection on
`R`-valued jet tuples, natural in `R` and equivariant under parameter scaling. -/
def chartJetChange {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂)
    (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (ε : ℝ) :
    {a : JetTuple R C₁.ambient m // IsJetAt C₁ m ε a} ≃
      {b : JetTuple R C₂.ambient m // IsJetAt C₂ m ε b} :=
  (schemeTruncatedArcsREquiv hP₁ R m ε).symm.trans (schemeTruncatedArcsREquiv hP₂ R m ε)

theorem chartJetChange_symm {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂)
    (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (ε : ℝ) :
    (chartJetChange hP₁ hP₂ R m ε).symm = chartJetChange hP₂ hP₁ R m ε :=
  rfl

/-- Naturality of `chartJetChange` under any `ℝ`-algebra homomorphism `α : R →ₐ[ℝ] S`. -/
theorem chartJetChange_map {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂)
    {R S : Type} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (m : ℕ+) (ε : ℝ) (α : R →ₐ[ℝ] S)
    (a : {a : JetTuple R C₁.ambient m // IsJetAt C₁ m ε a}) :
    (chartJetChange hP₁ hP₂ S m ε
        ⟨fun i k => α (a.val i k), Jets.isJetAt_map α a.property⟩).val =
      fun j k => α ((chartJetChange hP₁ hP₂ R m ε a).val j k) := by
  let φ := (schemeTruncatedArcsREquiv hP₁ R m ε).symm a
  have hφ : schemeTruncatedArcsREquiv hP₁ R m ε φ = a :=
    (schemeTruncatedArcsREquiv hP₁ R m ε).apply_symm_apply a
  have hmap1 : schemeTruncatedArcsREquiv hP₁ S m ε (schemeTruncatedArcRMap g m ε α φ) =
      ⟨fun i k => α (a.val i k), Jets.isJetAt_map α a.property⟩ := by
    apply Subtype.ext
    rw [schemeTruncatedArcsREquiv_map hP₁ m ε α φ, hφ]
  have hsymm :
      (schemeTruncatedArcsREquiv hP₁ S m ε).symm
          ⟨fun i k => α (a.val i k), Jets.isJetAt_map α a.property⟩ =
        schemeTruncatedArcRMap g m ε α φ := by
    rw [← hmap1, (schemeTruncatedArcsREquiv hP₁ S m ε).symm_apply_apply]
  change (schemeTruncatedArcsREquiv hP₂ S m ε
      ((schemeTruncatedArcsREquiv hP₁ S m ε).symm _)).val = _
  rw [hsymm, schemeTruncatedArcsREquiv_map hP₂ m ε α φ]
  rfl

/-- Equivariance of `chartJetChange` under parameter scaling `t ↦ lam * t` with `lam^m = 1`. -/
theorem chartJetChange_scale {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂)
    (R : Type) [CommRing R] [Algebra ℝ R] (m : ℕ+) (ε : ℝ)
    (lam : R) (hlam : lam ^ (m : ℕ) = 1)
    (a : {a : JetTuple R C₁.ambient m // IsJetAt C₁ m ε a}) :
    (chartJetChange hP₁ hP₂ R m ε
        ⟨scaleJet lam a.val, Jets.isJetAt_scale_of_pow_eq_one hlam a.property⟩).val =
      scaleJet lam (chartJetChange hP₁ hP₂ R m ε a).val := by
  let φ := (schemeTruncatedArcsREquiv hP₁ R m ε).symm a
  have hφ : schemeTruncatedArcsREquiv hP₁ R m ε φ = a :=
    (schemeTruncatedArcsREquiv hP₁ R m ε).apply_symm_apply a
  have hsc1 : schemeTruncatedArcsREquiv hP₁ R m ε (schemeTruncatedArcRScale g R m ε lam hlam φ) =
      ⟨scaleJet lam a.val, Jets.isJetAt_scale_of_pow_eq_one hlam a.property⟩ := by
    apply Subtype.ext
    rw [schemeTruncatedArcsREquiv_scaleR hP₁ R m ε lam hlam φ, hφ]
  have hsymm :
      (schemeTruncatedArcsREquiv hP₁ R m ε).symm
          ⟨scaleJet lam a.val, Jets.isJetAt_scale_of_pow_eq_one hlam a.property⟩ =
        schemeTruncatedArcRScale g R m ε lam hlam φ := by
    rw [← hsc1, (schemeTruncatedArcsREquiv hP₁ R m ε).symm_apply_apply]
  change (schemeTruncatedArcsREquiv hP₂ R m ε
      ((schemeTruncatedArcsREquiv hP₁ R m ε).symm _)).val = _
  rw [hsymm, schemeTruncatedArcsREquiv_scaleR hP₂ R m ε lam hlam φ]
  rfl

/-! #### 4. Universal jets and Yoneda isomorphisms on `jetCoordRingReal` and `jetCoordRingComplex` -/

/-- Universal real jet tuple in `jetCoordRingReal C m ε`. -/
def univRealJet (C : GermChart) (m : ℕ+) (ε : ℝ) :
    {a : JetTuple (jetCoordRingReal C m ε) C.ambient m // IsJetAt C m ε a} :=
  let a : JetTuple (jetCoordRingReal C m ε) C.ambient m :=
    fun i k => Ideal.Quotient.mk (jetIdealReal C m ε).radical
      (MvPolynomial.X (jetCoordEquiv C m (i, k)))
  have ha : IsJetAt C m ε a := by
    rw [← Jets.aeval_jetIdealReal_radical_eq_zero_iff C m ε a]
    intro p hp
    have hflat : jetTupleEquivFun (jetCoordRingReal C m ε) C m a =
        fun u => Ideal.Quotient.mk (jetIdealReal C m ε).radical (MvPolynomial.X u) := by
      funext u
      obtain ⟨⟨i, k⟩, rfl⟩ := (jetCoordEquiv C m).surjective u
      exact congrFun (congrFun ((jetTupleEquivFun _ C m).left_inv a) i) k
    have haeval : MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun (jetCoordRingReal C m ε) C m a) =
        Ideal.Quotient.mkₐ ℝ (jetIdealReal C m ε).radical := by
      apply MvPolynomial.algHom_ext
      intro u
      rw [MvPolynomial.aeval_X, hflat]
      rfl
    rw [haeval]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
  ⟨a, ha⟩

/-- Lift a jet tuple over any reduced `ℝ`-algebra `R` to an `ℝ`-algebra homomorphism
`jetCoordRingReal C m ε →ₐ[ℝ] R`. -/
def realJetToAlgHom (C : GermChart) (m : ℕ+) (ε : ℝ)
    {R : Type*} [CommRing R] [Algebra ℝ R] [IsReduced R]
    (a : {a : JetTuple R C.ambient m // IsJetAt C m ε a}) :
    jetCoordRingReal C m ε →ₐ[ℝ] R :=
  Ideal.Quotient.liftₐ (jetIdealReal C m ε).radical
    (MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun R C m a.val))
    (fun p hp => (Jets.aeval_jetIdealReal_radical_eq_zero_iff C m ε a.val).mpr a.property p hp)

@[simp]
theorem realJetToAlgHom_X (C : GermChart) (m : ℕ+) (ε : ℝ)
    {R : Type*} [CommRing R] [Algebra ℝ R] [IsReduced R]
    (a : {a : JetTuple R C.ambient m // IsJetAt C m ε a})
    (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) :
    realJetToAlgHom C m ε a
        (Ideal.Quotient.mk (jetIdealReal C m ε).radical
          (MvPolynomial.X (jetCoordEquiv C m (i, k)))) =
      a.val i k := by
  change MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun R C m a.val)
      (MvPolynomial.X (jetCoordEquiv C m (i, k))) = a.val i k
  rw [MvPolynomial.aeval_X]
  exact congrFun (congrFun ((jetTupleEquivFun R C m).left_inv a.val) i) k

/-- Chart-change `ℝ`-algebra homomorphism `jetCoordRingReal C₂ m ε →ₐ[ℝ] jetCoordRingReal C₁ m ε`. -/
def realChartAlgHom {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    jetCoordRingReal C₂ m ε →ₐ[ℝ] jetCoordRingReal C₁ m ε :=
  realJetToAlgHom C₂ m ε (chartJetChange hP₁ hP₂ (jetCoordRingReal C₁ m ε) m ε (univRealJet C₁ m ε))

theorem realChartAlgHom_X {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ)
    (j : Fin C₂.ambient) (k : Fin ((m : ℕ) + 1)) :
    realChartAlgHom hP₁ hP₂ m ε
        (Ideal.Quotient.mk (jetIdealReal C₂ m ε).radical
          (MvPolynomial.X (jetCoordEquiv C₂ m (j, k)))) =
      (chartJetChange hP₁ hP₂ (jetCoordRingReal C₁ m ε) m ε (univRealJet C₁ m ε)).val j k :=
  realJetToAlgHom_X C₂ m ε _ j k

theorem realChartAlgHom_comp {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    (realChartAlgHom hP₁ hP₂ m ε).comp (realChartAlgHom hP₂ hP₁ m ε) =
      AlgHom.id ℝ (jetCoordRingReal C₁ m ε) := by
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hmk : Ideal.Quotient.mk (jetIdealReal C₁ m ε).radical (MvPolynomial.C r) =
        algebraMap ℝ (jetCoordRingReal C₁ m ε) r := rfl
    rw [hmk, AlgHom.comp_apply, AlgHom.commutes, AlgHom.commutes, AlgHom.id_apply]
  | add p q hp hq =>
    have hmk : Ideal.Quotient.mk (jetIdealReal C₁ m ε).radical (p + q) =
        Ideal.Quotient.mk _ p + Ideal.Quotient.mk _ q := rfl
    rw [hmk, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p u hp =>
    have hmk : Ideal.Quotient.mk (jetIdealReal C₁ m ε).radical (p * MvPolynomial.X u) =
        Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (MvPolynomial.X u) := rfl
    rw [hmk, map_mul, map_mul, hp]
    congr 1
    obtain ⟨⟨i, k⟩, rfl⟩ := (jetCoordEquiv C₁ m).surjective u
    rw [AlgHom.comp_apply, AlgHom.id_apply, realChartAlgHom_X]
    change realChartAlgHom hP₁ hP₂ m ε
        ((chartJetChange hP₂ hP₁ (jetCoordRingReal C₂ m ε) m ε (univRealJet C₂ m ε)).val i k) =
      (univRealJet C₁ m ε).val i k
    have hnat := chartJetChange_map hP₂ hP₁ m ε (realChartAlgHom hP₁ hP₂ m ε) (univRealJet C₂ m ε)
    have hα : (⟨fun j l => realChartAlgHom hP₁ hP₂ m ε ((univRealJet C₂ m ε).val j l),
          Jets.isJetAt_map (realChartAlgHom hP₁ hP₂ m ε) (univRealJet C₂ m ε).property⟩ :
          {b : JetTuple (jetCoordRingReal C₁ m ε) C₂.ambient m // IsJetAt C₂ m ε b}) =
        chartJetChange hP₁ hP₂ (jetCoordRingReal C₁ m ε) m ε (univRealJet C₁ m ε) := by
      apply Subtype.ext
      funext j l
      exact realJetToAlgHom_X C₂ m ε _ j l
    have hnat_ik := congrFun (congrFun hnat i) k
    rw [hα] at hnat_ik
    rw [← hnat_ik]
    exact congrFun (congrFun (congrArg Subtype.val
      ((chartJetChange hP₁ hP₂ (jetCoordRingReal C₁ m ε) m ε).symm_apply_apply
        (univRealJet C₁ m ε))) i) k

/-- Chart-change `ℝ`-algebra isomorphism `jetCoordRingReal C₂ m ε ≃ₐ[ℝ] jetCoordRingReal C₁ m ε`. -/
def jetCoordRingRealChartEquiv {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    jetCoordRingReal C₂ m ε ≃ₐ[ℝ] jetCoordRingReal C₁ m ε :=
  AlgEquiv.ofAlgHom (realChartAlgHom hP₁ hP₂ m ε) (realChartAlgHom hP₂ hP₁ m ε)
    (realChartAlgHom_comp hP₁ hP₂ m ε) (realChartAlgHom_comp hP₂ hP₁ m ε)

/-- Generalization of `Jets.aeval_complex_jetIdealComplex_radical_eq_zero_iff` to any reduced
`ℂ`-algebra `R` (equipped with its restricted `ℝ`-algebra structure). -/
theorem aeval_jetIdealComplex_radical_eq_zero_iff {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℝ R] [IsScalarTower ℝ ℂ R] [IsReduced R]
    (C : GermChart) (m : ℕ+) (ε : ℝ) (a : JetTuple R C.ambient m) :
    (∀ g ∈ (jetIdealComplex C m ε).radical,
      MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun R C m a) g = 0) ↔ IsJetAt C m ε a := by
  have hbase :
      (∀ g ∈ jetIdealComplex C m ε,
        MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun R C m a) g = 0) ↔ IsJetAt C m ε a := by
    have hle :
        (∀ g ∈ jetIdealComplex C m ε,
          MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun R C m a) g = 0) ↔
          jetIdealComplex C m ε ≤
            RingHom.ker (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun R C m a)).toRingHom :=
      Iff.rfl
    rw [hle, jetIdealComplex, Ideal.map_le_iff_le_comap]
    have hcomp :
        RingHom.ker (MvPolynomial.aeval (R := ℝ) (jetTupleEquivFun R C m a)).toRingHom =
          Ideal.comap (MvPolynomial.map (algebraMap ℝ ℂ))
            (RingHom.ker (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun R C m a)).toRingHom) := by
      ext p
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have hsc : (algebraMap ℂ R).comp (algebraMap ℝ ℂ) = algebraMap ℝ R :=
        RingHom.ext fun r => (IsScalarTower.algebraMap_apply ℝ ℂ R r).symm
      rw [hsc]
    rw [← hcomp]
    exact Jets.aeval_jetIdealReal_eq_zero_iff C m ε a
  rw [← hbase]
  constructor
  · intro h g hg
    exact h g (Ideal.le_radical hg)
  · intro h g ⟨k, hk⟩
    apply IsReduced.eq_zero (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun R C m a) g)
    exact ⟨k, by rw [← map_pow, h _ hk]⟩

/-- Universal complex jet tuple in `jetCoordRingComplex C m ε`. -/
def univComplexJet (C : GermChart) (m : ℕ+) (ε : ℝ) :
    {a : JetTuple (jetCoordRingComplex C m ε) C.ambient m // IsJetAt C m ε a} :=
  let a : JetTuple (jetCoordRingComplex C m ε) C.ambient m :=
    fun i k => Ideal.Quotient.mk (jetIdealComplex C m ε).radical
      (MvPolynomial.X (jetCoordEquiv C m (i, k)))
  have ha : IsJetAt C m ε a := by
    rw [← aeval_jetIdealComplex_radical_eq_zero_iff C m ε a]
    intro p hp
    have hflat : jetTupleEquivFun (jetCoordRingComplex C m ε) C m a =
        fun u => Ideal.Quotient.mk (jetIdealComplex C m ε).radical (MvPolynomial.X u) := by
      funext u
      obtain ⟨⟨i, k⟩, rfl⟩ := (jetCoordEquiv C m).surjective u
      exact congrFun (congrFun ((jetTupleEquivFun _ C m).left_inv a) i) k
    have haeval : MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun (jetCoordRingComplex C m ε) C m a) =
        Ideal.Quotient.mkₐ ℂ (jetIdealComplex C m ε).radical := by
      apply MvPolynomial.algHom_ext
      intro u
      rw [MvPolynomial.aeval_X, hflat]
      rfl
    rw [haeval]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
  ⟨a, ha⟩

/-- Lift a jet tuple over any reduced `ℂ`-algebra `R` to a `ℂ`-algebra homomorphism
`jetCoordRingComplex C m ε →ₐ[ℂ] R`. -/
def complexJetToAlgHom (C : GermChart) (m : ℕ+) (ε : ℝ)
    {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℝ R] [IsScalarTower ℝ ℂ R] [IsReduced R]
    (a : {a : JetTuple R C.ambient m // IsJetAt C m ε a}) :
    jetCoordRingComplex C m ε →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ (jetIdealComplex C m ε).radical
    (MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun R C m a.val))
    (fun p hp => (aeval_jetIdealComplex_radical_eq_zero_iff C m ε a.val).mpr a.property p hp)

@[simp]
theorem complexJetToAlgHom_X (C : GermChart) (m : ℕ+) (ε : ℝ)
    {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℝ R] [IsScalarTower ℝ ℂ R] [IsReduced R]
    (a : {a : JetTuple R C.ambient m // IsJetAt C m ε a})
    (i : Fin C.ambient) (k : Fin ((m : ℕ) + 1)) :
    complexJetToAlgHom C m ε a
        (Ideal.Quotient.mk (jetIdealComplex C m ε).radical
          (MvPolynomial.X (jetCoordEquiv C m (i, k)))) =
      a.val i k := by
  change MvPolynomial.aeval (R := ℂ) (jetTupleEquivFun R C m a.val)
      (MvPolynomial.X (jetCoordEquiv C m (i, k))) = a.val i k
  rw [MvPolynomial.aeval_X]
  exact congrFun (congrFun ((jetTupleEquivFun R C m).left_inv a.val) i) k

/-- Chart-change `ℂ`-algebra homomorphism
`jetCoordRingComplex C₂ m ε →ₐ[ℂ] jetCoordRingComplex C₁ m ε`. -/
def complexChartAlgHom {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    jetCoordRingComplex C₂ m ε →ₐ[ℂ] jetCoordRingComplex C₁ m ε :=
  complexJetToAlgHom C₂ m ε
    (chartJetChange hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε (univComplexJet C₁ m ε))

theorem complexChartAlgHom_X {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ)
    (j : Fin C₂.ambient) (k : Fin ((m : ℕ) + 1)) :
    complexChartAlgHom hP₁ hP₂ m ε
        (Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical
          (MvPolynomial.X (jetCoordEquiv C₂ m (j, k)))) =
      (chartJetChange hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε (univComplexJet C₁ m ε)).val j k :=
  complexJetToAlgHom_X C₂ m ε _ j k

theorem complexChartAlgHom_comp {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    (complexChartAlgHom hP₁ hP₂ m ε).comp (complexChartAlgHom hP₂ hP₁ m ε) =
      AlgHom.id ℂ (jetCoordRingComplex C₁ m ε) := by
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C z =>
    have hmk : Ideal.Quotient.mk (jetIdealComplex C₁ m ε).radical (MvPolynomial.C z) =
        algebraMap ℂ (jetCoordRingComplex C₁ m ε) z := rfl
    rw [hmk, AlgHom.comp_apply, AlgHom.commutes, AlgHom.commutes, AlgHom.id_apply]
  | add p q hp hq =>
    have hmk : Ideal.Quotient.mk (jetIdealComplex C₁ m ε).radical (p + q) =
        Ideal.Quotient.mk _ p + Ideal.Quotient.mk _ q := rfl
    rw [hmk, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p u hp =>
    have hmk : Ideal.Quotient.mk (jetIdealComplex C₁ m ε).radical (p * MvPolynomial.X u) =
        Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (MvPolynomial.X u) := rfl
    rw [hmk, map_mul, map_mul, hp]
    congr 1
    obtain ⟨⟨i, k⟩, rfl⟩ := (jetCoordEquiv C₁ m).surjective u
    rw [AlgHom.comp_apply, AlgHom.id_apply, complexChartAlgHom_X]
    change complexChartAlgHom hP₁ hP₂ m ε
        ((chartJetChange hP₂ hP₁ (jetCoordRingComplex C₂ m ε) m ε (univComplexJet C₂ m ε)).val i k) =
      (univComplexJet C₁ m ε).val i k
    have hnat := chartJetChange_map hP₂ hP₁ m ε
      ((complexChartAlgHom hP₁ hP₂ m ε).restrictScalars ℝ) (univComplexJet C₂ m ε)
    have hα : (⟨fun j l => (complexChartAlgHom hP₁ hP₂ m ε).restrictScalars ℝ
          ((univComplexJet C₂ m ε).val j l),
          Jets.isJetAt_map ((complexChartAlgHom hP₁ hP₂ m ε).restrictScalars ℝ)
            (univComplexJet C₂ m ε).property⟩ :
          {b : JetTuple (jetCoordRingComplex C₁ m ε) C₂.ambient m // IsJetAt C₂ m ε b}) =
        chartJetChange hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε (univComplexJet C₁ m ε) := by
      apply Subtype.ext
      funext j l
      exact complexJetToAlgHom_X C₂ m ε _ j l
    have hnat_ik := congrFun (congrFun hnat i) k
    rw [hα] at hnat_ik
    exact hnat_ik.symm.trans (congrFun (congrFun (congrArg Subtype.val
      ((chartJetChange hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε).symm_apply_apply
        (univComplexJet C₁ m ε))) i) k)

/-- Chart-change `ℂ`-algebra isomorphism
`jetCoordRingComplex C₂ m ε ≃ₐ[ℂ] jetCoordRingComplex C₁ m ε`. -/
def jetCoordRingComplexChartEquiv {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    jetCoordRingComplex C₂ m ε ≃ₐ[ℂ] jetCoordRingComplex C₁ m ε :=
  AlgEquiv.ofAlgHom (complexChartAlgHom hP₁ hP₂ m ε) (complexChartAlgHom hP₂ hP₁ m ε)
    (complexChartAlgHom_comp hP₁ hP₂ m ε) (complexChartAlgHom_comp hP₂ hP₁ m ε)

/-- `Jets.quotientConjRingHom` viewed as an `ℝ`-algebra endomorphism of `jetCoordRingComplex C m ε`. -/
def quotientConjAlgHom (C : GermChart) (m : ℕ+) (ε : ℝ) :
    jetCoordRingComplex C m ε →ₐ[ℝ] jetCoordRingComplex C m ε where
  toRingHom := Jets.quotientConjRingHom (jetIdealReal C m ε)
  commutes' r := by
    change Ideal.Quotient.mk (jetIdealComplex C m ε).radical
        (DihedralVariety.DihedralLinearIdeal.affineConjRingHom (jetCoordDim C m)
          (MvPolynomial.C (algebraMap ℝ ℂ r))) =
      Ideal.Quotient.mk (jetIdealComplex C m ε).radical (MvPolynomial.C (algebraMap ℝ ℂ r))
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
    simp

/-- `complexChartAlgHom` commutes with `Jets.quotientConjRingHom`. -/
theorem complexChartAlgHom_conj {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    (Jets.quotientConjRingHom (jetIdealReal C₁ m ε)).comp
        (complexChartAlgHom hP₁ hP₂ m ε).toRingHom =
      (complexChartAlgHom hP₁ hP₂ m ε).toRingHom.comp
        (Jets.quotientConjRingHom (jetIdealReal C₂ m ε)) := by
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C z =>
    change Jets.quotientConjRingHom (jetIdealReal C₁ m ε)
        (complexChartAlgHom hP₁ hP₂ m ε (algebraMap ℂ (jetCoordRingComplex C₂ m ε) z)) =
      complexChartAlgHom hP₁ hP₂ m ε
        (Jets.quotientConjRingHom (jetIdealReal C₂ m ε)
          (Ideal.Quotient.mk _ (MvPolynomial.C z)))
    rw [(complexChartAlgHom hP₁ hP₂ m ε).commutes z]
    change Ideal.Quotient.mk _ (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _ (MvPolynomial.C z)) =
      complexChartAlgHom hP₁ hP₂ m ε
        (Ideal.Quotient.mk _ (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _ (MvPolynomial.C z)))
    rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C,
      DihedralVariety.DihedralLinearIdeal.affineConjRingHom_C]
    exact ((complexChartAlgHom hP₁ hP₂ m ε).commutes (Complex.conjAe z)).symm
  | add p q hp hq =>
    have hmk : Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical (p + q) =
        Ideal.Quotient.mk _ p + Ideal.Quotient.mk _ q := rfl
    change Jets.quotientConjRingHom (jetIdealReal C₁ m ε)
        (complexChartAlgHom hP₁ hP₂ m ε (Ideal.Quotient.mk _ (p + q))) =
      complexChartAlgHom hP₁ hP₂ m ε
        (Jets.quotientConjRingHom (jetIdealReal C₂ m ε) (Ideal.Quotient.mk _ (p + q)))
    rw [hmk]
    simp only [map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p u hp =>
    have hmk : Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical (p * MvPolynomial.X u) =
        Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (MvPolynomial.X u) := rfl
    change Jets.quotientConjRingHom (jetIdealReal C₁ m ε)
        (complexChartAlgHom hP₁ hP₂ m ε (Ideal.Quotient.mk _ (p * MvPolynomial.X u))) =
      complexChartAlgHom hP₁ hP₂ m ε
        (Jets.quotientConjRingHom (jetIdealReal C₂ m ε)
          (Ideal.Quotient.mk _ (p * MvPolynomial.X u)))
    rw [hmk]
    simp only [map_mul]
    refine congrArg₂ (· * ·) hp ?_
    obtain ⟨⟨j, k⟩, rfl⟩ := (jetCoordEquiv C₂ m).surjective u
    have hconjX2 : Jets.quotientConjRingHom (jetIdealReal C₂ m ε)
        (Ideal.Quotient.mk (Ideal.map (MvPolynomial.map (algebraMap ℝ ℂ)) (jetIdealReal C₂ m ε)).radical
          (MvPolynomial.X (jetCoordEquiv C₂ m (j, k)))) =
        Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical
          (MvPolynomial.X (jetCoordEquiv C₂ m (j, k))) := by
      change Ideal.Quotient.mk _
          (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _ (MvPolynomial.X _)) = _
      rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X]
      rfl
    rw [hconjX2, complexChartAlgHom_X]
    change quotientConjAlgHom C₁ m ε
        ((chartJetChange hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε (univComplexJet C₁ m ε)).val j k) =
      (chartJetChange hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε (univComplexJet C₁ m ε)).val j k
    have hnat := chartJetChange_map hP₁ hP₂ m ε (quotientConjAlgHom C₁ m ε) (univComplexJet C₁ m ε)
    have hfix : (⟨fun i l => quotientConjAlgHom C₁ m ε ((univComplexJet C₁ m ε).val i l),
          Jets.isJetAt_map (quotientConjAlgHom C₁ m ε) (univComplexJet C₁ m ε).property⟩ :
          {a : JetTuple (jetCoordRingComplex C₁ m ε) C₁.ambient m // IsJetAt C₁ m ε a}) =
        univComplexJet C₁ m ε := by
      apply Subtype.ext
      funext i l
      change Ideal.Quotient.mk _
          (DihedralVariety.DihedralLinearIdeal.affineConjRingHom _ (MvPolynomial.X _)) = _
      rw [DihedralVariety.DihedralLinearIdeal.affineConjRingHom_X]
      rfl
    have hnat_jk := congrFun (congrFun hnat j) k
    rw [hfix] at hnat_jk
    exact hnat_jk.symm

/-- `complexChartAlgHom` commutes with the `μ̂`-action `NegativeJets.quotientRotAlgHom`. -/
theorem complexChartAlgHom_rot {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) (η : muHat) :
    (NegativeJets.quotientRotAlgHom C₁ m ε η).comp (complexChartAlgHom hP₁ hP₂ m ε) =
      (complexChartAlgHom hP₁ hP₂ m ε).comp (NegativeJets.quotientRotAlgHom C₂ m ε η) := by
  let ζ : ℂ := ((muHatProj m η).val : ℂ)
  let lam : jetCoordRingComplex C₁ m ε := algebraMap ℂ (jetCoordRingComplex C₁ m ε) ζ
  have hζ_pow : ζ ^ (m : ℕ) = 1 :=
    (mem_rootsOfUnity' (m : ℕ) (muHatProj m η).val).mp (muHatProj m η).property
  have hlam_pow : lam ^ (m : ℕ) = 1 := by
    rw [← map_pow, hζ_pow, map_one]
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C z =>
    have hmk : Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical (MvPolynomial.C z) =
        algebraMap ℂ (jetCoordRingComplex C₂ m ε) z := rfl
    rw [hmk, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes, AlgHom.commutes]
  | add p q hp hq =>
    have hmk : Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical (p + q) =
        Ideal.Quotient.mk _ p + Ideal.Quotient.mk _ q := rfl
    rw [hmk, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p u hp =>
    have hmk : Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical (p * MvPolynomial.X u) =
        Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (MvPolynomial.X u) := rfl
    rw [hmk, map_mul, map_mul, hp]
    congr 1
    obtain ⟨⟨j, k⟩, rfl⟩ := (jetCoordEquiv C₂ m).surjective u
    rw [AlgHom.comp_apply, AlgHom.comp_apply, NegativeJets.quotientRotAlgHom_mk,
      Jets.jetPolyScaleHom_X_pair]
    have hmk_mul :
        Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical
            (MvPolynomial.C (ζ ^ (k : ℕ)) * MvPolynomial.X (jetCoordEquiv C₂ m (j, k))) =
          algebraMap ℂ (jetCoordRingComplex C₂ m ε) (ζ ^ (k : ℕ)) *
            Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical
              (MvPolynomial.X (jetCoordEquiv C₂ m (j, k))) := by
      rw [map_mul]
      rfl
    rw [hmk_mul, map_mul, (complexChartAlgHom hP₁ hP₂ m ε).commutes, map_pow,
      complexChartAlgHom, complexJetToAlgHom_X]
    change NegativeJets.quotientRotAlgHom C₁ m ε η
        ((chartJetChange hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε (univComplexJet C₁ m ε)).val j k) =
      lam ^ (k : ℕ) *
        (chartJetChange hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε (univComplexJet C₁ m ε)).val j k
    have hnat := chartJetChange_map hP₁ hP₂ m ε
      ((NegativeJets.quotientRotAlgHom C₁ m ε η).restrictScalars ℝ) (univComplexJet C₁ m ε)
    have hrot_univ :
        (⟨fun i l => (NegativeJets.quotientRotAlgHom C₁ m ε η).restrictScalars ℝ
            ((univComplexJet C₁ m ε).val i l),
          Jets.isJetAt_map ((NegativeJets.quotientRotAlgHom C₁ m ε η).restrictScalars ℝ)
            (univComplexJet C₁ m ε).property⟩ :
          {a : JetTuple (jetCoordRingComplex C₁ m ε) C₁.ambient m // IsJetAt C₁ m ε a}) =
        ⟨scaleJet lam (univComplexJet C₁ m ε).val,
          Jets.isJetAt_scale_of_pow_eq_one hlam_pow (univComplexJet C₁ m ε).property⟩ := by
      apply Subtype.ext
      funext i l
      change NegativeJets.quotientRotAlgHom C₁ m ε η
          (Ideal.Quotient.mk _ (MvPolynomial.X (jetCoordEquiv C₁ m (i, l)))) =
        lam ^ (l : ℕ) * Ideal.Quotient.mk _ (MvPolynomial.X (jetCoordEquiv C₁ m (i, l)))
      rw [NegativeJets.quotientRotAlgHom_mk, Jets.jetPolyScaleHom_X_pair, map_mul]
      congr 1
      change algebraMap ℂ (jetCoordRingComplex C₁ m ε) (ζ ^ (l : ℕ)) = lam ^ (l : ℕ)
      rw [map_pow]
    have hnat_jk := congrFun (congrFun hnat j) k
    rw [hrot_univ, chartJetChange_scale hP₁ hP₂ (jetCoordRingComplex C₁ m ε) m ε lam hlam_pow] at hnat_jk
    exact hnat_jk.symm

/-- Scheme isomorphism `Spec (jetCoordRingComplex C₁ m ε) ≅ Spec (jetCoordRingComplex C₂ m ε)`
induced by `jetCoordRingComplexChartEquiv`. -/
def complexChartSpecIso {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    Spec (.of (jetCoordRingComplex C₁ m ε)) ≅ Spec (.of (jetCoordRingComplex C₂ m ε)) :=
  Scheme.Spec.mapIso
    (ringEquivToCommRingCatIso
      (jetCoordRingComplexChartEquiv hP₁ hP₂ m ε).toRingEquiv).op

theorem complexChartSpecIso_hom {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    (complexChartSpecIso hP₁ hP₂ m ε).hom =
      Spec.map (CommRingCat.ofHom (complexChartAlgHom hP₁ hP₂ m ε).toRingHom) :=
  congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

theorem complexChartSpecIso_overC {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    (complexChartSpecIso hP₁ hP₂ m ε).hom ≫ (jetDihedralVariety C₂ m ε).rot.toC =
      (jetDihedralVariety C₁ m ε).rot.toC := by
  change (complexChartSpecIso hP₁ hP₂ m ε).hom ≫
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C₂ m ε).radical)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial (Fin (jetCoordDim C₂ m)) ℂ)))) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (jetIdealComplex C₁ m ε).radical)) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial (Fin (jetCoordDim C₁ m)) ℂ)))
  rw [complexChartSpecIso_hom, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact (complexChartAlgHom hP₁ hP₂ m ε).commutes z

theorem complexChartSpecIso_equivariant {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) (η : muHat) :
    ((jetDihedralVariety C₁ m ε).rot.action η).asIso.hom ≫
        (complexChartSpecIso hP₁ hP₂ m ε).hom =
      (complexChartSpecIso hP₁ hP₂ m ε).hom ≫
        ((jetDihedralVariety C₂ m ε).rot.action η).asIso.hom := by
  rw [complexChartSpecIso_hom, NegativeJets.jetDihedralVariety_rot_action_eq C₁ m ε η,
    NegativeJets.jetDihedralVariety_rot_action_eq C₂ m ε η,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact AlgHom.congr_fun (complexChartAlgHom_rot hP₁ hP₂ m ε η) x

theorem complexChartSpecIso_commutes {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    (jetDihedralVariety C₁ m ε).real.sigma.asIso.hom ≫ (complexChartSpecIso hP₁ hP₂ m ε).hom =
      (complexChartSpecIso hP₁ hP₂ m ε).hom ≫ (jetDihedralVariety C₂ m ε).real.sigma.asIso.hom := by
  rw [complexChartSpecIso_hom, NegativeJets.jetDihedralVariety_sigma_eq C₁ m ε,
    NegativeJets.jetDihedralVariety_sigma_eq C₂ m ε, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact complexChartAlgHom_conj hP₁ hP₂ m ε

end ChartIndependence

/-! ### 1. Scheme-theoretic isomorphisms of jet varieties across two certified charts -/

/-- **Chart independence of the real truncated-arc variety**:
for any two certified charts `hP₁ : PresentsGerm g C₁` and `hP₂ : PresentsGerm g C₂` presenting
the same smooth real germ `g : SmoothGerm`, the real truncated-arc varieties
`jetVarietyReal C₁ m ε` and `jetVarietyReal C₂ m ε` are canonically isomorphic over `ℝ`. -/
def jetVarietyRealChartIso {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    Variety.Iso (jetVarietyReal C₁ m ε) (jetVarietyReal C₂ m ε) where
  iso := Scheme.Spec.mapIso
    (ringEquivToCommRingCatIso
      (ChartIndependence.jetCoordRingRealChartEquiv hP₁ hP₂ m ε).toRingEquiv).op
  overBase := by
    change Spec.map (CommRingCat.ofHom (ChartIndependence.realChartAlgHom hP₁ hP₂ m ε).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℝ (jetCoordRingReal C₂ m ε))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℝ (jetCoordRingReal C₁ m ε)))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (ChartIndependence.realChartAlgHom hP₁ hP₂ m ε).commutes r

/-- **Chart independence of the dihedral truncated-arc variety**:
for any two certified charts `hP₁ : PresentsGerm g C₁` and `hP₂ : PresentsGerm g C₂` presenting
the same smooth real germ `g : SmoothGerm`, the dihedral truncated-arc varieties
`jetDihedralVariety C₁ m ε` and `jetDihedralVariety C₂ m ε` are canonically isomorphic as
`δ̂`-varieties. -/
def jetDihedralVarietyChartIso {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    DihedralVariety.Iso (jetDihedralVariety C₁ m ε) (jetDihedralVariety C₂ m ε) where
  rot :=
    { iso := ChartIndependence.complexChartSpecIso hP₁ hP₂ m ε
      overC := ChartIndependence.complexChartSpecIso_overC hP₁ hP₂ m ε
      equivariant := ChartIndependence.complexChartSpecIso_equivariant hP₁ hP₂ m ε }
  commutes := ChartIndependence.complexChartSpecIso_commutes hP₁ hP₂ m ε

/-! ### 2. Chart independence of jet classes and motivic zeta functions -/

/-- The class `[𝒳_m]` in `K^{δ̂} Var_ℝ` is independent of the certified chart. -/
theorem jetDihedralVariety_clsK_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    DihedralVariety.clsK (jetDihedralVariety C₁ m ε) =
      DihedralVariety.clsK (jetDihedralVariety C₂ m ε) :=
  DihedralVariety.clsK_iso (jetDihedralVarietyChartIso hP₁ hP₂ m ε)

/-- The class `[𝒳_m^ε]` in `K Var_ℝ` is independent of the certified chart. -/
theorem jetVarietyReal_cls_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) (ε : ℝ) :
    Variety.cls (jetVarietyReal C₁ m ε) = Variety.cls (jetVarietyReal C₂ m ε) :=
  Variety.cls_iso (jetVarietyRealChartIso hP₁ hP₂ m ε)

/-- The dihedral truncated-arc series `dihedralJetZeta` does not depend on the certified chart. -/
theorem dihedralJetZeta_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) :
    dihedralJetZeta C₁ = dihedralJetZeta C₂ := by
  ext n
  cases n with
  | zero =>
    rw [dihedralJetZeta_coeff_zero, dihedralJetZeta_coeff_zero]
  | succ k =>
    let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    change PowerSeries.coeff (m : ℕ) _ = PowerSeries.coeff (m : ℕ) _
    rw [dihedralJetZeta_coeff_pos, dihedralJetZeta_coeff_pos,
      jetDihedralVariety_clsK_indep_chart hP₁ hP₂ m 1, hP₁.dim_eq, hP₂.dim_eq]

/-- **Chart independence of the dihedral motivic zeta coefficients**:
for any two certified charts presenting the same smooth real germ `g`, the `m`-th dihedral zeta
coefficient `(η ∘ h_m ∘ ∫^◇)([𝒳]) ∈ K^{δ̂} Var_ℝ[[𝔸]⁻¹]` is the same. -/
theorem dihedralZetaCoeff_Theta_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) :
    dihedralZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C₁ hP₁.etaleAtOrigin m =
      dihedralZetaCoeff Theta.toRingHom Theta_reducedRESAffineClass C₂ hP₂.etaleAtOrigin m := by
  rw [dihedralZetaCoeff_Theta C₁ hP₁.etaleAtOrigin m,
    dihedralZetaCoeff_Theta C₂ hP₂.etaleAtOrigin m,
    jetDihedralVariety_clsK_indep_chart hP₁ hP₂ m 1, hP₁.dim_eq, hP₂.dim_eq]

/-- **Chart independence of the dihedral motivic zeta function**:
two certified charts presenting the same smooth real germ `g` produce the same dihedral motivic
zeta series in `K^{δ̂} Var_ℝ[[𝔸]⁻¹]⟦T⟧`. -/
theorem dihedralZeta_Theta_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) :
    dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C₁ hP₁.etaleAtOrigin =
      dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C₂ hP₂.etaleAtOrigin :=
  (dihedralZeta_Theta_eq_dihedralJetZeta C₁ hP₁.etaleAtOrigin).trans
    ((dihedralJetZeta_indep_chart hP₁ hP₂).trans
      (dihedralZeta_Theta_eq_dihedralJetZeta C₂ hP₂.etaleAtOrigin).symm)

/-- **Section 3.4 (chart independence of the coefficients of `Z^1(T)`)**:
for any two certified charts `hP₁ : PresentsGerm g C₁` and `hP₂ : PresentsGerm g C₂` presenting
the same smooth real germ `g`, the `m`-th coefficient of `Z^1(T)` in `K RVar[[𝔸]⁻¹]` is the same. -/
theorem positiveZetaTheta_coeff_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (positiveZetaTheta C₁ hP₁.etaleAtOrigin) =
      PowerSeries.coeff (m : ℕ) (positiveZetaTheta C₂ hP₂.etaleAtOrigin) := by
  rw [hP₁.proposition_3_16_coeff m, hP₂.proposition_3_16_coeff m,
    jetVarietyReal_cls_indep_chart hP₁ hP₂ m 1]

/-- **Section 3.4 (chart independence of `Z^1(T)`)**:
any two certified charts `C₁, C₂` presenting the same smooth real germ `g` produce the same
positive motivic zeta function `Z^1(T) ∈ K RVar[[𝔸]⁻¹]⟦T⟧`. -/
theorem positiveZetaTheta_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) :
    positiveZetaTheta C₁ hP₁.etaleAtOrigin = positiveZetaTheta C₂ hP₂.etaleAtOrigin := by
  ext n
  cases n with
  | zero =>
    rw [positiveZetaTheta_coeff_zero, positiveZetaTheta_coeff_zero]
  | succ k =>
    exact positiveZetaTheta_coeff_indep_chart hP₁ hP₂ ⟨k + 1, Nat.succ_pos k⟩

/-- **Section 3.4 (chart independence of the coefficients of `Z^{-1}(T)`)**:
any two certified charts `C₁, C₂` presenting the same smooth real germ `g` produce the same
`m`-th coefficient of `Z^{-1}(T)` in `K RVar[[𝔸]⁻¹]`. -/
theorem negativeZetaTheta_coeff_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) (m : ℕ+) :
    PowerSeries.coeff (m : ℕ) (negativeZetaTheta C₁ hP₁.etaleAtOrigin) =
      PowerSeries.coeff (m : ℕ) (negativeZetaTheta C₂ hP₂.etaleAtOrigin) := by
  rw [hP₁.negativeZetaTheta_coeff_eq_jet m, hP₂.negativeZetaTheta_coeff_eq_jet m,
    jetVarietyReal_cls_indep_chart hP₁ hP₂ m (-1)]

/-- **Section 3.4 (chart independence of `Z^{-1}(T)`)**:
any two certified charts `C₁, C₂` presenting the same smooth real germ `g` produce the same
negative motivic zeta function `Z^{-1}(T) ∈ K RVar[[𝔸]⁻¹]⟦T⟧`. -/
theorem negativeZetaTheta_indep_chart {g : SmoothGerm} {C₁ C₂ : GermChart}
    (hP₁ : PresentsGerm g C₁) (hP₂ : PresentsGerm g C₂) :
    negativeZetaTheta C₁ hP₁.etaleAtOrigin = negativeZetaTheta C₂ hP₂.etaleAtOrigin := by
  ext n
  cases n with
  | zero =>
    rw [negativeZetaTheta_coeff_zero, negativeZetaTheta_coeff_zero]
  | succ k =>
    exact negativeZetaTheta_coeff_indep_chart hP₁ hP₂ ⟨k + 1, Nat.succ_pos k⟩

/-! ### 3. Intrinsic smooth-germ motivic zeta functions (independent of chart) -/

/-- The chart-independent dihedral motivic zeta function of a smooth real germ `g : SmoothGerm`
in `K^{δ̂} Var_ℝ[[𝔸]⁻¹]⟦T⟧`. -/
def SmoothGerm.dihedralZeta (g : SmoothGerm) : PowerSeries DihedralAffineLocalization :=
  dihedralJetZeta (Classical.choose g.exists_presentsGerm)

/-- The chart-independent positive motivic zeta function `Z^1(T)` of a smooth real germ
`g : SmoothGerm` in `K RVar[[𝔸]⁻¹]⟦T⟧`. -/
def SmoothGerm.positiveZeta (g : SmoothGerm) : PowerSeries RealAffineLocalization :=
  let C := Classical.choose g.exists_presentsGerm
  let hP := Classical.choice (Classical.choose_spec g.exists_presentsGerm)
  positiveZetaTheta C hP.etaleAtOrigin

/-- The chart-independent negative motivic zeta function `Z^{-1}(T)` of a smooth real germ
`g : SmoothGerm` in `K RVar[[𝔸]⁻¹]⟦T⟧`. -/
def SmoothGerm.negativeZeta (g : SmoothGerm) : PowerSeries RealAffineLocalization :=
  let C := Classical.choose g.exists_presentsGerm
  let hP := Classical.choice (Classical.choose_spec g.exists_presentsGerm)
  negativeZetaTheta C hP.etaleAtOrigin

/-- For every certified chart `hP : PresentsGerm g C`, `g.dihedralZeta` agrees with the chart's
dihedral zeta function `dihedralZeta Theta ... C hP.etaleAtOrigin` and with `dihedralJetZeta C`. -/
theorem SmoothGerm.dihedralZeta_eq_of_presentsGerm {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) :
    g.dihedralZeta = dihedralJetZeta C ∧
      g.dihedralZeta =
        Section3.dihedralZeta Theta.toRingHom Theta_reducedRESAffineClass C hP.etaleAtOrigin := by
  let C' := Classical.choose g.exists_presentsGerm
  let hP' := Classical.choice (Classical.choose_spec g.exists_presentsGerm)
  have h1 : g.dihedralZeta = dihedralJetZeta C := dihedralJetZeta_indep_chart hP' hP
  exact ⟨h1, h1.trans (dihedralZeta_Theta_eq_dihedralJetZeta C hP.etaleAtOrigin).symm⟩

/-- For every certified chart `hP : PresentsGerm g C`, `g.positiveZeta` equals
`positiveZetaTheta C hP.etaleAtOrigin`. -/
theorem SmoothGerm.positiveZeta_eq_of_presentsGerm {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) :
    g.positiveZeta = positiveZetaTheta C hP.etaleAtOrigin :=
  positiveZetaTheta_indep_chart (Classical.choice (Classical.choose_spec g.exists_presentsGerm)) hP

/-- For every certified chart `hP : PresentsGerm g C`, `g.negativeZeta` equals
`negativeZetaTheta C hP.etaleAtOrigin`. -/
theorem SmoothGerm.negativeZeta_eq_of_presentsGerm {g : SmoothGerm} {C : GermChart}
    (hP : PresentsGerm g C) :
    g.negativeZeta = negativeZetaTheta C hP.etaleAtOrigin :=
  negativeZetaTheta_indep_chart (Classical.choice (Classical.choose_spec g.exists_presentsGerm)) hP

/-- **Proposition 3.16 (chart-independent form for a smooth real germ)**:
for any smooth real germ `g : SmoothGerm`, `g.positiveZeta` is obtained from `g.dihedralZeta` by
applying `Ξ` termwise, and for any certified chart `hP : PresentsGerm g C` and `m : ℕ+`, its `m`-th
coefficient is `[𝒳_m^1] [𝔸]^{-m · g.dim}`. -/
theorem SmoothGerm.proposition_3_16 (g : SmoothGerm) :
    g.positiveZeta = PowerSeries.map localizedXi g.dihedralZeta ∧
      ∀ {C : GermChart} (_hP : PresentsGerm g C) (m : ℕ+),
        PowerSeries.coeff (m : ℕ) g.positiveZeta =
          algebraMap KRVar RealAffineLocalization
              (XiR (Variety.cls (positiveJetVarietyReal C m))) *
            ((realAffineUnit ^ (-((m : ℕ) * g.dim : ℤ)) : RealAffineLocalizationˣ) :
              RealAffineLocalization) := by
  obtain ⟨C₀, ⟨hP₀⟩⟩ := g.exists_presentsGerm
  refine ⟨?_, fun hP m => ?_⟩
  · rw [g.positiveZeta_eq_of_presentsGerm hP₀, (g.dihedralZeta_eq_of_presentsGerm hP₀).1]
    exact hP₀.proposition_3_16.2
  · rw [g.positiveZeta_eq_of_presentsGerm hP]
    exact hP.proposition_3_16_coeff m

/-- **Section 3.4 (chart-independent form for `Z^{-1}(T)` on a smooth real germ)**:
for any smooth real germ `g : SmoothGerm`, `g.negativeZeta` is obtained from `g.dihedralZeta` by
applying the Remark 3.5 involution before `Ξ` termwise, and for any certified chart
`hP : PresentsGerm g C` and `m : ℕ+`, its `m`-th coefficient is `[𝒳_m^{-1}] [𝔸]^{-m · g.dim}`. -/
theorem SmoothGerm.negativeZeta_eq_jet (g : SmoothGerm) :
    g.negativeZeta =
        PowerSeries.map (localizedXi.comp remark_3_5_involutionLoc.toRingHom) g.dihedralZeta ∧
      ∀ {C : GermChart} (_hP : PresentsGerm g C) (m : ℕ+),
        PowerSeries.coeff (m : ℕ) g.negativeZeta =
          algebraMap KRVar RealAffineLocalization
              (XiR (Variety.cls (negativeJetVarietyReal C m))) *
            ((realAffineUnit ^ (-((m : ℕ) * g.dim : ℤ)) : RealAffineLocalizationˣ) :
              RealAffineLocalization) := by
  obtain ⟨C₀, ⟨hP₀⟩⟩ := g.exists_presentsGerm
  refine ⟨?_, fun hP m => ?_⟩
  · rw [g.negativeZeta_eq_of_presentsGerm hP₀, (g.dihedralZeta_eq_of_presentsGerm hP₀).1]
    exact hP₀.negativeZetaTheta_eq_negativeRealJetZeta.2
  · rw [g.negativeZeta_eq_of_presentsGerm hP]
    exact hP.negativeZetaTheta_coeff_eq_jet m

end MotivicMilnor.Section3
