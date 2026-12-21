import MilnorSection3.Theta.Theta
import MilnorSection3.Variety.RealAlgebraicSets
import HilbertMathlib.Foundation.ModelTheory.FieldBoundedProjection
import HilbertMathlib.Foundation.ModelTheory.PolynomialTerms

/-!
# Section 3 · The labeled residue object in Lemma 3.26

A constructible chart presentation of the residue points, together with its finite-to-one map
to the residue torus, determines an object of `RES[n]`. The ambient coordinates use the
zero-exponent Kummer frame, so their rotation action is trivial.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open DiamondIntegral.Section3
open DiamondIntegral.Section4
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.SmoothProjectiveResidue

open RealConstructible

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private abbrev ambient := DiamondIntegral.Section8.Closed.ambient
private abbrev ground := closedRealLaurentKummerGround
private abbrev Residue := ModelResidue ambient.N
private abbrev RV := CanonicalRV.RVSort ambient.N

/-- The ambient residue-field data for the labeled object of Lemma 3.26. A set of affine codes for
the residue points carries a real-definable map to the residue torus with finite fibers. -/
structure Data (m n : ℕ) where
  domain : Set (Fin m → Residue)
  domain_definable : Relative.Def closedRealResidueSubfield domain
  value : domain → Fin n → Residue
  graph_definable : Relative.Def closedRealResidueSubfield
    (Set.range (fun x : domain => Fin.append x.val (value x)))
  finite : ∀ y, {x : domain | value x = y}.Finite
  nonzero : ∀ x i, value x i ≠ 0

variable {m n : ℕ}

/-- Coordinatewise encoding of the residue field in the RV sort. -/
def encode {d : ℕ} (x : Fin d → Residue) : Fin d → RV := fun i => residueRV (x i)

theorem encode_injective {d : ℕ} : Function.Injective (encode (d := d)) := by
  intro x y h
  exact funext (fun i => residueRV_injective (congrFun h i))

theorem encode_append {l : ℕ} (x : Fin m → Residue) (y : Fin l → Residue) :
    encode (Fin.append x y) = Fin.append (encode x) (encode y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [encode, Fin.append_left]
  · simp only [encode, Fin.append_right]

theorem zeroDescend_eq_image {d : ℕ} (D : Set (Fin d → Residue)) :
    KummerReal.realDescendCarrier 1 (fun _ => 0) D = encode '' D := by
  ext u
  constructor
  · rintro ⟨r, x, hx, hu⟩
    exact ⟨x, hx, funext (fun i => by simpa only [encode, zpow_zero, one_mul] using (hu i).symm)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨realPosKummerRoot 1, x, hx, fun _ => by rw [zpow_zero, one_mul]; rfl⟩

/-- The RV domain of a zero-exponent residue frame. -/
def domainSet {d : ℕ} (D : Set (Fin d → Residue)) (hD : Relative.Def closedRealResidueSubfield D) :
    GammaGroundDefSet ground.hc ground.B_Γ (rawRVSpace (M := ambient.N) d) :=
  ⟨encode '' D, by
    rw [← zeroDescend_eq_image D]
    exact KummerReal.realDescendCarrier_definable 1 (fun _ => 0) D hD⟩

/-- The equivalence between the residue-field presentation and its RV domain. -/
def Data.equivDomain (D : Data m n) : D.domain ≃ domainSet D.domain D.domain_definable :=
  Equiv.ofBijective (fun x => ⟨encode x.val, x.val, x.property, rfl⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (encode_injective (congrArg Subtype.val h))
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩)

/-- The structural map of the labeled RES object of Lemma 3.26 in RV coordinates. -/
def Data.volume (D : Data m n) :
    GammaGroundMap (domainSet D.domain D.domain_definable)
      (GammaGroundDefSet.univ ground.hc ground.B_Γ (rawRVSpace (M := ambient.N) n)) where
  toFun u := ⟨encode (D.value (D.equivDomain.symm u)), Set.mem_univ _⟩
  graph_definable := by
    let DG := domainSet (Set.range (fun x : D.domain => Fin.append x.val (D.value x)))
      D.graph_definable
    have hp := DG.definable.preimage
      (rvAppendMap (M := ambient.N) (ground.S : Set ambient.N) m n)
    apply hp.congr
    rintro ⟨u, y⟩
    change (Fin.append u y ∈ DG.carrier) ↔
      ∃ x : domainSet D.domain D.domain_definable, x.val = u ∧
        encode (D.value (D.equivDomain.symm x)) = y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, h⟩
      rw [encode_append] at h
      have he : (encode x.val, encode (D.value x)) = (u, y) := rvAppend_injective h
      obtain ⟨hu, hv⟩ := Prod.ext_iff.mp he
      exact ⟨D.equivDomain x, hu, by rw [Equiv.symm_apply_apply]; exact hv⟩
    · rintro ⟨x, rfl, rfl⟩
      refine ⟨_, ⟨D.equivDomain.symm x, rfl⟩, ?_⟩
      rw [encode_append]
      exact congrArg (Fin.append · _) (congrArg Subtype.val (D.equivDomain.apply_symm_apply x))

/-- The object `𝐗 = (X(C), f)` of `RES[n]` used in Lemma 3.26, in the ambient interpretation.
The affine codes and the real-defined translated chart map are both represented in the RV sort
using the residue-field embedding. -/
def Data.object (D : Data m n) : GammaGroundRESObject ground.hc ground.B_Γ n := by
  refine ⟨⟨m, domainSet D.domain D.domain_definable, D.volume, ?_, ?_⟩, ?_⟩
  · intro y
    by_cases hy : ∃ x, D.volume x = y
    · obtain ⟨x₀, hx₀⟩ := hy
      apply ((D.finite (D.value (D.equivDomain.symm x₀))).image D.equivDomain).subset
      intro x hx
      refine ⟨D.equivDomain.symm x, ?_, D.equivDomain.apply_symm_apply x⟩
      exact encode_injective (congrArg Subtype.val (hx.trans hx₀.symm))
    · exact Set.Finite.subset Set.finite_empty (fun x hx => (hy ⟨x, hx⟩).elim)
  · intro x i hx
    apply D.nonzero (D.equivDomain.symm x) i
    apply residueRV_injective
    rw [residueRV_zero]
    apply Subtype.ext
    rw [RVOperations.zero_val]
    exact hx
  · change ((fun (t : Fin m → RV) i => Values.vrv (t i)) '' (encode '' D.domain)).Finite
    apply (Set.Finite.pi (fun _ : Fin m =>
      (Set.finite_singleton (1 : Values.GammaTop (M := ambient.N))).insert Values.infinity)).subset
    rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩ i _
    change Values.vrv (residueRV (x i)) ∈ {Values.infinity, 1}
    by_cases hx : x i = 0
    · left
      rw [hx, residueRV_zero]
      exact (Values.vrv_eq_infinity_iff (0 : RV)).mpr RVOperations.zero_val
    · right
      exact Kummer.vrv_residueRV_of_ne_zero hx

/-- The support of the residue object in Lemma 3.26 lies in the product of zero-exponent value lines. -/
theorem Data.support (D : Data m n) :
    D.object.obj.domain.carrier ⊆ valueLineProductSet ground 1 (fun _ => 0) := by
  change encode '' D.domain ⊆ _
  rw [← zeroDescend_eq_image]
  exact KummerReal.realDescendCarrier_subset_valueLineProduct 1 (fun _ => 0) D.domain

/-- The complex realization of the residue object in Lemma 3.26 is the set of complex points
of its real-defined affine presentation. -/
theorem Data.complexDomain (D : Data m n) :
    kummerCoordComplexImage 1 (fun _ => 0) D.object.obj.domain.carrier =
      {x | ambientComplexResidueHom ambient ∘ x ∈ D.domain} := by
  ext x
  change (ambientComplexResidueHom ambient ∘ x) ∈
    kummerCoordImage ground 1 (fun _ => 0) (realPosKummerRoot 1) (encode '' D.domain) ↔ _
  have he := KummerReal.kummerCoordImage_realDescendCarrier 1 (fun _ => 0) D.domain
    (fun _ _ => by simp only [zpow_zero, one_mul]) (realPosKummerRoot 1)
  rw [← zeroDescend_eq_image, he]
  rfl

/-- Ring-language realization of an algebraically constructible formula in Lemma 3.26. -/
def ringFormula {d : ℕ} : AlgFormula ℝ d → Language.ring.Formula (ℝ ⊕ Fin d)
  | .zero p =>
    (DiamondIntegral.Section5.polynomialTerm p).equal (Term.var (.inl 0))
  | .and φ ψ => ringFormula φ ⊓ ringFormula ψ
  | .neg φ => (ringFormula φ).not

theorem ringFormula_realize {d : ℕ} (φ : AlgFormula ℝ d)
    {L : Type} [Field L] [Algebra ℝ L] (x : Fin d → L) :
    (ringFormula φ).Realize (Sum.elim (algebraMap ℝ L) x) ↔ φ.holdsIn x := by
  induction φ with
  | zero p =>
    simp only [ringFormula, Formula.realize_equal,
      DiamondIntegral.Section5.polynomialTerm_realize, Term.realize_var, Sum.elim_inl,
      map_zero, AlgFormula.holdsIn_zero, MvPolynomial.aeval_def]
  | and φ ψ hφ hψ =>
    simp only [ringFormula, Formula.realize_inf, AlgFormula.holdsIn_and, hφ, hψ]
  | neg φ hφ =>
    simp only [ringFormula, Formula.realize_not, AlgFormula.holdsIn_neg, hφ]

theorem ringFormula_realize_complex {d : ℕ} (φ : AlgFormula ℝ d) (x : Fin d → ℂ) :
    (ringFormula φ).Realize (Sum.elim Complex.ofRealHom x) ↔ φ.holdsIn x :=
  ringFormula_realize φ x

private abbrev realAlgebra : Algebra ℝ Residue := (ambientRealResidueHom ambient).toAlgebra

theorem liftRingFormula_eq {d : ℕ} (φ : AlgFormula ℝ d) :
    KummerReal.liftRealFormulaSet (ringFormula φ) =
      {x : Fin d → Residue | @AlgFormula.holdsIn ℝ _ d Residue _ realAlgebra φ x} := by
  ext x
  exact @ringFormula_realize d φ Residue _ realAlgebra x

private theorem transfer_formula (φ : Language.ring.Formula ℝ) :
    φ.Realize Complex.ofRealHom ↔ φ.Realize (ambientRealResidueHom ambient) :=
  (KummerReal.closedComplexResidueElemEmb.map_formula φ Complex.ofRealHom).symm

private theorem split_rel {L : Type} {d e : ℕ} (c : ℝ → L) (x : Fin d → L) (y : Fin e → L) :
    Sum.elim c (Sum.elim x y) ∘ Sum.map id finSumFinEquiv.symm = Sum.elim c (Fin.append x y) := by
  funext a
  cases a with
  | inl r => rfl
  | inr i =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private theorem transfer_total (φ : Language.ring.Formula (ℝ ⊕ Fin m))
    (ψ : Language.ring.Formula (ℝ ⊕ Fin (m + n)))
    (h : ∀ (x : Fin m → ℂ), φ.Realize (Sum.elim Complex.ofRealHom x) →
      ∃! y : Fin n → ℂ, ψ.Realize (Sum.elim Complex.ofRealHom (Fin.append x y))) :
    ∀ x ∈ KummerReal.liftRealFormulaSet φ,
      ∃! y, Fin.append x y ∈ KummerReal.liftRealFormulaSet ψ := by
  let ψ' := ψ.relabel (Sum.map id finSumFinEquiv.symm)
  let θ : Language.ring.Formula ℝ := (φ.imp (BiUniqueFormula.rightUnique (⊤ : Language.ring.Formula
    (ℝ ⊕ Fin n)) ψ')).iAlls (Fin m)
  have hθ (L : Type) [Field L] (c : ℝ → L) :
      θ.Realize c ↔
        ∀ (x : Fin m → L), φ.Realize (Sum.elim c x) →
          ∃! y : Fin n → L, ψ.Realize (Sum.elim c (Fin.append x y)) := by
    simp only [θ, ψ', Formula.realize_iAlls, Formula.realize_imp,
      BiUniqueFormula.rightUnique_realize, Formula.realize_top, true_and,
      Formula.realize_relabel, split_rel]
  exact (hθ Residue _).mp ((transfer_formula θ).mp ((hθ ℂ _).mpr h))

private theorem transfer_graph_conditions (φ : Language.ring.Formula (ℝ ⊕ Fin m))
    (ψ : Language.ring.Formula (ℝ ⊕ Fin (m + n)))
    (h : ∀ z : Fin (m + n) → ℂ, ψ.Realize (Sum.elim Complex.ofRealHom z) →
      φ.Realize (Sum.elim Complex.ofRealHom (z ∘ Fin.castAdd n)) ∧
        ∀ i, z (Fin.natAdd m i) ≠ 0) :
    ∀ z ∈ KummerReal.liftRealFormulaSet ψ,
      z ∘ Fin.castAdd n ∈ KummerReal.liftRealFormulaSet φ ∧
        ∀ i, z (Fin.natAdd m i) ≠ 0 := by
  let θ : Language.ring.Formula ℝ :=
    (ψ.imp ((φ.relabel (Sum.map id (Fin.castAdd n))) ⊓
      Formula.iInf (fun i : Fin n =>
        ((Term.var (.inr (Fin.natAdd m i))).equal (Term.var (.inl 0))).not))).iAlls (Fin (m + n))
  have hθ (L : Type) [Field L] (c : ℝ →+* L) :
      θ.Realize c ↔
        ∀ z : Fin (m + n) → L, ψ.Realize (Sum.elim c z) →
          φ.Realize (Sum.elim c (z ∘ Fin.castAdd n)) ∧
            ∀ i, z (Fin.natAdd m i) ≠ 0 := by
    have he (z : Fin (m + n) → L) :
        Sum.elim c z ∘ Sum.map id (Fin.castAdd n) = Sum.elim c (z ∘ Fin.castAdd n) := by
      funext a
      cases a <;> rfl
    simp only [θ, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
      Formula.realize_relabel, he, Formula.realize_iInf, Formula.realize_not,
      Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, map_zero]
  exact (hθ Residue _).mp ((transfer_formula θ).mp ((hθ ℂ _).mpr h))

private theorem transfer_fiber_bound (ψ : Language.ring.Formula (ℝ ⊕ Fin (m + n)))
    {N : ℕ} (h : FieldBoundedProjection.Bounded {z : Fin (m + n) → ℂ |
      ψ.Realize (Sum.elim Complex.ofRealHom z)} (Fin.natAdd m) N) :
    FieldBoundedProjection.Bounded (KummerReal.liftRealFormulaSet ψ) (Fin.natAdd m) N :=
  (FieldBoundedProjection.formula_realize ψ (Fin.natAdd m) N _).mp
    ((transfer_formula (FieldBoundedProjection.formula ψ (Fin.natAdd m) N)).mp
      ((FieldBoundedProjection.formula_realize ψ (Fin.natAdd m) N _).mpr h))

/-- A pair of real algebraic formulas for the domain and chart graph in Lemma 3.26 gives the
ambient residue object data. Totality, uniqueness, torus values and a uniform fiber bound
are checked on complex points and transferred to the ambient residue field. -/
def Data.ofAlgFormulas (φ : AlgFormula ℝ m) (ψ : AlgFormula ℝ (m + n))
    (hgraph : ∀ z : Fin (m + n) → ℂ, ψ.holdsIn z →
      φ.holdsIn (z ∘ Fin.castAdd n) ∧ ∀ i, z (Fin.natAdd m i) ≠ 0)
    (htotal : ∀ (x : Fin m → ℂ), φ.holdsIn x → ∃! y : Fin n → ℂ,
      ψ.holdsIn (Fin.append x y))
    {N : ℕ} (hbound : FieldBoundedProjection.Bounded {z : Fin (m + n) → ℂ | ψ.holdsIn z}
      (Fin.natAdd m) N) : Data m n := by
  let D := KummerReal.liftRealFormulaSet (ringFormula φ)
  let R := KummerReal.liftRealFormulaSet (ringFormula ψ)
  have hR := transfer_graph_conditions (ringFormula φ) (ringFormula ψ)
    (by simpa only [ringFormula_realize_complex] using hgraph)
  have hD := transfer_total (ringFormula φ) (ringFormula ψ)
    (by simpa only [ringFormula_realize_complex] using htotal)
  have hN := transfer_fiber_bound (ringFormula ψ) (N := N)
    (by simpa only [ringFormula_realize_complex] using hbound)
  let f (x : D) := Classical.choose (hD x.val x.property)
  have hf (x : D) : Fin.append x.val (f x) ∈ R :=
    (Classical.choose_spec (hD x.val x.property)).1
  have he : Set.range (fun x : D => Fin.append x.val (f x)) = R := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩; exact hf x
    · intro hz
      let x : D := ⟨z ∘ Fin.castAdd n, (hR z hz).1⟩
      have hm : Fin.append x.val (z ∘ Fin.natAdd m) ∈ R := by
        exact Fin.append_castAdd_natAdd.symm ▸ hz
      have hval := (Classical.choose_spec (hD x.val x.property)).2 _ hm
      change z ∘ Fin.natAdd m = f x at hval
      refine ⟨x, ?_⟩
      change Fin.append x.val (f x) = z
      rw [← hval]
      exact Fin.append_castAdd_natAdd
  refine ⟨D, KummerReal.liftRealFormulaSet_definable _, f,
    he.symm ▸ KummerReal.liftRealFormulaSet_definable _, ?_, ?_⟩
  · intro y
    by_contra hinf
    let e : ℕ ↪ {x : D | f x = y} := Set.Infinite.natEmbedding _ hinf
    let z (i : Fin (N + 1)) := Fin.append (e i.val).val.val (f (e i.val).val)
    obtain ⟨i, j, hij, hz⟩ := hN z (fun i => hf (e i.val).val)
      (fun i => by
        funext k
        simp only [z, Function.comp_apply, Fin.append_right]
        rw [(e i.val).property, (e (0 : Fin (N + 1)).val).property])
    apply hij
    apply Fin.ext
    exact e.injective (Subtype.ext (Subtype.ext (funext fun k => by
      simpa only [z, Fin.append_left] using congrFun hz (Fin.castAdd n k))))
  · intro x i
    simpa only [Fin.append_right] using (hR _ (hf x)).2 i

/-- For the formula presentation of Lemma 3.26, the zero-weight complex points satisfy exactly
the original real algebraic formula. -/
theorem Data.complexDomain_ofAlgFormulas (φ : AlgFormula ℝ m) (ψ : AlgFormula ℝ (m + n))
    (hgraph : ∀ z : Fin (m + n) → ℂ, ψ.holdsIn z →
      φ.holdsIn (z ∘ Fin.castAdd n) ∧ ∀ i, z (Fin.natAdd m i) ≠ 0)
    (htotal : ∀ (x : Fin m → ℂ), φ.holdsIn x → ∃! y : Fin n → ℂ,
      ψ.holdsIn (Fin.append x y))
    {N : ℕ} (hbound : FieldBoundedProjection.Bounded {z : Fin (m + n) → ℂ | ψ.holdsIn z}
      (Fin.natAdd m) N) :
    kummerCoordComplexImage 1 (fun _ => 0)
        (Data.ofAlgFormulas φ ψ hgraph htotal hbound).object.obj.domain.carrier =
      {x : Fin m → ℂ | φ.holdsIn x} := by
  rw [Data.complexDomain]
  ext x
  change (ambientComplexResidueHom ambient ∘ x) ∈ KummerReal.liftRealFormulaSet (ringFormula φ) ↔
    φ.holdsIn x
  rw [KummerReal.liftRealFormulaSet_complex_iff, ringFormula_realize_complex]

end MotivicMilnor.Section3.SmoothProjectiveResidue
