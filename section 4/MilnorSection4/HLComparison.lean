import MilnorSection4.Lemma422
import MilnorSection4.RealVarietyEuler
import MilnorSection3.Variety.DihedralForgetful
import Section2.FixedBaseResidueFormulas
import «section 8».ThetaBridge
import «section 8».TruncClasses
import FubiniTheorems.Decomposition.ElementaryRESExtension

/-!
# Comparison with Hrushovski–Loeser

The residue comparison and the Euler characteristic of complex points give the same
integer-valued invariant of the motivic Milnor fiber.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Truncation (dcClass theta_diagonalRESClass)
open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5
open GeneralizedEuler.Section2.OMinimalFieldTheoryExample
open MotivicMilnor.Section2 MotivicMilnor.Section3

namespace MotivicMilnor.Section4

private abbrev P := closedPuiseuxPaperGround
private abbrev ambient := DiamondIntegral.Section8.Closed.ambient

private theorem thetaComplex_real :
    P.B_Γ.real = Set.range (ambient.e ∘ laurentCoefficientEnumeration) := by
  change ((puiseuxPaperGround ambient).S : Set ambient.N) = _
  rw [puiseuxPaperGround_S_eq]
  exact ambient.hB

/-- The comparison from reduced residue classes over the closed complex Puiseux ground
to the modified equivariant Grothendieck ring of complex varieties. -/
def thetaComplex : ReducedRESRing closedPuiseuxPaperGround ≃+* EquivariantVariety.ModifiedRing :=
  ambientPuiseuxComparisonEquiv P.hc ambient.e P.B_Γ thetaComplex_real P.gamma_names

private abbrev diagonalConcrete (X : DiagonalConstructible.Object) :=
  letI : LRV.Structure PuiseuxOriginal.Carrier := canonicalInterpret
  letI : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  rationalDescendedSet X.weights X.domain X.definable

private abbrev diagonalConcreteGround (X : DiagonalConstructible.Object) :=
  letI : LRV.Structure PuiseuxOriginal.Carrier := canonicalInterpret
  letI : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  GammaGroundDefSet.ofReal (hc := canonicalInterpret_isCanonical)
    (ground := EmptyGammaGround.base (Set.range laurentCoefficientEnumeration))
    ⟨(diagonalConcrete X).carrier, laurentCoefficientEnumeration_range.symm ▸
      (diagonalConcrete X).definable⟩

private abbrev diagonalExtendedGround (X : DiagonalConstructible.Object) :=
  letI : LRV.Structure PuiseuxOriginal.Carrier := canonicalInterpret
  letI : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  elementaryNativeRVExtension canonicalInterpret_isCanonical P.hc ambient.e
    laurentCoefficientEnumeration (diagonalConcreteGround X)

-- The descended Kummer set gives an ambient residue representative of the diagonal class.
private def diagonalRESObject (X : DiagonalConstructible.Object) :
    GammaGroundRESObject P.hc P.B_Γ X.arity :=
  letI : LRV.Structure PuiseuxOriginal.Carrier := canonicalInterpret
  letI : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  nativeRESObjectOfGammaSet P.hc P.B_Γ
    (GammaGroundDefSet.ofReal ⟨(diagonalExtendedGround X).carrier, thetaComplex_real.symm ▸
      (EmptyGammaGround.toReal P.hc (diagonalExtendedGround X)).definable⟩)
    (elementaryNativeRVExtension_finite canonicalInterpret_isCanonical P.hc ambient.e
      laurentCoefficientEnumeration (diagonalConcreteGround X) (by
        change ((fun t i => Values.vrv (t i)) '' (diagonalConcrete X).carrier).Finite
        exact (rationalDescendedSet_finite_values X.weights X.domain X.definable).subset
          (fun _ ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩)))

private theorem mem_diagonalRESObject (X : DiagonalConstructible.Object)
    (a : Fin X.arity → PuiseuxOriginal.RV) :
    (fun i => ComplexPairs.ambientRVOfNormal ambient (a i)) ∈
      (diagonalRESObject X).obj.domain.carrier ↔
        ∃ z ∈ X.domain, (fun i => linePoint (X.weights i) (z i)) = a := by
  let _ : LRV.Structure PuiseuxOriginal.Carrier := canonicalInterpret
  let _ : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  have hE : (fun i => ComplexPairs.ambientRVOfNormal ambient (a i)) =
      elementaryRVMap ambient.e ∘ (fun i => rvTag (a i)) := by
    funext i
    exact Subtype.ext (ComplexPairs.ambientRVOfNormal_val ambient (a i))
  change (fun i => ComplexPairs.ambientRVOfNormal ambient (a i)) ∈
    (diagonalExtendedGround X).carrier ↔ _
  rw [hE, elementaryNativeRVExtension_mem_image]
  change (fun i => rvTag (a i)) ∈ (diagonalConcrete X).carrier ↔ _
  rw [rationalDescent_mem_image _ _ _ X.invariant]
  exact exists_congr fun z => and_congr_right fun _ =>
    ⟨fun h => funext fun i => Sum.inr.inj (congrArg Subtype.val (congrFun h i)),
      fun h => congrArg (fun b i => rvTag (b i)) h⟩

private abbrev reducedClassOf {k : ℕ} (U : GammaGroundRESObject P.hc P.B_Γ k) :
    ReducedRESRing P :=
  Retraction.resToReducedRES P
    (Algebra.GrothendieckAddGroup.of (gammaGroundRESDirectSumClass U))

private theorem thetaComplex_diagonal (X : DiagonalConstructible.Object) :
    thetaComplex (reducedClassOf (diagonalRESObject X)) = dcClass X := by
  let _ : LRV.Structure PuiseuxOriginal.Carrier := canonicalInterpret
  let _ : PuiseuxOriginal.Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
  let U := diagonalRESObject X
  let C := Section3RVChartBridge.chartRES U
  have hcls : reducedClassOf U = nativeRESChartClass C := by
    change RESDimensionFreeReduction.fromOrdinary P.B_Γ
      ((Section3RESRingEquivalences.ordinary P.hc P.B_Γ).symm
        (Section3RESClassCuts.ordinaryClass U)) = _
    rw [Section3RESRingEquivalences.ordinary_symm_class]
    rfl
  rw [hcls]
  obtain ⟨D, hD, hmem, hTheta⟩ := DiamondIntegral.Section8.Truncation.ambient_chart_class
    P.hc ambient.e P.B_Γ thetaComplex_real P.gamma_names C
  have hcarrier : D.carrier = (diagonalConcrete X).carrier := by
    ext x
    rw [hmem]
    have hval : (fun i => ambient.e (x i).val) = rvValues (elementaryRVMap ambient.e ∘ x) := rfl
    rw [hval]
    change rvValues (elementaryRVMap ambient.e ∘ x) ∈
      Section3RVCodeBridge.rawDomain U.obj.domain ↔ _
    exact (mem_rawDomain_iff U.obj.domain _).trans
      (elementaryNativeRVExtension_mem_image canonicalInterpret_isCanonical P.hc ambient.e
        laurentCoefficientEnumeration (diagonalConcreteGround X) x)
  change ambientPuiseuxComparison P.hc ambient.e P.B_Γ thetaComplex_real P.gamma_names
      (nativeRESChartClass C) = _
  rw [hTheta, resSetClass_congr _ _ _ hD _ hcarrier]
  change theta_5_14_concrete (RESDimensionFreeReduction.quotient originalPuiseuxGround
      (diagonalRESClass X)) = _
  exact theta_diagonalRESClass X

section ComplexPoints

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

open Semialgebraic

/-- The real coordinate of the chosen complex coordinate. -/
def complexRealIndex {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩

/-- The imaginary coordinate of the chosen complex coordinate. -/
def complexImagIndex {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩

private def complexCoord {n : ℕ} (j : Fin (2 * n)) : Fin n :=
  ⟨j.val / 2, by have := j.isLt; omega⟩

/-- Real and imaginary parts, interleaved in the order of the complex coordinates. -/
def complexRealTuple {n : ℕ} (z : Fin n → ℂ) (j : Fin (2 * n)) : ℝ :=
  if j.val % 2 = 0 then (z (complexCoord j)).re else (z (complexCoord j)).im

@[simp] theorem complexRealTuple_real {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    complexRealTuple z (complexRealIndex i) = (z i).re := by
  have h : complexCoord (complexRealIndex i) = i := Fin.ext (by
    change 2 * i.val / 2 = i.val
    omega)
  have hi : (complexRealIndex i).val % 2 = 0 := by change 2 * i.val % 2 = 0; omega
  rw [complexRealTuple, ite_eq_left hi, h]

@[simp] theorem complexRealTuple_imag {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    complexRealTuple z (complexImagIndex i) = (z i).im := by
  have h : complexCoord (complexImagIndex i) = i := Fin.ext (by
    change (2 * i.val + 1) / 2 = i.val
    omega)
  have hi : (complexImagIndex i).val % 2 ≠ 0 := by change (2 * i.val + 1) % 2 ≠ 0; omega
  rw [complexRealTuple, ite_eq_right hi, h]

private def complexFromReal {n : ℕ} (x : Fin (2 * n) → ℝ) (i : Fin n) : ℂ :=
  ⟨x (complexRealIndex i), x (complexImagIndex i)⟩

private theorem complexFromReal_complexRealTuple {n : ℕ} (z : Fin n → ℂ) :
    complexFromReal (complexRealTuple z) = z := by
  funext i
  apply Complex.ext <;> simp [complexFromReal]

private theorem complexRealTuple_complexFromReal {n : ℕ} (x : Fin (2 * n) → ℝ) :
    complexRealTuple (complexFromReal x) = x := by
  funext j
  by_cases hj : j.val % 2 = 0
  · rw [complexRealTuple, ite_eq_left hj]
    change x (complexRealIndex (complexCoord j)) = x j
    congr 1
    exact Fin.ext (by change 2 * (j.val / 2) = j.val; omega)
  · rw [complexRealTuple, ite_eq_right hj]
    change x (complexImagIndex (complexCoord j)) = x j
    congr 1
    exact Fin.ext (by change 2 * (j.val / 2) + 1 = j.val; omega)

/-- A subset of complex affine space in real and imaginary coordinates. -/
def complexRealCarrier {n : ℕ} (S : Set (Fin n → ℂ)) : Set (Fin (2 * n) → ℝ) :=
  complexFromReal ⁻¹' S

theorem complexRealCarrier_eq_image {n : ℕ} (S : Set (Fin n → ℂ)) :
    complexRealCarrier S = complexRealTuple '' S := by
  ext x
  constructor
  · intro hx
    exact ⟨complexFromReal x, hx, complexRealTuple_complexFromReal x⟩
  · rintro ⟨z, hz, rfl⟩
    change complexFromReal (complexRealTuple z) ∈ S
    rwa [complexFromReal_complexRealTuple]

private theorem realPolynomialParts {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    ∃ a b : MvPolynomial (Fin (2 * n)) ℝ, ∀ x,
      MvPolynomial.eval x a = (MvPolynomial.eval (complexFromReal x) p).re ∧
      MvPolynomial.eval x b = (MvPolynomial.eval (complexFromReal x) p).im := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c.re, MvPolynomial.C c.im, fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hp⟩ := hp
    obtain ⟨c, d, hq⟩ := hq
    exact ⟨a + c, b + d, fun x => by
      simp only [MvPolynomial.eval_add, Complex.add_re, Complex.add_im, hp x, hq x, and_self]⟩
  | mul_X p i hp =>
    obtain ⟨a, b, hp⟩ := hp
    let u : MvPolynomial (Fin (2 * n)) ℝ := MvPolynomial.X (complexRealIndex i)
    let v : MvPolynomial (Fin (2 * n)) ℝ := MvPolynomial.X (complexImagIndex i)
    refine ⟨a * u - b * v, a * v + b * u, fun x => ?_⟩
    simp only [u, v, MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_add,
      MvPolynomial.eval_sub, Complex.mul_re, Complex.mul_im, hp x, complexFromReal, and_self]

/-- A constructible complex set is semialgebraic in real and imaginary coordinates. -/
theorem complexRealCarrier_semialgebraic {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : RealConstructible.IsAlgConstructible S) : IsSemialgebraic (complexRealCarrier S) := by
  obtain ⟨φ, rfl⟩ := hS
  induction φ with
  | zero p =>
    obtain ⟨a, b, h⟩ := realPolynomialParts p
    have hs : complexRealCarrier {z | (RealConstructible.AlgFormula.zero p).holds z} =
        {x | MvPolynomial.eval x a = 0} ∩ {x | MvPolynomial.eval x b = 0} := by
      ext x
      simp only [complexRealCarrier, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff,
        RealConstructible.AlgFormula.holds_zero, (h x).1, (h x).2]
      constructor
      · intro hzero
        rw [hzero]
        exact ⟨rfl, rfl⟩
      · exact fun hz => Complex.ext hz.1 hz.2
    rw [hs]
    exact (isSemialgebraic_eq_zero a).inter (isSemialgebraic_eq_zero b)
  | and φ ψ hφ hψ => exact hφ.inter hψ
  | neg φ hφ => exact hφ.compl

/-- Constructibility from a formula in the algebraically closed field of complex numbers. -/
theorem algConstructible_of_complexDefinable {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : (Set.univ : Set ℂ).Definable Language.ring S) : RealConstructible.IsAlgConstructible S := by
  have hs := (KummerReal.isComplexConstructible_iff_definable S).mpr hS
  clear hS
  induction hs with
  | zeroSet p => exact RealConstructible.isAlgConstructible_zeroSet p
  | compl _ ih => exact ih.compl
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂

private def complexRealCast (n m : ℕ) : Fin (2 * (n + m)) ≃ Fin (2 * n + 2 * m) :=
  Fin.castOrderIso (Nat.mul_add 2 n m) |>.toEquiv

private theorem complexFromReal_cast_left {n m : ℕ} (z : Fin (2 * n + 2 * m) → ℝ) :
    complexFromReal (z ∘ complexRealCast n m) ∘ Fin.castAdd m =
      complexFromReal (z ∘ Fin.castAdd (2 * m)) := by
  funext i
  apply Complex.ext
  · change z (complexRealCast n m (complexRealIndex (Fin.castAdd m i))) =
      z (Fin.castAdd (2 * m) (complexRealIndex i))
    congr 1
  · change z (complexRealCast n m (complexImagIndex (Fin.castAdd m i))) =
      z (Fin.castAdd (2 * m) (complexImagIndex i))
    congr 1

private theorem complexFromReal_cast_right {n m : ℕ} (z : Fin (2 * n + 2 * m) → ℝ) :
    complexFromReal (z ∘ complexRealCast n m) ∘ Fin.natAdd n =
      complexFromReal (z ∘ Fin.natAdd (2 * n)) := by
  funext i
  apply Complex.ext
  · change z (complexRealCast n m (complexRealIndex (Fin.natAdd n i))) =
      z (Fin.natAdd (2 * n) (complexRealIndex i))
    congr 1
    exact Fin.ext (by change 2 * (n + i.val) = 2 * n + 2 * i.val; omega)
  · change z (complexRealCast n m (complexImagIndex (Fin.natAdd n i))) =
      z (Fin.natAdd (2 * n) (complexImagIndex i))
    congr 1
    exact Fin.ext (by change 2 * (n + i.val) + 1 = 2 * n + (2 * i.val + 1); omega)

private def complexRealEquiv {n : ℕ} (S : Set (Fin n → ℂ)) : complexRealCarrier S ≃ S where
  toFun x := ⟨complexFromReal x.val, x.property⟩
  invFun z := ⟨complexRealTuple z.val, by
    change complexFromReal (complexRealTuple z.val) ∈ S
    rw [complexFromReal_complexRealTuple]
    exact z.property⟩
  left_inv x := Subtype.ext (complexRealTuple_complexFromReal x.val)
  right_inv z := Subtype.ext (complexFromReal_complexRealTuple z.val)

private theorem cls_complexProduct {n m : ℕ} {S : Set (Fin n → ℂ)} {T : Set (Fin m → ℂ)}
    (hS : RealConstructible.IsAlgConstructible S) (hT : RealConstructible.IsAlgConstructible T) :
    KDef.clsSet
      (complexRealCarrier {z | z ∘ Fin.castAdd m ∈ S ∧ z ∘ Fin.natAdd n ∈ T})
      (complexRealCarrier_semialgebraic (hS.prod hT)) =
      KDef.clsSet (complexRealCarrier S) (complexRealCarrier_semialgebraic hS) *
        KDef.clsSet (complexRealCarrier T) (complexRealCarrier_semialgebraic hT) := by
  rw [← KDef.clsSet_prod]
  let e := complexRealCast n m
  let A := complexRealCarrier {z | z ∘ Fin.castAdd m ∈ S ∧ z ∘ Fin.natAdd n ∈ T}
  let B := semialgebraicProd (complexRealCarrier S) (complexRealCarrier T)
  have h (z : Fin (2 * n + 2 * m) → ℝ) : z ∘ e ∈ A ↔ z ∈ B := by
    simp [A, B, e, complexRealCarrier, semialgebraicProd, complexFromReal_cast_left,
      complexFromReal_cast_right]
  let f : A ≃ B :=
    { toFun := fun x => ⟨x.val ∘ e.symm, (h _).mp (by simp [Function.comp_def, x.property])⟩
      invFun := fun y => ⟨y.val ∘ e, (h _).mpr y.property⟩
      left_inv := fun x => Subtype.ext (by funext j; simp)
      right_inv := fun y => Subtype.ext (by funext j; simp) }
  let X : Semialgebraic.Object ℝ := ⟨_, A, complexRealCarrier_semialgebraic (hS.prod hT)⟩
  let Y : Semialgebraic.Object ℝ :=
    ⟨_, B, isSemialgebraic_prod (complexRealCarrier_semialgebraic hS)
      (complexRealCarrier_semialgebraic hT)⟩
  let g := ContinuousMap.ofPolynomial X Y (fun j => MvPolynomial.X (e.symm j))
    (fun x => by
      change (fun j => MvPolynomial.eval x.val (MvPolynomial.X (e.symm j))) ∈ B
      simp only [MvPolynomial.eval_X]
      exact (f x).property)
  apply KDef.clsSet_bij
  have hg : g.toFun = f := by
    funext x
    apply Subtype.ext
    funext j
    exact MvPolynomial.eval_X _
  have hgraph := g.semialgebraic_graph
  change IsSemialgebraic (semialgebraicGraph g.toFun) at hgraph
  exact ⟨⟨f, hg ▸ hgraph⟩⟩

private def complexGraphToSemialgebraicBij {n m : ℕ}
    {S : Set (Fin n → ℂ)} {T : Set (Fin m → ℂ)} (f : S ≃ T)
    (hf : RealConstructible.IsAlgConstructible (framedEquivGraph S T f)) :
    SemialgebraicBij (complexRealCarrier S) (complexRealCarrier T) := by
  let fR := (complexRealEquiv S).trans (f.trans (complexRealEquiv T).symm)
  refine ⟨fR, ?_⟩
  have hgraph : semialgebraicGraph fR =
      (fun z => z ∘ complexRealCast n m) ⁻¹' complexRealCarrier (framedEquivGraph S T f) := by
    ext z
    simp only [semialgebraicGraph, Set.mem_ofPred_eq, Set.mem_preimage, complexRealCarrier,
      framedEquivGraph, ← Function.comp_def (f := complexFromReal (z ∘ complexRealCast n m)),
      complexFromReal_cast_left, complexFromReal_cast_right]
    constructor
    · rintro ⟨hx, he⟩
      refine ⟨⟨_, hx⟩, rfl, ?_⟩
      rw [← he]
      change complexFromReal (complexRealTuple _) = _
      exact complexFromReal_complexRealTuple _
    · rintro ⟨x, hx, hy⟩
      have hx' : complexFromReal (z ∘ Fin.castAdd (2 * m)) ∈ S := hx.symm ▸ x.property
      refine ⟨hx', ?_⟩
      have he : (complexRealEquiv S) ⟨_, hx'⟩ = x := Subtype.ext hx
      change complexRealTuple (f ((complexRealEquiv S) ⟨_, hx'⟩)).val = _
      rw [he, ← hy, complexRealTuple_complexFromReal]
  rw [hgraph]
  exact (complexRealCarrier_semialgebraic hf).preimage_coordinates _

private theorem cls_complexScissor {n : ℕ} {S T : Set (Fin n → ℂ)}
    (hS : RealConstructible.IsAlgConstructible S) (hT : RealConstructible.IsAlgConstructible T) :
    KDef.clsSet (complexRealCarrier S) (complexRealCarrier_semialgebraic hS) =
      KDef.clsSet (complexRealCarrier (S ∩ T)) (complexRealCarrier_semialgebraic (hS.inter hT)) +
      KDef.clsSet (complexRealCarrier (S \ T)) (complexRealCarrier_semialgebraic (hS.sdiff hT)) := by
  have hUnion : complexRealCarrier S =
      complexRealCarrier (S ∩ T) ∪ complexRealCarrier (S \ T) := by
    ext x
    change complexFromReal x ∈ S ↔
      (complexFromReal x ∈ S ∧ complexFromReal x ∈ T) ∨
        (complexFromReal x ∈ S ∧ complexFromReal x ∉ T)
    tauto
  exact (KDef.cls_eq_of_domain_eq _ _ hUnion).trans
    (KDef.cls_disjointUnion _ _ (Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2))

private def diagonalComplexToKDefInvariant : DiagonalConstructible.Invariant (KDef ℝ) where
  value X := KDef.clsSet (complexRealCarrier X.domain)
    (complexRealCarrier_semialgebraic (algConstructible_of_complexDefinable X.definable))
  unit := KDef.cls_unit
  product X Y :=
    cls_complexProduct (algConstructible_of_complexDefinable X.definable)
      (algConstructible_of_complexDefinable Y.definable)
  iso _ _ e := KDef.clsSet_bij _ _
    ⟨complexGraphToSemialgebraicBij e.equiv
      (algConstructible_of_complexDefinable e.graph_definable)⟩
  empty X hX := KDef.cls_empty ⟨_, complexRealCarrier X.domain,
    complexRealCarrier_semialgebraic (algConstructible_of_complexDefinable X.definable)⟩
    (by simp [complexRealCarrier, hX])
  scissor X _ hD _ := cls_complexScissor (algConstructible_of_complexDefinable X.definable)
    (algConstructible_of_complexDefinable hD)

private def diagonalComplexToKDef : DiagonalConstructible.Ring →+* KDef ℝ :=
  DiagonalConstructible.lift diagonalComplexToKDefInvariant

private theorem diagonalComplexToKDef_class (X : DiagonalConstructible.Object) :
    diagonalComplexToKDef (DiagonalConstructible.objectClass X) =
      KDef.clsSet (complexRealCarrier X.domain)
        (complexRealCarrier_semialgebraic (algConstructible_of_complexDefinable X.definable)) :=
  DiagonalConstructible.lift_objectClass _ _

private def rawComplexToKDef : EquivariantVariety.Ring →+* KDef ℝ :=
  diagonalComplexToKDef.comp EquivariantVariety.toDiagonalRing

private theorem diagonalComplexToKDef_linearActionIdeal :
    DiagonalConstructible.linearActionIdeal ≤ RingHom.ker diagonalComplexToKDef := by
  apply Ideal.span_le.mpr
  rintro _ ⟨X, n, q, rfl⟩
  change diagonalComplexToKDef _ = 0
  rw [map_sub, DiagonalConstructible.objectClass_product, DiagonalConstructible.objectClass_product,
    map_mul, map_mul, diagonalComplexToKDef_class (DiagonalConstructible.affineSpace q),
    diagonalComplexToKDef_class (DiagonalConstructible.affineSpace (fun _ : Fin n => 0))]
  exact sub_self _

private theorem rawComplexToKDef_linearActionIdeal :
    EquivariantVariety.linearActionIdeal ≤ RingHom.ker rawComplexToKDef := by
  rw [← geometric_linearActionIdeal_correspondence, Ideal.map_le_iff_le_comap]
  intro x hx
  change diagonalComplexToKDef (EquivariantVariety.toDiagonalRing (DiagonalConstructible.toVarietyRing x)) = 0
  have h := DFunLike.congr_fun toDiagonalRing_toVarietyRing x
  change EquivariantVariety.toDiagonalRing (DiagonalConstructible.toVarietyRing x) = x at h
  rw [h]
  exact diagonalComplexToKDef_linearActionIdeal hx

private def modifiedComplexToKDef : EquivariantVariety.ModifiedRing →+* KDef ℝ :=
  Ideal.Quotient.lift _ rawComplexToKDef fun _ hx => rawComplexToKDef_linearActionIdeal hx

open AlgebraicGeometry CategoryTheory Topology

private theorem rationalAffineObject_zero_action {n : ℕ} (η : CompatibleRoots ℂ) :
    ((rationalAffineObject (fun _ : Fin n => (0 : ℚ))).action η).asIso.hom = 𝟙 _ := by
  change (algebraSpecAction (rationalPolynomialAction (fun _ : Fin n => -(0 : ℚ))) η).asIso.hom =
    𝟙 _
  rw [algebraSpecAction_hom]
  have hhom : (rationalPolynomialAction (fun _ : Fin n => -(0 : ℚ)) η⁻¹).toAlgHom =
      AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    change rationalPolynomialHom (fun _ => -(0 : ℚ)) η⁻¹ (MvPolynomial.X i) =
      MvPolynomial.X i
    simp [rationalPolynomialHom]
  have hr : (rationalPolynomialAction (fun _ : Fin n => -(0 : ℚ)) η⁻¹).toRingHom =
      RingHom.id (MvPolynomial (Fin n) ℂ) :=
    congrArg AlgHom.toRingHom hhom
  rw [hr]
  exact Spec.map_id _

-- Forget the actions while keeping all underlying immersions in the presentation.
private def trivialDiagonalPresentation {X : EquivariantVariety.Object}
    (c : DiagonalVarietyPresentation X) :
    DiagonalVarietyPresentation (underlyingComplex X).trivialObject where
  presentation :=
    { index := c.presentation.index
      finite := c.presentation.finite
      piece := fun i => (underlyingComplex (c.presentation.piece i)).trivialObject
      inclusion := fun i => (underlyingComplexMorphism (c.presentation.inclusion i)).trivialMorphism
      immersion := c.presentation.immersion
      contained := c.presentation.contained
      partition := c.presentation.partition }
  arity := c.arity
  weights := fun _ _ => 0
  embedding i :=
    { hom := (c.embedding i).hom
      overC := (c.embedding i).overC
      equivariant η := by
        rw [rationalAffineObject_zero_action]
        change (𝟙 _) ≫ (c.embedding i).hom = (c.embedding i).hom ≫ (𝟙 _)
        simp }
  immersion := c.immersion

private def spectrumLocusClass {n : ℕ}
    (D : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) (hD : IsConstructible D) : KDef ℝ :=
  KDef.clsSet (complexRealCarrier {x | complexTupleSpectrumPoint x ∈ D})
    (complexRealCarrier_semialgebraic (algConstructible_of_complexDefinable
      (complex_constructible_domain_definable D hD)))

private theorem spectrumLocusClass_congr {n : ℕ}
    {D E : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))} (hD : IsConstructible D)
    (hE : IsConstructible E) (h : D = E) :
    spectrumLocusClass D hD = spectrumLocusClass E hE := by
  subst E
  rfl

private theorem rawComplexToKDef_presentation {X : EquivariantVariety.Object}
    (c : DiagonalVarietyPresentation X) :
    let _ := c.presentation.finite
    rawComplexToKDef (EquivariantVariety.objectClass X) =
      ∑ i, spectrumLocusClass (Set.range (c.embedding i).hom) (by
        let _ := c.immersion i
        let _ := (rationalAffineObject (c.weights i)).noetherian
        exact locallyClosed_constructible_of_noetherian (c.embedding i).hom.isLocallyClosed_range) := by
  simp only [rawComplexToKDef, RingHom.comp_apply, EquivariantVariety.toDiagonalRing_objectClass,
    geometricPreimage_eq_presentation X c, DiagonalVarietyPresentation.preimage, map_sum,
    diagonalComplexToKDef_class]
  rfl

private theorem trivialDiagonalPresentation_range {X : EquivariantVariety.Object}
    (c : DiagonalVarietyPresentation X) (i : c.presentation.index) :
    Set.range ((trivialDiagonalPresentation c).embedding i).hom =
      Set.range (c.embedding i).hom := rfl

private theorem rawComplexToKDef_trivialize (X : EquivariantVariety.Object) :
    rawComplexToKDef (EquivariantVariety.objectClass X) =
      rawComplexToKDef (EquivariantVariety.objectClass (underlyingComplex X).trivialObject) := by
  obtain ⟨c⟩ := diagonal_variety_presentation X
  exact (rawComplexToKDef_presentation c).trans
    ((Finset.sum_congr rfl fun i _ =>
      spectrumLocusClass_congr _ _ (trivialDiagonalPresentation_range c i).symm).trans
        (rawComplexToKDef_presentation (trivialDiagonalPresentation c)).symm)

private def trivialComplexActionInvariant : Variety.Invariant ℂ EquivariantVariety.Ring where
  toFun X := EquivariantVariety.objectClass X.toComplex.trivialObject
  iso e := EquivariantVariety.objectClass_iso
    ⟨e.iso, e.overBase, fun _ => by simp [ComplexVariety.trivialObject]⟩
  empty := EquivariantVariety.objectClass_empty _ (Variety.emptyObject_isEmpty ℂ)
  unit := EquivariantVariety.objectClass_unit _ (inferInstanceAs (IsIso (𝟙 (Spec (.of ℂ)))))
  product X Y := by
    let C := Variety.productPresentation X Y
    exact EquivariantVariety.objectClass_product _ _ _
      ⟨C.iso, C.overBase, fun _ => by simp [ComplexVariety.trivialObject],
        fun _ => by simp [ComplexVariety.trivialObject]⟩
  scissor h := by
    obtain ⟨i, j, hi, hj, hcomp⟩ := h
    exact EquivariantVariety.objectClass_scissor _ _ _ i.toComplex.trivialMorphism
      j.toComplex.trivialMorphism hi hj hcomp

private def trivialComplexAction : KVarC →+* EquivariantVariety.ModifiedRing :=
  qMu.comp (Variety.lift trivialComplexActionInvariant)

private theorem trivialComplexAction_cls (X : Variety.Object ℂ) :
    trivialComplexAction (Variety.cls X) =
      qMu (EquivariantVariety.objectClass X.toComplex.trivialObject) := by
  rw [trivialComplexAction, RingHom.comp_apply, Variety.lift_cls]
  rfl

private def ordinaryComplexToKDef : KVarC →+* KDef ℝ :=
  modifiedComplexToKDef.comp trivialComplexAction

private theorem modifiedComplexToKDef_forgetMu :
    modifiedComplexToKDef = ordinaryComplexToKDef.comp forgetMu := by
  apply Ideal.Quotient.ringHom_ext
  apply Ideal.Quotient.ringHom_ext (I := EquivariantVariety.relationIdeal)
  apply FreeCommRing.hom_ext
  intro X
  change modifiedComplexToKDef (qMu (EquivariantVariety.objectClass X)) =
    modifiedComplexToKDef (trivialComplexAction (forgetMu (qMu (EquivariantVariety.objectClass X))))
  rw [forgetMu_qMu_objectClass, trivialComplexAction_cls]
  exact rawComplexToKDef_trivialize X

/-- The o-minimal Euler characteristic of the underlying complex points in real and imaginary
coordinates. For complex constructible sets it is the compactly supported Euler characteristic
(M. Coste, *Real algebraic sets*, §1.8), giving the paper's χ_c. The affine line has value 1,
so the homomorphism also factors through the ordinary variety ring modulo the affine line minus
the point. -/
def complexPointEuler (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) : EquivariantVariety.ModifiedRing →+* ℤ :=
  (ominimalEuler hcell heuler ℝ).toRingHom.comp (ordinaryComplexToKDef.comp forgetMu)

/-- On a diagonal constructible generator, take Euler characteristic of the underlying
semialgebraic set of real and imaginary parts. -/
theorem complexPointEuler_dcClass (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (X : DiagonalConstructible.Object) :
    complexPointEuler hcell heuler (DiamondIntegral.Section8.Truncation.dcClass X) =
      ominimalEuler hcell heuler ℝ (KDef.clsSet (complexRealCarrier X.domain)
        (complexRealCarrier_semialgebraic (algConstructible_of_complexDefinable X.definable))) := by
  rw [complexPointEuler, ← modifiedComplexToKDef_forgetMu]
  change ominimalEuler hcell heuler ℝ
    (rawComplexToKDef (DiagonalConstructible.toVarietyRing (DiagonalConstructible.objectClass X))) = _
  rw [rawComplexToKDef, RingHom.comp_apply]
  have h := DFunLike.congr_fun toDiagonalRing_toVarietyRing (DiagonalConstructible.objectClass X)
  change EquivariantVariety.toDiagonalRing (DiagonalConstructible.toVarietyRing
    (DiagonalConstructible.objectClass X)) = _ at h
  rw [h, RingHom.id_apply, diagonalComplexToKDef_class]

private theorem complexPointEuler_realLine (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) :
    ominimalEuler hcell heuler ℝ
      (KDef.clsSet (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ) = -1 := by
  simpa only [realAffineClass, kRVarEuler, RingHom.comp_apply,
    pointsBCRQuot_XiR_cls, Variety.RealPointComparison.pointsBCR_affineLine,
    constructibleToKDef_cls, RealConstructible.affineSpaceObject,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using kRVarEuler_realAffineClass hcell heuler

/-- The complex affine line has Euler characteristic 1. -/
@[simp] theorem complexPointEuler_affineLine (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) :
    complexPointEuler hcell heuler modifiedAffineLineClass = 1 := by
  have he : modifiedAffineLineClass =
      DiamondIntegral.Section8.Truncation.dcClass (DiagonalConstructible.affineLine 0) := by
    unfold modifiedAffineLineClass DiamondIntegral.Section8.Truncation.dcClass
    rw [DiagonalConstructible.affineLine, DiagonalConstructible.toVarietyRing_affineSpace]
  rw [he, complexPointEuler_dcClass]
  have hprod : complexRealCarrier (DiagonalConstructible.affineLine 0).domain =
      semialgebraicProd (Set.univ : Set (Fin 1 → ℝ)) (Set.univ : Set (Fin 1 → ℝ)) := by
    ext x
    simp [complexRealCarrier, DiagonalConstructible.affineLine, DiagonalConstructible.affineSpace,
      DiagonalConstructible.ofSet, semialgebraicProd]
  have hcls : KDef.clsSet (complexRealCarrier (DiagonalConstructible.affineLine 0).domain)
        (complexRealCarrier_semialgebraic (algConstructible_of_complexDefinable
          (DiagonalConstructible.affineLine 0).definable)) =
      KDef.clsSet (semialgebraicProd (Set.univ : Set (Fin 1 → ℝ)) (Set.univ : Set (Fin 1 → ℝ)))
        (isSemialgebraic_prod isSemialgebraic_univ isSemialgebraic_univ) :=
    KDef.cls_eq_of_domain_eq _ _ hprod
  rw [hcls, KDef.clsSet_prod isSemialgebraic_univ isSemialgebraic_univ, map_mul,
    complexPointEuler_realLine hcell heuler, neg_mul_neg, one_mul]

private theorem forgetMu_modifiedAffineLineClass :
    forgetMu modifiedAffineLineClass =
      Variety.cls (Variety.RealPointComparison.affineSpace ℂ 1) := by
  change forgetMu (qMu (EquivariantVariety.objectClass (rationalAffineObject (0 : Fin 1 → ℚ)))) = _
  rw [forgetMu_qMu_objectClass]
  rfl

/-- The affine-line relation in the ordinary Grothendieck ring of complex varieties. -/
def complexAffineRelation : Ideal KVarC :=
  Ideal.span {Variety.cls (Variety.RealPointComparison.affineSpace ℂ 1) - 1}

/-- The Euler characteristic of complex points on the quotient by the affine-line relation. -/
def complexPointEulerQuot (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) : (KVarC ⧸ complexAffineRelation) →+* ℤ := by
  let e := (ominimalEuler hcell heuler ℝ).toRingHom.comp ordinaryComplexToKDef
  refine Ideal.Quotient.lift complexAffineRelation e (fun x hx => ?_)
  have hker : complexAffineRelation ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    change e (Variety.cls (Variety.RealPointComparison.affineSpace ℂ 1) - 1) = 0
    rw [map_sub, map_one, ← forgetMu_modifiedAffineLineClass]
    change complexPointEuler hcell heuler modifiedAffineLineClass - 1 = 0
    rw [complexPointEuler_affineLine, sub_self]
  exact hker hx

/-- Forgetting the action and passing to the affine-line quotient gives the paper's compactly
supported Euler characteristic. -/
theorem complexPointEuler_factorization (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) :
    complexPointEuler hcell heuler =
      (complexPointEulerQuot hcell heuler).comp
        ((Ideal.Quotient.mk complexAffineRelation).comp forgetMu) :=
  rfl

end ComplexPoints

section RealResidueInclusion

open ComplexResidue

private abbrev realO := realPuiseuxValuationRing
private abbrev realConvex := realPuiseuxValuationRing_isOrderConvex
private abbrev realM := realPuiseuxTCVFStructure
private abbrev realB := realPuiseuxOrdFullBase
private abbrev residueEquiv := realPuiseuxResidueEquiv

private theorem exists_residue_polynomial_term {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    letI := residueLinearOrder realO realConvex
    letI := standardStructure (Residue realO)
    ∃ t : orderedFieldLanguage.Term (ℝ ⊕ Fin n), ∀ x : Fin n → Residue realO,
      residueEquiv (t.realize (Sum.elim residueEquiv.symm x)) = p.eval (residueEquiv ∘ x) := by
  let _ := residueLinearOrder realO realConvex
  let _ := standardStructure (Residue realO)
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact ⟨.var (.inl r), fun x => by
      rw [MvPolynomial.eval_C]
      exact residueEquiv.apply_symm_apply r⟩
  | add p q hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨u, hu⟩ := hq
    let z : orderedFieldLanguage.Term (ℝ ⊕ Fin n) := .func Func.zero Fin.elim0
    let nu : orderedFieldLanguage.Term (ℝ ⊕ Fin n) := .func Func.sub ![z, u]
    refine ⟨.func Func.sub ![t, nu], fun x => ?_⟩
    change residueEquiv (t.realize (Sum.elim residueEquiv.symm x) -
      (0 - u.realize (Sum.elim residueEquiv.symm x))) = _
    rw [map_sub residueEquiv, map_sub residueEquiv, map_zero residueEquiv, ht, hu,
      MvPolynomial.eval_add, zero_sub, sub_neg_eq_add]
  | mul_X p i hp =>
    obtain ⟨t, ht⟩ := hp
    refine ⟨.func Func.mul ![t, .var (.inr i)], fun x => ?_⟩
    change residueEquiv (t.realize (Sum.elim residueEquiv.symm x) * x i) = _
    rw [map_mul residueEquiv, ht, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rfl

private theorem exists_residue_semialgebraic_formula {n : ℕ} (φ : Semialgebraic.Formula ℝ n) :
    letI := residueLinearOrder realO realConvex
    letI := standardStructure (Residue realO)
    ∃ ψ : orderedFieldLanguage.Formula (ℝ ⊕ Fin n), ψ.IsQF ∧
      ∀ x : Fin n → Residue realO, ψ.Realize (Sum.elim residueEquiv.symm x) ↔
        φ.holds (residueEquiv ∘ x) := by
  let _ := residueLinearOrder realO realConvex
  let _ := standardStructure (Residue realO)
  let z : orderedFieldLanguage.Term (ℝ ⊕ Fin n) := .func Func.zero Fin.elim0
  induction φ with
  | zero p =>
    obtain ⟨t, ht⟩ := exists_residue_polynomial_term p
    refine ⟨t.equal z, (BoundedFormula.IsAtomic.equal _ _).isQF, fun x => ?_⟩
    rw [Formula.realize_equal]
    change t.realize (Sum.elim residueEquiv.symm x) = 0 ↔ p.eval (residueEquiv ∘ x) = 0
    rw [← ht, ← map_zero residueEquiv]
    exact residueEquiv.injective.eq_iff.symm
  | pos p =>
    obtain ⟨t, ht⟩ := exists_residue_polynomial_term p
    let f : orderedFieldLanguage.Formula (ℝ ⊕ Fin n) :=
      Relations.formula₂ (L := orderedFieldLanguage) Rel.le t z
    refine ⟨f.not, (BoundedFormula.IsAtomic.rel _ _).isQF.not, fun x => ?_⟩
    rw [Formula.realize_not]
    change ¬(Relations.formula₂ (L := orderedFieldLanguage) Rel.le t z).Realize _ ↔ _
    rw [Formula.realize_rel₂]
    change ¬t.realize (Sum.elim residueEquiv.symm x) ≤ 0 ↔ 0 < p.eval (residueEquiv ∘ x)
    rw [← realPuiseuxResidueEquiv_le_iff, map_zero, ht, not_le]
  | and φ ψ hp hq =>
    obtain ⟨p, hqp, hp⟩ := hp
    obtain ⟨q, hqq, hq⟩ := hq
    exact ⟨p ⊓ q, hqp.inf hqq, fun x => Formula.realize_inf.trans
      ((hp x).and (hq x))⟩
  | neg φ h =>
    obtain ⟨p, hqp, hp⟩ := h
    exact ⟨p.not, hqp.not, fun x => Formula.realize_not.trans ((hp x).not)⟩

/-- The copy of a real number inside the real Puiseux RV sort. -/
def realResiduePoint (a : ℝ) : RealPuiseuxRV0 :=
  residueRV realO (residueEquiv.symm a)

private theorem realResiduePoint_injective : Function.Injective realResiduePoint :=
  (residueRV_injective realO).comp residueEquiv.symm.injective

/-- Embed a set of real tuples in the residue part of the real Puiseux RV sort. -/
def realResidueCarrier {I : Type} (A : Set (I → ℝ)) : Set (I → RealPuiseuxRV0) :=
  (fun x => realResiduePoint ∘ x) '' A

private theorem realResidueGuard {I : Type} [Finite I] :
    SortedDefinableOver realM realB.carrier
      {a : SortedAssignment (CanonicalSort realO) (RVVariables I) |
        ∀ i, a .rv i ∈ Set.range realResiduePoint} := by
  have hrange : Set.range realResiduePoint = Set.range (residueRV realO) :=
    Function.Surjective.range_comp residueEquiv.symm.surjective _
  have guard (i : I) : SortedDefinableOver realM realB.carrier
      {a : SortedAssignment (CanonicalSort realO) (RVVariables I) |
        a .rv i ∈ Set.range realResiduePoint} := by
    let x : SortedTerm orderedFieldLanguage ℚ
        (fun s => (realB.carrier s : Type) ⊕ RVVariables I s) .rv := .var (.inr i)
    refine ⟨(SortedFormula.equal x rvZeroTerm).disjunction
      (.rel .residueNonzero (Fin.cases x (fun j => j.elim0))), fun a => ?_⟩
    rw [SortedFormula.realize_disjunction, hrange, range_residueRV]
    rfl
  simpa only [Set.ofPred_forall] using SortedDefinableOver.iInter guard

/-- The embedding of a real semialgebraic set is definable in the RV sort. -/
theorem realResidueCarrier_definable {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : Semialgebraic.IsSemialgebraic A) :
    isRVSet realM realB (realResidueCarrier A) := by
  let _ := standardStructure RealPuiseux
  let _ := residueLinearOrder realO realConvex
  let _ := standardStructure (Residue realO)
  obtain ⟨φ, rfl⟩ := hA
  obtain ⟨ψ, hq, hψ⟩ := exists_residue_semialgebraic_formula φ
  obtain ⟨θ, hθ⟩ := exists_lifted_residue_qf realO realConvex realPuiseuxRVPow ψ hq
    (fun r => by cases r; exact ⟨rfl, rfl⟩) (interprets_standardStructure (Residue realO))
  let rename : ∀ s, RVVariables ((ℝ ⊕ Fin n) ⊕ Fin 0) s →
      (realB.carrier s : Type) ⊕ RVVariables (Fin n) s
    | .vf => PEmpty.elim
    | .rv => Sum.elim (Sum.elim (fun r => .inl ⟨realResiduePoint r, Set.mem_univ _⟩)
        Sum.inr) Fin.elim0
  let test := θ.relabel rename
  have test_def : SortedDefinableOver realM realB.carrier
      {a : SortedAssignment (CanonicalSort realO) (RVVariables (Fin n)) |
        test.realize realM (fun s => Sum.elim Subtype.val (a s))} := ⟨test, fun _ => Iff.rfl⟩
  have on_points (x : Fin n → ℝ)
      (a : SortedAssignment (CanonicalSort realO) (RVVariables (Fin n)))
      (ha : realResiduePoint ∘ x = a .rv) :
      test.realize realM (fun s => Sum.elim Subtype.val (a s)) ↔ φ.holds x := by
    let y := residueEquiv.symm ∘ x
    have assign : (fun s => Sum.elim Subtype.val (a s) ∘ rename s) =
        rvTermAssignment (Z := CanonicalSort realO) (residueRV realO ∘
          Sum.elim (Sum.elim residueEquiv.symm y) (Fin.elim0 : Fin 0 → Residue realO)) := by
      funext s i
      cases s with
      | vf => exact i.elim
      | rv =>
        rcases i with (r | j) | j
        · rfl
        · exact (congrFun ha j).symm
        · exact j.elim0
    have hy : residueEquiv ∘ y = x := funext fun i => residueEquiv.apply_symm_apply _
    dsimp only [test]
    rw [SortedFormula.realize_relabel, assign]
    exact (hθ _ _).trans ((hψ y).trans (hy ▸ Iff.rfl))
  unfold isRVSet
  convert (realResidueGuard (I := Fin n)).inter test_def using 1
  ext a
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨fun i => ⟨x i, congrFun he i⟩, (on_points x a he).mpr hx⟩
  · rintro ⟨hx, ht⟩
    choose x he using hx
    exact ⟨x, (on_points x a (funext he)).mp ht, funext he⟩

/-- The embedded residue carrier has finite signed value support. -/
theorem realResidueCarrier_finite {n : ℕ} (A : Set (Fin n → ℝ)) :
    (Set.range fun x : realResidueCarrier A => realPuiseuxSignedLabel ∘ x.val).Finite :=
  Lemma422Tubes.realResidueTuple_finite _ (by
    rintro _ ⟨x, _, rfl⟩ i
    exact (Set.ext_iff.mp (range_residueRV realO) _).mp ⟨residueEquiv.symm (x i), rfl⟩)

private theorem realResidueTuple_injective {I : Type} :
    Function.Injective (fun x : I → ℝ => realResiduePoint ∘ x) :=
  fun _ _ h => funext fun i => realResiduePoint_injective (congrFun h i)

private def realResidueCarrierEquiv {I : Type} (A : Set (I → ℝ)) : A ≃ realResidueCarrier A :=
  Equiv.ofBijective (fun x : A => (⟨realResiduePoint ∘ x.val, ⟨x.val, x.property, rfl⟩⟩ :
    realResidueCarrier A)) ⟨
      fun _ _ h => Subtype.ext (realResidueTuple_injective (congrArg Subtype.val h)),
      fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩

private theorem realResidueCarrierEquiv_apply {I : Type} (A : Set (I → ℝ)) (x : A) :
    (realResidueCarrierEquiv A x).val = realResiduePoint ∘ x.val := rfl

private theorem realResidueCarrier_iso {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (e : SemialgebraicBij A B) :
    RVDefinablyEquivalent realM realB.carrier (realResidueCarrier A) (realResidueCarrier B) := by
  let f := (realResidueCarrierEquiv A).symm.trans (e.equiv.trans (realResidueCarrierEquiv B))
  let p : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  refine ⟨f, ?_⟩
  have hd := isRVSet_precomp p (realResidueCarrier_definable e.semialgebraic_graph)
  change isRVSet realM realB {w | ∃ a : realResidueCarrier A,
    a.val = w ∘ Sum.inl ∧ (f a).val = w ∘ Sum.inr}
  convert hd using 1
  ext w
  have hleft : p ∘ Fin.castAdd m = Sum.inl := funext (fun i => finSumFinEquiv_symm_apply_castAdd i)
  have hright : p ∘ Fin.natAdd n = Sum.inr := funext (fun i => finSumFinEquiv_symm_apply_natAdd i)
  have hf (x : A) : f (realResidueCarrierEquiv A x) = realResidueCarrierEquiv B (e.equiv x) := by
    simp [f]
  constructor
  · rintro ⟨a, ha, hb⟩
    obtain ⟨x, rfl⟩ := (realResidueCarrierEquiv A).surjective a
    rw [hf, realResidueCarrierEquiv_apply] at hb
    rw [realResidueCarrierEquiv_apply] at ha
    refine ⟨Fin.append x.val (e.equiv x).val, (append_mem_semialgebraicGraph _ _ _).mpr
      ⟨x.property, rfl⟩, ?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_apply, Fin.append_left, p, finSumFinEquiv_symm_apply_castAdd]
        using congrFun ha j
    · simpa only [Function.comp_apply, Fin.append_right, p, finSumFinEquiv_symm_apply_natAdd]
        using congrFun hb j
  · rintro ⟨x, hx, he⟩
    obtain ⟨hxA, hxB⟩ := hx
    change realResiduePoint ∘ x = w ∘ p at he
    let a : A := ⟨x ∘ Fin.castAdd m, hxA⟩
    refine ⟨realResidueCarrierEquiv A a, ?_, ?_⟩
    · rw [realResidueCarrierEquiv_apply]
      change (realResiduePoint ∘ x) ∘ Fin.castAdd m = w ∘ Sum.inl
      rw [he, Function.comp_assoc, hleft]
    · rw [hf, realResidueCarrierEquiv_apply]
      have he' : (e.equiv a).val = x ∘ Fin.natAdd n := hxB
      rw [he']
      change (realResiduePoint ∘ x) ∘ Fin.natAdd n = w ∘ Sum.inr
      rw [he, Function.comp_assoc, hright]

/-- Definably equivalent finite-valued RV carriers have the same residue class. -/
theorem realResidueClass_eq {I J : Type} [Finite I] [Finite J]
    {A : Set (I → RealPuiseuxRV0)} {B : Set (J → RealPuiseuxRV0)}
    (hA : isRVSet realM realB A) (hB : isRVSet realM realB B)
    (fA : (Set.range fun x : A => realPuiseuxSignedLabel ∘ x.val).Finite)
    (fB : (Set.range fun x : B => realPuiseuxSignedLabel ∘ x.val).Finite)
    (h : RVDefinablyEquivalent realM realB.carrier A B) :
    classOf (tresSingle A hA fA) = classOf (tresSingle B hB fB) := by
  apply congrArg (SemiringGroupification.of KPlusTRES)
  apply Subtype.ext
  exact (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_iso hA hB h)

private def realResidueObjectClass (X : Semialgebraic.Object ℝ) : KTRES :=
  classOf (tresSingle (realResidueCarrier X.domain)
    (realResidueCarrier_definable X.semialgebraic) (realResidueCarrier_finite X.domain))

private theorem realResidueObjectClass_unit : realResidueObjectClass (defUnitObject ℝ) = 1 := by
  change SemiringGroupification.of KPlusTRES (positiveClass (tresSingle _ _ _)) = 1
  rw [← map_one (SemiringGroupification.of KPlusTRES)]
  apply congrArg (SemiringGroupification.of KPlusTRES)
  apply Subtype.ext
  refine (RVFamily.cls_eq_iff _ _).mpr (RVFamily.single_unit _ ⟨Fin.elim0, ?_⟩)
  ext w
  exact ⟨fun _ => Set.mem_singleton_iff.mpr (funext fun i => i.elim0), fun _ =>
    ⟨Fin.elim0, Set.mem_univ _, funext fun i => i.elim0⟩⟩

private theorem realResidueObjectClass_union {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : Semialgebraic.IsSemialgebraic A) (hB : Semialgebraic.IsSemialgebraic B)
    (hd : Disjoint A B) :
    realResidueObjectClass ⟨n, A ∪ B, hA.union hB⟩ =
      realResidueObjectClass ⟨n, A, hA⟩ + realResidueObjectClass ⟨n, B, hB⟩ := by
  let A' := realResidueCarrier A
  let B' := realResidueCarrier B
  have hd' : Disjoint A' B' := Set.disjoint_image_of_injective realResidueTuple_injective hd
  have hu : realResidueCarrier (A ∪ B) = A' ∪ B' := Set.image_union _ _ _
  unfold realResidueObjectClass classOf
  rw [← map_add]
  apply congrArg (SemiringGroupification.of KPlusTRES)
  apply Subtype.ext
  refine (RVFamily.cls_eq_iff _ _).mpr (RVFamily.iso_symm _ _ ?_)
  have he (X Y : Set (Fin n → RealPuiseuxRV0))
      (hx : isRVSet realM realB X) (hy : isRVSet realM realB Y) (h : X = Y) :
      RVFamily.single (M := realM) (S := realB) X hx =
        RVFamily.single (M := realM) (S := realB) Y hy := by
    subst Y
    rfl
  let ha := realResidueCarrier_definable hA
  let hb := realResidueCarrier_definable hB
  have hab : isRVSet realM realB (A' ∪ B') :=
    hu ▸ realResidueCarrier_definable (hA.union hB)
  change ((RVFamily.single (M := realM) (S := realB) A' ha).append
    (RVFamily.single (M := realM) (S := realB) B' hb)).Iso
    (RVFamily.single (M := realM) (S := realB) (realResidueCarrier (A ∪ B))
      (realResidueCarrier_definable (hA.union hB)))
  rw [he _ _ _ hab hu]
  exact RVFamily.single_cut ha hb hd'

private theorem realResidueObjectClass_product (A B : Semialgebraic.Object ℝ) :
    realResidueObjectClass (defProdObject A B) =
      realResidueObjectClass A * realResidueObjectClass B := by
  let p : Fin (A.arity + B.arity) ≃ Fin A.arity ⊕ Fin B.arity := finSumFinEquiv.symm
  let A' := realResidueCarrier A.domain
  let B' := realResidueCarrier B.domain
  let C := realResidueCarrier (defProdObject A B).domain
  have hc : C = {w | w ∘ p.symm ∈ productSet A' B'} := by
    have hleft : p.symm ∘ Sum.inl = Fin.castAdd B.arity := funext finSumFinEquiv_apply_left
    have hright : p.symm ∘ Sum.inr = Fin.natAdd A.arity := funext finSumFinEquiv_apply_right
    ext w
    change (∃ u ∈ semialgebraicProd A.domain B.domain, realResiduePoint ∘ u = w) ↔
      (w ∘ p.symm) ∘ Sum.inl ∈ A' ∧ (w ∘ p.symm) ∘ Sum.inr ∈ B'
    rw [Function.comp_assoc, Function.comp_assoc, hleft, hright]
    constructor
    · rintro ⟨u, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩⟩
    · rintro ⟨⟨a, ha, hea⟩, b, hb, heb⟩
      refine ⟨Fin.append a b, (append_mem_semialgebraicProd _ _).mpr ⟨ha, hb⟩, ?_⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Function.comp_apply, Fin.append_left] using congrFun hea j
      · simpa only [Function.comp_apply, Fin.append_right] using congrFun heb j
  have hA := realResidueCarrier_definable A.semialgebraic
  have hB := realResidueCarrier_definable B.semialgebraic
  unfold realResidueObjectClass classOf
  rw [← map_mul]
  apply congrArg (SemiringGroupification.of KPlusTRES)
  apply Subtype.ext
  let e : Unit ≃ Unit × Unit :=
    ⟨fun _ => ((), ()), fun _ => (), fun ⟨⟩ => rfl, fun ⟨⟨⟩, ⟨⟩⟩ => rfl⟩
  refine (RVFamily.cls_eq_iff _ _).mpr (RVFamily.iso_retag _ _ e (fun _ => ?_))
  change RVDefinablyEquivalent realM realB.carrier C (productSet A' B')
  rw [hc]
  exact (rv_reindex_equivalent realM realB p _ (rv_product_definable hA hB)).symm

/-- Send a real semialgebraic class to its class in the real Puiseux residue sort. -/
def realResidueInclusion : KDef ℝ →+* KTRES :=
  KDef.lift realResidueObjectClass
    (fun h => by
      obtain ⟨e⟩ := h
      exact realResidueClass_eq _ _ _ _ (realResidueCarrier_iso e))
    realResidueObjectClass_unit realResidueObjectClass_union realResidueObjectClass_product

/-- On a semialgebraic generator, the inclusion takes its coordinatewise residue image. -/
theorem realResidueInclusion_clsSet {n : ℕ} (A : Set (Fin n → ℝ))
    (hA : Semialgebraic.IsSemialgebraic A) :
    realResidueInclusion (KDef.clsSet A hA) =
      classOf (tresSingle (realResidueCarrier A)
        (realResidueCarrier_definable hA) (realResidueCarrier_finite A)) :=
  KDef.lift_cls _ _ _ _ _ ⟨n, A, hA⟩

end RealResidueInclusion

private abbrev O := realPuiseuxValuationRing

private def rvScale (q : ℚ) : RealPuiseuxRV0 :=
  realPuiseuxRVEquiv.symm (Multiplicative.ofAdd q, 1)

private theorem rvScale_ne_zero (q : ℚ) : rvScale q ≠ 0 := WithZero.coe_ne_zero

private theorem realResiduePoint_eq_leading (a : ℝ) :
    residueRV O (realPuiseuxResidueEquiv.symm a) =
      if h : a = 0 then 0 else (realPuiseuxRVEquiv.symm (1, Units.mk0 a h) : RealPuiseuxRV0) := by
  by_cases ha : a = 0
  · subst a
    simp
  · rw [dite_eq_right ha, realPuiseuxResidueEquiv_symm_eq_residue,
      residueRV_residue_of_ne_zero _ _]
    · have hc : realToRealPuiseux a = puiseuxMonomial 0 a := by
        apply Subtype.ext
        rw [realToRealPuiseux_coe, puiseuxMonomial_coe]
        rfl
      change rv O (realToRealPuiseux a) = _
      rw [hc, show (1 : Multiplicative ℚ) = Multiplicative.ofAdd 0 from rfl]
      rw [realPuiseuxRVEquiv_symm_apply, ← rv_coe_unit]
      rfl
    · rw [← realPuiseuxResidueEquiv_symm_eq_residue]
      exact (map_ne_zero realPuiseuxResidueEquiv.symm).mpr ha

private theorem divide_rvComponent (q : ℚ) (a : ℝ) :
    (if h : a = 0 then 0 else
      (realPuiseuxRVEquiv.symm (Multiplicative.ofAdd q, Units.mk0 a h) : RealPuiseuxRV0)) /
      rvScale q = residueRV O (realPuiseuxResidueEquiv.symm a) := by
  rw [realResiduePoint_eq_leading]
  by_cases ha : a = 0
  · simp only [dite_eq_left ha]
    exact zero_div (rvScale q)
  · rw [dite_eq_right ha, dite_eq_right ha, rvScale, ← WithZero.coe_div]
    congr 1
    rw [← map_div realPuiseuxRVEquiv.symm, Prod.mk_div_mk, div_self', div_one]

private theorem divide_iota_linePoint (q : ℚ) (z : ℂ) :
    let p := rvComplexToRealPair (linePoint q z)
    p.1 / rvScale q = residueRV O (realPuiseuxResidueEquiv.symm z.re) ∧
      p.2 / rvScale q = residueRV O (realPuiseuxResidueEquiv.symm z.im) := by
  by_cases hz : z = 0
  · subst z
    have hzero : linePoint q (0 : ℂ) = none := by simp [linePoint]
    simp only [hzero, rvComplexToRealPair_zero, Complex.zero_re, Complex.zero_im,
      map_zero, residueRV_zero]
    exact ⟨zero_div (rvScale q), zero_div (rvScale q)⟩
  · rw [linePoint, dite_eq_right hz]
    exact ⟨divide_rvComponent q z.re, divide_rvComponent q z.im⟩

private theorem modifiedRing_hom_ext {f g : EquivariantVariety.ModifiedRing →+* ℤ}
    (h : ∀ X : DiagonalConstructible.Object, f (dcClass X) = g (dcClass X)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  let e := DiagonalConstructible.rawGeometricComparison
  suffices hcomp :
      (f.comp (Ideal.Quotient.mk EquivariantVariety.linearActionIdeal)).comp e.toRingHom =
        (g.comp (Ideal.Quotient.mk EquivariantVariety.linearActionIdeal)).comp e.toRingHom by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact RingHom.congr_fun hcomp y
  apply Ideal.Quotient.ringHom_ext
  apply FreeCommRing.hom_ext
  exact h

private def diagonalScale (X : DiagonalConstructible.Object) (j : Fin (2 * X.arity)) :
    RealPuiseuxRV0 :=
  rvScale (X.weights (complexCoord j))

private theorem divide_iota_tuple (X : DiagonalConstructible.Object) (z : Fin X.arity → ℂ) :
    rvTupleEmbed X.arity (fun i => linePoint (X.weights i) (z i)) / diagonalScale X =
      realResiduePoint ∘ complexRealTuple z := by
  funext j
  change rvTupleEmbed X.arity (fun i => linePoint (X.weights i) (z i)) j / diagonalScale X j =
    realResiduePoint (complexRealTuple z j)
  by_cases hj : j.val % 2 = 0
  · simpa only [rvTupleEmbed, diagonalScale, complexRealTuple, ite_eq_left hj,
      complexCoord, realResiduePoint] using
      (divide_iota_linePoint (X.weights (complexCoord j)) (z (complexCoord j))).1
  · simpa only [rvTupleEmbed, diagonalScale, complexRealTuple, ite_eq_right hj,
      complexCoord, realResiduePoint] using
      (divide_iota_linePoint (X.weights (complexCoord j)) (z (complexCoord j))).2

open ComplexResidue in
-- Dividing by the RV monomials brings both components into the real residue field.
private theorem diagonal_iota_image (X : DiagonalConstructible.Object) :
    (fun r => r / diagonalScale X) ''
        interpRVSet ambient (diagonalRESObject X).obj.domain.carrier =
      realResidueCarrier (complexRealCarrier X.domain) := by
  rw [realResidueCarrier, complexRealCarrier_eq_image, Set.image_image]
  ext r
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_diagonalRESObject X a).mp ha
    exact ⟨z, hz, (divide_iota_tuple X z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    let a (i : Fin X.arity) := linePoint (X.weights i) (z i)
    exact ⟨rvTupleEmbed _ a, ⟨a, (mem_diagonalRESObject X a).mpr ⟨z, hz, rfl⟩, rfl⟩,
      divide_iota_tuple X z⟩

open ComplexResidue in
private theorem diagonalResidueClass (X : DiagonalConstructible.Object)
    (hX : Semialgebraic.IsSemialgebraic (complexRealCarrier X.domain)) :
    classOf (complexRESObject ambient (diagonalRESObject X)) =
      realResidueInclusion (KDef.clsSet _ hX) := by
  let _ : orderedFieldLanguage.Structure RealPuiseux := standardStructure RealPuiseux
  let _ : LinearOrder (Residue O) :=
    residueLinearOrder O realPuiseuxValuationRing_isOrderConvex
  let _ : orderedFieldLanguage.Structure (Residue O) := standardStructure (Residue O)
  have h := divide_fiber_equivalent (J := orderedFieldLanguage) O
    realPuiseuxValuationRing_isOrderConvex realPuiseuxRVPow realPuiseuxOrdFullBase
      _ (interpRVSet_definable ambient (diagonalRESObject X).obj.domain) (diagonalScale X)
      (fun _ => Set.mem_univ _) (fun j => rvScale_ne_zero (X.weights (complexCoord j)))
  have he := congrArg (RVDefinablyEquivalent realPuiseuxTCVFStructure
    realPuiseuxOrdFullBase.carrier (interpRVSet ambient (diagonalRESObject X).obj.domain.carrier))
      (diagonal_iota_image X)
  rw [realResidueInclusion_clsSet]
  exact realResidueClass_eq _ _ _ _ (he.mp h)

/-- The complex-point Euler characteristic after the residue comparison agrees with
the Euler characteristic of the real interpretation of complex residue objects. -/
theorem hl_comparison (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (eK : KTRES ≃+* ℤ) :
    (complexPointEuler hcell heuler).comp thetaComplex.toRingHom =
      eK.toRingHom.comp D_RES := by
  have hEuler := ominimalEuler_unique hcell heuler ℝ
    (eK.toRingHom.comp realResidueInclusion)
  have h :
      complexPointEuler hcell heuler =
        (eK.toRingHom.comp D_RES).comp thetaComplex.symm.toRingHom := by
    apply modifiedRing_hom_ext
    intro X
    rw [← thetaComplex_diagonal X]
    change complexPointEuler hcell heuler (thetaComplex (reducedClassOf (diagonalRESObject X))) =
      eK (D_RES (thetaComplex.symm (thetaComplex (reducedClassOf (diagonalRESObject X)))))
    rw [RingEquiv.symm_apply_apply, D_RES_class, thetaComplex_diagonal,
      complexPointEuler_dcClass, diagonalResidueClass]
    exact (RingHom.congr_fun hEuler _).symm
  apply RingHom.ext
  intro x
  change complexPointEuler hcell heuler (thetaComplex x) = eK (D_RES x)
  rw [h]
  change eK (D_RES (thetaComplex.symm (thetaComplex x))) = _
  rw [RingEquiv.symm_apply_apply]

/-- The bounded motivic Milnor class has the complex Euler characteristic both through inverse
residue comparison and through its complex points. -/
theorem theorem_4_23_hl_comparison (hcell : SemialgebraicCellDecomposition)
    (heuler : SemialgebraicEulerExistence) (eK : KTRES ≃+* ℤ)
    (x : GammaGroundVFGrothendieckRing closedPuiseuxPaperGround.hc
      closedPuiseuxPaperGround.B_Γ) :
    let 𝒮 := thetaComplex (retractionBOnQuotient P (theorem_2_4_vfIntegral P x))
    chiComplex eK x = eK (D_RES (thetaComplex.symm 𝒮)) ∧
      chiComplex eK x = complexPointEuler hcell heuler 𝒮 := by
  let a := retractionBOnQuotient P (theorem_2_4_vfIntegral P x)
  change eK (D_RES a) = eK (D_RES (thetaComplex.symm (thetaComplex a))) ∧
    eK (D_RES a) = complexPointEuler hcell heuler (thetaComplex a)
  exact ⟨(congrArg (fun y => eK (D_RES y)) (thetaComplex.symm_apply_apply a)).symm,
    (RingHom.congr_fun (hl_comparison hcell heuler eK) a).symm⟩

end MotivicMilnor.Section4
