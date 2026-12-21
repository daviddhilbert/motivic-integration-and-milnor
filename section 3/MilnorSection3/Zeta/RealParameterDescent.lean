import MilnorSection3.KummerReal
import «section 8».TruncTransfer
import «section 8».TruncDefinable

/-!
# Section 3 · Descent of truncation predicates to the real ground

A predicate over the complex Laurent parameters descends to the real Laurent ground if its
restriction to the concrete Puiseux model is conjugation invariant. Complex Laurent parameters
are definable over the real parameters and a root of `X² + 1`. Existentially quantifying over
the two roots descends the predicate, and elementarity transfers the resulting definition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Truncation

namespace MotivicMilnor.Section3.RealParameterDescent

local instance concreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance concreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

variable (C : PuiseuxAmbient)

private abbrev params (C : PuiseuxAmbient) : Set C.N := (realLaurentKummerGround C).S

/-- The real parameter set of the concrete model. -/
def realNames : Set Carrier := C.e ⁻¹' params C

theorem image_realNames : C.e '' realNames C = params C := by
  refine Set.Subset.antisymm (Set.image_preimage_subset _ _) ?_
  intro x hx
  have hr : x ∈ Set.range C.e := by
    rw [← KummerReal.vfFieldSubstructure_complexPuiseux_carrier_eq_range C]
    exact RealGround.vfFieldSubstructure_mono C.hc
      (ambientRealLaurentSubfield_le_complexPuiseux C) hx
  obtain ⟨y, rfl⟩ := hr
  exact ⟨y, hx, rfl⟩

private abbrev imaginary : ComplexPuiseux := puiseuxConstant Complex.I

private abbrev imaginaryCode : Carrier := Sum.inl imaginary

private theorem imaginary_sq : imaginary ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private theorem named_real (a : RealLaurent) :
    Sum.inl (realLaurentToComplexPuiseux a) ∈ realNames C := by
  change C.e (Sum.inl (realLaurentToComplexPuiseux a)) ∈ params C
  exact Or.inl ⟨ambientRealLaurentHom C a, ⟨a, rfl⟩, rfl⟩

private theorem laurent_split (g : ComplexLaurent) :
    complexLaurentToComplexPuiseux g =
      realLaurentToComplexPuiseux (g.map Complex.reAddGroupHom) +
        imaginary * realLaurentToComplexPuiseux (g.map Complex.imAddGroupHom) := by
  have hg : g = realLaurentToComplexLaurent (g.map Complex.reAddGroupHom) +
      HahnSeries.C Complex.I * realLaurentToComplexLaurent (g.map Complex.imAddGroupHom) := by
    ext j
    simp only [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, realLaurentToComplexLaurent,
      RealGround.hahnMapRingHom_coeff]
    change g.coeff j = ((g.coeff j).re : ℂ) + Complex.I * (g.coeff j).im
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hI : complexLaurentToComplexPuiseux (HahnSeries.C Complex.I) = imaginary := by
    apply Subtype.ext
    change laurentToRational (n := 1) (by omega) (HahnSeries.C Complex.I) = _
    rw [puiseuxConstant_coe]
    rw [HahnSeries.C_apply]
    change HahnSeries.embDomain _ (HahnSeries.single (0 : ℤ) Complex.I) = _
    rw [HahnSeries.embDomain_single, HahnSeries.C_apply]
    have hzero : rationalExponentMap 1 (0 : ℤ) = 0 := by simp [rationalExponentMap]
    simp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, hzero]
  conv_lhs => rw [hg]
  rw [map_add, map_mul, hI]
  rfl

private theorem complex_name_definable {x : Carrier} (hx : baseCarrier x) :
    (insert imaginaryCode (realNames C)).Definable₁ LRV {x} := by
  let T : Set Carrier := insert imaginaryCode (realNames C)
  have hVF (f : ComplexPuiseux) (hf : f ∈ puiseuxBaseSubfield ℂ) :
      DefinableClosureAt T .vf (Sum.inl f) := by
    obtain ⟨g, rfl⟩ := hf
    let F := vfDefinableClosureField T
    let a : VFType (M := Carrier) :=
      ⟨Sum.inl (realLaurentToComplexPuiseux (g.map Complex.reAddGroupHom)), trivial⟩
    let b : VFType (M := Carrier) :=
      ⟨Sum.inl (realLaurentToComplexPuiseux (g.map Complex.imAddGroupHom)), trivial⟩
    let i : VFType (M := Carrier) := ⟨imaginaryCode, trivial⟩
    have ha : a ∈ F := definableClosureAt_of_mem (Set.mem_insert_of_mem _ (named_real C _)) a.property
    have hb : b ∈ F := definableClosureAt_of_mem (Set.mem_insert_of_mem _ (named_real C _)) b.property
    have hi : i ∈ F := definableClosureAt_of_mem (Set.mem_insert _ _) i.property
    have hsum := F.add_mem ha (F.mul_mem hi hb)
    change DefinableClosureAt T .vf (Sum.inl (complexLaurentToComplexPuiseux g))
    rw [laurent_split]
    have he : a + i * b = taggedFieldEquiv.symm
        (realLaurentToComplexPuiseux (g.map Complex.reAddGroupHom) +
          imaginary * realLaurentToComplexPuiseux (g.map Complex.imAddGroupHom)) := by
      rw [map_add, map_mul]
      rfl
    rwa [he] at hsum
  cases x with
  | inl f => exact (hVF f hx).raw_definable
  | inr r =>
    obtain ⟨f, hf, rfl⟩ := (baseCarrier_rv_iff r).mp hx
    have hr := (definableClosureAt_function_symbol T Fn.rvMap ![Sum.inl f]
      (by intro j; fin_cases j; trivial) (by intro j; fin_cases j; exact hVF f hf)).raw_definable
    change T.Definable₁ LRV {iRv (Sum.inl f)} at hr
    rwa [iRv_inl] at hr

private theorem imaginary_roots_definable :
    (∅ : Set Carrier).Definable₁ LRV {imaginaryCode, Sum.inl (-imaginary)} := by
  let x : LRV.Term (Fin 1) := .var 0
  let sq : LRV.Term (Fin 1) := .func Fn.vfMul ![x, x]
  let one : LRV.Term (Fin 1) := .func Fn.vfOne Fin.elim0
  let negOne : LRV.Term (Fin 1) := .func Fn.vfNeg ![one]
  apply Set.empty_definable_iff.mpr
  refine ⟨(Relations.formula₁ (L := LRV) Rel.memVF x) ⊓ (sq.equal negOne), ?_⟩
  ext y
  symm
  simp only [Set.mem_ofPred_eq, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_equal]
  have hsq : sq.realize y = iVFMul (y 0) (y 0) := by
    dsimp only [sq, Term.realize_func, iVFMul]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hneg : negOne.realize y = iVFNeg (Structure.funMap (L := LRV) Fn.vfOne Fin.elim0) := by
    dsimp only [negOne, Term.realize_func, iVFNeg]
    congr 1
    funext i
    fin_cases i
    dsimp only [Matrix.cons_val_zero, one, Term.realize_func]
    congr 1
  rw [hsq, hneg]
  change iVF (y 0) ∧ iVFMul (y 0) (y 0) = iVFNeg (Structure.funMap (L := LRV) Fn.vfOne Fin.elim0) ↔
    y 0 ∈ ({imaginaryCode, Sum.inl (-imaginary)} : Set Carrier)
  rcases hy : y 0 with f | r
  · have hf : ∀ i : Fin 2, @sortEval Carrier interpret (Fn.argSort Fn.vfMul i) (![Sum.inl f, Sum.inl f] i) := by
      intro i; fin_cases i <;> trivial
    change (True ∧ (if _ then Sum.inl (f * f) else _) =
      iVFNeg (Structure.funMap (L := LRV) Fn.vfOne Fin.elim0)) ↔ _
    rw [ite_eq_left hf]
    have hn : iVFNeg (Structure.funMap (L := LRV) Fn.vfOne Fin.elim0) =
        (Sum.inl (-1) : Carrier) := by
      have he := congrArg Subtype.val (map_neg taggedFieldEquiv.symm (1 : ComplexPuiseux))
      rw [map_one] at he
      exact he.symm
    rw [hn]
    change (True ∧ Sum.inl (f * f) = (Sum.inl (-1) : Carrier)) ↔ _
    simp only [true_and, Set.mem_insert_iff, Set.mem_singleton_iff, imaginaryCode, Sum.inl.injEq]
    rw [← pow_two, ← imaginary_sq, sq_eq_sq_iff_eq_or_eq_neg]
  · change (False ∧ _) ↔ _
    simp [imaginaryCode]

private theorem conj_imaginaryCode :
    puiseuxConjLanguageEquiv imaginaryCode = Sum.inl (-imaginary) := by
  change Sum.inl (puiseuxConj imaginary) = Sum.inl (-imaginary)
  rw [puiseuxConj_puiseuxConstant, Complex.conj_I, map_neg]

private theorem conj_fixes_realName (x : realNames C) :
    puiseuxConjLanguageEquiv x.val = x.val := by
  rw [← KummerReal.deltaHatLanguageEquiv_conj]
  exact KummerReal.deltaHatLanguageEquiv_fixes_realLaurent C deltaHatConj x.val x.property

/-- A concrete complex-Laurent definable set whose points are invariant under coefficientwise
conjugation is definable over the real Laurent parameters. -/
theorem concrete_definable_of_conj {n : ℕ} {X : Set (Fin n → Carrier)}
    (hX : {c | baseCarrier c}.Definable LRV X)
    (hconj : ∀ x, puiseuxConjLanguageEquiv ∘ x ∈ X ↔ x ∈ X) :
    (realNames C).Definable LRV X := by
  have hX' := SpecialTransformations.DefinableConstants.eliminate_parameters X
    (fun _ hx => complex_name_definable C hx) hX
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX'
  let replace : ↥(insert imaginaryCode (realNames C)) ⊕ Fin n →
      ↥(realNames C) ⊕ Fin (n + 1) := Sum.elim
    (fun z => if h : z.val = imaginaryCode then .inr 0 else
      .inl ⟨z.val, (Set.mem_insert_iff.mp z.property).resolve_left h⟩)
    (fun j => .inr j.succ)
  let V : Set (Fin (n + 1) → Carrier) :=
    {z | (φ.relabel replace).Realize (Sum.elim Subtype.val z)}
  have hV : (realNames C).Definable LRV V :=
    Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel replace, rfl⟩
  let vr (u : Carrier) (x : Fin n → Carrier) :=
    Sum.elim (Subtype.val : ↥(realNames C) → Carrier) (Fin.cons u x) ∘ replace
  have hv (u : Carrier) (x : Fin n → Carrier) :
      Fin.cons u x ∈ V ↔ φ.Realize (vr u x) := Formula.realize_relabel
  have hvr (x : Fin n → Carrier) : vr imaginaryCode x = Sum.elim Subtype.val x := by
    funext j
    rcases j with z | j
    · by_cases hz : z.val = imaginaryCode
      · simpa only [vr, Function.comp_apply, replace, Sum.elim_inl, dite_eq_left hz,
          Sum.elim_inr, Fin.cons_zero] using hz.symm
      · simp only [vr, Function.comp_apply, replace, Sum.elim_inl, dite_eq_right hz]
    · simp only [vr, Function.comp_apply, replace, Sum.elim_inr, Fin.cons_succ]
  have hI (x : Fin n → Carrier) : Fin.cons imaginaryCode x ∈ V ↔ x ∈ X := by
    rw [hv, hvr, hφ]
    rfl
  have hvconj (x : Fin n → Carrier) :
      vr (Sum.inl (-imaginary)) x =
        puiseuxConjLanguageEquiv ∘ vr imaginaryCode (puiseuxConjLanguageEquiv ∘ x) := by
    funext j
    rcases j with z | j
    · by_cases hz : z.val = imaginaryCode
      · simp only [vr, Function.comp_apply, replace, Sum.elim_inl, dite_eq_left hz,
          Sum.elim_inr, Fin.cons_zero, conj_imaginaryCode]
      · simp only [vr, Function.comp_apply, replace, Sum.elim_inl, dite_eq_right hz]
        exact (conj_fixes_realName C ⟨z.val, (Set.mem_insert_iff.mp z.property).resolve_left hz⟩).symm
    · simp only [vr, Function.comp_apply, replace, Sum.elim_inr, Fin.cons_succ]
      exact (puiseuxConjLanguageEquiv_involutive (x j)).symm
  have hnI (x : Fin n → Carrier) : Fin.cons (Sum.inl (-imaginary)) x ∈ V ↔ x ∈ X := by
    rw [hv, hvconj, StrongHomClass.realize_formula, ← hv, hI, hconj]
  have hroots :
      (realNames C).Definable LRV
        {z : Fin (n + 1) → Carrier | z 0 ∈ ({imaginaryCode, Sum.inl (-imaginary)} : Set Carrier)} :=
    (imaginary_roots_definable.mono (Set.empty_subset _)).preimage_comp (fun _ : Fin 1 => 0)
  have hproj := KummerReal.definable_exists_cons (hV.inter hroots)
  convert hproj using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.cons_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hx
    exact ⟨imaginaryCode, (hI x).mpr hx, Or.inl rfl⟩
  · rintro ⟨y, hy, rfl | rfl⟩
    · exact (hI x).mp hy
    · exact (hnI x).mp hy

/-- A predicate over the ambient complex Laurent parameters descends when its concrete trace
is invariant under coefficientwise conjugation. -/
theorem definable_of_conj {n : ℕ} {A : Set (Fin n → C.N)}
    (hA : (C.G.real : Set C.N).Definable LRV A)
    (hconj : ∀ x : Fin n → Carrier,
      C.e ∘ puiseuxConjLanguageEquiv ∘ x ∈ A ↔ C.e ∘ x ∈ A) :
    (params C).Definable LRV A := by
  let eC := elementaryActualDefinableEquiv C.e laurentCoefficientEnumeration (n := n)
  have hA' : (Set.range (C.e ∘ laurentCoefficientEnumeration)).Definable LRV A := C.hB ▸ hA
  have htrace : (Set.range laurentCoefficientEnumeration).Definable LRV
      {x : Fin n → Carrier | C.e ∘ x ∈ A} :=
    (eC (⟨A, hA'⟩ : LRV.DefinableSet _ (Fin n))).property
  rw [laurentCoefficientEnumeration_range] at htrace
  have hreal := concrete_definable_of_conj C htrace hconj
  let eR := elementaryActualDefinableEquiv C.e (Subtype.val : realNames C → Carrier) (n := n)
  have hR₀ : Set.range (Subtype.val : realNames C → Carrier) = realNames C :=
    Subtype.range_coe_subtype
  have hR₁ : Set.range (C.e ∘ (Subtype.val : realNames C → Carrier)) = params C := by
    rw [Set.range_comp, hR₀, image_realNames]
  let D : LRV.DefinableSet (Set.range (Subtype.val : realNames C → Carrier)) (Fin n) :=
    ⟨{x | C.e ∘ x ∈ A}, by rw [hR₀]; exact hreal⟩
  let B := eR.symm D
  have hB : (params C).Definable LRV B.val := hR₁ ▸ B.property
  have hsub : params C ⊆ (C.G.real : Set C.N) := by
    have hc := realLaurentKummerGround_S_subset_puiseux C
    rw [MotivicMilnor.Section2.puiseuxPaperGround_S_eq] at hc
    exact hc
  have he : eC (⟨B.val, C.hB ▸ hB.mono hsub⟩ :
      LRV.DefinableSet _ (Fin n)) = eC (⟨A, hA'⟩ : LRV.DefinableSet _ (Fin n)) := by
    apply Subtype.ext
    have h : {x : Fin n → Carrier | C.e ∘ x ∈ B.val} = {x | C.e ∘ x ∈ A} :=
      congrArg (fun T : LRV.DefinableSet (Set.range (Subtype.val : realNames C → Carrier)) (Fin n) =>
        T.val) (eR.apply_symm_apply D)
    exact h
  have hBA : B.val = A := congrArg Subtype.val (eC.injective he)
  exact hBA ▸ hB

end MotivicMilnor.Section3.RealParameterDescent
