import MilnorSection3.Poincare.PresentationInputs

/-!
# Betti numbers of modifications and disjoint unions

Poincaré duality gives surjectivity on homology for a surjective relative homeomorphism
between closed bounded nonsingular algebraic sets of the same dimension when the two
subsets have vanishing homology in top degree. The homology sequences of the pairs
then give the modification identity. The file also computes Betti numbers for disjoint
closed bounded unions, the empty set, and a point.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators Simplicial

namespace MotivicMilnor.Section3.SemialgebraicHomology

open AlgebraicSets Semialgebraic

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [OrderTopology R]

/-! ## Singular chains and cochains -/

private def chainCoords (X : Object R) (i : ℕ) :
    (chainComplex X).X i ≃ₗ[ZMod 2] (SingularSimplex X i →₀ ZMod 2) := by
  classical
  exact (ModuleCat.coprodIsoDirectSum (fun _ : SingularSimplex X i =>
    ModuleCat.of (ZMod 2) (ZMod 2))).toLinearEquiv.trans (finsuppLequivDFinsupp _).symm

private def simplexChain {X : Object R} {i : ℕ} (s : SingularSimplex X i) (r : ZMod 2) :
    (chainComplex X).X i :=
  (Sigma.ι (fun _ : SingularSimplex X i => ModuleCat.of (ZMod 2) (ZMod 2)) s) r

@[simp] private theorem chainCoords_simplexChain {X : Object R} {i : ℕ}
    (s : SingularSimplex X i) (r : ZMod 2) :
    chainCoords X i (simplexChain s r) = Finsupp.single s r := by
  classical
  let Z := fun _ : SingularSimplex X i => ModuleCat.of (ZMod 2) (ZMod 2)
  change (finsuppLequivDFinsupp (M := ZMod 2) (ZMod 2)).symm
    ((ModuleCat.coprodIsoDirectSum Z).hom (Sigma.ι Z s r)) = _
  rw [ModuleCat.ι_coprodIsoDirectSum_hom_apply, DirectSum.lof_eq_of]
  exact DFinsupp.toFinsupp_single s r

private theorem chainLinear_ext {X : Object R} {i : ℕ} {M : Type}
    [AddCommGroup M] [Module (ZMod 2) M]
    {f g : (chainComplex X).X i →ₗ[ZMod 2] M}
    (h : ∀ (s : SingularSimplex X i) (r : ZMod 2), f (simplexChain s r) = g (simplexChain s r)) :
    f = g := by
  have hfg : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply Sigma.hom_ext
    intro s
    apply ModuleCat.hom_ext
    exact LinearMap.ext (h s)
  exact congrArg ModuleCat.Hom.hom hfg

private def cochainEval {X : Object R} {i : ℕ} (a : Cochain X i) :
    (chainComplex X).X i →ₗ[ZMod 2] ZMod 2 :=
  (Finsupp.linearCombination (ZMod 2) a).comp (chainCoords X i).toLinearMap

private theorem cochainEval_apply {X : Object R} {i : ℕ} (a : Cochain X i)
    (c : (chainComplex X).X i) : cochainEval a c = evaluate a (chainCoords X i c) :=
  rfl

@[simp] private theorem cochainEval_simplexChain {X : Object R} {i : ℕ} (a : Cochain X i)
    (s : SingularSimplex X i) (r : ZMod 2) :
    cochainEval a (simplexChain s r) = r * a s := by
  rw [cochainEval, LinearMap.comp_apply, LinearEquiv.coe_coe, chainCoords_simplexChain,
    Finsupp.linearCombination_single, smul_eq_mul]

private def cochainRep {X : Object R} {i : ℕ}
    (l : (chainComplex X).X i →ₗ[ZMod 2] ZMod 2) : Cochain X i :=
  fun s => l (simplexChain s 1)

@[simp] private theorem cochainEval_rep {X : Object R} {i : ℕ}
    (l : (chainComplex X).X i →ₗ[ZMod 2] ZMod 2) : cochainEval (cochainRep l) = l := by
  apply chainLinear_ext
  intro s r
  have h : simplexChain s r = r • simplexChain s 1 := by
    let g := Sigma.ι (fun _ : SingularSimplex X i => ModuleCat.of (ZMod 2) (ZMod 2)) s
    change g.hom r = r • g.hom 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [cochainEval_simplexChain, cochainRep, ← smul_eq_mul, ← map_smul, h]

@[simp] private theorem cochainRep_eval {X : Object R} {i : ℕ} (a : Cochain X i) :
    cochainRep (cochainEval a) = a := by
  funext s
  rw [cochainRep, cochainEval_simplexChain, one_mul]

@[simp] private theorem cochainEval_zero {X : Object R} {i : ℕ} :
    cochainEval (0 : Cochain X i) = 0 := by
  apply chainLinear_ext
  intro s r
  rw [cochainEval_simplexChain, Pi.zero_apply, mul_zero, LinearMap.zero_apply]

private theorem freeF2_map_simplex {A B : Type} (f : A → B) (s : A) (r : ZMod 2) :
    freeF2.map (↾f)
      (Sigma.ι (fun _ : A => ModuleCat.of (ZMod 2) (ZMod 2)) s r) =
        Sigma.ι (fun _ : B => ModuleCat.of (ZMod 2) (ZMod 2)) (f s) r := by
  have h :
      Sigma.ι (fun _ : A => ModuleCat.of (ZMod 2) (ZMod 2)) s ≫ freeF2.map (↾f) =
        Sigma.ι (fun _ : B => ModuleCat.of (ZMod 2) (ZMod 2)) (f s) := by
    rw [sigmaConst_obj_map, Sigma.ι_comp_map', Category.id_comp]
    rfl
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) r

private theorem differential_simplexChain {X : Object R} {i : ℕ}
    (s : SingularSimplex X (i + 1)) (r : ZMod 2) :
    (chainComplex X).d (i + 1) i (simplexChain s r) =
      ∑ j : Fin (i + 2), simplexChain (face j s) r := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD]
  change ((∑ j : Fin (i + 2), (-1 : ℤ) ^ (j : ℕ) • (simplicialModule X).δ j).hom) _ = _
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Int.cast_smul_eq_zsmul (ZMod 2)]
  have hneg : (-1 : ZMod 2) = 1 := ZMod.neg_eq_self_mod_two 1
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, hneg, one_pow, one_smul]
  exact freeF2_map_simplex (face j) s r

private theorem cochainEval_coboundary {X : Object R} {i : ℕ} (a : Cochain X i) :
    cochainEval (coboundary a) = (cochainEval a).comp ((chainComplex X).d (i + 1) i).hom := by
  apply chainLinear_ext
  intro s r
  rw [cochainEval_simplexChain, LinearMap.comp_apply]
  change _ = cochainEval a ((chainComplex X).d (i + 1) i (simplexChain s r))
  rw [differential_simplexChain, map_sum, coboundary, Finset.mul_sum]
  simp only [cochainEval_simplexChain]

private theorem chain_prev_succ (i : ℕ) : (ComplexShape.down ℕ).prev i = i + 1 :=
  (ComplexShape.down ℕ).prev_eq' rfl

private theorem chain_next_pred (i : ℕ) : (ComplexShape.down ℕ).next (i + 1) = i :=
  (ComplexShape.down ℕ).next_eq' rfl

private theorem chain_d_zero (X : Object R) (i : ℕ) : (chainComplex X).d 0 i = 0 :=
  (chainComplex X).shape 0 i (by simp [ComplexShape.down_Rel])

private theorem isCocycle_iff {X : Object R} {i : ℕ} (a : Cochain X i) :
    IsCocycle a ↔ (cochainEval a).comp ((chainComplex X).d ((ComplexShape.down ℕ).prev i) i).hom = 0 := by
  rw [chain_prev_succ, ← cochainEval_coboundary, ← cochainEval_zero]
  constructor
  · exact congrArg cochainEval
  · intro h
    simpa only [cochainRep_eval, IsCocycle] using congrArg cochainRep h

private theorem isCycle_iff {X : Object R} {i : ℕ} (c : (chainComplex X).X i) :
    IsCycle (chainCoords X i c) ↔ (chainComplex X).d i ((ComplexShape.down ℕ).next i) c = 0 := by
  cases i with
  | zero => simp [IsCycle]
  | succ i =>
    rw [chain_next_pred]
    change (∀ b, cochainEval (coboundary b) c = 0) ↔ _
    simp only [cochainEval_coboundary, LinearMap.comp_apply]
    constructor
    · intro h
      apply (chainCoords X i).injective
      ext s
      change chainCoords X i (((chainComplex X).d (i + 1) i).hom c) s = (chainCoords X i 0) s
      simpa using h (cochainRep ((Finsupp.lapply s).comp (chainCoords X i).toLinearMap))
    · intro h b
      change ((chainComplex X).d (i + 1) i).hom c = 0 at h
      rw [h, map_zero]

private theorem isCycle_succ_iff {X : Object R} {i : ℕ} (c : (chainComplex X).X (i + 1)) :
    IsCycle (chainCoords X (i + 1) c) ↔ (chainComplex X).d (i + 1) i c = 0 := by
  rw [isCycle_iff, chain_next_pred]

private theorem isCoboundary_iff {X : Object R} {i : ℕ} (a : Cochain X i) :
    IsCoboundary a ↔ ∀ c, IsCycle (chainCoords X i c) → cochainEval a c = 0 := by
  cases i with
  | zero =>
    change a = 0 ↔ ∀ c, True → cochainEval a c = 0
    constructor
    · rintro rfl c _
      simp
    · intro h
      funext s
      simpa only [cochainEval_simplexChain, one_mul, Pi.zero_apply] using h (simplexChain s 1) trivial
  | succ i =>
    rw [show IsCoboundary a ↔ ∃ b, a = coboundary b from Iff.rfl]
    simp only [isCycle_succ_iff]
    let D := ((chainComplex X).d (i + 1) i).hom
    change (∃ b, a = coboundary b) ↔ ∀ c, D c = 0 → cochainEval a c = 0
    constructor
    · rintro ⟨b, rfl⟩ c hc
      rw [cochainEval_coboundary, LinearMap.comp_apply]
      change cochainEval b (D c) = 0
      rw [hc, map_zero]
    · intro h
      have hker : D.ker ≤ (cochainEval a).ker := fun c hc => h c hc
      let l := (D.ker.liftQ (cochainEval a) hker).comp D.quotKerEquivRange.symm.toLinearMap
      obtain ⟨g, hg⟩ := l.exists_extend
      refine ⟨cochainRep g, ?_⟩
      have heval : cochainEval a = cochainEval (coboundary (cochainRep g)) := by
        rw [cochainEval_coboundary, cochainEval_rep]
        apply LinearMap.ext
        intro c
        change cochainEval a c = g (D c)
        let y : D.range := ⟨D c, LinearMap.mem_range_self D c⟩
        change cochainEval a c = (g.comp D.range.subtype) y
        rw [hg]
        change cochainEval a c = D.ker.liftQ (cochainEval a) hker (D.quotKerEquivRange.symm y)
        rw [show y = ⟨D c, y.property⟩ from rfl, LinearMap.quotKerEquivRange_symm_apply_image]
        rfl
      simpa only [cochainRep_eval] using congrArg cochainRep heval

private def singularVertex (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : ℕ) : simplex R i := by
  classical
  refine ⟨Pi.single 0 1, fun j => ?_, ?_⟩
  · by_cases hj : j = 0 <;> simp [hj]
  · simp [Pi.single_apply, Finset.sum_ite_eq']

private def constantSimplex {X : Object R} (i : ℕ) (x : X) : SingularSimplex X i :=
  Semialgebraic.ContinuousMap.ofPolynomial _ _ (fun j => MvPolynomial.C (x.val j)) (fun _ => by
    simpa only [MvPolynomial.eval_C] using x.property)

private theorem constantSimplex_apply {X : Object R} (i : ℕ) (x : X) (y : simplex R i) :
    constantSimplex i x y = x := by
  apply Subtype.ext
  funext j
  exact MvPolynomial.eval_C _

private theorem eq_constantSimplex_zero {X : Object R} (s : SingularSimplex X 0) :
    s = constantSimplex 0 (s (singularVertex R 0)) := by
  apply Semialgebraic.ContinuousMap.ext
  intro t
  rw [constantSimplex_apply]
  congr 1
  apply Subtype.ext
  funext j
  have ht := t.property.2
  have hg := (singularVertex R 0).property.2
  rw [Fin.sum_univ_one] at ht hg
  have hj : j = 0 := Fin.eq_zero (j : Fin 1)
  rw [hj]
  exact ht.trans hg.symm

section

variable [TarskiSeidenberg R]

private abbrev chainMap {X Y : Object R} (f : Semialgebraic.ContinuousMap X Y) :
    chainComplex X ⟶ chainComplex Y :=
  chainFunctor.map (show X ⟶ Y from f)

private theorem chainMap_simplexChain {X Y : Object R} (f : Semialgebraic.ContinuousMap X Y)
    {i : ℕ} (s : SingularSimplex X i) (r : ZMod 2) :
    (chainMap f).f i (simplexChain s r) = simplexChain (f.comp s) r :=
  freeF2_map_simplex (fun s => f.comp s) s r

private def pullCochain {X Y : Object R} (f : Semialgebraic.ContinuousMap X Y) {i : ℕ}
    (a : Cochain Y i) : Cochain X i :=
  fun s => a (f.comp s)

private theorem cochainEval_pull {X Y : Object R} (f : Semialgebraic.ContinuousMap X Y)
    {i : ℕ} (a : Cochain Y i) :
    cochainEval (pullCochain f a) = (cochainEval a).comp ((chainMap f).f i).hom := by
  apply chainLinear_ext
  intro s r
  rw [cochainEval_simplexChain, LinearMap.comp_apply]
  change r * a (f.comp s) = cochainEval a ((chainMap f).f i (simplexChain s r))
  rw [chainMap_simplexChain, cochainEval_simplexChain]

private theorem homologyMap_surjective_zero {X Y : Object R} (f : Semialgebraic.ContinuousMap X Y)
    (hf : Function.Surjective f) : Function.Surjective (HomologicalComplex.homologyMap (chainMap f) 0) := by
  have hs : Function.Surjective (fun s : SingularSimplex X 0 => f.comp s) := by
    intro s
    obtain ⟨x, hx⟩ := hf (s (singularVertex R 0))
    refine ⟨constantSimplex 0 x, ?_⟩
    rw [eq_constantSimplex_zero s, ← hx]
    apply Semialgebraic.ContinuousMap.ext
    intro t
    rw [Semialgebraic.ContinuousMap.comp_apply, constantSimplex_apply, constantSimplex_apply]
  let : Epi ((chainMap f).f 0) := by
    constructor
    intro M a b hab
    apply Sigma.hom_ext
    intro s
    obtain ⟨t, rfl⟩ := hs s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hab) (simplexChain t r)
    change a ((chainMap f).f 0 (simplexChain t r)) = b ((chainMap f).f 0 (simplexChain t r)) at h
    rw [chainMap_simplexChain] at h
    exact h
  let : IsIso ((chainComplex X).iCycles 0) :=
    (chainComplex X).isIso_iCycles 0 _ rfl (chain_d_zero X _)
  let : IsIso ((chainComplex Y).iCycles 0) :=
    (chainComplex Y).isIso_iCycles 0 _ rfl (chain_d_zero Y _)
  let : Epi (HomologicalComplex.cyclesMap (chainMap f) 0) := by
    apply (epi_comp_iff_of_isIso _ ((chainComplex Y).iCycles 0)).mp
    rw [HomologicalComplex.cyclesMap_i]
    infer_instance
  apply (ModuleCat.epi_iff_surjective _).mp
  exact epi_of_epi_fac (HomologicalComplex.homologyπ_naturality (chainMap f) 0)

end

/-! ## Cup products -/

private theorem precompose_precompose {X : Object R} {l m n : ℕ}
    (f : Fin (l + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (n + 1))
    (s : SingularSimplex X n) : precompose f (precompose g s) = precompose (g ∘ f) s := by
  apply Semialgebraic.ContinuousMap.ext
  intro x
  change s (simplexMap g (simplexMap f x)) = s (simplexMap (g ∘ f) x)
  apply congrArg s
  apply Subtype.ext
  funext j
  rw [simplexMap_apply_val, simplexMap_apply_val, FunOnFinite.linearMap_comp]
  change FunOnFinite.linearMap R R g (simplexMap f x).val j =
    FunOnFinite.linearMap R R g (FunOnFinite.linearMap R R f x.val) j
  rw [show (simplexMap f x).val = FunOnFinite.linearMap R R f x.val from
    funext (simplexMap_apply_val f x)]

private def intervalVertices (start : ℕ) {m n : ℕ} (h : start + m ≤ n)
    (k : Fin (m + 1)) : Fin (n + 1) := ⟨start + k.val, by omega⟩

private def frontVertices {m n : ℕ} (h : m ≤ n) (k : Fin (m + 1)) : Fin (n + 1) :=
  ⟨k.val, by omega⟩

private theorem succAbove_val {n : ℕ} (k : Fin (n + 1)) (l : Fin n) :
    (k.succAbove l).val = if l.val < k.val then l.val else l.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

private theorem coboundary_cup {X : Object R} {i j : ℕ} (a : Cochain X i) (b : Cochain X j) :
    coboundary (cup rfl a b) =
      cup (by omega : (i + 1) + j = (i + j) + 1) (coboundary a) b +
      cup (by omega : i + (j + 1) = (i + j) + 1) a (coboundary b) := by
  funext s
  let front : SingularSimplex X i :=
    precompose (frontVertices (by omega)) s
  let front' : SingularSimplex X (i + 1) :=
    precompose (frontVertices (by omega)) s
  let back : SingularSimplex X j :=
    precompose (intervalVertices (i + 1) (by omega)) s
  let back' : SingularSimplex X (j + 1) :=
    precompose (intervalVertices i (by omega)) s
  let kleft (k : Fin (i + 1)) : Fin (i + j + 2) := ⟨k.val, by omega⟩
  let kright (k : Fin (j + 1)) : Fin (i + j + 2) := ⟨i + 1 + k.val, by omega⟩
  -- Split the faces at the vertex where the two factors overlap.
  have left_front (k : Fin (i + 1)) :
      precompose (frontVertices (by omega)) (face (kleft k) s) =
        face k.castSucc front' := by
    simp only [front', face, precompose_precompose]
    congr 1
    funext l
    apply Fin.ext
    simp [frontVertices, succAbove_val, kleft]
  have left_back (k : Fin (i + 1)) :
      precompose (intervalVertices i (by omega)) (face (kleft k) s) = back := by
    simp only [back, face, precompose_precompose]
    congr 1
    funext l
    apply Fin.ext
    simp only [Function.comp_apply, succAbove_val, intervalVertices, kleft]
    split <;> omega
  have right_front (k : Fin (j + 1)) :
      precompose (frontVertices (by omega)) (face (kright k) s) = front := by
    simp only [front, face, precompose_precompose]
    congr 1
    funext l
    apply Fin.ext
    simp only [Function.comp_apply, succAbove_val, frontVertices, kright]
    split <;> omega
  have right_back (k : Fin (j + 1)) :
      precompose (intervalVertices i (by omega)) (face (kright k) s) =
        face k.succ back' := by
    simp only [back', face, precompose_precompose]
    congr 1
    funext l
    apply Fin.ext
    simp only [Function.comp_apply, succAbove_val, intervalVertices, kright, Fin.val_succ]
    split <;> split <;> omega
  have front_last : face (Fin.last (i + 1)) front' = front := by
    simp only [front', front, face, precompose_precompose, Fin.succAbove_last]
    rfl
  have back_zero : face 0 back' = back := by
    simp only [back', back, face, precompose_precompose, Fin.succAbove_zero]
    congr 1
    funext l
    apply Fin.ext
    simp [intervalVertices]
    omega
  let term (k : Fin (i + j + 2)) : ZMod 2 :=
    a (precompose (frontVertices (by omega)) (face k s)) *
      b (precompose (intervalVertices i (by omega)) (face k s))
  simp only [coboundary, Pi.add_apply, cup]
  change (∑ k, term k) = (∑ k, a (face k front')) * b back + a front * (∑ k, b (face k back'))
  have split_sum : (∑ k, term k) = (∑ k, term (kleft k)) + ∑ k, term (kright k) := by
    let e : Fin ((i + 1) + (j + 1)) ≃ Fin (i + j + 2) := finCongr (by omega)
    rw [← e.sum_comp term, Fin.sum_univ_add]
    rfl
  rw [split_sum, Fin.sum_univ_castSucc (fun k => a (face k front')),
    Fin.sum_univ_succ (fun k => b (face k back')), front_last, back_zero]
  simp only [term, left_front, left_back, right_front, right_back, Finset.sum_mul,
    Finset.mul_sum, add_mul, mul_add]
  -- The two terms at the overlap are identical and cancel in characteristic two.
  rw [add_assoc, ← add_assoc (a front * b back), ZModModule.add_self, zero_add]

private theorem cup_isCocycle {X : Object R} {i j d : ℕ} (h : i + j = d)
    (a : Cochain X i) (b : Cochain X j) (ha : IsCocycle a) (hb : IsCocycle b) :
    IsCocycle (cup h a b) := by
  subst d
  change coboundary (cup rfl a b) = 0
  rw [coboundary_cup, show coboundary a = 0 from ha, show coboundary b = 0 from hb]
  funext s
  simp [cup]

private theorem cup_isCoboundary_left {X : Object R} {i j d : ℕ} (h : i + j = d)
    (a : Cochain X i) (b : Cochain X j) (ha : IsCoboundary a) (hb : IsCocycle b) :
    IsCoboundary (cup h a b) := by
  cases i with
  | zero =>
    have hd : d = j := by omega
    revert h
    rw [hd]
    intro h
    change a = 0 at ha
    have hz : cup h a b = 0 := by
      subst a
      funext s
      simp [cup]
    rw [hz]
    cases j with
    | zero => rfl
    | succ j => exact ⟨0, by funext s; simp [coboundary]⟩
  | succ i =>
    obtain ⟨a', rfl⟩ := ha
    have hd : d = i + j + 1 := by omega
    revert h
    rw [hd]
    intro h
    refine ⟨cup rfl a' b, ?_⟩
    rw [coboundary_cup, show coboundary b = 0 from hb]
    funext s
    simp [cup]

private theorem cup_isCoboundary_right {X : Object R} {i j d : ℕ} (h : i + j = d)
    (a : Cochain X i) (b : Cochain X j) (ha : IsCocycle a) (hb : IsCoboundary b) :
    IsCoboundary (cup h a b) := by
  subst d
  cases j with
  | zero =>
    change b = 0 at hb
    have hz : cup rfl a b = 0 := by
      subst b
      funext s
      simp [cup]
    rw [hz]
    cases i with
    | zero => rfl
    | succ i => exact ⟨0, by funext s; simp [coboundary]⟩
  | succ j =>
    obtain ⟨b', rfl⟩ := hb
    refine ⟨cup rfl a b', ?_⟩
    rw [coboundary_cup, show coboundary a = 0 from ha]
    funext s
    simp [cup]


/-! ## Homology and its linear dual -/

private theorem chain_isCycle {X : Object R} {i : ℕ} (z : (chainComplex X).cycles i) :
    IsCycle (chainCoords X i ((chainComplex X).iCycles i z)) := by
  apply (isCycle_iff _).2
  exact congrFun (congrArg (fun f : (chainComplex X).cycles i ⟶ _ => (f : _ → _))
    ((chainComplex X).iCycles_d i ((ComplexShape.down ℕ).next i))) z

private theorem exists_cycle {X : Object R} {i : ℕ} (c : (chainComplex X).X i)
    (hc : IsCycle (chainCoords X i c)) :
    ∃ z : (chainComplex X).cycles i, (chainComplex X).iCycles i z = c := by
  let S := (chainComplex X).sc i
  let z : S.moduleCatLeftHomologyData.K := ⟨c, (isCycle_iff c).1 hc⟩
  refine ⟨S.moduleCatCyclesIso.inv z, ?_⟩
  exact S.moduleCatCyclesIso_inv_iCycles_apply z

private def dualRepresentative {X : Object R} {i : ℕ}
    (l : Module.Dual (ZMod 2) (homologyF2 X i)) : Cochain X i :=
  cochainRep (l.comp (((chainComplex X).homologyπ i).hom.comp
    ((chainComplex X).iCycles i).hom.leftInverse))

private theorem dualRepresentative_eval {X : Object R} {i : ℕ}
    (l : Module.Dual (ZMod 2) (homologyF2 X i)) (z : (chainComplex X).cycles i) :
    cochainEval (dualRepresentative l) ((chainComplex X).iCycles i z) =
      l ((chainComplex X).homologyπ i z) := by
  rw [dualRepresentative, cochainEval_rep]
  simp only [LinearMap.comp_apply]
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2
    ((ModuleCat.mono_iff_injective _).1 inferInstance))]

private theorem dualRepresentative_isCocycle {X : Object R} {i : ℕ}
    (l : Module.Dual (ZMod 2) (homologyF2 X i)) : IsCocycle (dualRepresentative l) := by
  rw [isCocycle_iff]
  ext c
  let K := chainComplex X
  let j := (ComplexShape.down ℕ).prev i
  change cochainEval (dualRepresentative l) (K.d j i c) = 0
  rw [← K.toCycles_i j i]
  change cochainEval (dualRepresentative l) (K.iCycles i (K.toCycles j i c)) = 0
  rw [dualRepresentative_eval]
  change l ((K.toCycles j i ≫ K.homologyπ i) c) = 0
  rw [K.toCycles_comp_homologyπ]
  change l ((0 : K.X j ⟶ K.homology i).hom c) = 0
  rw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

private def cocycleDualHom {X : Object R} {i : ℕ} {a : Cochain X i} (ha : IsCocycle a) :
    homologyF2 X i ⟶ ModuleCat.of (ZMod 2) (ZMod 2) := by
  let S := (chainComplex X).sc i
  let e : S.X₂ ⟶ ModuleCat.of (ZMod 2) (ZMod 2) := ModuleCat.ofHom (cochainEval a)
  refine S.descHomology (S.iCycles ≫ e) ?_
  rw [← Category.assoc, S.toCycles_i]
  apply ModuleCat.hom_ext
  exact (isCocycle_iff a).1 ha

private abbrev cocycleDual {X : Object R} {i : ℕ} {a : Cochain X i} (ha : IsCocycle a) :
    Module.Dual (ZMod 2) (homologyF2 X i) := (cocycleDualHom ha).hom

private theorem cocycleDual_eval {X : Object R} {i : ℕ} {a : Cochain X i}
    (ha : IsCocycle a) (z : (chainComplex X).cycles i) :
    cocycleDual ha ((chainComplex X).homologyπ i z) =
      cochainEval a ((chainComplex X).iCycles i z) := by
  let S := (chainComplex X).sc i
  have heq : S.homologyπ ≫ cocycleDualHom ha =
      S.iCycles ≫ (show S.X₂ ⟶ ModuleCat.of (ZMod 2) (ZMod 2) from
        ModuleCat.ofHom (cochainEval a)) := by
    unfold cocycleDualHom
    exact S.π_descHomology _ _
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom heq) z

private theorem cochainEval_sub {X : Object R} {i : ℕ} (a b : Cochain X i) :
    cochainEval (a - b) = cochainEval a - cochainEval b := by
  apply chainLinear_ext
  intro s r
  rw [LinearMap.sub_apply, cochainEval_simplexChain, cochainEval_simplexChain,
    cochainEval_simplexChain, Pi.sub_apply, mul_sub]

private theorem cochain_dual_agree {X : Object R} {i : ℕ} {a : Cochain X i}
    (ha : IsCocycle a) : IsCoboundary (a - dualRepresentative (cocycleDual ha)) := by
  apply (isCoboundary_iff _).2
  intro c hc
  obtain ⟨z, rfl⟩ := exists_cycle c hc
  rw [cochainEval_sub, LinearMap.sub_apply, dualRepresentative_eval, cocycleDual_eval, sub_self]

private theorem dual_eq_zero_of_isCoboundary {X : Object R} {i : ℕ}
    (l : Module.Dual (ZMod 2) (homologyF2 X i)) (hl : IsCoboundary (dualRepresentative l)) :
    l = 0 := by
  have hsurj := (ModuleCat.epi_iff_surjective ((chainComplex X).homologyπ i)).1 inferInstance
  ext y
  obtain ⟨z, rfl⟩ := hsurj y
  rw [← dualRepresentative_eval]
  exact (isCoboundary_iff _).1 hl _ (chain_isCycle z)

private theorem dualRepresentative_add {X : Object R} {i : ℕ}
    (l₁ l₂ : Module.Dual (ZMod 2) (homologyF2 X i)) :
    dualRepresentative (l₁ + l₂) = dualRepresentative l₁ + dualRepresentative l₂ := rfl

private theorem dualRepresentative_smul {X : Object R} {i : ℕ}
    (r : ZMod 2) (l : Module.Dual (ZMod 2) (homologyF2 X i)) :
    dualRepresentative (r • l) = r • dualRepresentative l := rfl

private def cupEvaluation {X : Object R} {i j d : ℕ} (h : i + j = d)
    (c : SingularSimplex X d →₀ ZMod 2) : Cochain X i →ₗ[ZMod 2] Cochain X j →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun a b => evaluate (cup h a b) c)
    (by
      intro a a' b
      simp only [evaluate, cup, Finsupp.sum, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (by
      intro k a b
      simp only [evaluate, cup, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ac_rfl)
    (by
      intro a b b'
      simp only [evaluate, cup, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro k a b
      simp only [evaluate, cup, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ac_rfl)

/-! ## Exact sequences of pairs -/

section
variable [TarskiSeidenberg R]

private theorem freeF2_mono_of_injective {α β : Type} (u : α ⟶ β)
    (hu : Function.Injective u) : Mono (freeF2.map u) := by
  rcases isEmpty_or_nonempty α with h | h
  · have hzero : 𝟙 (freeF2.obj α) = 0 := by
      apply Sigma.hom_ext
      intro x
      exact IsEmpty.elim h x
    exact mono_of_mono_fac (f := 0) (h := 𝟙 _) (by rw [comp_zero, hzero])
  · let v : β ⟶ α := ↾(Function.invFun u)
    have huv : u ≫ v = 𝟙 α := by
      apply ConcreteCategory.hom_ext
      exact Function.leftInverse_invFun hu
    exact mono_of_mono_fac (f := freeF2.map v) (h := 𝟙 _)
      (by
        rw [← freeF2.map_comp, huv]
        exact freeF2.map_id α)

private theorem inclusionChainMap_mono (P : Pair R) : Mono (inclusionChainMap P) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  let u : SingularSimplex P.subspace i ⟶ SingularSimplex P.space i :=
    ↾(fun s => P.inclusion.comp s)
  change Mono (freeF2.map u)
  apply freeF2_mono_of_injective
  intro s t hst
  apply Semialgebraic.ContinuousMap.ext
  intro x
  apply Subtype.ext
  have h := congrArg (fun q : SingularSimplex P.space i => (q x).val) hst
  change (P.inclusion (s x)).val = (P.inclusion (t x)).val at h
  rw [Pair.inclusion_apply, Pair.inclusion_apply] at h
  exact h

private abbrev pairShortComplex (P : Pair R) :
    ShortComplex (ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :=
  ShortComplex.mk (inclusionChainMap P) (cokernel.π (inclusionChainMap P)) (cokernel.condition _)

private theorem pairShortExact (P : Pair R) : (pairShortComplex P).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := inclusionChainMap_mono P
  epi_g := show Epi (cokernel.π (inclusionChainMap P)) from inferInstance

private abbrev pairHomologyι (P : Pair R) (i : ℕ) :
    homologyF2 P.subspace i ⟶ homologyF2 P.space i :=
  HomologicalComplex.homologyMap (pairShortComplex P).f i

private abbrev pairHomologyπ (P : Pair R) (i : ℕ) :
    homologyF2 P.space i ⟶ (relativeChainComplex P).homology i :=
  HomologicalComplex.homologyMap (pairShortComplex P).g i

private abbrev pairHomologyδ (P : Pair R) (i : ℕ) :
    (relativeChainComplex P).homology (i + 1) ⟶ homologyF2 P.subspace i :=
  (pairShortExact P).δ (i + 1) i rfl

private theorem pairHomologyπ_naturality {P Q : Pair R} (f : Pair.Map P Q) (i : ℕ) :
    pairHomologyπ P i ≫ relativeHomologyMap f i =
      (homologyFunctor i).map (show P.space ⟶ Q.space from f.map) ≫ pairHomologyπ Q i := by
  change HomologicalComplex.homologyMap (cokernel.π (inclusionChainMap P)) i ≫
      HomologicalComplex.homologyMap (relativeChainMap f) i =
    HomologicalComplex.homologyMap (chainFunctor.map (show P.space ⟶ Q.space from f.map)) i ≫
      HomologicalComplex.homologyMap (cokernel.π (inclusionChainMap Q)) i
  have hchain : cokernel.π (inclusionChainMap P) ≫ relativeChainMap f =
      chainFunctor.map (show P.space ⟶ Q.space from f.map) ≫ cokernel.π (inclusionChainMap Q) :=
    cokernel.π_desc _ _ _
  exact (HomologicalComplex.homologyMap_comp _ _ i).symm.trans
    ((congrArg (fun k => HomologicalComplex.homologyMap k i) hchain).trans
      (HomologicalComplex.homologyMap_comp _ _ i))

private theorem homologyMap_injective_of_relative {P Q : Pair R} (f : Pair.Map P Q) (i : ℕ)
    [IsIso (relativeHomologyMap f i)] (h : Subsingleton (homologyF2 P.subspace i)) :
    Function.Injective ((homologyFunctor i).map (show P.space ⟶ Q.space from f.map)) := by
  have hπ : Function.Injective (pairHomologyπ P i) := by
    apply LinearMap.ker_eq_bot.mp
    have hι : (pairHomologyι P i).hom = 0 := by
      ext x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    have hexact := ((pairShortExact P).homology_exact₂ i).moduleCat_range_eq_ker
    change (pairHomologyι P i).hom.range = (pairHomologyπ P i).hom.ker at hexact
    rw [← hexact, hι, LinearMap.range_zero]
  intro x y hxy
  apply hπ
  apply (ModuleCat.mono_iff_injective (relativeHomologyMap f i)).mp inferInstance
  have hcomm (z : homologyF2 P.space i) :
      relativeHomologyMap f i (pairHomologyπ P i z) =
        pairHomologyπ Q i ((homologyFunctor i).map (show P.space ⟶ Q.space from f.map) z) :=
    congrArg (fun k => k z) (pairHomologyπ_naturality f i)
  exact (hcomm x).trans ((congrArg (pairHomologyπ Q i) hxy).trans (hcomm y).symm)

private theorem finrank_exact {K : Type} [Field K] {S : ShortComplex (ModuleCat.{0} K)}
    (hS : S.Exact) [Module.Finite K S.X₂] :
    Module.finrank K S.g.hom.range + Module.finrank K S.f.hom.range = Module.finrank K S.X₂ := by
  rw [hS.moduleCat_range_eq_ker, LinearMap.finrank_range_add_finrank_ker]

private theorem betti_balance_of_relative [IsRealClosed R] (H : HomologyTheorems R)
    {P Q : Pair R} (f : Pair.Map P Q) (hf : f.IsRelativeHomeomorphism)
    (hsurj : ∀ i, Function.Surjective ((homologyFunctor i).map (show P.space ⟶ Q.space from f.map)))
    (i : ℕ) :
    bettiF2 P.space i + bettiF2 Q.subspace i = bettiF2 Q.space i + bettiF2 P.subspace i := by
  have : ∀ j, IsIso (relativeHomologyMap f j) := H.relativeHomeomorphism P Q f hf
  have hπ (j : ℕ) :
      Submodule.map (relativeHomologyMap f j).hom (pairHomologyπ P j).hom.range =
        (pairHomologyπ Q j).hom.range := by
    have hcomp :
        (relativeHomologyMap f j).hom.comp (pairHomologyπ P j).hom =
          (pairHomologyπ Q j).hom.comp
            ((homologyFunctor j).map (show P.space ⟶ Q.space from f.map)).hom :=
      congrArg ModuleCat.Hom.hom (pairHomologyπ_naturality f j)
    rw [← LinearMap.range_comp, hcomp]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (hsurj j))
  -- Surjectivity identifies the images in relative homology.
  have hπrank :
      Module.finrank (ZMod 2) (pairHomologyπ P i).hom.range =
        Module.finrank (ZMod 2) (pairHomologyπ Q i).hom.range := by
    rw [← hπ i]
    exact ((asIso (relativeHomologyMap f i)).toLinearEquiv.finrank_map_eq _).symm
  have hδ (U : Pair R) : (pairHomologyπ U (i + 1)).hom.range = (pairHomologyδ U i).hom.ker :=
    ((pairShortExact U).homology_exact₃ (i + 1) i rfl).moduleCat_range_eq_ker
  -- The connecting maps have isomorphic ranges by exactness in the next degree.
  have hδrank :
      Module.finrank (ZMod 2) (pairHomologyδ P i).hom.range =
        Module.finrank (ZMod 2) (pairHomologyδ Q i).hom.range := by
    let e := (asIso (relativeHomologyMap f (i + 1))).toLinearEquiv
    have hker : Submodule.map (e : _ →ₗ[ZMod 2] _) (pairHomologyδ P i).hom.ker =
        (pairHomologyδ Q i).hom.ker := by
      rw [← hδ P, ← hδ Q]
      exact hπ (i + 1)
    let equiv := ((pairHomologyδ P i).hom.quotKerEquivRange).symm.trans
      ((Submodule.Quotient.equiv _ _ e hker).trans (pairHomologyδ Q i).hom.quotKerEquivRange)
    exact equiv.finrank_eq
  have : Module.Finite (ZMod 2) (homologyF2 P.space i) := H.finite P.space hf.source_space i
  have : Module.Finite (ZMod 2) (homologyF2 P.subspace i) := H.finite P.subspace hf.source_sub i
  have : Module.Finite (ZMod 2) (homologyF2 Q.space i) := H.finite Q.space hf.target_space i
  have : Module.Finite (ZMod 2) (homologyF2 Q.subspace i) := H.finite Q.subspace hf.target_sub i
  have h₁ (U : Pair R) [Module.Finite (ZMod 2) (homologyF2 U.subspace i)] :
      Module.finrank (ZMod 2) (pairHomologyι U i).hom.range +
          Module.finrank (ZMod 2) (pairHomologyδ U i).hom.range = bettiF2 U.subspace i :=
    @finrank_exact _ _ _ ((pairShortExact U).homology_exact₁ (i + 1) i rfl)
      ‹Module.Finite (ZMod 2) (homologyF2 U.subspace i)›
  have h₂ (U : Pair R) [Module.Finite (ZMod 2) (homologyF2 U.space i)] :
      Module.finrank (ZMod 2) (pairHomologyπ U i).hom.range +
          Module.finrank (ZMod 2) (pairHomologyι U i).hom.range = bettiF2 U.space i :=
    @finrank_exact _ _ _ ((pairShortExact U).homology_exact₂ i)
      ‹Module.Finite (ZMod 2) (homologyF2 U.space i)›
  have hP₁ := h₁ P
  have hP₂ := h₂ P
  have hQ₁ := h₁ Q
  have hQ₂ := h₂ Q
  omega

end

/-! ## Duality and the modification identity -/

private def dualRepresentativeLinear {X : Object R} {i : ℕ} :
    Module.Dual (ZMod 2) (homologyF2 X i) →ₗ[ZMod 2] Cochain X i where
  toFun := dualRepresentative
  map_add' := dualRepresentative_add
  map_smul' := dualRepresentative_smul

private theorem betti_le_complementary {X : Object R} {i j d : ℕ} (h : i + j = d)
    [Module.Finite (ZMod 2) (homologyF2 X j)]
    (c : SingularSimplex X d →₀ ZMod 2) (hc : IsCycle c)
    (hdual : ∀ (a : Cochain X i), IsCocycle a →
      (∀ b : Cochain X j, IsCocycle b → evaluate (cup h a b) c = 0) → IsCoboundary a) :
    bettiF2 X i ≤ bettiF2 X j := by
  let pairing := (cupEvaluation h c).compl₁₂ dualRepresentativeLinear dualRepresentativeLinear
  have hinj : Function.Injective pairing := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro l hl
    rw [Submodule.mem_bot]
    change pairing l = 0 at hl
    apply dual_eq_zero_of_isCoboundary
    refine hdual _ (dualRepresentative_isCocycle l) ?_
    intro b hb
    let l' := cocycleDual hb
    have hbdy := cup_isCoboundary_right h (dualRepresentative l) _
      (dualRepresentative_isCocycle l) (cochain_dual_agree hb)
    let z := (chainCoords X d).symm c
    have hz : chainCoords X d z = c := (chainCoords X d).apply_symm_apply c
    have hzero := (isCoboundary_iff _).1 hbdy z (hz.symm ▸ hc)
    rw [cochainEval_apply, hz] at hzero
    change cupEvaluation h c (dualRepresentative l) (b - dualRepresentative l') = 0 at hzero
    rw [map_sub] at hzero
    change cupEvaluation h c (dualRepresentative l) b - pairing l l' = 0 at hzero
    change cupEvaluation h c (dualRepresentative l) b = 0
    simpa [hl] using hzero
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Subspace.dual_finrank_eq, bettiF2] using hdim

section

variable [TarskiSeidenberg R]

private theorem betti_top_eq_betti_zero [IsRealClosed R] (H : HomologyTheorems R) {n : ℕ}
    {V : Set (Fin n → R)} (hV : IsClosedBoundedNonsingularAlgebraicSet V)
    {d : ℕ} (hd : dim V = d) :
    bettiF2 hV.algebraic.toSemialgebraic d = bettiF2 hV.algebraic.toSemialgebraic 0 := by
  let X := hV.algebraic.toSemialgebraic
  have hfin (i : ℕ) : Module.Finite (ZMod 2) (homologyF2 X i) :=
    H.finite X ⟨hV.isClosed, hV.isBounded⟩ i
  obtain ⟨c, hc, hdual⟩ := H.duality n V hV d hd
  exact le_antisymm
    (betti_le_complementary (Nat.add_zero d) c hc (hdual d 0 _))
    (betti_le_complementary (Nat.zero_add d) c hc (hdual 0 d _))

private theorem precompose_postcompose {X Y : Object R} {m n : ℕ}
    (f : Semialgebraic.ContinuousMap X Y) (u : Fin (m + 1) → Fin (n + 1))
    (s : SingularSimplex X n) : precompose u (f.comp s) = f.comp (precompose u s) := by
  apply Semialgebraic.ContinuousMap.ext
  intro x
  rfl

private theorem pullCochain_isCocycle {X Y : Object R} (f : Semialgebraic.ContinuousMap X Y)
    {i : ℕ} {a : Cochain Y i} (ha : IsCocycle a) : IsCocycle (pullCochain f a) := by
  funext s
  have hz := congrFun ha (f.comp s)
  simpa only [coboundary, pullCochain, face, precompose_postcompose, Pi.zero_apply] using hz

private theorem pullCochain_cup {X Y : Object R} (f : Semialgebraic.ContinuousMap X Y)
    {i j d : ℕ} (h : i + j = d) (a : Cochain Y i) (b : Cochain Y j) :
    pullCochain f (cup h a b) = cup h (pullCochain f a) (pullCochain f b) := by
  funext s
  simp only [pullCochain, cup, precompose_postcompose]

private theorem cyclesMap_apply {X Y : Object R} (f : Semialgebraic.ContinuousMap X Y)
    {i : ℕ} (z : (chainComplex X).cycles i) :
    (chainComplex Y).iCycles i (HomologicalComplex.cyclesMap (chainMap f) i z) =
      (chainMap f).f i ((chainComplex X).iCycles i z) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i (chainMap f) i)) z

private theorem homologyMap_surjective_of_cocycles {X Y : Object R}
    (f : Semialgebraic.ContinuousMap X Y) (i : ℕ)
    (h : ∀ (a : Cochain Y i), IsCocycle a → IsCoboundary (pullCochain f a) → IsCoboundary a) :
    Function.Surjective (HomologicalComplex.homologyMap (chainMap f) i) := by
  apply LinearMap.dualMap_injective_iff.mp
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro l hl
  rw [Submodule.mem_bot]
  change (HomologicalComplex.homologyMap (chainMap f) i).hom.dualMap l = 0 at hl
  apply dual_eq_zero_of_isCoboundary
  refine h _ (dualRepresentative_isCocycle l) ((isCoboundary_iff _).2 ?_)
  intro c hc
  obtain ⟨z, rfl⟩ := exists_cycle c hc
  rw [cochainEval_pull, LinearMap.comp_apply]
  change cochainEval (dualRepresentative l) ((chainMap f).f i ((chainComplex X).iCycles i z)) = 0
  rw [← cyclesMap_apply, dualRepresentative_eval]
  change l ((HomologicalComplex.cyclesMap (chainMap f) i ≫
    (chainComplex Y).homologyπ i) z) = 0
  rw [← HomologicalComplex.homologyπ_naturality]
  exact DFunLike.congr_fun hl ((chainComplex X).homologyπ i z)

private theorem homologyMap_surjective_of_top {X Y : Object R}
    (f : Semialgebraic.ContinuousMap X Y) {d : ℕ}
    (c : SingularSimplex Y d →₀ ZMod 2) (hc : IsCycle c)
    (hdual : ∀ (i j : ℕ) (h : i + j = d) (a : Cochain Y i), IsCocycle a →
      (∀ b : Cochain Y j, IsCocycle b → evaluate (cup h a b) c = 0) → IsCoboundary a)
    (htop : Function.Surjective (HomologicalComplex.homologyMap (chainMap f) d))
    (i : ℕ) (hi : i ≤ d) :
    Function.Surjective (HomologicalComplex.homologyMap (chainMap f) i) := by
  let c' := (chainCoords Y d).symm c
  have hc' : chainCoords Y d c' = c := (chainCoords Y d).apply_symm_apply c
  obtain ⟨w, hw⟩ := exists_cycle c' (hc'.symm ▸ hc)
  -- Lift the fundamental class and choose a cycle representing the lift.
  obtain ⟨vClass, hvClass⟩ := htop ((chainComplex Y).homologyπ d w)
  have hπ := (ModuleCat.epi_iff_surjective ((chainComplex X).homologyπ d)).1 inferInstance
  obtain ⟨v, rfl⟩ := hπ vClass
  have hv : (chainComplex Y).homologyπ d (HomologicalComplex.cyclesMap (chainMap f) d v) =
      (chainComplex Y).homologyπ d w := by
    change ((HomologicalComplex.cyclesMap (chainMap f) d ≫ (chainComplex Y).homologyπ d) v) = _
    rw [← HomologicalComplex.homologyπ_naturality]
    exact hvClass
  apply homologyMap_surjective_of_cocycles
  intro a ha hapull
  have h : i + (d - i) = d := by omega
  apply hdual i (d - i) h a ha
  intro b hb
  have hcoc := cup_isCocycle h a b ha hb
  have hbdy := cup_isCoboundary_left h (pullCochain f a) (pullCochain f b)
    hapull (pullCochain_isCocycle f hb)
  calc
    evaluate (cup h a b) c =
        cochainEval (cup h a b) ((chainComplex Y).iCycles d w) := by
      rw [cochainEval_apply, hw, hc']
    _ = cocycleDual hcoc ((chainComplex Y).homologyπ d w) := (cocycleDual_eval hcoc w).symm
    _ = cocycleDual hcoc
        ((chainComplex Y).homologyπ d (HomologicalComplex.cyclesMap (chainMap f) d v)) := by
      rw [hv]
    _ = cochainEval (cup h a b) ((chainMap f).f d ((chainComplex X).iCycles d v)) := by
      rw [cocycleDual_eval, cyclesMap_apply]
    _ = cochainEval (cup h (pullCochain f a) (pullCochain f b)) ((chainComplex X).iCycles d v) := by
      rw [← pullCochain_cup, cochainEval_pull, LinearMap.comp_apply]
    _ = 0 := (isCoboundary_iff _).1 hbdy _ (chain_isCycle v)

private theorem homologyF2_subsingleton_above_dim [IsRealClosed R] (H : HomologyTheorems R)
    {n : ℕ} {V : Set (Fin n → R)} (hV : IsClosedBoundedNonsingularAlgebraicSet V)
    {d i : ℕ} (hd : dim V = d) (hi : d < i) :
    Subsingleton (homologyF2 hV.algebraic.toSemialgebraic i) :=
  H.vanishesAboveDim n V hV.algebraic hV.isBounded i (by
    rw [hd]
    exact_mod_cast hi)

/-- A surjective relative homeomorphism of nonsingular sets of the same dimension
preserves the difference between the Betti numbers of each set and its distinguished subset
when the subsets have vanishing homology in and above the common dimension. -/
theorem bettiF2_modification [IsRealClosed R] (H : HomologyTheorems R) {n m : ℕ} {V : Set (Fin n → R)}
    {W : Set (Fin m → R)} (hV : IsClosedBoundedNonsingularAlgebraicSet V)
    (hW : IsClosedBoundedNonsingularAlgebraicSet W) (d : ℕ) (hVd : dim V = d) (hWd : dim W = d)
    (A : Set (Fin n → R)) (hA : IsSemialgebraic A) (hAV : A ⊆ V)
    (B : Set (Fin m → R)) (hB : IsSemialgebraic B) (hBW : B ⊆ W)
    (f : Pair.Map ⟨hV.algebraic.toSemialgebraic, A, hA, hAV⟩
      ⟨hW.algebraic.toSemialgebraic, B, hB, hBW⟩)
    (hf : f.IsRelativeHomeomorphism) (hsurj : Function.Surjective f.map)
    (hA0 : ∀ i, d ≤ i → Subsingleton (homologyF2
      (Pair.subspace ⟨hV.algebraic.toSemialgebraic, A, hA, hAV⟩) i))
    (hB0 : ∀ i, d ≤ i → Subsingleton (homologyF2
      (Pair.subspace ⟨hW.algebraic.toSemialgebraic, B, hB, hBW⟩) i))
    (i : ℕ) :
    bettiF2 hV.algebraic.toSemialgebraic i + bettiF2 ⟨m, B, hB⟩ i =
      bettiF2 hW.algebraic.toSemialgebraic i + bettiF2 ⟨n, A, hA⟩ i := by
  by_cases hi : d < i
  · let _ := homologyF2_subsingleton_above_dim H hV hVd hi
    let _ := homologyF2_subsingleton_above_dim H hW hWd hi
    let _ : Subsingleton (homologyF2 ⟨n, A, hA⟩ i) := hA0 i hi.le
    let _ : Subsingleton (homologyF2 ⟨m, B, hB⟩ i) := hB0 i hi.le
    simp only [bettiF2, Module.finrank_eq_zero_of_subsingleton]
  let X := hV.algebraic.toSemialgebraic
  let Y := hW.algebraic.toSemialgebraic
  have hXfin (j : ℕ) : Module.Finite (ZMod 2) (homologyF2 X j) :=
    H.finite X hf.source_space j
  have hYfin (j : ℕ) : Module.Finite (ZMod 2) (homologyF2 Y j) :=
    H.finite Y hf.target_space j
  have hzero := homologyMap_surjective_zero f.map hsurj
  have hzero_le : bettiF2 Y 0 ≤ bettiF2 X 0 :=
    LinearMap.finrank_le_finrank_of_surjective (f := (HomologicalComplex.homologyMap
      (chainMap f.map) 0).hom) hzero
  have : IsIso (relativeHomologyMap f d) := H.relativeHomeomorphism _ _ f hf d
  have hinj := homologyMap_injective_of_relative f d (hA0 d le_rfl)
  let F := (HomologicalComplex.homologyMap (chainMap f.map) d).hom
  have hle : bettiF2 X d ≤ bettiF2 Y d :=
    LinearMap.finrank_le_finrank_of_injective (f := F) hinj
  have heq : bettiF2 X d = bettiF2 Y d := le_antisymm hle (by
    change bettiF2 hW.algebraic.toSemialgebraic d ≤ bettiF2 hV.algebraic.toSemialgebraic d
    rw [betti_top_eq_betti_zero H hW hWd, betti_top_eq_betti_zero H hV hVd]
    exact hzero_le)
  have htop : Function.Surjective (HomologicalComplex.homologyMap (chainMap f.map) d) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F) heq).mp hinj
  obtain ⟨c, hc, hdual⟩ := H.duality m W hW d hWd
  apply betti_balance_of_relative H f hf _ i
  intro j
  by_cases hj : j ≤ d
  · exact homologyMap_surjective_of_top f.map c hc hdual htop j hj
  · have hsub := homologyF2_subsingleton_above_dim H hW hWd (Nat.lt_of_not_ge hj)
    intro y
    exact ⟨0, hsub.elim _ _⟩

end

/-! ## The empty set, a point, and disjoint unions -/

section

omit [OrderTopology R] in
private theorem isEmpty_simplex_of_domain_empty (X : Object R) (hX : X.domain = ∅) (i : ℕ) :
    IsEmpty (SingularSimplex X i) :=
  ⟨fun s => by simpa [hX] using (s (singularVertex R i)).property⟩

private theorem isZero_freeF2_of_isEmpty (A : Type) [IsEmpty A] : IsZero (freeF2.obj A) := by
  apply IsInitial.isZero
  letI (Y : ModuleCat (ZMod 2)) : Unique (freeF2.obj A ⟶ Y) :=
    ⟨⟨0⟩, fun f => CategoryTheory.Limits.Sigma.hom_ext _ _ isEmptyElim⟩
  exact IsInitial.ofUnique _

private theorem isZero_homologyF2_of_domain_empty (X : Object R) (hX : X.domain = ∅)
    (i : ℕ) : IsZero (homologyF2 X i) := by
  let := isEmpty_simplex_of_domain_empty X hX i
  apply ShortComplex.isZero_homology_of_isZero_X₂
  exact isZero_freeF2_of_isEmpty (SingularSimplex X i)

/-- The empty semialgebraic set has zero Betti numbers in every degree. -/
theorem bettiF2_eq_zero_of_isEmpty (X : Object R) (hX : X.domain = ∅) (i : ℕ) :
    bettiF2 X i = 0 := by
  let := ModuleCat.isZero_iff_subsingleton.mp (isZero_homologyF2_of_domain_empty X hX i)
  exact Module.finrank_eq_zero_of_subsingleton _ _

omit [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R] in
private theorem subsingleton_point (X : Object R) (x : Fin X.arity → R)
    (hX : X.domain = {x}) : Subsingleton X :=
  ⟨fun y z => by
    apply Subtype.ext
    have hy : y.val ∈ ({x} : Set _) := hX ▸ y.property
    have hz : z.val ∈ ({x} : Set _) := hX ▸ z.property
    exact (Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hz).symm⟩

private def pointSimplicialModuleIso (X : Object R) (x : Fin X.arity → R)
    (hX : X.domain = {x}) :
    simplicialModule X ≅ (Functor.const SimplexCategoryᵒᵖ).obj (ModuleCat.of (ZMod 2) (ZMod 2)) := by
  let M := ModuleCat.of (ZMod 2) (ZMod 2)
  letI := subsingleton_point X x hX
  let p : X := ⟨x, by rw [hX]; exact Set.mem_singleton _⟩
  let s (i : SimplexCategoryᵒᵖ) : (singularSet X).obj i := constantSimplex i.unop.len p
  let e (i : SimplexCategoryᵒᵖ) : (simplicialModule X).obj i ≅ M :=
    { hom := CategoryTheory.Limits.Sigma.desc (fun _ => 𝟙 M)
      inv := CategoryTheory.Limits.Sigma.ι (fun _ => M) (s i)
      hom_inv_id := by
        apply CategoryTheory.Limits.Sigma.hom_ext
        intro b
        have hb : b = s i :=
          Semialgebraic.ContinuousMap.ext fun _ => Subsingleton.elim _ _
        subst b
        rw [← Category.assoc, CategoryTheory.Limits.Sigma.ι_comp_desc, Category.id_comp]
        exact (Category.comp_id _).symm
      inv_hom_id := CategoryTheory.Limits.Sigma.ι_comp_desc _ _ }
  refine NatIso.ofComponents e fun {i j} f => ?_
  apply CategoryTheory.Limits.Sigma.hom_ext
  intro b
  change CategoryTheory.Limits.Sigma.ι (fun _ => M) b ≫
      (freeF2.map ((singularSet X).map f) ≫ (e j).hom) =
    CategoryTheory.Limits.Sigma.ι (fun _ => M) b ≫ ((e i).hom ≫ 𝟙 M)
  simp only [e, sigmaConst_obj_map, CategoryTheory.Limits.Sigma.ι_comp_map'_assoc,
    CategoryTheory.Limits.Sigma.ι_comp_desc, Category.comp_id]
  exact Category.id_comp (𝟙 M)

private def pointChainComplexIso (X : Object R) (x : Fin X.arity → R)
    (hX : X.domain = {x}) :
    chainComplex X ≅ ChainComplex.alternatingConst.obj (ModuleCat.of (ZMod 2) (ZMod 2)) :=
  ((AlgebraicTopology.alternatingFaceMapComplex _).mapIso
    (pointSimplicialModuleIso X x hX)).trans
      (AlgebraicTopology.alternatingFaceMapComplexConst.app _)

/-- A singleton has Betti number one in degree zero and zero in positive degrees. -/
theorem bettiF2_point (X : Object R) (x : Fin X.arity → R) (hX : X.domain = {x}) (i : ℕ) :
    bettiF2 X i = if i = 0 then 1 else 0 := by
  let M := ModuleCat.of (ZMod 2) (ZMod 2)
  let e := HomologicalComplex.homologyMapIso (pointChainComplexIso X x hX) i
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl]
    exact ((e.trans (ChainComplex.alternatingConstHomologyZero M)).toLinearEquiv.finrank_eq).trans
      (Module.finrank_self _)
  · rw [ite_eq_right hi]
    have hz := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
      (ChainComplex.alternatingConst_exactAt M i hi)
    let := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso e)
    exact Module.finrank_eq_zero_of_subsingleton _ _

private def unionRetraction (X : Object R) {S T : Set (Fin X.arity → R)}
    (hS : IsSemialgebraic S) (hT : IsSemialgebraic T)
    (hSc : IsClosed S) (hTc : IsClosed T)
    (hdisj : Disjoint S T) (hX : X.domain = S ∪ T) {t : Fin X.arity → R} (ht : t ∈ T) :
    Semialgebraic.ContinuousMap X (⟨X.arity, T, hT⟩ : Object R) := by
  classical
  let g (x : Fin X.arity → R) := if x ∈ T then x else t
  have hg (x : X) : g x.val ∈ T := by
    dsimp [g]
    split_ifs with hx
    · exact hx
    · exact ht
  refine ⟨fun x => ⟨g x.val, hg x⟩, ?_, ?_⟩
  · apply Continuous.subtype_mk
    refine (continuousOn_iff_continuous_domRestrict (s := X.domain) (f := g)).mp ?_
    rw [hX]
    apply ContinuousOn.union_of_isClosed _ _ hSc hTc
    · have hct : ContinuousOn (fun _ : Fin X.arity → R => t) S := continuousOn_const
      refine hct.congr (fun x hx => ?_)
      exact ite_eq_right (Set.disjoint_left.mp hdisj hx)
    · refine continuousOn_id.congr (fun x hx => ?_)
      exact ite_eq_left hx
  · let Y : Object R := ⟨X.arity, S, hS⟩
    let Z : Object R := ⟨X.arity, T, hT⟩
    let c : Semialgebraic.ContinuousMap Y Z :=
      Semialgebraic.ContinuousMap.ofPolynomial _ _ (fun j => MvPolynomial.C (t j)) (fun _ => by
        simpa only [MvPolynomial.eval_C] using ht)
    let e : Semialgebraic.ContinuousMap Z Z := Semialgebraic.ContinuousMap.id Z
    have heq : graph (fun x : X => (⟨g x.val, hg x⟩ : Z)) =
        graph (X := Y) (Y := Z) c.toFun ∪ graph (X := Z) (Y := Z) e.toFun := by
      ext z
      let a := z ∘ Fin.castAdd X.arity
      let b := z ∘ Fin.natAdd X.arity
      change (∃ _ : a ∈ X.domain, g a = b) ↔
        (∃ ha : a ∈ S, (c ⟨a, ha⟩).val = b) ∨ (∃ ha : a ∈ T, (e ⟨a, ha⟩).val = b)
      have hc (ha : a ∈ S) : (c ⟨a, ha⟩).val = t := by
        funext j
        exact MvPolynomial.eval_C _
      have he (ha : a ∈ T) : (e ⟨a, ha⟩).val = a :=
        congrArg Subtype.val (Semialgebraic.ContinuousMap.id_apply (⟨a, ha⟩ : Z))
      simp only [hc, he, exists_prop, hX, Set.mem_union]
      by_cases ha : a ∈ T
      · have hn : a ∉ S := fun hs => Set.disjoint_left.mp hdisj hs ha
        simp [g, ha, hn]
      · simp [g, ha]
    rw [heq]
    exact c.semialgebraic_graph.union e.semialgebraic_graph

private theorem isZero_chainComplex_of_domain_empty (X : Object R) (hX : X.domain = ∅) :
    IsZero (chainComplex X) := by
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  change (𝟙 ((chainComplex X).X i)) = 0
  let := isEmpty_simplex_of_domain_empty X hX i
  exact (isZero_freeF2_of_isEmpty (SingularSimplex X i)).eq_of_src _ _

variable [TarskiSeidenberg R]

private def relativeEmptyIso (P : Pair R) (hP : P.sub = ∅) :
    relativeChainComplex P ≅ chainComplex P.space := by
  have hz : IsZero (chainComplex P.subspace) := isZero_chainComplex_of_domain_empty _ hP
  have hf : inclusionChainMap P = 0 := hz.eq_of_src _ _
  exact (cokernelIsoOfEq hf).trans cokernelZeroIsoTarget

/-- Betti numbers add on disjoint unions of closed bounded semialgebraic sets. -/
theorem bettiF2_union [IsRealClosed R] (H : HomologyTheorems R) (X : Object R)
    (S T : Set (Fin X.arity → R)) (hS : IsSemialgebraic S) (hT : IsSemialgebraic T)
    (hSc : Object.IsClosedBounded (⟨X.arity, S, hS⟩ : Object R))
    (hTc : Object.IsClosedBounded (⟨X.arity, T, hT⟩ : Object R))
    (hdisj : Disjoint S T) (hX : X.domain = S ∪ T) (i : ℕ) :
    bettiF2 X i = bettiF2 ⟨X.arity, S, hS⟩ i + bettiF2 ⟨X.arity, T, hT⟩ i := by
  classical
  let Y : Object R := ⟨X.arity, S, hS⟩
  let Z : Object R := ⟨X.arity, T, hT⟩
  have hSX : S ⊆ X.domain := hX ▸ Set.subset_union_left
  have hTX : T ⊆ X.domain := hX ▸ Set.subset_union_right
  have hXc : X.IsClosedBounded := by
    refine ⟨hX ▸ hSc.isClosed.union hTc.isClosed, ?_⟩
    obtain ⟨s, hs, hsB⟩ := hSc.isBounded
    obtain ⟨t, ht, htB⟩ := hTc.isBounded
    refine ⟨max s t, hs.trans (le_max_left _ _), fun x hx j => ?_⟩
    rcases hX ▸ hx with hx | hx
    · exact (hsB x hx j).trans (le_max_left _ _)
    · exact (htB x hx j).trans (le_max_right _ _)
  have hEmpty : IsSemialgebraic (∅ : Set (Fin X.arity → R)) := by
    simpa only [Set.compl_univ] using (isSemialgebraic_univ (R := R) (n := X.arity)).compl
  let P : Pair R := ⟨Y, ∅, hEmpty, Set.empty_subset _⟩
  let Q : Pair R := ⟨X, T, hT, hTX⟩
  let U : Pair R := ⟨X, S, hS, hSX⟩
  let f : Pair.Map P Q := ⟨U.inclusion, fun _ h => False.elim h⟩
  have hf : f.IsRelativeHomeomorphism := by
    refine ⟨hSc, ⟨isClosed_empty, ⟨0, le_rfl, fun _ hx => False.elim hx⟩⟩,
      hXc, hTc, ?_, ?_, ?_⟩
    · intro x
      change U.subspace at x
      change (U.inclusion x).val ∈ T ↔ False
      refine iff_false_intro fun hx => ?_
      exact Set.disjoint_left.mp hdisj x.property ((Pair.inclusion_apply U x) ▸ hx)
    · intro x y _ _ h
      apply Subtype.ext
      have h' : (U.inclusion x).val = (U.inclusion y).val := congrArg Subtype.val h
      exact ((Pair.inclusion_apply U x).symm.trans h').trans (Pair.inclusion_apply U y)
    · intro y hy
      have hyST : y.val ∈ S ∪ T := hX ▸ y.property
      have hyS : y.val ∈ S := hyST.resolve_right hy
      exact ⟨⟨y.val, hyS⟩, Subtype.ext (Pair.inclusion_apply U _)⟩
  have : IsIso (relativeHomologyMap f i) := H.relativeHomeomorphism _ _ f hf i
  let e : (relativeChainComplex Q).homology i ≅ homologyF2 Y i :=
    (asIso (relativeHomologyMap f i)).symm.trans
      (HomologicalComplex.homologyMapIso (relativeEmptyIso P rfl) i)
  have hsplit :
      ∃ r : chainComplex X ⟶ chainComplex Z, inclusionChainMap Q ≫ r = 𝟙 _ := by
    by_cases hTn : T.Nonempty
    · obtain ⟨t, ht⟩ := hTn
      let r : Q.space ⟶ Q.subspace :=
        unionRetraction X hS hT hSc.isClosed hTc.isClosed hdisj hX ht
      let inc : Q.subspace ⟶ Q.space := Q.inclusion
      refine ⟨chainFunctor.map r, ?_⟩
      have hr : inc ≫ r = 𝟙 Q.subspace := by
        apply Semialgebraic.ContinuousMap.ext
        intro x
        apply Subtype.ext
        change (if (Q.inclusion x).val ∈ T then (Q.inclusion x).val else t) =
          (Semialgebraic.ContinuousMap.id Q.subspace x).val
        have hx : (Q.inclusion x).val ∈ T :=
          (Pair.inclusion_apply Q x).symm ▸ x.property
        exact (ite_eq_left hx).trans ((Pair.inclusion_apply Q x).trans
          (congrArg Subtype.val (Semialgebraic.ContinuousMap.id_apply x)).symm)
      calc
        inclusionChainMap Q ≫ chainFunctor.map r = chainFunctor.map (inc ≫ r) :=
          (chainFunctor.map_comp inc r).symm
        _ = 𝟙 _ := (congrArg (fun a => chainFunctor.map a) hr).trans (chainFunctor.map_id _)
    · have hTe := Set.not_nonempty_iff_eq_empty.mp hTn
      have hz := isZero_chainComplex_of_domain_empty Z hTe
      exact ⟨0, hz.eq_of_src _ _⟩
  obtain ⟨r, hr⟩ := hsplit
  let split := ShortComplex.Splitting.ofExactOfRetraction (pairShortComplex Q)
    (pairShortExact Q).exact r hr (pairShortExact Q).epi_g
  let k := (split.map (HomologicalComplex.homologyFunctor _ _ i)).isoBinaryBiproduct
  let e' : homologyF2 X i ≅ homologyF2 Z i ⊞ homologyF2 Y i :=
    k.trans (biprod.mapIso (Iso.refl _) e)
  let _ := H.finite Y hSc i
  let _ := H.finite Z hTc i
  calc
    bettiF2 X i = Module.finrank (ZMod 2) (homologyF2 Z i × homologyF2 Y i) :=
      (e'.trans (ModuleCat.biprodIsoProd _ _)).toLinearEquiv.finrank_eq
    _ = bettiF2 Y i + bettiF2 Z i := Module.finrank_prod.trans (Nat.add_comm _ _)

end

end MotivicMilnor.Section3.SemialgebraicHomology
