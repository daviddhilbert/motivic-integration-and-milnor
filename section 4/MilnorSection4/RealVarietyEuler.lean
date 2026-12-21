import MilnorSection4.SemialgebraicEuler
import MilnorSection3.Zeta.ThetaLocalization

/-!
# Euler characteristic of real varieties

Forgetting algebraic constructibility gives a map to the Grothendieck ring of semialgebraic
sets. Taking the o-minimal Euler characteristic of real points then gives an integer-valued
motivic measure, which extends across the inverse of the real affine-line class.
-/

set_option autoImplicit false

noncomputable section

open MotivicMilnor.Section3
open Variety.RealPointComparison (AffineCoordPresentation)

namespace MotivicMilnor.Section4

open Semialgebraic

private theorem regularMap_semialgebraic_graph {X Y : RealConstructible.Object ℝ}
    (f : RealConstructible.RegularMap X Y) :
    IsSemialgebraic (semialgebraicGraph f.toFun) := by
  let diagonal : Set (Fin (Y.arity + Y.arity) → ℝ) :=
    {z | z ∘ Fin.castAdd Y.arity = z ∘ Fin.natAdd Y.arity}
  have hdiag : RealConstructible.IsAlgConstructible diagonal := by
    have heq : diagonal = ⋂ i ∈ (Finset.univ : Finset (Fin Y.arity)),
        {z | MvPolynomial.eval z (MvPolynomial.X (Fin.castAdd Y.arity i) -
          MvPolynomial.X (Fin.natAdd Y.arity i)) = 0} := by
      ext z
      simp only [diagonal, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_const,
        map_sub, MvPolynomial.eval_X, sub_eq_zero, funext_iff, Function.comp_apply]
    rw [heq]
    exact RealConstructible.isAlgConstructible_biInter Finset.univ _ fun _ _ =>
      RealConstructible.isAlgConstructible_zeroSet _
  have h := (X.constructible.prod Y.constructible).preimage_regular
    (f.regular.prod (RealConstructible.regular_val Y.domain)) hdiag
  apply IsSemialgebraic.of_isAlgConstructible
  convert h using 1
  ext z
  simp only [semialgebraicGraph, Set.mem_ofPred_eq, diagonal, funext_iff, Function.comp_apply,
    Variety.RealAlgebraicSets.tupleProdEquiv_apply_castAdd,
    Variety.RealAlgebraicSets.tupleProdEquiv_apply_natAdd]
  constructor
  · rintro ⟨hx, he⟩
    have hy : (fun j => z (Fin.natAdd X.arity j)) ∈ Y.domain := by
      rw [← funext he]
      exact (f.toFun ⟨_, hx⟩).property
    exact ⟨⟨hx, hy⟩, he⟩
  · rintro ⟨⟨hx, _⟩, he⟩
    exact ⟨hx, he⟩

/-- Gluing the graphs of the biregular maps on the pieces gives a semialgebraic bijection. -/
def piecewiseBiregularToSemialgebraic {X Y : RealConstructible.Object ℝ}
    (e : RealConstructible.PiecewiseBiregularIso X Y) :
    SemialgebraicBij X.domain Y.domain := by
  classical
  letI := e.finite
  let related (x : X.domain) (y : Y.domain) : Prop :=
    ∃ (i : e.index) (hx : x.val ∈ e.srcPiece i), ((e.iso i).equiv ⟨_, hx⟩).val = y.val
  have targetMem {x : X.domain} {y : Y.domain} {i : e.index}
      {hx : x.val ∈ e.srcPiece i} (h : ((e.iso i).equiv ⟨_, hx⟩).val = y.val) :
      y.val ∈ e.dstPiece i :=
    h ▸ ((e.iso i).equiv ⟨_, hx⟩).property
  have total (x : X.domain) : ∃ y, related x y := by
    obtain ⟨i, hx⟩ := e.srcCover x.val x.property
    let y := (e.iso i).equiv ⟨_, hx⟩
    exact ⟨⟨y.val, e.dstSubset i y.property⟩, i, hx, rfl⟩
  have functional {x : X.domain} {y y' : Y.domain} :
      related x y → related x y' → y = y' := by
    rintro ⟨i, hxi, hi⟩ ⟨j, hxj, hj⟩
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (e.srcDisjoint hne) hxi hxj
    subst j
    exact Subtype.ext (hi.symm.trans hj)
  choose f hf using total
  have bijective : Function.Bijective f := by
    constructor
    · intro x x' he
      obtain ⟨i, hxi, hi⟩ := hf x
      obtain ⟨j, hxj, hj⟩ := hf x'
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (e.dstDisjoint hne) (targetMem hi) (he ▸ targetMem hj)
      subst j
      apply Subtype.ext
      exact congrArg (fun t : e.srcPiece i => t.val) ((e.iso i).equiv.injective
        (Subtype.ext (hi.trans ((congrArg Subtype.val he).trans hj.symm))))
    · intro y
      obtain ⟨i, hy⟩ := e.dstCover y.val y.property
      let x := (e.iso i).equiv.symm ⟨_, hy⟩
      refine ⟨⟨x.val, e.srcSubset i x.property⟩, functional (hf _) ⟨i, x.property, ?_⟩⟩
      exact congrArg Subtype.val ((e.iso i).equiv.apply_symm_apply ⟨_, hy⟩)
  refine ⟨Equiv.ofBijective f bijective, ?_⟩
  have hgraph : semialgebraicGraph (Equiv.ofBijective f bijective) =
      ⋃ i, semialgebraicGraph (e.iso i).equiv := by
    ext z
    simp only [semialgebraicGraph, Set.mem_ofPred_eq, Set.mem_iUnion, Equiv.ofBijective_apply]
    constructor
    · rintro ⟨hx, he⟩
      obtain ⟨i, hxi, hi⟩ := hf ⟨_, hx⟩
      exact ⟨i, hxi, hi.trans he⟩
    · rintro ⟨i, hxi, hi⟩
      have hx := e.srcSubset i hxi
      have hy : z ∘ Fin.natAdd X.arity ∈ Y.domain := by
        rw [← hi]
        exact e.dstSubset i ((e.iso i).equiv ⟨_, hxi⟩).property
      let y : Y.domain := ⟨_, hy⟩
      exact ⟨hx, congrArg Subtype.val (functional (hf ⟨_, hx⟩) (y' := y) ⟨i, hxi, hi⟩)⟩
  rw [hgraph]
  exact isSemialgebraic_iUnion fun i =>
    regularMap_semialgebraic_graph ⟨(e.iso i).equiv, (e.iso i).regular_toFun⟩

private def constructibleToKDefInvariant : RealConstructible.Invariant ℝ (KDef ℝ) where
  toFun X := KDef.clsSet X.domain (IsSemialgebraic.of_isAlgConstructible X.constructible)
  iso e := KDef.clsSet_bij _ _ ⟨piecewiseBiregularToSemialgebraic e⟩
  empty := KDef.cls_emptyObject
  unit := KDef.cls_unit
  product X Y := KDef.clsSet_prod (IsSemialgebraic.of_isAlgConstructible X.constructible)
    (IsSemialgebraic.of_isAlgConstructible Y.constructible)
  scissor {X Y Z} h := by
    obtain ⟨A, hA, rfl, rfl⟩ := h
    have hdisj : Disjoint (X.domain ∩ A) (X.domain \ A) :=
      Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    have hunion : (X.domain ∩ A) ∪ (X.domain \ A) = X.domain := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    exact (KDef.cls_eq_of_domain_eq _ _ hunion.symm).trans (KDef.cls_disjointUnion _ _ hdisj)

/-- Regard algebraically constructible subsets of real affine spaces as semialgebraic sets. -/
def constructibleToKDef : RealConstructible.K ℝ →+* KDef ℝ :=
  RealConstructible.lift constructibleToKDefInvariant

/-- On each generator the forgetful map keeps the underlying subset of affine space. -/
@[simp]
theorem constructibleToKDef_cls (X : RealConstructible.Object ℝ) :
    constructibleToKDef (RealConstructible.cls X) =
      KDef.clsSet X.domain (IsSemialgebraic.of_isAlgConstructible X.constructible) :=
  RealConstructible.lift_cls _ _

variable (hcell : SemialgebraicCellDecomposition) (heuler : SemialgebraicEulerExistence)

/-- The semialgebraic Euler characteristic of real points on the real variety ring. -/
def kRVarEuler : KRVar →+* ℤ :=
  (ominimalEuler hcell heuler ℝ).toRingHom.comp (constructibleToKDef.comp pointsBCRQuot)

/-- For an affine variety, compute its Euler characteristic on the real zero locus of a
finite polynomial presentation of its coordinate algebra. -/
theorem kRVarEuler_cls_affine (X : Variety.AffineObject ℝ) (P : AffineCoordPresentation X) :
    kRVarEuler hcell heuler (XiR (Variety.cls X.val)) =
      ominimalEuler hcell heuler ℝ (KDef.clsSet P.object.domain
        (IsSemialgebraic.of_isAlgConstructible P.object.constructible)) := by
  simp [kRVarEuler, pointsBCR_cls_affine X P]

/-- The Euler characteristic of a real algebraically constructible class is the semialgebraic
Euler characteristic of its underlying set. -/
theorem kRVarEuler_realConstructibleClass {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : RealConstructible.IsAlgConstructible S) :
    kRVarEuler hcell heuler (realConstructibleClass S hS) =
      ominimalEuler hcell heuler ℝ
        (KDef.clsSet S (IsSemialgebraic.of_isAlgConstructible hS)) := by
  simp [kRVarEuler, pointsBCRQuot_realConstructibleClass]

/-- The open positive half-line in one-coordinate affine space. -/
def positiveHalfline : Set (Fin 1 → ℝ) :=
  {x | 0 < x 0}

/-- The open positive half-line is given by a strict polynomial inequality. -/
theorem isSemialgebraic_positiveHalfline : IsSemialgebraic positiveHalfline := by
  simpa only [positiveHalfline, MvPolynomial.eval_X] using
    isSemialgebraic_pos (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)

private def positiveHalflineBij : SemialgebraicBij positiveHalfline (openBox ℝ 1) := by
  let toUnit (x : positiveHalfline) : openBox ℝ 1 :=
    ⟨fun _ => x.val 0 / (1 + x.val 0), fun _ =>
      ⟨div_pos x.property (add_pos zero_lt_one x.property),
        (div_lt_one (add_pos zero_lt_one x.property)).mpr (lt_one_add _)⟩⟩
  let fromUnit (y : openBox ℝ 1) : positiveHalfline :=
    ⟨fun _ => y.val 0 / (1 - y.val 0), div_pos (y.property 0).1 (sub_pos.mpr (y.property 0).2)⟩
  refine ⟨⟨toUnit, fromUnit, ?_, ?_⟩, ?_⟩
  · intro x
    have hx : 0 < x.val 0 := x.property
    have hden := add_pos zero_lt_one hx
    have hsub := sub_pos.mpr ((div_lt_one hden).mpr (lt_one_add (x.val 0)))
    apply Subtype.ext
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (x.val 0 / (1 + x.val 0)) / (1 - x.val 0 / (1 + x.val 0)) = x.val 0
    field_simp
    ring
  · intro y
    have hden := sub_pos.mpr (y.property 0).2
    have hsum := add_pos zero_lt_one (div_pos (y.property 0).1 hden)
    apply Subtype.ext
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (y.val 0 / (1 - y.val 0)) / (1 + y.val 0 / (1 - y.val 0)) = y.val 0
    field_simp
    ring
  · change IsSemialgebraic (semialgebraicGraph toUnit)
    let x := MvPolynomial.X (Fin.castAdd 1 (0 : Fin 1)) (R := ℝ)
    let y := MvPolynomial.X (Fin.natAdd 1 (0 : Fin 1)) (R := ℝ)
    have hgraph : semialgebraicGraph toUnit =
        {z | 0 < MvPolynomial.eval z x} ∩ {z | MvPolynomial.eval z (y * (1 + x) - x) = 0} := by
      ext z
      simp only [semialgebraicGraph, toUnit, Set.mem_ofPred_eq, Set.mem_inter_iff, x, y,
        MvPolynomial.eval_X, map_sub, map_mul, map_add, map_one, sub_eq_zero]
      constructor
      · rintro ⟨hz, he⟩
        refine ⟨hz, ?_⟩
        have hden : 1 + z (Fin.castAdd 1 0) ≠ 0 := ne_of_gt (add_pos zero_lt_one hz)
        exact (eq_div_iff hden).mp (congrFun he 0).symm
      · rintro ⟨hz, he⟩
        refine ⟨hz, ?_⟩
        funext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        have hden : 1 + z (Fin.castAdd 1 0) ≠ 0 := ne_of_gt (add_pos zero_lt_one hz)
        exact ((eq_div_iff hden).mpr he).symm
    rw [hgraph]
    exact (isSemialgebraic_pos x).inter (isSemialgebraic_eq_zero (y * (1 + x) - x))

private theorem cls_positiveHalfline :
    KDef.clsSet positiveHalfline isSemialgebraic_positiveHalfline = -1 :=
  (KDef.clsSet_bij _ _ ⟨positiveHalflineBij⟩).trans KDef.cls_openBox_one

/-- The positive real half-line has o-minimal Euler characteristic `-1`. -/
theorem ominimalEuler_positiveHalfline :
    ominimalEuler hcell heuler ℝ
      (KDef.clsSet positiveHalfline isSemialgebraic_positiveHalfline) = -1 := by
  rw [cls_positiveHalfline, map_neg, map_one]

private def negativeHalfline : Set (Fin 1 → ℝ) :=
  {x | x 0 < 0}

private theorem isSemialgebraic_negativeHalfline : IsSemialgebraic negativeHalfline := by
  simpa only [negativeHalfline, map_neg, MvPolynomial.eval_X, neg_pos] using
    isSemialgebraic_pos (-(MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ))

private theorem cls_negativeHalfline :
    KDef.clsSet negativeHalfline isSemialgebraic_negativeHalfline = -1 := by
  let X : Semialgebraic.Object ℝ := ⟨1, negativeHalfline, isSemialgebraic_negativeHalfline⟩
  let Y : Semialgebraic.Object ℝ := ⟨1, positiveHalfline, isSemialgebraic_positiveHalfline⟩
  let f := ContinuousMap.ofPolynomial X Y (fun i => -MvPolynomial.X i) (by
    intro x
    change 0 < MvPolynomial.eval x.val (-MvPolynomial.X 0)
    simpa only [map_neg, MvPolynomial.eval_X, neg_pos] using (show x.val 0 < 0 from x.property))
  let e : negativeHalfline ≃ positiveHalfline :=
    { toFun := f.toFun
      invFun := fun y => ⟨fun i => -y.val i, show -y.val 0 < 0 from neg_neg_of_pos y.property⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        change -MvPolynomial.eval x.val (-MvPolynomial.X i) = x.val i
        simp)
      right_inv := fun y => Subtype.ext (funext fun i => by
        change MvPolynomial.eval (fun j => -y.val j) (-MvPolynomial.X i) = y.val i
        simp) }
  exact (KDef.clsSet_bij _ _ ⟨⟨e, f.semialgebraic_graph⟩⟩).trans cls_positiveHalfline

private theorem cls_realLine :
    KDef.clsSet (Set.univ : Set (Fin 1 → ℝ)) isSemialgebraic_univ = -1 := by
  let Z : Set (Fin 1 → ℝ) := {0}
  have hZ : IsSemialgebraic Z := isSemialgebraic_singleton _
  have hdisj₁ : Disjoint negativeHalfline Z := Set.disjoint_left.mpr fun x hx hz => by
    have he : x = 0 := hz
    subst x
    exact (lt_irrefl (0 : ℝ)) hx
  have hdisj₂ : Disjoint (negativeHalfline ∪ Z) positiveHalfline :=
    Set.disjoint_left.mpr fun x hx hp => by
      rcases hx with hn | hz
      · exact lt_asymm (show 0 < x 0 from hp) (show x 0 < 0 from hn)
      · have he : x = 0 := hz
        subst x
        exact (lt_irrefl (0 : ℝ)) hp
  have hsplit : (negativeHalfline ∪ Z) ∪ positiveHalfline = Set.univ := by
    ext x
    apply iff_true_intro
    rcases lt_trichotomy (x 0) 0 with hn | hz | hp
    · exact Or.inl (Or.inl hn)
    · exact Or.inl (Or.inr (funext fun i => (Subsingleton.elim i 0) ▸ hz))
    · exact Or.inr hp
  have hclsZ : KDef.clsSet Z hZ = 1 := KDef.cls_singleton ⟨1, Z, hZ⟩ rfl
  let hneg := isSemialgebraic_negativeHalfline
  let hpos := isSemialgebraic_positiveHalfline
  rw [← KDef.cls_eq_of_domain_eq ((hneg.union hZ).union hpos) isSemialgebraic_univ hsplit,
    KDef.cls_disjointUnion (hneg.union hZ) hpos hdisj₂, KDef.cls_disjointUnion hneg hZ hdisj₁,
    cls_negativeHalfline, cls_positiveHalfline, hclsZ, neg_add_cancel, zero_add]

/-- The real affine-line class has Euler characteristic `-1`. -/
@[simp]
theorem kRVarEuler_realAffineClass : kRVarEuler hcell heuler realAffineClass = -1 := by
  simp only [realAffineClass, kRVarEuler, RingHom.comp_apply, pointsBCRQuot_XiR_cls,
    Variety.RealPointComparison.pointsBCR_affineLine, constructibleToKDef_cls,
    RealConstructible.affineSpaceObject]
  rw [cls_realLine, map_neg, map_one]

/-- Euler characteristic extends to real variety classes with the affine-line class inverted. -/
def kRVarEulerLoc : RealAffineLocalization →+* ℤ :=
  IsLocalization.Away.lift realAffineClass (g := kRVarEuler hcell heuler) (by
    rw [kRVarEuler_realAffineClass]
    exact isUnit_one.neg)

/-- The localized map agrees with real-point Euler characteristic on original classes. -/
@[simp]
theorem kRVarEulerLoc_algebraMap (x : KRVar) :
    kRVarEulerLoc hcell heuler (algebraMap KRVar RealAffineLocalization x) =
      kRVarEuler hcell heuler x :=
  IsLocalization.Away.lift_eq _ _ _

/-- In the localization, the distinguished affine-line unit has Euler characteristic `-1`. -/
@[simp]
theorem kRVarEulerLoc_realAffineUnit :
    kRVarEulerLoc hcell heuler (realAffineUnit : RealAffineLocalization) = -1 := by
  rw [realAffineUnit_val, kRVarEulerLoc_algebraMap, kRVarEuler_realAffineClass]

end MotivicMilnor.Section4
