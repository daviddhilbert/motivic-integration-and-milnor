import MilnorSection3.Variety.RealAlgebraicSets

/-!
# The Grothendieck ring of algebraically constructible sets with involution

The ring uses equivariant biregular isomorphisms, cuts along invariant constructible subsets,
and relations identifying regular linear lifts of an involution with trivial affine fibers.
Forgetting the involution is split by equipping every constructible set with the identity action.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open SpecialTransformations.Section4

namespace MotivicMilnor.Section3.RealConstructible.Involutive

variable {k : Type} [Field k]

/-- An algebraically constructible set with a biregular involution. -/
structure InvObject (k : Type) [Field k] extends Object k where
  /-- The automorphism that acts on the constructible set. -/
  inv : BiregularIso toObject toObject
  /-- Applying the automorphism twice fixes every point. -/
  involutive : Function.Involutive inv.equiv

/-- A regular self-map whose square is the identity defines a biregular involution. -/
def InvObject.ofInvolution (X : Object k) (f : X.domain → X.domain)
    (hf : Function.Involutive f) (hreg : Regular X.domain (fun x => (f x).val)) : InvObject k where
  toObject := X
  inv := ⟨⟨f, f, hf, hf⟩, hreg, hreg⟩
  involutive := hf

/-- The constructible set equipped with the identity involution. -/
def trivial (X : Object k) : InvObject k where
  toObject := X
  inv := BiregularIso.refl X
  involutive := fun _ => rfl

/-- The empty constructible set with its identity involution. -/
def empty (k : Type) [Field k] : InvObject k := trivial (emptyObject k)

/-- The one-point constructible set with its identity involution. -/
def point (k : Type) [Field k] : InvObject k := trivial (pointObject k)

/-- The Cartesian product with the diagonal involution. -/
def product (X Y : InvObject k) : InvObject k where
  toObject := RealConstructible.product X.toObject Y.toObject
  inv := X.inv.prod Y.inv
  involutive := by
    let e := productDomainEquiv X.toObject Y.toObject
    intro z
    apply e.injective
    change e (e.symm (Equiv.prodCongr X.inv.equiv Y.inv.equiv
      (e (e.symm (Equiv.prodCongr X.inv.equiv Y.inv.equiv (e z)))))) = e z
    simp only [Equiv.apply_symm_apply, Equiv.prodCongr_apply]
    exact Prod.ext (X.involutive _) (Y.involutive _)

private theorem product_trivial_inv (X Y : Object k)
    (z : (product (trivial X) (trivial Y)).domain) :
    (product (trivial X) (trivial Y)).inv.equiv z = z := by
  let e := productDomainEquiv X Y
  change e.symm ((e z).1, (e z).2) = z
  exact e.symm_apply_apply z

/-- Membership in the subset is preserved by the involution on the ambient object. -/
def InvariantSubset (X : InvObject k) (A : Set (Fin X.arity → k)) : Prop :=
  ∀ x : X.domain, x.val ∈ A ↔ (X.inv.equiv x).val ∈ A

private def restrictTo (X : InvObject k) (A : Set (Fin X.arity → k))
    (hA : IsAlgConstructible A) (hsub : A ⊆ X.domain) (hInv : InvariantSubset X A) :
    InvObject k where
  toObject := ⟨X.arity, A, hA⟩
  inv := X.inv.restrict hA hA hsub hsub hInv
  involutive x := by
    apply Subtype.ext
    exact congrArg (fun y : X.domain => y.val) (X.involutive ⟨x.val, hsub x.property⟩)

/-- The induced involution on the intersection with an invariant constructible subset. -/
def inter (X : InvObject k) (A : Set (Fin X.arity → k))
    (hA : IsAlgConstructible A) (hInv : InvariantSubset X A) : InvObject k :=
  restrictTo X (X.domain ∩ A) (X.constructible.inter hA) Set.inter_subset_left
    (fun x => ⟨fun hx => ⟨(X.inv.equiv x).property, (hInv x).mp hx.2⟩,
      fun hx => ⟨x.property, (hInv x).mpr hx.2⟩⟩)

/-- The induced involution on the relative complement of an invariant constructible subset. -/
def sdiff (X : InvObject k) (A : Set (Fin X.arity → k))
    (hA : IsAlgConstructible A) (hInv : InvariantSubset X A) : InvObject k :=
  restrictTo X (X.domain \ A) (X.constructible.sdiff hA) Set.sdiff_subset
    (fun x => ⟨fun hx => ⟨(X.inv.equiv x).property, (hInv x).not.mp hx.2⟩,
      fun hx => ⟨x.property, (hInv x).not.mpr hx.2⟩⟩)

/-- A biregular isomorphism that commutes with the involutions on the two objects. -/
structure EquivariantIso (X Y : InvObject k) extends BiregularIso X.toObject Y.toObject where
  /-- The isomorphism sends the image under the source involution to the image under the target involution. -/
  commutes : ∀ x, equiv (X.inv.equiv x) = Y.inv.equiv (equiv x)

/-- Every biregular isomorphism is equivariant when both involutions are identities. -/
def EquivariantIso.ofTrivial {X Y : Object k} (e : BiregularIso X Y) :
    EquivariantIso (trivial X) (trivial Y) := ⟨e, fun _ => rfl⟩

/-- The two pieces obtained by cutting an object along an invariant constructible subset. -/
def InvariantCut (X Y Z : InvObject k) : Prop :=
  ∃ (A : Set (Fin X.arity → k)) (hA : IsAlgConstructible A) (hInv : InvariantSubset X A),
    Y = inter X A hA hInv ∧ Z = sdiff X A hA hInv

/-- The presentation by equivariant isomorphisms, products, and cuts along invariant subsets. -/
def presentation (k : Type) [Field k] : PositiveGrothendieck.Presentation (InvObject k) where
  iso X Y := Nonempty (EquivariantIso X Y)
  empty := empty k
  unit := point k
  product := product
  scissor Y Z X E := InvariantCut X Y Z ∧ E = empty k

section LinearBundles

open Variety.RealAlgebraicSets
open scoped Matrix

/-- A matrix-valued function is regular if its entries form a regular map to affine space. -/
def MatrixRegular (X : InvObject k) {n : ℕ} (A : X.domain → Matrix (Fin n) (Fin n) k) :
    Prop :=
  Regular X.domain (fun x i => A x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

private theorem regular_append {l m n : ℕ} {D : Set (Fin l → k)}
    {f : D → Fin m → k} {g : D → Fin n → k} (hf : Regular D f) (hg : Regular D g) :
    Regular D (fun x => tupleProdEquiv m n k (f x, g x)) := by
  intro x
  obtain ⟨d, hd, p, q, hpq⟩ := hf x
  obtain ⟨e, he, r, s, hrs⟩ := hg x
  refine ⟨d * e, by rw [map_mul]; exact mul_ne_zero hd he, Fin.append p r, Fin.append q s, ?_⟩
  intro y hy i
  rw [map_mul] at hy
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [Fin.append_left, tupleProdEquiv_apply_castAdd] using
      hpq y (left_ne_zero_of_mul hy) j
  · intro j
    simpa only [Fin.append_right, tupleProdEquiv_apply_natAdd] using
      hrs y (right_ne_zero_of_mul hy) j

private def linearBundleMap (X : InvObject k) {n : ℕ} (A : X.domain → Matrix (Fin n) (Fin n) k)
    (z : (RealConstructible.product X.toObject (affineSpaceObject k n)).domain) :
    (RealConstructible.product X.toObject (affineSpaceObject k n)).domain :=
  let e := productDomainEquiv X.toObject (affineSpaceObject k n)
  let (x, v) := e z
  e.symm (X.inv.equiv x, ⟨A x *ᵥ v.val, Set.mem_univ _⟩)

private theorem linearBundleMap_involutive (X : InvObject k) {n : ℕ}
    (A : X.domain → Matrix (Fin n) (Fin n) k) (hAA : ∀ x, A (X.inv.equiv x) * A x = 1) :
    Function.Involutive (linearBundleMap X A) := by
  intro z
  let x := (productDomainEquiv X.toObject (affineSpaceObject k n) z).1
  let v := (productDomainEquiv X.toObject (affineSpaceObject k n) z).2
  apply (productDomainEquiv X.toObject (affineSpaceObject k n)).injective
  simp only [linearBundleMap, Equiv.apply_symm_apply]
  refine Prod.ext (X.involutive x) (Subtype.ext ?_)
  change A (X.inv.equiv x) *ᵥ (A x *ᵥ v.val) = v.val
  rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]

private theorem regular_linearBundleMap (X : InvObject k) {n : ℕ}
    (A : X.domain → Matrix (Fin n) (Fin n) k) (hA : MatrixRegular X A) :
    Regular (RealConstructible.product X.toObject (affineSpaceObject k n)).domain
      (fun z => (linearBundleMap X A z).val) := by
  let P := RealConstructible.product X.toObject (affineSpaceObject k n)
  let E := affineSpaceObject k ((X.arity + n * n) + n)
  let e := productDomainEquiv X.toObject (affineSpaceObject k n)
  -- The regular map records the image of the base point, the matrix, and the fiber vector.
  let f : P.domain → E.domain := fun z =>
    ⟨tupleProdEquiv (X.arity + n * n) n k
      (tupleProdEquiv X.arity (n * n) k
        ((X.inv.equiv (e z).1).val,
         fun i => A (e z).1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
       (e z).2.val), Set.mem_univ _⟩
  have hf : Regular P.domain (fun z => (f z).val) :=
    (regular_append X.inv.regular_toFun hA).prod (regular_val (affineSpaceObject k n).domain)
  -- The polynomial map keeps the base coordinates and multiplies the matrix by the vector.
  let p : Fin (X.arity + n) → MvPolynomial (Fin ((X.arity + n * n) + n)) k :=
    Fin.append
      (fun i => MvPolynomial.X (Fin.castAdd n (Fin.castAdd (n * n) i)))
      (fun i => ∑ j : Fin n,
        MvPolynomial.X (Fin.castAdd n (Fin.natAdd X.arity (finProdFinEquiv (i, j)))) *
        MvPolynomial.X (Fin.natAdd (X.arity + n * n) j))
  have hg := regular_of_poly E.domain p (fun y i => MvPolynomial.eval y.val (p i)) (fun _ _ => rfl)
  refine (hf.comp hg).congr (fun z => ?_)
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change MvPolynomial.eval (f z).val (p (Fin.castAdd n j)) =
      tupleProdEquiv X.arity n k ((X.inv.equiv (e z).1).val, A (e z).1 *ᵥ (e z).2.val)
        (Fin.castAdd n j)
    simp only [p, Fin.append_left, MvPolynomial.eval_X, f, tupleProdEquiv_apply_castAdd]
  · intro j
    change MvPolynomial.eval (f z).val (p (Fin.natAdd X.arity j)) =
      tupleProdEquiv X.arity n k ((X.inv.equiv (e z).1).val, A (e z).1 *ᵥ (e z).2.val)
        (Fin.natAdd X.arity j)
    simp only [p, Fin.append_right, map_sum, map_mul, MvPolynomial.eval_X, f,
      tupleProdEquiv_apply_castAdd, tupleProdEquiv_apply_natAdd, Equiv.symm_apply_apply,
      Matrix.mulVec, dotProduct]

/-- The product with affine space on which the involution acts by a regular matrix on each fiber. -/
def linearBundle (X : InvObject k) {n : ℕ} (A : X.domain → Matrix (Fin n) (Fin n) k)
    (hA : MatrixRegular X A) (hAA : ∀ x, A (X.inv.equiv x) * A x = 1) : InvObject k :=
  InvObject.ofInvolution (RealConstructible.product X.toObject (affineSpaceObject k n))
    (linearBundleMap X A) (linearBundleMap_involutive X A hAA) (regular_linearBundleMap X A hA)

/-- The underlying constructible set of the linear bundle is the product with affine space. -/
@[simp]
theorem linearBundle_toObject (X : InvObject k) {n : ℕ}
    (A : X.domain → Matrix (Fin n) (Fin n) k) (hA : MatrixRegular X A)
    (hAA : ∀ x, A (X.inv.equiv x) * A x = 1) :
    (linearBundle X A hA hAA).toObject =
      RealConstructible.product X.toObject (affineSpaceObject k n) :=
  rfl

/-- The linear bundle sends the point `(x, v)` to `(inv x, A x *ᵥ v)` in product coordinates. -/
theorem linearBundle_inv (X : InvObject k) {n : ℕ}
    (A : X.domain → Matrix (Fin n) (Fin n) k) (hA : MatrixRegular X A)
    (hAA : ∀ x, A (X.inv.equiv x) * A x = 1) (x : X.domain)
    (v : (affineSpaceObject k n).domain) :
    let e := productDomainEquiv X.toObject (affineSpaceObject k n)
    e ((linearBundle X A hA hAA).inv.equiv (e.symm (x, v))) =
      (X.inv.equiv x, ⟨A x *ᵥ v.val, Set.mem_univ _⟩) := by
  simp [linearBundle, InvObject.ofInvolution, linearBundleMap]

private theorem signMatrix_regular (X : InvObject k) {n : ℕ} (s : Fin n → k) :
    MatrixRegular X (fun _ => Matrix.diagonal s) :=
  regular_const X.domain _

private theorem signMatrix_sq {n : ℕ} (s : Fin n → k) (hs : ∀ i, s i ^ 2 = 1) :
    Matrix.diagonal s * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun j => s j * s j) = fun _ => (1 : k) :=
    funext fun j => by simpa only [pow_two] using hs j
  rw [h, Matrix.diagonal_one]

/-- The product with affine space on which the involution multiplies each fiber coordinate by a sign. -/
def signBundle (X : InvObject k) {n : ℕ} (s : Fin n → k) (hs : ∀ i, s i ^ 2 = 1) :
    InvObject k :=
  linearBundle X (fun _ => Matrix.diagonal s) (signMatrix_regular X s) (fun _ => signMatrix_sq s hs)

/-- The sign bundle sends `(x, v)` to `(inv x, fun j => s j * v j)` in product coordinates. -/
theorem signBundle_inv (X : InvObject k) {n : ℕ} (s : Fin n → k) (hs : ∀ i, s i ^ 2 = 1)
    (x : X.domain) (v : (affineSpaceObject k n).domain) :
    let e := productDomainEquiv X.toObject (affineSpaceObject k n)
    e ((signBundle X s hs).inv.equiv (e.symm (x, v))) =
      (X.inv.equiv x, ⟨fun j => s j * v.val j, Set.mem_univ _⟩) := by
  dsimp only [signBundle]
  rw [linearBundle_inv]
  exact Prod.ext rfl (Subtype.ext (funext (Matrix.mulVec_diagonal _ _)))

end LinearBundles

/-! ## The equivariant presentation and the linear-action quotient -/

/-- The Grothendieck ring with equivariant isomorphisms and invariant cuts. -/
abbrev Raw (k : Type) [Field k] := PositiveGrothendieck.KRing (presentation k)

/-- The class of an involutive object before imposing the linear-action relations. -/
def rawCls (X : InvObject k) : Raw k := PositiveGrothendieck.ringOf (presentation k) X

/-- The ideal generated by differences between linear lifts and trivial affine fibers. -/
def linearIdeal (k : Type) [Field k] : Ideal (Raw k) :=
  Ideal.span {z | ∃ (X : InvObject k) (n : ℕ) (A : X.domain → Matrix (Fin n) (Fin n) k)
      (hA : MatrixRegular X A) (hAA : ∀ x, A (X.inv.equiv x) * A x = 1),
    z = rawCls (linearBundle X A hA hAA) - rawCls (product X (trivial (affineSpaceObject k n)))}

/-- The Grothendieck ring of involutive constructible sets with the linear-action relations. -/
abbrev KInv (k : Type) [Field k] := Raw k ⧸ linearIdeal k

/-- The class of an involutive constructible set in the Grothendieck ring. -/
def cls (X : InvObject k) : KInv k := Ideal.Quotient.mk (linearIdeal k) (rawCls X)

private def fromPositive (k : Type) [Field k] :
    PositiveGrothendieck.KPlus (presentation k) →+* KInv k :=
  (Ideal.Quotient.mk (linearIdeal k)).comp (PositiveGrothendieck.completionHom (presentation k))

/-- Equivariantly biregular isomorphic sets have equal classes. -/
theorem cls_equivariantIso {X Y : InvObject k} (e : EquivariantIso X Y) : cls X = cls Y :=
  congrArg (fromPositive k) (PositiveGrothendieck.of_iso (presentation k) ⟨e⟩)

/-- The empty involutive set has class zero. -/
@[simp] theorem cls_emptyObject (k : Type) [Field k] : cls (empty k) = 0 :=
  (congrArg (fromPositive k) (PositiveGrothendieck.of_empty (presentation k))).trans
    (map_zero (fromPositive k))

/-- Every involutive set with empty domain has class zero. -/
theorem cls_empty (X : InvObject k) (hX : X.domain = ∅) : cls X = 0 := by
  refine (cls_equivariantIso ⟨BiregularIso.isoEmpty hX, ?_⟩).trans (cls_emptyObject k)
  intro x
  exact (Set.eq_empty_iff_forall_notMem.mp hX x.val x.property).elim

/-- The point with the identity involution has class one. -/
@[simp] theorem cls_point (k : Type) [Field k] : cls (point k) = 1 :=
  (congrArg (fromPositive k) (PositiveGrothendieck.of_unit (presentation k))).trans
    (map_one (fromPositive k))

/-- The class of the diagonal product is the product of the classes. -/
theorem cls_product (X Y : InvObject k) : cls (product X Y) = cls X * cls Y :=
  (congrArg (fromPositive k) (PositiveGrothendieck.of_product (presentation k) X Y)).trans
    (map_mul (fromPositive k) _ _)

/-- Cutting along an invariant constructible subset decomposes the class into two summands. -/
theorem cls_scissor (X : InvObject k) (A : Set (Fin X.arity → k))
    (hA : IsAlgConstructible A) (hInv : InvariantSubset X A) :
    cls X = cls (inter X A hA hInv) + cls (sdiff X A hA hInv) := by
  have h := PositiveGrothendieck.of_scissor (presentation k)
    (show (presentation k).scissor (inter X A hA hInv) (sdiff X A hA hInv) X (empty k) from
      ⟨⟨A, hA, hInv, rfl, rfl⟩, rfl⟩)
  have heq := congrArg (fromPositive k) h
  rw [map_add, map_add] at heq
  change cls (inter X A hA hInv) + cls (sdiff X A hA hInv) = cls X + cls (empty k) at heq
  simpa only [cls_emptyObject, add_zero] using heq.symm

/-- A regular linear lift has the same class as the product with a trivial affine fiber. -/
theorem cls_linearBundle (X : InvObject k) {n : ℕ} (A : X.domain → Matrix (Fin n) (Fin n) k)
    (hA : MatrixRegular X A) (hAA : ∀ x, A (X.inv.equiv x) * A x = 1) :
    cls (linearBundle X A hA hAA) = cls (product X (trivial (affineSpaceObject k n))) := by
  apply sub_eq_zero.mp
  unfold cls
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨X, n, A, hA, hAA, rfl⟩)

/-- The class of the affine line with the identity involution. -/
def affine (k : Type) [Field k] : KInv k := cls (trivial (affineSpaceObject k 1))

private theorem cls_trivial_product (X Y : Object k) :
    cls (trivial (RealConstructible.product X Y)) = cls (trivial X) * cls (trivial Y) := by
  let e : EquivariantIso (trivial (RealConstructible.product X Y))
      (product (trivial X) (trivial Y)) :=
    ⟨BiregularIso.refl _, fun z => (product_trivial_inv X Y z).symm⟩
  exact (cls_equivariantIso e).trans (cls_product (trivial X) (trivial Y))

/-- Affine space of dimension `n` with the trivial involution has the `n`th power of the
affine line class. -/
theorem cls_trivial_affineSpace (k : Type) [Field k] (n : ℕ) :
    cls (trivial (affineSpaceObject k n)) = affine k ^ n := by
  induction n with
  | zero =>
      rw [pow_zero]
      exact cls_point k
  | succ n ih =>
      have h : (affineSpaceObject k (n + 1)).domain =
          (RealConstructible.product (affineSpaceObject k n) (affineSpaceObject k 1)).domain := by
        ext z
        simp [affineSpaceObject, RealConstructible.product]
      have e : BiregularIso (affineSpaceObject k (n + 1))
          (RealConstructible.product (affineSpaceObject k n) (affineSpaceObject k 1)) :=
        BiregularIso.ofEqDomain _ _ h
      rw [cls_equivariantIso (EquivariantIso.ofTrivial e), cls_trivial_product, ih, pow_succ]
      rfl

/-- Coordinate sign changes on an affine fiber give the class of the base times the affine power. -/
theorem cls_signBundle (X : InvObject k) {n : ℕ} (s : Fin n → k) (hs : ∀ j, s j ^ 2 = 1) :
    cls (signBundle X s hs) = cls X * affine k ^ n := by
  rw [signBundle, cls_linearBundle, cls_product, cls_trivial_affineSpace]

/-! ## Forgetting the action and equipping sets with the identity action -/

private def forgetInvariant (k : Type) [Field k] :
    PositiveGrothendieck.Invariant (presentation k) (R := K k) where
  toFun X := RealConstructible.cls X.toObject
  iso h := h.elim (fun e => RealConstructible.cls_biregular e.toBiregularIso)
  empty := RealConstructible.cls_emptyObject k
  unit := RealConstructible.cls_pointObject k
  product X Y := RealConstructible.cls_product X.toObject Y.toObject
  scissor h := by
    rcases h with ⟨⟨A, hA, _, rfl, rfl⟩, rfl⟩
    change RealConstructible.cls (_ : Object k) + RealConstructible.cls (_ : Object k) =
      RealConstructible.cls (_ : Object k) + RealConstructible.cls (emptyObject k)
    rw [RealConstructible.cls_emptyObject, add_zero]
    exact (RealConstructible.cls_cut _ A hA).symm

private def forgetRaw (k : Type) [Field k] : Raw k →+* K k :=
  PositiveGrothendieck.ringUniversalEquiv (presentation k) (forgetInvariant k)

private theorem forgetRaw_rawCls (X : InvObject k) :
    forgetRaw k (rawCls X) = RealConstructible.cls X.toObject :=
  PositiveGrothendieck.ringUniversalEquiv_of (presentation k) (forgetInvariant k) X

/-- The ring homomorphism that forgets the involutions. -/
def forget (k : Type) [Field k] : KInv k →+* K k :=
  Ideal.Quotient.lift (linearIdeal k) (forgetRaw k) (by
    have h : linearIdeal k ≤ RingHom.ker (forgetRaw k) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨X, n, A, hA, hAA, rfl⟩
      change forgetRaw k _ = 0
      rw [map_sub, forgetRaw_rawCls, forgetRaw_rawCls]
      exact sub_self _
    exact fun z hz => h hz)

/-- Forgetting sends an involutive class to the class of its underlying constructible set. -/
@[simp] theorem forget_cls (k : Type) [Field k] (X : InvObject k) :
    forget k (cls X) = RealConstructible.cls X.toObject :=
  forgetRaw_rawCls X

/-- Forgetting the identity action on the affine line gives the ordinary affine-line class. -/
@[simp] theorem forget_affine (k : Type) [Field k] :
    forget k (affine k) = RealConstructible.cls (affineSpaceObject k 1) :=
  forget_cls k (trivial (affineSpaceObject k 1))

private theorem cls_trivial_cut {X Y Z : Object k} (h : ConstructibleCut X Y Z) :
    cls (trivial X) = cls (trivial Y) + cls (trivial Z) := by
  obtain ⟨A, hA, rfl, rfl⟩ := h
  have hInv : InvariantSubset (trivial X) A := fun _ => Iff.rfl
  exact cls_scissor (trivial X) A hA hInv

/-- Equipping constructible sets with identity involutions defines a ring homomorphism. -/
def trivialHom (k : Type) [Field k] : K k →+* KInv k :=
  RealConstructible.lift (RealConstructible.Invariant.ofBiregular (fun X => cls (trivial X))
    (fun e => cls_equivariantIso (EquivariantIso.ofTrivial e))
    (cls_emptyObject k) (cls_point k) cls_trivial_product cls_trivial_cut)

/-- The trivial-action homomorphism equips each class with the identity involution. -/
@[simp] theorem trivialHom_cls (k : Type) [Field k] (X : Object k) :
    trivialHom k (RealConstructible.cls X) = cls (trivial X) :=
  RealConstructible.lift_cls _ X

/-- Forgetting the identity involution gives back the original class. -/
theorem forget_comp_trivialHom (k : Type) [Field k] :
    (forget k).comp (trivialHom k) = RingHom.id (K k) := by
  apply RealConstructible.hom_ext
  intro X
  change forget k (trivialHom k (RealConstructible.cls X)) = RealConstructible.cls X
  rw [trivialHom_cls, forget_cls]
  rfl

private def twoPointsObject (k : Type) [Field k] : Object k where
  arity := 1
  domain := ({fun _ => 1} : Set (Fin 1 → k)) ∪ {fun _ => -1}
  constructible := (isAlgConstructible_singleton _).union (isAlgConstructible_singleton _)

/-- The subset of the affine line consisting of `1` and `-1`, acted on by multiplication
by the sign `ε`. -/
def twoPoints (k : Type) [Field k] (ε : k)
    (hε : ε = 1 ∨ ε = -1 := by first | exact Or.inl rfl | exact Or.inr rfl) : InvObject k := by
  let f : (twoPointsObject k).domain → (twoPointsObject k).domain := fun x =>
    ⟨fun i => ε * x.val i, by
      rcases hε with rfl | rfl
      · simpa only [one_mul] using x.property
      · let v : Fin 1 → k := x.val
        have hv : v ∈ ({fun _ => 1} : Set (Fin 1 → k)) ∪ {fun _ => -1} := x.property
        change (fun i => -1 * v i) ∈ ({fun _ => 1} : Set (Fin 1 → k)) ∪ {fun _ => -1}
        rcases Set.mem_or_mem_of_mem_union hv with hv | hv
        · have heq := Set.mem_singleton_iff.mp hv
          exact Set.mem_union_right _ (Set.mem_singleton_iff.mpr (by simp [heq]))
        · have heq := Set.mem_singleton_iff.mp hv
          exact Set.mem_union_left _ (Set.mem_singleton_iff.mpr (by simp [heq]))⟩
  refine InvObject.ofInvolution (twoPointsObject k) f ?_ ?_
  · intro x
    apply Subtype.ext
    funext i
    change ε * (ε * x.val i) = x.val i
    rcases hε with rfl | rfl <;> simp
  · exact regular_of_poly _ (fun i => MvPolynomial.C ε * MvPolynomial.X i) _
      (fun x i => by simp [f])

/-- The support of the signed two-point set consists of the tuples `1` and `-1`. -/
theorem twoPoints_domain (k : Type) [Field k] (ε : k) (hε : ε = 1 ∨ ε = -1) :
    (twoPoints k ε hε).domain = ({fun _ => 1} : Set (Fin 1 → k)) ∪ {fun _ => -1} :=
  rfl

/-- The involution on the signed two-point set multiplies each coordinate by the chosen sign. -/
theorem twoPoints_inv_apply (k : Type) [Field k] (ε : k) (hε : ε = 1 ∨ ε = -1)
    (x : (twoPoints k ε hε).domain) (i : Fin 1) :
    ((twoPoints k ε hε).inv.equiv x).val i = ε * x.val i :=
  rfl

private theorem cls_twoPointsObject (k : Type) [Field k] (h₂ : (2 : k) ≠ 0) :
    RealConstructible.cls (twoPointsObject k) = 2 := by
  have hne : (fun _ : Fin 1 => (1 : k)) ≠ (fun _ => -1) := by
    intro h
    have h₁ : (1 : k) = -1 := congrFun h 0
    exact h₂ (by simpa only [one_add_one_eq_two] using eq_neg_iff_add_eq_zero.mp h₁)
  let hPos := isAlgConstructible_singleton (fun _ : Fin 1 => (1 : k))
  let hNeg := isAlgConstructible_singleton (fun _ : Fin 1 => (-1 : k))
  calc
    RealConstructible.cls (twoPointsObject k) =
        RealConstructible.cls ⟨1, _, hPos⟩ + RealConstructible.cls ⟨1, _, hNeg⟩ :=
      RealConstructible.cls_disjoint_union hPos hNeg (Set.disjoint_singleton.mpr hne)
    _ = 2 := by
      rw [RealConstructible.cls_singleton _ _ rfl, RealConstructible.cls_singleton _ _ rfl,
        one_add_one_eq_two]

/-- Two distinct points fixed by the involution have equivariant class two. -/
theorem cls_twoPoints_one (k : Type) [Field k] (h₂ : (2 : k) ≠ 0) :
    cls (twoPoints k 1) = 2 := by
  have e : EquivariantIso (twoPoints k 1) (trivial (twoPointsObject k)) :=
    { toBiregularIso := BiregularIso.refl _
      commutes := fun x => Subtype.ext (funext fun i => one_mul (x.val i)) }
  rw [cls_equivariantIso e, ← trivialHom_cls k, cls_twoPointsObject k h₂, map_ofNat]

/-- Two distinct points interchanged by the involution have ordinary class two. -/
theorem forget_cls_twoPoints_neg_one (k : Type) [Field k] (h₂ : (2 : k) ≠ 0) :
    forget k (cls (twoPoints k (-1))) = 2 := by
  rw [forget_cls]
  exact cls_twoPointsObject k h₂

end MotivicMilnor.Section3.RealConstructible.Involutive
