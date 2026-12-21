import MilnorSection3.Trace
import MilnorSection3.Poincare.PuiseuxVarieties
import FubiniTheorems.Decomposition.VFPolynomialNativeDomains
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRelations

/-!
# Section 3.5 · Puiseux varieties in the valued-field trace category

The paragraph before Remark 3.25 restricts the partial complex Puiseux maps
of an isomorphism and its inverse to the locus where they are mutually inverse.
This restriction gives a morphism on real Puiseux points and induces a ring
homomorphism on Grothendieck classes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open CategoryTheory hiding Iso
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

open RealConstructible (AlgFormula)

local notation "Amb" => DiamondIntegral.Section8.Closed.ambient
local notation "U" => DiamondIntegral.Section8.Closed.ambient.N
local notation "S" => RealLaurent

local instance ambientLaurentAlgebra : Algebra S (VF U) :=
  (ambientRealLaurentHom Amb).toAlgebra

private abbrev realTrace := closedRealPuiseuxHenselianSubstructure

namespace PuiseuxVarietyTrace

/-- The Laurent coefficient embedding in the complex Puiseux field. -/
instance complexLaurentAlgebra : Algebra S ComplexPuiseux :=
  realLaurentToComplexPuiseux.toAlgebra

abbrev ground := closedRealLaurentKummerGround.toPaperGround

abbrev pureSpace (n : ℕ) := rawMixedSpace (M := U) n 0

theorem holdsIn_map {K L : Type} [Field K] [Field L] [Algebra S K] [Algebra S L]
    (i : K →+* L) (hi : i.comp (algebraMap S K) = algebraMap S L)
    {n : ℕ} (φ : AlgFormula S n) (x : Fin n → K) :
    φ.holdsIn (i ∘ x) ↔ φ.holdsIn x := by
  induction φ with
  | zero p =>
    simp only [AlgFormula.holdsIn_zero, MvPolynomial.aeval_def]
    rw [← hi, ← MvPolynomial.eval₂_comp_left, map_eq_zero]
  | and φ ψ ihφ ihψ => simp only [AlgFormula.holdsIn_and, ihφ, ihψ]
  | neg φ ih => simp only [AlgFormula.holdsIn_neg, ih]

theorem real_mem_sub_iff (v : VF U) :
    v.val ∈ realTrace.sub ↔ ∃ x : RealPuiseux, ambientRealPuiseuxHom Amb x = v :=
  (realTrace.fieldBase.mem_iff v).symm

def packReal {n : ℕ} (x : Fin n → RealPuiseux) : Mixed U n 0 :=
  (ambientRealPuiseuxHom Amb ∘ x, Fin.elim0)

theorem packReal_injective (n : ℕ) : Function.Injective (packReal (n := n)) := by
  intro x y h
  funext j
  exact (ambientRealPuiseuxHom Amb).injective (congrFun (congrArg Prod.fst h) j)

theorem mem_mixedPoints_iff_packReal {n : ℕ} (q : Mixed U n 0) :
    q ∈ realTrace.mixedPoints n 0 ↔ ∃ x, packReal x = q := by
  constructor
  · intro h
    choose x hx using fun j => (real_mem_sub_iff (q.1 j)).mp (h.1 j)
    exact ⟨x, Prod.ext (funext hx) (Subsingleton.elim _ _)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun j => (real_mem_sub_iff _).mpr ⟨x j, rfl⟩, fun j => j.elim0⟩

theorem packReal_holdsIn {n : ℕ} (φ : AlgFormula S n) (x : Fin n → RealPuiseux) :
    φ.holdsIn (packReal x).1 ↔ φ.holdsIn x :=
  holdsIn_map (ambientRealPuiseuxHom Amb) (ambientRealLaurentHom_eq_comp_realPuiseux Amb).symm φ x

theorem ambient_definable {n : ℕ} (φ : AlgFormula S n) :
    GammaGroundDefinable ground.hc ground.B_Γ (pureSpace n) {q | φ.holdsIn q.1} := by
  induction φ with
  | zero p =>
    let r := MvPolynomial.map (ambientRealLaurentHom Amb) p
    have hc : ∀ q ∈ ({r} : Finset _), ∀ d, (q.coeff d).val ∈ ground.B_Γ.real := by
      intro q hq d
      rw [Finset.mem_singleton.mp hq, MvPolynomial.coeff_map]
      exact (ground.B₀.mem_iff _).mp ⟨_, rfl⟩
    apply (nativeVFPolynomialDomain ground.hc {r} hc).definable.congr
    intro q
    rw [nativeVFPolynomialDomain_mem]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq, AlgFormula.holdsIn_zero,
      MvPolynomial.aeval_def, r, MvPolynomial.eval_map]
    rfl
  | and φ ψ hφ hψ => exact hφ.inter hψ
  | neg φ hφ => exact hφ.compl

def formulaDomain {n : ℕ} (φ : AlgFormula S n) :
    GammaGroundDefSet ground.hc ground.B_Γ (pureSpace n) :=
  ⟨{q | φ.holdsIn q.1}, ambient_definable φ⟩

def formulaObject {n : ℕ} (φ : AlgFormula S n) :
    GammaGroundFiniteVFObject ground.hc ground.B_Γ :=
  ⟨n, 0, formulaDomain φ, fun _ => Set.toFinite _⟩

theorem packReal_mem_trace {n : ℕ} (φ : AlgFormula S n) (x : Fin n → RealPuiseux) :
    packReal x ∈ (realTrace.vfTraceObj (formulaObject φ)).carrier ↔ φ.holdsIn x := by
  change (_ ∧ packReal x ∈ realTrace.mixedPoints n 0) ↔ _
  rw [and_iff_left ((mem_mixedPoints_iff_packReal _).mpr ⟨x, rfl⟩)]
  exact packReal_holdsIn φ x

def traceEquiv {n : ℕ} (φ : AlgFormula S n) :
    {x : Fin n → RealPuiseux | φ.holdsIn x} ≃ (realTrace.vfTraceObj (formulaObject φ)).carrier :=
  Equiv.ofBijective (fun x => ⟨packReal x.val, (packReal_mem_trace φ x.val).mpr x.property⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (packReal_injective n (congrArg Subtype.val h))
    · intro q
      obtain ⟨x, hx⟩ := (mem_mixedPoints_iff_packReal q.val).mp q.property.2
      exact ⟨⟨x, (packReal_mem_trace φ x).mp (by simpa only [hx] using q.property)⟩,
        Subtype.ext hx⟩)

theorem formulaRelation_definable {n m : ℕ} (φ : AlgFormula S (n + m)) :
    GammaGroundRelationDefinable ground.hc ground.B_Γ (pureSpace n) (pureSpace m)
      (fun x y => φ.holdsIn (Fin.append x.1 y.1)) :=
  (ambient_definable φ).preimage (mixedAppendMap ground.B_Γ.real n 0 m 0)

section Relation

variable {α β : Type} {r : α → β → Prop}
variable (hr : ∀ x y y', r x y → r x y' → y = y')
variable (hs : ∀ y x x', r x y → r x' y → x = x')

/-- A relation functional in both directions induces a bijection between its projections. -/
def graphEquiv : {x : α | ∃ y, r x y} ≃ {y : β | ∃ x, r x y} where
  toFun x := ⟨x.property.choose, x, x.property.choose_spec⟩
  invFun y := ⟨y.property.choose, y, y.property.choose_spec⟩
  left_inv x := Subtype.ext (hs _ _ _ (Exists.choose_spec (p := fun w => r w x.property.choose) _)
    x.property.choose_spec)
  right_inv y := Subtype.ext (hr _ _ _ (Exists.choose_spec (p := fun w => r y.property.choose w) _)
    y.property.choose_spec)

theorem graphEquiv_apply {x : {x : α | ∃ y, r x y}} {y : β} :
    (graphEquiv hr hs x).val = y ↔ r x.val y :=
  ⟨fun h => h ▸ x.property.choose_spec, fun h => hr _ _ _ x.property.choose_spec h⟩

end Relation

section DefinableRelation

variable {n m : ℕ}
variable {r : Mixed U n 0 → Mixed U m 0 → Prop}
variable (hr : GammaGroundRelationDefinable ground.hc ground.B_Γ (pureSpace n) (pureSpace m) r)
variable (hf : ∀ x y y', r x y → r x y' → y = y')
variable (hg : ∀ y x x', r x y → r x' y → x = x')

def source : GammaGroundDefSet ground.hc ground.B_Γ (pureSpace n) where
  carrier := {x | ∃ y, r x y}
  definable := (hr.image (universalProductFst (pureSpace n) (pureSpace m) ground.B_Γ.real)).congr (by
    intro x
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨b, hab⟩
    · rintro ⟨b, hb⟩
      exact ⟨(x, b), hb, rfl⟩)

def target : GammaGroundDefSet ground.hc ground.B_Γ (pureSpace m) :=
  source hr.symm

def graphBijection : GammaGroundBijection (source hr) (target hr) where
  map := ⟨graphEquiv hf hg, GammaGroundDefinable.congr hr (by
    rintro ⟨x, y⟩
    change r x y ↔ ∃ a : source hr, a.val = x ∧ (graphEquiv hf hg a).val = y
    constructor
    · intro h
      let a : source hr := ⟨x, y, h⟩
      exact ⟨a, rfl, (graphEquiv_apply hf hg).mpr h⟩
    · rintro ⟨a, rfl, h⟩
      exact (graphEquiv_apply hf hg).mp h)⟩
  bijective := (graphEquiv hf hg).bijective

theorem graphBijection_apply {x : source hr} {y : Mixed U m 0} :
    ((graphBijection hr hf hg).map x).val = y ↔ r x.val y :=
  graphEquiv_apply hf hg

end DefinableRelation

section InverseLocus

variable {K : Type} [Field K] [Algebra S K] {n m : ℕ}

/-- The graph cut out by membership in both varieties and the two inverse tests. -/
def inverseGraph (X : AlgFormula S n) (Y : AlgFormula S m)
    (F : AlgFormula S (n + m)) (G : AlgFormula S (m + n))
    (x : Fin n → K) (y : Fin m → K) : Prop :=
  X.holdsIn x ∧ Y.holdsIn y ∧ F.holdsIn (Fin.append x y) ∧ G.holdsIn (Fin.append y x)

end InverseLocus

section AmbientInverseLocus

variable {n m : ℕ} (X : AlgFormula S n) (Y : AlgFormula S m)
variable (F : AlgFormula S (n + m)) (G : AlgFormula S (m + n))

theorem inverseGraph_definable :
    GammaGroundRelationDefinable ground.hc ground.B_Γ (pureSpace n) (pureSpace m)
      (fun x y => inverseGraph X Y F G x.1 y.1) :=
  ((ambient_definable X).preimage (universalProductFst (pureSpace n) (pureSpace m) ground.B_Γ.real)).inter
    (((ambient_definable Y).preimage (universalProductSnd (pureSpace n) (pureSpace m) ground.B_Γ.real)).inter
      ((formulaRelation_definable F).inter (formulaRelation_definable G).symm))

end AmbientInverseLocus

section Embeddings

variable {K L : Type} [Field K] [Field L] [Algebra S K] [Algebra S L]
variable {n m : ℕ}

omit [Algebra S K] [Algebra S L] in
theorem append_map (i : K →+* L) (x : Fin n → K) (y : Fin m → K) :
    Fin.append (i ∘ x) (i ∘ y) = i ∘ Fin.append x y := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [Function.comp_def]
  · simp [Function.comp_def]

theorem inverseGraph_map (i : K →+* L) (hi : i.comp (algebraMap S K) = algebraMap S L)
    (X : AlgFormula S n) (Y : AlgFormula S m)
    (F : AlgFormula S (n + m)) (G : AlgFormula S (m + n))
    (x : Fin n → K) (y : Fin m → K) :
    inverseGraph X Y F G (i ∘ x) (i ∘ y) ↔ inverseGraph X Y F G x y := by
  simp only [inverseGraph, append_map, holdsIn_map i hi]

end Embeddings

section TraceMap

variable {n m : ℕ} {φ : AlgFormula S n} {ψ : AlgFormula S m}
variable {r : Mixed U n 0 → Mixed U m 0 → Prop}
variable (hr : GammaGroundRelationDefinable ground.hc ground.B_Γ (pureSpace n) (pureSpace m) r)
variable (hf : ∀ x y y', r x y → r x y' → y = y')
variable (hg : ∀ y x x', r x y → r x' y → x = x')
variable (e : {x : Fin n → RealPuiseux | φ.holdsIn x} ≃
  {y : Fin m → RealPuiseux | ψ.holdsIn y})

def traceHomOfRelation
    (hleft : ∀ x y, r x y → φ.holdsIn x.1)
    (hright : ∀ x y, r x y → ψ.holdsIn y.1)
    (hreal : ∀ x, r (packReal x.val) (packReal (e x).val)) :
    TraceVFHom (realTrace.vfTraceObj (formulaObject φ)) (realTrace.vfTraceObj (formulaObject ψ)) where
  toEquiv := (traceEquiv φ).symm.trans (e.trans (traceEquiv ψ))
  exists_witness := by
    have hU : realTrace.trace (source hr).carrier = (realTrace.vfTraceObj (formulaObject φ)).carrier := by
      ext q
      change ((∃ y, r q y) ∧ q ∈ realTrace.mixedPoints n 0) ↔
        φ.holdsIn q.1 ∧ q ∈ realTrace.mixedPoints n 0
      refine ⟨fun ⟨⟨y, hy⟩, hq⟩ => ⟨hleft q y hy, hq⟩, ?_⟩
      rintro ⟨hq, hp⟩
      obtain ⟨x, rfl⟩ := (mem_mixedPoints_iff_packReal q).mp hp
      exact ⟨⟨_, hreal ⟨x, (packReal_holdsIn φ x).mp hq⟩⟩, hp⟩
    have hV : realTrace.trace (target hr).carrier = (realTrace.vfTraceObj (formulaObject ψ)).carrier := by
      ext q
      change ((∃ x, r x q) ∧ q ∈ realTrace.mixedPoints m 0) ↔
        ψ.holdsIn q.1 ∧ q ∈ realTrace.mixedPoints m 0
      refine ⟨fun ⟨⟨x, hx⟩, hq⟩ => ⟨hright x q hx, hq⟩, ?_⟩
      rintro ⟨hq, hp⟩
      obtain ⟨y, rfl⟩ := (mem_mixedPoints_iff_packReal q).mp hp
      let b := (⟨y, (packReal_holdsIn ψ y).mp hq⟩ : {y | ψ.holdsIn y})
      have hb := hreal (e.symm b)
      rw [e.apply_symm_apply] at hb
      exact ⟨⟨_, hb⟩, hp⟩
    refine ⟨source hr, target hr, hU, hV, graphBijection hr hf hg, fun a => ?_⟩
    apply (graphBijection_apply hr hf hg).mpr
    have h := hreal ((traceEquiv φ).symm a)
    have ha : packReal ((traceEquiv φ).symm a).val = a.val :=
      congrArg Subtype.val ((traceEquiv φ).apply_symm_apply a)
    rw [ha] at h
    exact h

end TraceMap

section PuiseuxIsomorphisms

open PuiseuxVariety

variable {X Y : PuiseuxObject}

theorem real_graph (e : Iso X Y) (x : X.domain) :
    inverseGraph X.formula Y.formula e.forwardFormula e.inverseFormula x.val (e.toEquiv x).val :=
  ⟨x.property, (e.toEquiv x).property, e.holdsIn_forwardFormula.mpr ⟨x.property, rfl⟩,
    e.holdsIn_inverseFormula.mpr ⟨(e.toEquiv x).property,
      congrArg Subtype.val (e.toEquiv.symm_apply_apply x)⟩⟩

theorem inverseGraph_functional (e : Iso X Y) {K : Type} [Field K] [Algebra S K]
    (x : Fin X.arity → K) (y y' : Fin Y.arity → K)
    (h : inverseGraph X.formula Y.formula e.forwardFormula e.inverseFormula x y)
    (h' : inverseGraph X.formula Y.formula e.forwardFormula e.inverseFormula x y') :
    y = y' :=
  e.forwardFormula_functional h.2.2.1 h'.2.2.1

theorem inverseGraph_injective (e : Iso X Y) {K : Type} [Field K] [Algebra S K]
    (y : Fin Y.arity → K) (x x' : Fin X.arity → K)
    (h : inverseGraph X.formula Y.formula e.forwardFormula e.inverseFormula x y)
    (h' : inverseGraph X.formula Y.formula e.forwardFormula e.inverseFormula x' y) :
    x = x' :=
  e.inverseFormula_functional h.2.2.2 h'.2.2.2

theorem complex_real_graph (e : Iso X Y) (x : X.domain) :
    inverseGraph X.formula Y.formula e.forwardFormula e.inverseFormula
      (realPuiseuxToComplexPuiseux ∘ x.val) (realPuiseuxToComplexPuiseux ∘ (e.toEquiv x).val) :=
  (inverseGraph_map realPuiseuxToComplexPuiseux realLaurentToComplexPuiseux_eq_comp_realPuiseux.symm
    X.formula Y.formula e.forwardFormula e.inverseFormula x.val (e.toEquiv x).val).mpr
    (real_graph e x)

theorem ambient_real_graph (e : Iso X Y) (x : X.domain) :
    inverseGraph X.formula Y.formula e.forwardFormula e.inverseFormula
      (packReal x.val).1 (packReal (e.toEquiv x).val).1 :=
  (inverseGraph_map (ambientRealPuiseuxHom Amb) (ambientRealLaurentHom_eq_comp_realPuiseux Amb).symm
     X.formula Y.formula e.forwardFormula e.inverseFormula x.val (e.toEquiv x).val).mpr
      (real_graph e x)

end PuiseuxIsomorphisms

end PuiseuxVarietyTrace

namespace PuiseuxVariety

open PuiseuxVarietyTrace

variable {X Y : PuiseuxObject}

/-- The graph of the restriction in Section 3.5 before Remark 3.25. A pair of
complex Puiseux points lies on this graph if the two partial rational maps are
defined at the corresponding points and take each point to the other. -/
def Iso.complexRestrictionGraph (e : Iso X Y)
    (x : Fin X.arity → ComplexPuiseux) (y : Fin Y.arity → ComplexPuiseux) : Prop :=
  inverseGraph X.formula Y.formula e.forwardFormula e.inverseFormula x y

/-- A Boolean polynomial formula over the Laurent field for the complex
restriction graph in Section 3.5 before Remark 3.25. -/
def Iso.complexRestrictionFormula (e : Iso X Y) : AlgFormula S (X.arity + Y.arity) :=
  (X.formula.prod Y.formula).and
    (e.forwardFormula.and
      (e.inverseFormula.rename (Fin.addCases (Fin.natAdd X.arity) (Fin.castAdd Y.arity))))

/-- The Laurent-coefficient formula defines exactly the graph of the complex
Puiseux bijection in Section 3.5 before Remark 3.25. -/
theorem Iso.holdsIn_complexRestrictionFormula (e : Iso X Y)
    (x : Fin X.arity → ComplexPuiseux) (y : Fin Y.arity → ComplexPuiseux) :
    e.complexRestrictionFormula.holdsIn (Fin.append x y) ↔ e.complexRestrictionGraph x y := by
  have hx : Fin.append x y ∘ Fin.castAdd Y.arity = x := funext (Fin.append_left x y)
  have hy : Fin.append x y ∘ Fin.natAdd X.arity = y := funext (Fin.append_right x y)
  have hs : Fin.append x y ∘ Fin.addCases (Fin.natAdd X.arity) (Fin.castAdd Y.arity) =
      Fin.append y x := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp
    · simp
  simp only [complexRestrictionFormula, complexRestrictionGraph, inverseGraph,
    AlgFormula.holdsIn_and, PuiseuxVarieties.holdsIn_prod, PuiseuxVarieties.holdsIn_rename,
    hx, hy, hs]
  tauto

/-- The complex Puiseux bijection in Section 3.5 before Remark 3.25. Its source
is the locus where the forward map lands in the target and the inverse is
defined there and recovers the original point. Its target is the image. -/
def Iso.complexRestriction (e : Iso X Y) :
    {x | ∃ y, e.complexRestrictionGraph x y} ≃ {y | ∃ x, e.complexRestrictionGraph x y} :=
  graphEquiv (inverseGraph_functional e) (inverseGraph_injective e)

/-- In Section 3.5 before Remark 3.25, the restricted complex bijection has the
graph obtained by checking the forward and inverse maps on the same pair. -/
theorem Iso.complexRestriction_apply_iff (e : Iso X Y)
    (x : {x | ∃ y, e.complexRestrictionGraph x y}) (y : Fin Y.arity → ComplexPuiseux) :
    (e.complexRestriction x).val = y ↔ e.complexRestrictionGraph x.val y :=
  graphEquiv_apply (inverseGraph_functional e) (inverseGraph_injective e)

/-- The complex restriction in Section 3.5 before Remark 3.25 contains every
real Puiseux point of the source and agrees with the given isomorphism there.
Its image contains every real Puiseux point of the target. -/
theorem Iso.complexRestriction_real_points (e : Iso X Y) :
    (∀ x : X.domain,
      e.complexRestrictionGraph (realPuiseuxToComplexPuiseux ∘ x.val)
        (realPuiseuxToComplexPuiseux ∘ (e.toEquiv x).val)) ∧
    (∀ y : Y.domain, ∃ x : X.domain,
      e.complexRestrictionGraph (realPuiseuxToComplexPuiseux ∘ x.val)
        (realPuiseuxToComplexPuiseux ∘ y.val)) :=
  ⟨complex_real_graph e, fun y => ⟨e.toEquiv.symm y, by
    simpa only [complexRestrictionGraph, Equiv.apply_symm_apply] using
      complex_real_graph e (e.toEquiv.symm y)⟩⟩

/-- The real Puiseux points of a variety as an object of `VF_puR` in
Section 3.5 before Remark 3.25. The ambient equations are interpreted in the
fixed valued-field model and the object has only VF coordinates. -/
def traceVFObject (X : PuiseuxObject) : TraceVFObj closedRealPuiseuxHenselianSubstructure :=
  closedRealPuiseuxHenselianSubstructure.vfTraceObj (formulaObject X.formula)

/-- The point identification used by the trace construction in Section 3.5
before Remark 3.25. It embeds each coordinate into the ambient valued field. -/
def traceVFPoints (X : PuiseuxObject) : X.domain ≃ (traceVFObject X).carrier :=
  traceEquiv X.formula

/-- The morphism of `VF_puR` in Section 3.5 before Remark 3.25. The ambient
definable witness uses the same equations as the complex restriction, and
its forward and inverse graphs contain the graphs on real Puiseux points. -/
def Iso.traceVFMorphism (e : Iso X Y) : TraceVFHom (traceVFObject X) (traceVFObject Y) :=
  traceHomOfRelation
    (inverseGraph_definable X.formula Y.formula e.forwardFormula e.inverseFormula)
    (fun a b b' h h' => Prod.ext (inverseGraph_functional e a.1 b.1 b'.1 h h')
      (Subsingleton.elim _ _))
    (fun b a a' h h' => Prod.ext (inverseGraph_injective e b.1 a.1 a'.1 h h')
      (Subsingleton.elim _ _))
    e.toEquiv (fun _ _ h => h.1) (fun _ _ h => h.2.1) (ambient_real_graph e)

/-- The inclusion into the trace category in Section 3.5 before Remark 3.25.
Objects retain their chosen affine presentations. On morphisms the functor
restricts each Laurent-defined isomorphism to its real Puiseux points. -/
def traceVFFunctor : PuiseuxObject ⥤ TraceVFObj closedRealPuiseuxHenselianSubstructure where
  obj := traceVFObject
  map e := (show Iso _ _ from e).traceVFMorphism
  map_id X := by
    apply TraceVFHom.ext
    change (traceVFPoints X).symm.trans ((Equiv.refl X.domain).trans (traceVFPoints X)) = Equiv.refl _
    simp
  map_comp {X Y Z} e f := by
    apply TraceVFHom.ext
    apply Equiv.ext
    intro x
    change traceVFPoints Z (f.toEquiv (e.toEquiv ((traceVFPoints X).symm x))) =
      traceVFPoints Z (f.toEquiv ((traceVFPoints Y).symm
        (traceVFPoints Y (e.toEquiv ((traceVFPoints X).symm x)))))
    rw [Equiv.symm_apply_apply]

/-- The inclusion of Section 3.5 before Remark 3.25 is faithful, since the
induced trace morphism determines the bijection of real Puiseux points. -/
instance : traceVFFunctor.Faithful where
  map_injective {X Y} {e f} h := by
    apply Iso.ext
    apply Equiv.ext
    intro x
    have he := Equiv.congr_fun (congrArg TraceVFHom.toEquiv h) (traceVFPoints X x)
    change traceVFPoints Y (e.toEquiv ((traceVFPoints X).symm (traceVFPoints X x))) =
      traceVFPoints Y (f.toEquiv ((traceVFPoints X).symm (traceVFPoints X x))) at he
    rw [Equiv.symm_apply_apply] at he
    exact (traceVFPoints Y).injective he

end PuiseuxVariety

namespace PuiseuxVarietyTrace

open PuiseuxVariety

theorem traceVFObject_empty :
    traceVFObject (emptyObject S RealPuiseux) = TraceVFObj.empty realTrace := by
  change realTrace.vfTraceObj (formulaObject (AlgFormula.bot : AlgFormula S 0)) =
    realTrace.vfTraceObj (GammaGroundFiniteVFObject.empty ground.hc ground.B_Γ)
  congr 1
  change GammaGroundFiniteVFObject.mk 0 0 _ _ = GammaGroundFiniteVFObject.mk 0 0 _ _
  congr 1
  change GammaGroundDefSet.mk _ _ = GammaGroundDefSet.mk _ _
  congr 1
  ext q
  simp [AlgFormula.bot, DefSet.empty]

theorem traceVFObject_point :
    traceVFObject (pointObject S RealPuiseux) = TraceVFObj.unit realTrace := by
  change realTrace.vfTraceObj (formulaObject (AlgFormula.top : AlgFormula S 0)) =
    realTrace.vfTraceObj (GammaGroundFiniteVFObject.unit ground.hc ground.B_Γ)
  congr 1
  change GammaGroundFiniteVFObject.mk 0 0 _ _ = GammaGroundFiniteVFObject.mk 0 0 _ _
  congr 1
  change GammaGroundDefSet.mk _ _ = GammaGroundDefSet.mk _ _
  congr 1
  ext q
  simp [AlgFormula.top, DefSet.univ]

theorem traceVFObject_product (X Y : PuiseuxObject) :
    traceVFObject (product X Y) = (traceVFObject X).product (traceVFObject Y) := by
  change realTrace.vfTraceObj (formulaObject (X.formula.prod Y.formula)) = _
  rw [show (traceVFObject X).product (traceVFObject Y) =
      realTrace.vfTraceObj ((formulaObject X.formula).product (formulaObject Y.formula)) from
    (vfTraceObj_product realTrace (formulaObject X.formula) (formulaObject Y.formula)).symm]
  congr 1
  change GammaGroundFiniteVFObject.mk (X.arity + Y.arity) 0 _ _ =
    GammaGroundFiniteVFObject.mk (X.arity + Y.arity) 0 _ _
  congr 1
  change GammaGroundDefSet.mk _ _ = GammaGroundDefSet.mk _ _
  congr 1
  ext q
  change (X.formula.prod Y.formula).holdsIn q.1 ↔ q ∈
    (gammaGroundMixedProductDomain (formulaDomain X.formula) (formulaDomain Y.formula)).carrier
  rw [mem_gammaGroundMixedProductDomain]
  exact PuiseuxVarieties.holdsIn_prod X.formula Y.formula q.1

theorem traceVFObject_scissor (X : PuiseuxObject) (φ : AlgFormula S X.arity) :
    traceVFScissor (traceVFObject (X.inter φ)) (traceVFObject (X.sdiff φ)) (traceVFObject X)
      (TraceVFObj.empty realTrace) := by
  let V := formulaObject X.formula
  let D := formulaDomain (X.formula.and φ)
  have hD : D.carrier ⊆ V.domain.carrier := fun _ h => h.1
  refine ⟨V, D, hD, rfl, ?_, rfl, rfl⟩
  change realTrace.vfTraceObj (formulaObject (X.formula.sdiff φ)) =
    realTrace.vfTraceObj (V.restrict (V.domain.sdiff D) (fun _ h => h.1))
  congr 1
  change GammaGroundFiniteVFObject.mk X.arity 0 _ _ = GammaGroundFiniteVFObject.mk X.arity 0 _ _
  congr 1
  change GammaGroundDefSet.mk _ _ = GammaGroundDefSet.mk _ _
  congr 1
  ext q
  change (X.formula.holdsIn q.1 ∧ ¬ φ.holdsIn q.1) ↔
    (X.formula.holdsIn q.1 ∧ ¬ (X.formula.holdsIn q.1 ∧ φ.holdsIn q.1))
  tauto

def traceInvariant : PositiveGrothendieck.Invariant (presentation S RealPuiseux)
    (R := TraceVFPositiveSemiring realTrace) where
  toFun X := traceVFSemiringClass (traceVFObject X)
  iso := by
    rintro X Y ⟨e⟩
    exact traceVFSemiringClass_iso (traceVFFunctor.mapIso (asIso (show X ⟶ Y from e)))
  empty := by
    change traceVFSemiringClass (traceVFObject (emptyObject S RealPuiseux)) = 0
    rw [traceVFObject_empty, traceVFSemiringClass_empty]
  unit := by
    change traceVFSemiringClass (traceVFObject (pointObject S RealPuiseux)) = 1
    rw [traceVFObject_point, traceVFSemiringClass_unit]
  product X Y := by
    change traceVFSemiringClass (traceVFObject (product X Y)) = _
    rw [traceVFObject_product, traceVFSemiringClass_product]
  scissor := by
    rintro Y Z X E ⟨⟨φ, rfl, rfl⟩, rfl⟩
    change _ + _ = _ + traceVFSemiringClass (traceVFObject (emptyObject S RealPuiseux))
    rw [traceVFObject_empty]
    exact traceVFSemiringClass_scissor (traceVFObject_scissor X φ)

end PuiseuxVarietyTrace

namespace PuiseuxVariety

/-- The homomorphism from `K tRVar_S` to `K VF_puR` in Section 3.5 before
Remark 3.25. It sends a Laurent-defined variety to the class of its real
Puiseux points and uses the constructible cuts in the affine presentation. -/
def vfTraceHom : KPuiseux →+* TraceVFGrothendieckRing closedRealPuiseuxHenselianSubstructure :=
  Algebra.GrothendieckAddGroup.liftRingHom
    (Algebra.GrothendieckAddGroup.ofRingHom.comp
      (PositiveGrothendieck.lift _ PuiseuxVarietyTrace.traceInvariant))

/-- On generators, the homomorphism in Section 3.5 before Remark 3.25 is the
class of the real Puiseux trace object. -/
@[simp]
theorem vfTraceHom_cls (X : PuiseuxObject) :
    vfTraceHom (cls X) =
      PositiveGrothendieck.completionHom _ (traceVFSemiringClass (traceVFObject X)) :=
  (Algebra.GrothendieckAddGroup.liftRingHom_apply_of _ _).trans
    (congrArg (Algebra.GrothendieckAddGroup.of : TraceVFPositiveSemiring realTrace → _)
      (PositiveGrothendieck.lift_of _ PuiseuxVarietyTrace.traceInvariant X))

end PuiseuxVariety

end MotivicMilnor.Section3
