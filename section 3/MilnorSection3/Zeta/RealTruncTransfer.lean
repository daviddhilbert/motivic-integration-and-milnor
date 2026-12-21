import MilnorSection3.Zeta.RealRESClasses
import «section 8».TruncLift
import «section 7».ChartOfMeasured
import FubiniTheorems.Decomposition.ElementaryRESExtensionData

/-!
# Section 3 · Elementary transfer of truncation bijections

An ambient definable relation is a bijection if its Puiseux trace is a bijection.
This transfers the geometric arguments for truncations after the relation has
been defined over the real ground.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2
open DiamondIntegral.Section8.Truncation

namespace MotivicMilnor.Section3.RealTruncTransfer

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

local notation "C" => DiamondIntegral.Section8.Closed.ambient
local notation "P" => closedRealLaurentKummerGround.toPaperGround
private abbrev ground : Set (C).N := (P).S
private abbrev RVSet (n : ℕ) := DefSet (rawRVSpace (M := (C).N) n) ground

/-- The preimage of an ambient RV set under the Puiseux elementary embedding. -/
def Trace {n : ℕ} (A : RVSet n) : Set (Fin n → CanonicalRV.RVSort Carrier) :=
  {x | (fun i => elementaryRVMap (C).e (x i)) ∈ A.carrier}

private theorem definable_range {ι : Type} {T : Set (ι → (C).N)}
    (hT : ground.Definable LRV T) : (Set.range ((C).e ∘ laurentCoefficientEnumeration)).Definable LRV T := by
  rw [← (C).hB]
  apply hT.mono
  have h := closedRealLaurent_S_subset_closedPuiseux
  change ground ⊆ ((puiseuxPaperGround C).S : Set (C).N) at h
  rwa [puiseuxPaperGround_S_eq] at h

private theorem concrete_decode {n : ℕ} {x : Fin n → Carrier} {a : Fin n → CanonicalRV.RVSort (C).N}
    (ha : rvValues a = (C).e ∘ x) :
    ∃ u : Fin n → CanonicalRV.RVSort Carrier,
      rvValues u = x ∧ (fun i => elementaryRVMap (C).e (u i)) = a := by
  have hs i : iRV (x i) := (e_sort C .rv (x i)).mp (by
    change iRV ((C).e (x i))
    rw [← show (a i).val = (C).e (x i) from congrFun ha i]
    exact (a i).property)
  refine ⟨fun i => ⟨x i, hs i⟩, rfl, ?_⟩
  funext i
  exact Subtype.ext (congrFun ha i).symm

theorem mem_rawRV_preimage {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {n : ℕ}
    (A : Set (Fin n → CanonicalRV.RVSort M)) (x : Fin n → M) :
    x ∈ (rawRVSpace (M := M) n).preimage A ↔ ∃ a ∈ A, rvValues a = x := by
  rw [DiamondIntegral.Section7.ChartOfMeasured.rv_preimage]
  rfl

theorem mem_rawRV_relation {n k : ℕ}
    (rel : (Fin n → CanonicalRV.RVSort (C).N) → (Fin k → CanonicalRV.RVSort (C).N) → Prop)
    (z : Fin n ⊕ Fin k → (C).N) :
    z ∈ (rawRVSpace (M := (C).N) n).relation (rawRVSpace k) rel ↔
      ∃ a b, rel a b ∧ rvValues a = z ∘ Sum.inl ∧ rvValues b = z ∘ Sum.inr :=
  rawRV_relation_iff' C rel z

/-- A real-definable relation whose restriction is a bijection induces an ambient real-definable
bijection. Membership in the graph is only used on the specified domain and codomain. -/
theorem exists_bijection_of_trace {n k : ℕ} (A : RVSet n) (B : RVSet k)
    (rel : (Fin n → CanonicalRV.RVSort (C).N) → (Fin k → CanonicalRV.RVSort (C).N) → Prop)
    (hrel : (rawRVSpace (M := (C).N) n).RelationDefinable (rawRVSpace k) ground rel)
    (f : Trace A → Trace B) (hf : Function.Bijective f)
    (htrace : ∀ x ∈ Trace A, ∀ y ∈ Trace B,
      rel (fun i => elementaryRVMap (C).e (x i)) (fun i => elementaryRVMap (C).e (y i)) ↔
      ∃ a : Trace A, a.val = x ∧ (f a).val = y) :
    Nonempty (DefinableBijection A B) := by
  let Q := rawRVSpace (M := (C).N) n
  let Q' := rawRVSpace (M := (C).N) k
  let c := laurentCoefficientEnumeration
  let rel' := fun x y => (x ∈ A.carrier ∧ y ∈ B.carrier) ∧ rel x y
  have hrel' : Q.RelationDefinable Q' ground rel' :=
    ((A.definable.left_relation Q Q').inter Q Q' (B.definable.right_relation Q Q')).inter Q Q' hrel
  let XA : LRV.DefinableSet (Set.range ((C).e ∘ c)) (Fin n) :=
    ⟨Q.preimage A.carrier, definable_range A.definable⟩
  let XB : LRV.DefinableSet (Set.range ((C).e ∘ c)) (Fin k) :=
    ⟨Q'.preimage B.carrier, definable_range B.definable⟩
  let G : LRV.DefinableSet (Set.range ((C).e ∘ c)) (Fin (n + k)) :=
    ⟨{z | z ∘ finSumFinEquiv ∈ Q.relation Q' rel'},
      (definable_range hrel').preimage_comp finSumFinEquiv⟩
  have memA (x : Fin n → (C).N) :
      x ∈ XA.val ↔ ∃ a ∈ A.carrier, rvValues a = x := mem_rawRV_preimage _ _
  have memB (y : Fin k → (C).N) :
      y ∈ XB.val ↔ ∃ b ∈ B.carrier, rvValues b = y := mem_rawRV_preimage _ _
  have memG (x : Fin n → (C).N) (y : Fin k → (C).N) :
      Fin.append x y ∈ G.val ↔ ∃ a b, rel' a b ∧ rvValues a = x ∧ rvValues b = y := by
    change _ ∘ finSumFinEquiv ∈ Q.relation Q' rel' ↔ _
    rw [mem_rawRV_relation]
    have hx : (Fin.append x y ∘ finSumFinEquiv) ∘ Sum.inl = x := by ext i; simp
    have hy : (Fin.append x y ∘ finSumFinEquiv) ∘ Sum.inr = y := by ext i; simp
    simp only [hx, hy]
    exact Iff.rfl
  have hG (x : Fin n → Carrier) (y : Fin k → Carrier) :
      (C).e ∘ Fin.append x y ∈ G.val ↔
      ∃ a : Trace A, rvValues a.val = x ∧ rvValues (f a).val = y := by
    rw [raw_tuple_comp_append, memG]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hr⟩, hax, hby⟩
      obtain ⟨u, hu, rfl⟩ := concrete_decode hax
      obtain ⟨v, hv, rfl⟩ := concrete_decode hby
      obtain ⟨a', rfl, hfv⟩ := (htrace u ha v hb).mp hr
      exact ⟨a', hu, (congrArg rvValues hfv).trans hv⟩
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨_, _, ⟨⟨a.property, (f a).property⟩,
        (htrace a.val a.property (f a).val (f a).property).mpr ⟨a, rfl, rfl⟩⟩, rfl, rfl⟩
  have htotal := elementary_total_transfer (C).e c XA G (by
    intro x hx
    obtain ⟨a, ha, he⟩ := (memA _).mp hx
    obtain ⟨u, rfl, rfl⟩ := concrete_decode he
    exact ⟨rvValues (f ⟨u, ha⟩).val, (hG _ _).mpr ⟨⟨u, ha⟩, rfl, rfl⟩⟩)
  have hfun := elementary_functional_transfer (C).e c G (by
    intro x y z hy hz
    obtain ⟨a, ha, rfl⟩ := (hG x y).mp hy
    obtain ⟨b, hb, rfl⟩ := (hG x z).mp hz
    have hab : a = b := Subtype.ext (rvValues_injective (ha.trans hb.symm))
    rw [hab])
  have hswap (x : Fin n → Carrier) (y : Fin k → Carrier) :
      (C).e ∘ Fin.append y x ∈ (definableTupleSwap G).val ↔
        (C).e ∘ Fin.append x y ∈ G.val := by
    rw [raw_tuple_comp_append, mem_definableTupleSwap, ← raw_tuple_comp_append]
  have hsurj := elementary_total_transfer (C).e c XB (definableTupleSwap G) (by
    intro y hy
    obtain ⟨b, hb, he⟩ := (memB _).mp hy
    obtain ⟨v, rfl, rfl⟩ := concrete_decode he
    obtain ⟨a, ha⟩ := hf.surjective ⟨v, hb⟩
    exact ⟨rvValues a.val, (hswap _ _).mpr ((hG _ _).mpr ⟨a, rfl, congrArg (rvValues ∘ Subtype.val) ha⟩)⟩)
  have hinj := elementary_functional_transfer (C).e c (definableTupleSwap G) (by
    intro y x z hx hz
    obtain ⟨a, rfl, ha⟩ := (hG x y).mp ((hswap x y).mp hx)
    obtain ⟨b, rfl, hb⟩ := (hG z y).mp ((hswap z y).mp hz)
    have hab : f a = f b := Subtype.ext (rvValues_injective (ha.trans hb.symm))
    rw [hf.injective hab])
  have memG' (x : Fin n → CanonicalRV.RVSort (C).N) (y : Fin k → CanonicalRV.RVSort (C).N) :
      Fin.append (rvValues x) (rvValues y) ∈ G.val ↔ rel' x y := by
    rw [memG]
    exact ⟨fun ⟨a, b, hab, ha, hb⟩ => rvValues_injective ha ▸ rvValues_injective hb ▸ hab,
      fun h => ⟨x, y, h, rfl, rfl⟩⟩
  have htotal' (a : A) : ∃ b : B, rel' a.val b.val := by
    obtain ⟨y, hy⟩ := htotal (rvValues a.val) ((memA _).mpr ⟨a.val, a.property, rfl⟩)
    obtain ⟨x, y', hxy, hx, _⟩ := (memG _ _).mp hy
    have he : x = a.val := rvValues_injective hx
    exact ⟨⟨y', hxy.1.2⟩, he ▸ hxy⟩
  let F : A → B := fun a => (htotal' a).choose
  have hF (a : A) : rel' a.val (F a).val := (htotal' a).choose_spec
  have hfg (a : A) (b : Fin k → CanonicalRV.RVSort (C).N) (h : rel' a.val b) :
      (F a).val = b :=
    rvValues_injective (hfun _ _ _ ((memG' _ _).mpr (hF a)) ((memG' _ _).mpr h))
  let F' : Map A B := ⟨F, hrel'.congr Q Q' (by
    intro x y
    constructor
    · intro h
      exact ⟨⟨x, h.1.1⟩, rfl, hfg ⟨x, h.1.1⟩ y h⟩
    · rintro ⟨a, rfl, rfl⟩
      exact hF a)⟩
  refine ⟨⟨F', ⟨?_, ?_⟩⟩⟩
  · intro a a' he
    have h₁ := (mem_definableTupleSwap G _ _).mpr ((memG' _ _).mpr (hF a))
    have h₂ := (mem_definableTupleSwap G _ _).mpr ((memG' _ _).mpr (hF a'))
    change F a = F a' at he
    rw [← he] at h₂
    exact Subtype.ext (rvValues_injective (hinj _ _ _ h₁ h₂))
  · intro b
    obtain ⟨x, hx⟩ := hsurj (rvValues b.val) ((memB _).mpr ⟨b.val, b.property, rfl⟩)
    obtain ⟨x', y, hxy, _, hy⟩ := (memG _ _).mp ((mem_definableTupleSwap G _ _).mp hx)
    have hh : rel' x' b.val := rvValues_injective hy ▸ hxy
    exact ⟨⟨x', hh.1.1⟩, Subtype.ext (hfg ⟨x', hh.1.1⟩ b.val hh)⟩

/-- A coordinate projection is a graph definable over the real ground. -/
theorem coordinate_relation {n k : ℕ} (p : Fin k → Fin n) :
    (rawRVSpace (M := (C).N) n).RelationDefinable (rawRVSpace k) ground
      (fun (x : Fin n → CanonicalRV.RVSort (C).N) y => x ∘ p = y) := by
  let Q := rawRVSpace (M := (C).N) n
  let Q' := rawRVSpace (M := (C).N) k
  have heq : ground.Definable LRV
      {z : Fin n ⊕ Fin k → (C).N | ∀ j, z (.inl (p j)) = z (.inr j)} := by
    convert Set.definable_iInter_of_finite (fun j : Fin k =>
      (Set.DefinableFun.proj (A := ground) (L := LRV) (i := Sum.inl (p j))).ofPred_eq
        (Set.DefinableFun.proj (A := ground) (L := LRV) (i := Sum.inr j))) using 1
    ext z
    simp
  have hs := ((Q.definable_domain ground).preimage_comp (Sum.inl : Fin n → Fin n ⊕ Fin k)).inter
    (((Q'.definable_domain ground).preimage_comp (Sum.inr : Fin k → Fin n ⊕ Fin k)).inter heq)
  have he : Q.relation Q' (fun x y => x ∘ p = y) =
      (fun z : Fin n ⊕ Fin k → (C).N => z ∘ Sum.inl) ⁻¹' Q.domain ∩
        ((fun z : Fin n ⊕ Fin k → (C).N => z ∘ Sum.inr) ⁻¹' Q'.domain ∩
          {z | ∀ j, z (.inl (p j)) = z (.inr j)}) := by
    refine Set.ext fun z => ?_
    rw [mem_rawRV_relation]
    constructor
    · rintro ⟨x, y, rfl, hx, hy⟩
      exact ⟨⟨x, hx⟩, ⟨x ∘ p, hy⟩, fun j => (congrFun hx (p j)).symm.trans (congrFun hy j)⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
      refine ⟨x, y, funext fun j => Subtype.ext ?_, hx, hy⟩
      exact (congrFun hx (p j)).trans ((h j).trans (congrFun hy j).symm)
  change ground.Definable LRV (Q.relation Q' (fun x y => x ∘ p = y))
  rw [he]
  exact hs

/-- Coordinate selection preserves the reduced class when it is bijective on the Puiseux trace. -/
theorem reducedClass_reindex_of_trace {n k : ℕ} (A : RVSet n) (B : RVSet k)
    (hA : RealRESClasses.FiniteValues P A) (hB : RealRESClasses.FiniteValues P B)
    (p : Fin k → Fin n)
    (h : Set.BijOn (fun (x : Fin n → CanonicalRV.RVSort Carrier) => x ∘ p) (Trace A) (Trace B)) :
    RealRESClasses.reducedClass P A hA = RealRESClasses.reducedClass P B hB := by
  let f : Trace A → Trace B := fun a => ⟨a.val ∘ p, h.mapsTo a.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y he => Subtype.ext (h.injOn x.property y.property (congrArg Subtype.val he)), ?_⟩
    intro y
    obtain ⟨x, hx, he⟩ := h.surjOn y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  obtain ⟨F⟩ := exists_bijection_of_trace A B _ (coordinate_relation p) f hf (by
    intro x hx y _
    constructor
    · intro hxy
      refine ⟨⟨x, hx⟩, rfl, funext fun j => elementaryRVMap_injective (C).e ?_⟩
      exact congrFun hxy j
    · rintro ⟨a, rfl, rfl⟩
      rfl)
  exact RealRESClasses.reducedClass_bijection P A B hA hB F

/-- Regard a real-definable Puiseux trace as a concrete RV set with complex parameters. -/
def traceComplex {n : ℕ} (A : RVSet n) :
    DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c} :=
  ⟨Trace A, by
    let X : LRV.DefinableSet (Set.range ((C).e ∘ laurentCoefficientEnumeration)) (Fin n) :=
      ⟨(rawRVSpace (M := (C).N) n).preimage A.carrier, definable_range A.definable⟩
    have h : (Set.range laurentCoefficientEnumeration).Definable LRV
        {x : Fin n → Carrier | (C).e ∘ x ∈ X.val} :=
      (elementaryActualDefinableEquiv (C).e laurentCoefficientEnumeration X).property
    rw [laurentCoefficientEnumeration_range] at h
    change {c | baseCarrier c}.Definable LRV ((rawRVSpace (M := Carrier) n).preimage (Trace A))
    have he : (rawRVSpace (M := Carrier) n).preimage (Trace A) =
        {x : Fin n → Carrier | (C).e ∘ x ∈ X.val} := by
      refine Set.ext fun x => ?_
      rw [mem_rawRV_preimage]
      change _ ↔ (C).e ∘ x ∈ (rawRVSpace (M := (C).N) n).preimage A.carrier
      rw [mem_rawRV_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨fun i => elementaryRVMap (C).e (u i), hu, rfl⟩
      · rintro ⟨u, hu, he⟩
        obtain ⟨v, hv, rfl⟩ := concrete_decode he
        exact ⟨v, hu, hv⟩
    rw [he]
    exact h⟩

theorem traceComplex_finite {n : ℕ} (A : RVSet n) (hA : RealRESClasses.FiniteValues P A) :
    (Set.range (fun u : traceComplex A => fun i => Values.vrv (u.val i))).Finite := by
  let E : (Fin n → Values.GammaTop (M := Carrier)) → (Fin n → Values.GammaTop (M := (C).N)) :=
    fun g i => elementaryGammaTopMap (C).e (g i)
  have hi : Function.Injective E := fun x y h => funext fun i =>
    elementaryGammaTopMap_injective (C).e (congrFun h i)
  refine (hA.preimage (f := E) hi.injOn).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨fun i => elementaryRVMap (C).e (u.val i), u.property⟩, rfl⟩

/-- Inclusion of real-definable RV sets is detected on their Puiseux traces. -/
theorem subset_of_trace_subset {n : ℕ} (A B : RVSet n) (h : Trace A ⊆ Trace B) :
    A.carrier ⊆ B.carrier := by
  let c := laurentCoefficientEnumeration
  let Q := rawRVSpace (M := (C).N) n
  let X : LRV.DefinableSet (Set.range ((C).e ∘ c)) (Fin n) :=
    ⟨Q.preimage A.carrier, definable_range A.definable⟩
  let Y : LRV.DefinableSet (Set.range ((C).e ∘ c)) (Fin n) :=
    ⟨Q.preimage B.carrier, definable_range B.definable⟩
  have H := elementaryActual_subset (C).e c X Y (by
    intro x hx
    change (C).e ∘ x ∈ Q.preimage A.carrier at hx
    change (C).e ∘ x ∈ Q.preimage B.carrier
    rw [mem_rawRV_preimage] at hx ⊢
    obtain ⟨a, ha, he⟩ := hx
    obtain ⟨u, hu, rfl⟩ := concrete_decode he
    exact ⟨fun i => elementaryRVMap (C).e (u i), h ha, congrArg (fun x => (C).e ∘ x) hu⟩)
  intro x hx
  have hx' := H ((mem_rawRV_preimage A.carrier (rvValues x)).mpr ⟨x, hx, rfl⟩)
  change rvValues x ∈ Q.preimage B.carrier at hx'
  obtain ⟨y, hy, he⟩ := (mem_rawRV_preimage B.carrier _).mp hx'
  exact rvValues_injective he ▸ hy

/-- Restrict a definable RV set to the points whose selected coordinates belong to another set. -/
def cut {n k : ℕ} (A : RVSet n) (D : RVSet k) (p : Fin k → Fin n) : RVSet n :=
  ⟨{x | x ∈ A.carrier ∧ x ∘ p ∈ D.carrier}, by
    let Q := rawRVSpace (M := (C).N) n
    let Q' := rawRVSpace (M := (C).N) k
    have hd := D.definable.preimage_comp p
    change ground.Definable LRV (Q.preimage _)
    have ha : ground.Definable LRV (Q.preimage A.carrier) := A.definable
    have he : Q.preimage {x | x ∈ A.carrier ∧ x ∘ p ∈ D.carrier} =
        Q.preimage A.carrier ∩ (fun x : Fin n → (C).N => x ∘ p) ⁻¹' Q'.preimage D.carrier := by
      refine Set.ext fun x => ?_
      change _ ↔ x ∈ Q.preimage A.carrier ∧ x ∘ p ∈ Q'.preimage D.carrier
      constructor
      · intro hx
        obtain ⟨u, ⟨hu, hv⟩, rfl⟩ := (mem_rawRV_preimage _ _).mp hx
        exact ⟨(mem_rawRV_preimage _ _).mpr ⟨u, hu, rfl⟩,
          (mem_rawRV_preimage _ _).mpr ⟨u ∘ p, hv, rfl⟩⟩
      · rintro ⟨hxu, hxv⟩
        obtain ⟨u, hu, rfl⟩ := (mem_rawRV_preimage _ _).mp hxu
        obtain ⟨v, hv, hvu⟩ := (mem_rawRV_preimage _ _).mp hxv
        have e : v = u ∘ p := rvValues_injective hvu
        exact (mem_rawRV_preimage _ _).mpr ⟨u, ⟨hu, e ▸ hv⟩, rfl⟩
    rw [he]
    exact ha.inter hd⟩

theorem cut_finite {n k : ℕ} (A : RVSet n) (D : RVSet k) (p : Fin k → Fin n)
    (hA : RealRESClasses.FiniteValues P A) :
    RealRESClasses.FiniteValues P (cut A D p) := by
  apply hA.subset
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨u.val, u.property.1⟩, rfl⟩

theorem trace_cut {n k : ℕ} (A : RVSet n) (D : RVSet k) (p : Fin k → Fin n)
    (x : Fin n → CanonicalRV.RVSort Carrier) :
    x ∈ Trace (cut A D p) ↔ x ∈ Trace A ∧ x ∘ p ∈ Trace D := Iff.rfl

end MotivicMilnor.Section3.RealTruncTransfer
