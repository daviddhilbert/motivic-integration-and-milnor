import MilnorSection3.Zeta.RealTruncChain
import MilnorSection3.Zeta.RealTruncation
import MilnorSection3.Zeta.RealTruncTransfer

/-!
# Section 3 · The graph of a step on the truncated points

The graph on truncated points is definable over the complex Laurent ground by the
thickened-graph argument. The underlying real map commutes with coefficientwise
conjugation, as do truncation and scaling by powers of the real uniformizer.
The conjugation-invariant graph therefore descends to the real Laurent ground.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section8
open DiamondIntegral.Section8.Truncation
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3.RealTruncGraph

open RealTruncation (conjPoint conj_mixedRaw conj_RI conj_truncOf)

local instance concreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance concreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

local notation "C" => Closed.ambient
private abbrev ground : Set (C).N := closedRealLaurentKummerGround.S

private abbrev CPoint (n r : ℕ) := (Fin n → Ser) × (Fin r → RV)
private abbrev realConj := puiseuxConjLanguageEquiv

variable {n r s : ℕ}
  {A : DefSet (rawMixedSpace (M := (C).N) n r) ground}
  {B : DefSet (rawMixedSpace (M := (C).N) n s) ground}

private theorem unscale_conj (L : ℕ) (p : CPoint n r) :
    unscaleP L (conjPoint p) = conjPoint (unscaleP L p) := by
  apply Prod.ext
  · funext i
    change tInv L * puiseuxConj (p.1 i) = puiseuxConj (tInv L * p.1 i)
    rw [map_mul, tInv, map_inv₀, tPow, map_pow, puiseuxConj_puiseuxRoot]
  · rfl

/-- Rational scaled traces are unchanged by conjugation of all coordinates. -/
theorem conj_mem_strace (L : ℕ) (p : CPoint n r) :
    conjPoint p ∈ mixedSet (strace C L (RealTruncChain.complexSet C A)) ↔
      p ∈ mixedSet (strace C L (RealTruncChain.complexSet C A)) := by
  rw [mem_strace, mem_strace, unscale_conj]
  exact (RealTruncation.mem_trace A _).symm.trans
    ((RealTruncation.conj_mem A _).trans (RealTruncation.mem_trace A _))

/-- The induced map on the concrete points of the scaled trace commutes with conjugation. -/
theorem phiPt_conj (L : ℕ) (f : Map A B) {p : CPoint n r}
    (hp : p ∈ mixedSet (strace C L (RealTruncChain.complexSet C A))) :
    phiPt C L (RealTruncChain.complexMap C f) (conjPoint p) =
      conjPoint (phiPt C L (RealTruncChain.complexMap C f) p) := by
  let F := RealTruncChain.complexMap C f
  let q := phiPt C L F p
  have hgraph : ground.Definable LRV (graphRaw C F) :=
    f.graph_definable.preimage_comp (pairIdx n r s)
  have hp' := (mem_strace C L _ _).mp hp
  have he : ∀ (x : Fin (n + r) → Carrier) (y : Fin (n + s) → Carrier),
      (C).e ∘ Fin.append x y = Fin.append ((C).e ∘ x) ((C).e ∘ y) := by
    intro x y
    funext i
    exact Fin.addCases (fun j => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) i
  have hconj : realConj ∘ Fin.append (mixedRaw (unscaleP L p)) (mixedRaw (unscaleP L q)) =
      Fin.append (mixedRaw (conjPoint (unscaleP L p))) (mixedRaw (conjPoint (unscaleP L q))) := by
    rw [conj_mixedRaw, conj_mixedRaw]
    funext i
    exact Fin.addCases (fun j => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) i
  have h := KummerReal.realDefinable_invariant_deltaHat C hgraph deltaHatConj
    (Fin.append (mixedRaw (unscaleP L p)) (mixedRaw (unscaleP L q)))
  change ((C).e ∘ KummerReal.deltaHatLanguageEquiv deltaHatConj ∘
      Fin.append (mixedRaw (unscaleP L p)) (mixedRaw (unscaleP L q)) ∈ graphRaw C F) ↔
    ((C).e ∘ Fin.append (mixedRaw (unscaleP L p)) (mixedRaw (unscaleP L q)) ∈ graphRaw C F) at h
  have hc : (KummerReal.deltaHatLanguageEquiv deltaHatConj : Carrier → Carrier) = realConj :=
    funext KummerReal.deltaHatLanguageEquiv_conj
  rw [hc] at h
  change (C).e ∘ (realConj ∘ Fin.append (mixedRaw (unscaleP L p)) (mixedRaw (unscaleP L q))) ∈
      graphRaw C F ↔ _ at h
  rw [hconj, he, he, mem_graphRaw_iff, mem_graphRaw_iff, ← unscale_conj, ← unscale_conj] at h
  obtain ⟨ha, hb⟩ := h.mpr ⟨hp', phiPt_spec C L F hp'⟩
  exact phiPt_eq C L F ha hb

private theorem conj_thick_mem (m : ℕ+) (b : Fin n → ℕ) (L : ℕ) (f : Map A B)
    (p : CPoint n r) (q : CPoint n s)
    (h : joinP p q ∈ mixedSet (fromPair (thickPair C m b L (RealTruncChain.complexMap C f)))) :
    joinP (conjPoint p) (conjPoint q) ∈
      mixedSet (fromPair (thickPair C m b L (RealTruncChain.complexMap C f))) := by
  rw [mem_fromPair, mem_thickPair] at h ⊢
  obtain ⟨hp, hq, hcong, hlabels⟩ := h
  refine ⟨(conj_mem_strace L p).mpr hp, (conj_mem_strace L q).mpr hq, ?_, ?_⟩
  · rw [phiPt_conj L f hp]
    intro i
    change ((lev m (b i) : ℚ) : WithTop ℚ) <
      ordS (puiseuxConj ((phiPt C L (RealTruncChain.complexMap C f) p).1 i) - puiseuxConj (q.1 i))
    rw [← map_sub, ordS, puiseuxConj_orderTop]
    exact hcong i
  · rw [phiPt_conj L f hp]
    exact congrArg (fun u => puiseuxConjNormalRV ∘ u) hlabels

variable (m : ℕ+) (b : Fin n → ℕ) (L : ℕ) (f : Map A B)

local notation "F" => RealTruncChain.complexMap C f
local notation "X" => mixedSet (strace C L (RealTruncChain.complexSet C A))
local notation "Y" => mixedSet (strace C L (RealTruncChain.complexSet C B))

/-- The graph relation assembled from the truncation of the thickened graph. -/
def truncRel
    (u : Fin (Kt b r) → CanonicalRV.RVSort Carrier)
    (v : Fin (Kt b s) → CanonicalRV.RVSort Carrier) : Prop :=
  ∃ p q, joinP p q ∈ mixedSet (fromPair (thickPair C m b L F)) ∧ RI m p ∧ RI m q ∧
    u = truncOf m b p ∧ v = truncOf m b q

private theorem rawTruncRel_conj (z : Fin (Kt b r) ⊕ Fin (Kt b s) → Carrier) :
    realConj ∘ z ∈ (rawRVSpace (M := Carrier) (Kt b r)).relation
      (rawRVSpace (M := Carrier) (Kt b s)) (truncRel m b L f) ↔
    z ∈ (rawRVSpace (M := Carrier) (Kt b r)).relation
      (rawRVSpace (M := Carrier) (Kt b s)) (truncRel m b L f) := by
  let W := (rawRVSpace (M := Carrier) (Kt b r)).relation
    (rawRVSpace (M := Carrier) (Kt b s)) (truncRel m b L f)
  have hforward : ∀ x, x ∈ W → realConj ∘ x ∈ W := by
    intro x hx
    obtain ⟨u, v, ⟨p, q, hpq, hp, hq, rfl, rfl⟩, hu, hv⟩ :=
      (rawRV_relation_iff _ _).mp hx
    refine (rawRV_relation_iff _ _).mpr ⟨_, _, ⟨conjPoint p, conjPoint q,
      conj_thick_mem m b L f p q hpq, conj_RI m p hp, conj_RI m q hq, rfl, rfl⟩, ?_, ?_⟩
    · rw [conj_truncOf]
      funext i
      change Sum.inr (puiseuxConjNormalRV (taggedRVEquiv (truncOf m b p i))) =
        realConj (x (.inl i))
      have h := congrFun hu i
      change (truncOf m b p i).val = x (.inl i) at h
      rw [← h, ← congrArg Subtype.val (taggedRVEquiv.symm_apply_apply (truncOf m b p i))]
      rfl
    · rw [conj_truncOf]
      funext i
      change Sum.inr (puiseuxConjNormalRV (taggedRVEquiv (truncOf m b q i))) =
        realConj (x (.inr i))
      have h := congrFun hv i
      change (truncOf m b q i).val = x (.inr i) at h
      rw [← h, ← congrArg Subtype.val (taggedRVEquiv.symm_apply_apply (truncOf m b q i))]
      rfl
  refine ⟨fun h => ?_, hforward z⟩
  have h := hforward _ h
  change (fun i => realConj (realConj (z i))) ∈ W at h
  simpa only [show ∀ t, realConj (realConj t) = t from puiseuxConjLanguageEquiv_involutive] using h

local notation "Near" => DiamondIntegral.Section6.Congruent (rad C m b L)

/-- The truncation relation of an individual step descends to the real parameters. -/
theorem truncRel_definable
    (hF : ∀ a a' : A, Near a.val.1 a'.val.1 → a.val.2 = a'.val.2 →
      Near (f a).val.1 (f a').val.1 ∧ (f a).val.2 = (f a').val.2)
    (hX : Invariant m b X) (hY : Invariant m b Y)
    {QX : Finset (Fin r → ℤ)} {QY : Finset (Fin s → ℤ)}
    (hQX : Covers m QX X) (hQY : Covers m QY Y) :
    (rawRVSpace (M := Carrier) (Kt b r)).RelationDefinable
      (rawRVSpace (M := Carrier) (Kt b s)) (RealParameterDescent.realNames C) (truncRel m b L f) := by
  have hBd : {c | baseCarrier c}.Definable LRV
      (strace C L (RealTruncChain.complexSet C B)) := by
    obtain ⟨h, -⟩ := (definableOver_iff_normalized_raw _ _ _).mp (strace_definableOver C L _)
    rwa [SpecialTransformations.Section4.canonical_normalize_eq canonicalInterpret_isCanonical] at h
  have hW := fromPair_definableOver (thickPair_definable C m b L F hBd)
  have hWi := thick_invariant C m b L F hF hX hY
  have hWQ := covers_pairs m hQX hQY (W := fromPair (thickPair C m b L F))
    (fun p q h _ _ => by
      rw [mem_fromPair, mem_thickPair] at h
      exact ⟨h.1, h.2.1⟩)
  have hr := pairTrunc_relation_definable m b _ hW hWi hWQ
  change (RealParameterDescent.realNames C).Definable LRV ((rawRVSpace (M := Carrier) (Kt b r)).relation
    (rawRVSpace (M := Carrier) (Kt b s)) (truncRel m b L f))
  let ι : Fin (Kt b r) ⊕ Fin (Kt b s) ≃ Fin (Kt b r + Kt b s) := finSumFinEquiv
  change {c | baseCarrier c}.Definable LRV ((rawRVSpace (M := Carrier) (Kt b r)).relation
    (rawRVSpace (M := Carrier) (Kt b s)) (truncRel m b L f)) at hr
  have hd := RealParameterDescent.concrete_definable_of_conj C (hr.preimage_comp ι) (fun x =>
    rawTruncRel_conj m b L f (x ∘ ι))
  have hd' := hd.preimage_comp ι.symm
  have he : (fun z : Fin (Kt b r) ⊕ Fin (Kt b s) → Carrier => (z ∘ ι.symm) ∘ ι) = id := by
    funext z i
    exact congrArg z (ι.symm_apply_apply i)
  change (RealParameterDescent.realNames C).Definable LRV
    ((fun z : Fin (Kt b r) ⊕ Fin (Kt b s) → Carrier => (z ∘ ι.symm) ∘ ι) ⁻¹'
      ((rawRVSpace (M := Carrier) (Kt b r)).relation
        (rawRVSpace (M := Carrier) (Kt b s)) (truncRel m b L f))) at hd'
  rwa [he, Set.preimage_id] at hd'

/-- At a cutoff respected in both directions, the real relation describes a bijection
of the concrete truncations. -/
theorem truncRel_bijection (hbij : Function.Bijective f)
    (hF : ∀ a a' : A, Near a.val.1 a'.val.1 → a.val.2 = a'.val.2 →
      Near (f a).val.1 (f a').val.1 ∧ (f a).val.2 = (f a').val.2)
    (hG : ∀ a a' : A, Near (f a).val.1 (f a').val.1 → (f a).val.2 = (f a').val.2 →
      Near a.val.1 a'.val.1 ∧ a.val.2 = a'.val.2)
    (hlowX : RationalIntegral m X) (hlowY : RationalIntegral m Y) :
    ∃ g : fullTruncSet m b X → fullTruncSet m b Y, Function.Bijective g ∧
      ∀ u v, truncRel m b L f u v ↔ ∃ a : fullTruncSet m b X, a.val = u ∧ (g a).val = v := by
  let Φ := phiPt C L F
  have hRI {p : CPoint n r} (hp : p ∈ X) (hr : RI m p) : RI m (Φ p) := by
    have h := phiPt_rational C m L F hp ⟨fun i => (hr.1 i).1, hr.2⟩
    exact ⟨fun i => ⟨h.1 i, hlowY _ (phiPt_mem C L F hp) h.1 i⟩, h.2⟩
  have hsurj {q : CPoint n s} (hq : q ∈ Y) (hr : RI m q) :
      ∃ p ∈ X, RI m p ∧ Φ p = q := by
    obtain ⟨p, hp, h, rfl⟩ := phiPt_surj C m L F hbij hq ⟨fun i => (hr.1 i).1, hr.2⟩
    exact ⟨p, hp, ⟨fun i => ⟨h.1 i, hlowX _ hp h.1 i⟩, h.2⟩, rfl⟩
  have hcongr {p p' : CPoint n r} (hp : p ∈ X) (hp' : p' ∈ X) (hr : RI m p) (hr' : RI m p') :
      truncOf m b p = truncOf m b p' ↔ truncOf m b (Φ p) = truncOf m b (Φ p') := by
    rw [truncOf_eq_iff m b hr hr', truncOf_eq_iff m b (hRI hp hr) (hRI hp' hr')]
    constructor
    · rintro ⟨hc, hl⟩
      obtain ⟨h1, h2⟩ := phiPt_congr C m b L F hF hp hp' hc (funext hl)
      exact ⟨h1, fun j => congrFun h2 j⟩
    · rintro ⟨hc, hl⟩
      obtain ⟨h1, h2⟩ := phiPt_congr_inv C m b L F hG hp hp' hc (funext hl)
      exact ⟨h1, fun j => congrFun h2 j⟩
  have hr (u : fullTruncSet m b X) : ∃ p ∈ X, RI m p ∧ u.val = truncOf m b p :=
    (mem_fullTruncSet_iff m b _ _).mp u.property
  choose point hp hr he using hr
  let g : fullTruncSet m b X → fullTruncSet m b Y := fun u =>
    ⟨truncOf m b (Φ (point u)), (mem_fullTruncSet_iff m b _ _).mpr
      ⟨Φ (point u), phiPt_mem C L F (hp u), hRI (hp u) (hr u), rfl⟩⟩
  have hg (u : fullTruncSet m b X) {p : CPoint n r} (h : p ∈ X) (h' : RI m p)
      (hu : u.val = truncOf m b p) : (g u).val = truncOf m b (Φ p) :=
    (hcongr (hp u) h (hr u) h').mp ((he u).symm.trans hu)
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    exact Subtype.ext ((he u).trans (((hcongr (hp u) (hp v) (hr u) (hr v)).mpr
      (congrArg Subtype.val huv)).trans (he v).symm))
  · intro v
    obtain ⟨q, hq, hqr, hv⟩ := (mem_fullTruncSet_iff m b _ _).mp v.property
    obtain ⟨p, hp', hr', rfl⟩ := hsurj hq hqr
    have hu : truncOf m b p ∈ fullTruncSet m b X :=
      (mem_fullTruncSet_iff m b _ _).mpr ⟨p, hp', hr', rfl⟩
    exact ⟨⟨_, hu⟩, Subtype.ext ((hg ⟨_, hu⟩ hp' hr' rfl).trans hv.symm)⟩
  · intro u v
    constructor
    · rintro ⟨p, q, hpq, hrp, hrq, rfl, rfl⟩
      rw [mem_fromPair, mem_thickPair] at hpq
      obtain ⟨hp', _, hc, hl⟩ := hpq
      have hu : truncOf m b p ∈ fullTruncSet m b X :=
        (mem_fullTruncSet_iff m b _ _).mpr ⟨p, hp', hrp, rfl⟩
      have hq := (truncOf_eq_iff m b (hRI hp' hrp) hrq).mpr ⟨hc, fun j => congrFun hl j⟩
      exact ⟨⟨_, hu⟩, rfl, (hg ⟨_, hu⟩ hp' hrp rfl).trans hq⟩
    · rintro ⟨u, rfl, rfl⟩
      refine ⟨point u, Φ (point u), ?_, hr u, hRI (hp u) (hr u), he u, rfl⟩
      rw [mem_fromPair, mem_thickPair]
      exact ⟨hp u, phiPt_mem C L F (hp u), congrS_refl m b _, rfl⟩

/-- Among RV tuples, extend any real-definable concrete relation to the ambient model. -/
theorem lift_relation {a b : ℕ}
    (rel : (Fin a → CanonicalRV.RVSort Carrier) → (Fin b → CanonicalRV.RVSort Carrier) → Prop)
    (hrel : (rawRVSpace (M := Carrier) a).RelationDefinable (rawRVSpace (M := Carrier) b)
      (RealParameterDescent.realNames C) rel) :
    ∃ R : (Fin a → CanonicalRV.RVSort (C).N) → (Fin b → CanonicalRV.RVSort (C).N) → Prop,
      (rawRVSpace (M := (C).N) a).RelationDefinable (rawRVSpace (M := (C).N) b) ground R ∧
      ∀ x y, R (elementaryRVMap (C).e ∘ x) (elementaryRVMap (C).e ∘ y) ↔ rel x y := by
  let names := RealParameterDescent.realNames C
  let c : names → Carrier := Subtype.val
  have hc : Set.range c = names := Subtype.range_coe_subtype
  have he : Set.range ((C).e ∘ c) = ground := by
    rw [Set.range_comp, hc, RealParameterDescent.image_realNames]
    rfl
  let ι : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let D : LRV.DefinableSet (Set.range c) (Fin (a + b)) :=
    ⟨{z | z ∘ ι ∈ (rawRVSpace (M := Carrier) a).relation (rawRVSpace (M := Carrier) b) rel},
      by rw [hc]; exact hrel.preimage_comp ι⟩
  let e := elementaryActualDefinableEquiv (C).e c (n := a + b)
  let E := e.symm D
  have hE : ground.Definable LRV E.val := by
    rw [← he]
    exact E.property
  let R := fun (x : Fin a → CanonicalRV.RVSort (C).N) (y : Fin b → CanonicalRV.RVSort (C).N) =>
    Fin.append (rvValues x) (rvValues y) ∈ E.val
  refine ⟨R, ?_, ?_⟩
  · let P := rawRVSpace (M := (C).N) a
    let Q := rawRVSpace (M := (C).N) b
    have hd := ((P.definable_domain ground).preimage_comp Sum.inl).inter
      (((Q.definable_domain ground).preimage_comp Sum.inr).inter (hE.preimage_comp ι.symm))
    change ground.Definable LRV (P.relation Q R)
    convert hd using 1
    ext z
    change z ∈ (rawRVSpace a).relation (rawRVSpace b) R ↔ _
    rw [RealTruncTransfer.mem_rawRV_relation]
    change (∃ x y, R x y ∧ rvValues x = z ∘ Sum.inl ∧ rvValues y = z ∘ Sum.inr) ↔
      ((∃ x, rvValues x = z ∘ Sum.inl) ∧ (∃ y, rvValues y = z ∘ Sum.inr) ∧ z ∘ ι.symm ∈ E.val)
    constructor
    · rintro ⟨x, y, h, hx, hy⟩
      refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
      have hxy : Fin.append (rvValues x) (rvValues y) = z ∘ ι.symm := by
        rw [hx, hy]
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
          simp [ι, Fin.append_left, Fin.append_right]
      exact hxy ▸ h
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
      refine ⟨x, y, ?_, hx, hy⟩
      change Fin.append (rvValues x) (rvValues y) ∈ E.val
      rw [hx, hy]
      convert h using 1
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [ι, Fin.append_left, Fin.append_right]
  · intro x y
    have hh := congrArg (fun Z : LRV.DefinableSet (Set.range c) (Fin (a + b)) => Z.val)
      (e.apply_symm_apply D)
    change {z : Fin (a + b) → Carrier | (C).e ∘ z ∈ E.val} = D.val at hh
    change Fin.append ((C).e ∘ rvValues x) ((C).e ∘ rvValues y) ∈ E.val ↔ rel x y
    have happ : (C).e ∘ Fin.append (rvValues x) (rvValues y) =
        Fin.append ((C).e ∘ rvValues x) ((C).e ∘ rvValues y) := by
      funext j
      exact Fin.addCases (fun i => by simp [Fin.append_left]) (fun i => by simp [Fin.append_right]) j
    rw [← happ]
    change Fin.append (rvValues x) (rvValues y) ∈ {z | (C).e ∘ z ∈ E.val} ↔ _
    rw [hh]
    change Fin.append (rvValues x) (rvValues y) ∘ ι ∈
      (rawRVSpace (M := Carrier) a).relation (rawRVSpace (M := Carrier) b) rel ↔ _
    rw [rawRV_relation_iff]
    have hx : (Fin.append (rvValues x) (rvValues y) ∘ ι) ∘ Sum.inl = rvValues x := by
      funext j
      simp [ι]
    have hy : (Fin.append (rvValues x) (rvValues y) ∘ ι) ∘ Sum.inr = rvValues y := by
      funext j
      simp [ι]
    rw [hx, hy]
    exact ⟨fun ⟨x', y', h, hx', hy'⟩ => rvValues_injective hx' ▸ rvValues_injective hy' ▸ h,
      fun h => ⟨x, y, h, rfl, rfl⟩⟩

/-- A step respecting the cutoff in both directions induces an ambient real-definable
bijection of its truncations. The realization of each truncation is specified by its Puiseux trace. -/
theorem step_bijection (hbij : Function.Bijective f)
    (hF : ∀ a a' : A, Near a.val.1 a'.val.1 → a.val.2 = a'.val.2 →
      Near (f a).val.1 (f a').val.1 ∧ (f a).val.2 = (f a').val.2)
    (hG : ∀ a a' : A, Near (f a).val.1 (f a').val.1 → (f a).val.2 = (f a').val.2 →
      Near a.val.1 a'.val.1 ∧ a.val.2 = a'.val.2)
    (hlowX : RationalIntegral m X) (hlowY : RationalIntegral m Y)
    (hX : Invariant m b X) (hY : Invariant m b Y)
    {QX : Finset (Fin r → ℤ)} {QY : Finset (Fin s → ℤ)}
    (hQX : Covers m QX X) (hQY : Covers m QY Y)
    (U : DefSet (rawRVSpace (M := (C).N) (Kt b r)) ground)
    (V : DefSet (rawRVSpace (M := (C).N) (Kt b s)) ground)
    (hU : RealTruncTransfer.Trace U = fullTruncSet m b X)
    (hV : RealTruncTransfer.Trace V = fullTruncSet m b Y) :
    Nonempty (DefinableBijection U V) := by
  obtain ⟨g, hbijg, hgraph⟩ := truncRel_bijection m b L f hbij hF hG hlowX hlowY
  obtain ⟨R, hR, htrace⟩ := lift_relation (truncRel m b L f)
    (truncRel_definable m b L f hF hX hY hQX hQY)
  let eu : RealTruncTransfer.Trace U ≃ fullTruncSet m b X :=
    ⟨fun a => ⟨a.val, hU ▸ a.property⟩, fun a => ⟨a.val, hU.symm ▸ a.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let ev : RealTruncTransfer.Trace V ≃ fullTruncSet m b Y :=
    ⟨fun a => ⟨a.val, hV ▸ a.property⟩, fun a => ⟨a.val, hV.symm ▸ a.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let F' : RealTruncTransfer.Trace U → RealTruncTransfer.Trace V := ev.symm ∘ g ∘ eu
  refine RealTruncTransfer.exists_bijection_of_trace U V R hR F'
    (ev.symm.bijective.comp (hbijg.comp eu.bijective)) fun u _ v _ => ?_
  exact (htrace u v).trans ((hgraph u v).trans
    ⟨fun ⟨a, ha, hga⟩ => ⟨eu.symm a, ha, hga⟩, fun ⟨a, ha, hga⟩ => ⟨eu a, ha, hga⟩⟩)

end MotivicMilnor.Section3.RealTruncGraph
