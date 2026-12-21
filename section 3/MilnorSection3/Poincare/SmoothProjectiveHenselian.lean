import MilnorSection3.Poincare.SmoothProjectiveGeometry
import StacksFrontier.RingTheory.Henselian.EtaleLifting.IndEtale
import Section7.ValuationHenselian

/-!
# Section 3.5 · Henselian lifting on étale charts

The residue field point of an étale chart in Lemma 3.26 has a unique lift over a given
valuation-ring point of its target. Affine neighborhoods of the two images of the
closed point reduce this assertion to lifting an algebra map along residue reduction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5.PuiseuxOriginal
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.Section3

namespace MotivicMilnor.Section3.SmoothProjectiveHenselian

private theorem affineLifting {R : Type} [CommRing R] [HenselianLocalRing R] {Y Z : CommRingCat}
    (q : Spec Y ⟶ Spec Z) (hq : Etale q)
    (a : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec Y)
    (b : Spec (.of R) ⟶ Spec Z)
    (sq : CommSq a (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) q b) :
    Nonempty (Unique sq.LiftStruct) := by
  let ρ := IsLocalRing.residue R
  let f := (Spec.preimage q).hom
  let g := (Spec.preimage b).hom
  let ψ := (Spec.preimage a).hom
  have hf : f.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp (by
    simpa only [Spec.map_preimage] using hq)
  let : Algebra Z Y := f.toAlgebra
  let : Algebra Z R := g.toAlgebra
  let : Algebra.Etale Z Y := hf
  have hab : ψ.comp f = ρ.comp g := by
    have h := congrArg (fun t => (Spec.preimage t).hom) sq.w
    simpa only [Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
      CommRingCat.hom_ofHom, ψ, f, ρ, g] using h
  let ψa : Y →ₐ[Z] IsLocalRing.ResidueField R :=
    ⟨ψ, fun z => RingHom.congr_fun hab z⟩
  obtain ⟨g₀, hg₀, hu⟩ := HenselianLocalRing.existsUnique_algHom_residue_of_etale ψa
  let ℓ := Spec.map (CommRingCat.ofHom g₀.toRingHom)
  have left : Spec.map (CommRingCat.ofHom ρ) ≫ ℓ = a := by
    apply Spec.preimage_injective
    apply CommRingCat.hom_ext
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map, CommRingCat.hom_comp]
    exact RingHom.ext hg₀
  have right : ℓ ≫ q = b := by
    apply Spec.preimage_injective
    apply CommRingCat.hom_ext
    rw [Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp]
    exact RingHom.ext g₀.commutes
  let lift : sq.LiftStruct := ⟨ℓ, left, right⟩
  refine ⟨⟨⟨lift⟩, fun l => ?_⟩⟩
  let k := (Spec.preimage l.l).hom
  have hk : k.comp f = g := by
    have h := congrArg (fun t => (Spec.preimage t).hom) l.fac_right
    simpa only [Spec.preimage_comp, CommRingCat.hom_comp] using h
  let ka : Y →ₐ[Z] R := ⟨k, fun z => RingHom.congr_fun hk z⟩
  have hres : ρ.comp k = ψ := by
    have h := congrArg (fun t => (Spec.preimage t).hom) l.fac_left
    simpa only [Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp,
      CommRingCat.hom_ofHom, ρ, k, ψ] using h
  have hka : ka = g₀ := hu ka (fun y => RingHom.congr_fun hres y)
  apply CommSq.LiftStruct.ext
  apply Spec.preimage_injective
  apply CommRingCat.hom_ext
  change k = (Spec.preimage ℓ).hom
  rw [Spec.preimage_map]
  exact congrArg AlgHom.toRingHom hka

private theorem range_of_closedPoint {R : Type} [CommRing R] [IsLocalRing R] {Y Z : Scheme}
    (f : Spec (.of R) ⟶ Z) (i : Y ⟶ Z) [hi : IsOpenImmersion i]
    (h : f.base (IsLocalRing.closedPoint R) ∈ Set.range i) : Set.range f ⊆ Set.range i := by
  rintro _ ⟨x, rfl⟩
  exact (IsLocalRing.specializes_closedPoint x).mem_open
    (hi.base_open.isOpen_range.preimage f.base.hom.continuous) h

private theorem henselianLifting {R : Type} [CommRing R] [HenselianLocalRing R] {Y Z : Scheme}
    (q : Y ⟶ Z) (hq : Etale q)
    (a : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Y) (b : Spec (.of R) ⟶ Z)
    (sq : CommSq a (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) q b) :
    Nonempty (Unique sq.LiftStruct) := by
  let κ := IsLocalRing.ResidueField R
  let ρ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let c := IsLocalRing.closedPoint κ
  have hc : ρ.base c = IsLocalRing.closedPoint R := IsLocalRing.PrimeSpectrum.comap_residue R c
  have hqac : q.base (a.base c) = b.base (IsLocalRing.closedPoint R) := by
    have h := congrArg (fun t : Spec (.of κ) ⟶ Z => t.base c) sq.w
    change q.base (a.base c) = b.base (ρ.base c) at h
    rwa [hc] at h
  obtain ⟨S, j, hj, hb, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := Z) (U := ⊤) (x := b.base (IsLocalRing.closedPoint R)) (by trivial)
  let := hj
  have hbr := range_of_closedPoint b j hb
  let b' := IsOpenImmersion.lift j b hbr
  have hb' : b' ≫ j = b := IsOpenImmersion.lift_fac j b hbr
  let U := q ⁻¹ᵁ j.opensRange
  have haU : a.base c ∈ U := by
    change q.base (a.base c) ∈ Set.range j
    exact hqac.symm ▸ hb
  obtain ⟨T, i, hi, ha, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset haU
  let := hi
  have har := range_of_closedPoint a i ha
  let a' := IsOpenImmersion.lift i a har
  have ha' : a' ≫ i = a := IsOpenImmersion.lift_fac i a har
  have hqr : Set.range (i ≫ q) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact hsub ⟨x, rfl⟩
  let q' := IsOpenImmersion.lift j (i ≫ q) hqr
  have hq' : q' ≫ j = i ≫ q := IsOpenImmersion.lift_fac j (i ≫ q) hqr
  let : Etale q := hq
  let : Etale (q' ≫ j) := hq'.symm ▸ (inferInstance : Etale (i ≫ q))
  let sq' : CommSq a' ρ q' b' := ⟨by
    apply (cancel_mono j).mp
    rw [Category.assoc, hq', ← Category.assoc a', ha', Category.assoc, hb']
    exact sq.w⟩
  obtain ⟨u⟩ := affineLifting q' (Etale.of_comp q' j) a' b' sq'
  let ℓ : sq.LiftStruct :=
    ⟨u.default.l ≫ i, by rw [← Category.assoc, u.default.fac_left, ha'],
      by rw [Category.assoc, ← hq', ← Category.assoc, u.default.fac_right, hb']⟩
  refine ⟨⟨⟨ℓ⟩, fun l => ?_⟩⟩
  have hlc : l.l.base (IsLocalRing.closedPoint R) ∈ Set.range i := by
    rw [← hc]
    have h := congrArg (fun t : Spec (.of κ) ⟶ Y => t.base c) l.fac_left
    change l.l.base (ρ.base c) = a.base c at h
    rw [h]
    exact ha
  have hlr := range_of_closedPoint l.l i hlc
  let l' := IsOpenImmersion.lift i l.l hlr
  have hl' : l' ≫ i = l.l := IsOpenImmersion.lift_fac i l.l hlr
  let lift' : sq'.LiftStruct := ⟨l', by
    apply (cancel_mono i).mp
    rw [Category.assoc, hl', ha']
    exact l.fac_left, by
    apply (cancel_mono j).mp
    rw [Category.assoc, hq', ← Category.assoc l', hl', hb']
    exact l.fac_right⟩
  apply CommSq.LiftStruct.ext
  change l.l = u.default.l ≫ i
  rw [← hl']
  exact congrArg (fun t : sq'.LiftStruct => t.l ≫ i) (u.uniq lift')

end MotivicMilnor.Section3.SmoothProjectiveHenselian

namespace MotivicMilnor.Section3

/-- The Henselian lifting step of Lemma 3.26 from the étale-algebra uniqueness theorem.
The valuation ring is Henselian because its fraction field is algebraically closed. -/
theorem etaleValuationRingLifting (P : PuiseuxAmbient) : EtaleValuationRingLifting P := by
  let : IsAlgClosed (VFType (M := P.N)) := VFAlgClosed.isAlgClosed_vfType
  let : HenselianLocalRing (ambientValuationRing P) :=
    SpecialTransformations.Section7.valuationRing_henselian Values.presentationValuation
  intro Y Z q hq a b sq
  exact SmoothProjectiveHenselian.henselianLifting q hq a b sq

end MotivicMilnor.Section3
