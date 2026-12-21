import MilnorSection3.Dihedral
import MilnorSection3.Poincare.Theorem323
import HilbertMathlib.Foundation.Series.PuiseuxAlgebraicClosedness

/-!
# Section 3 · Real closedness of the real Puiseux field

The real Puiseux field used in Remark 3.20 and §3.5 is real closed. The canonical
ordering identifies its nonnegative elements with squares. Newton–Puiseux gives
algebraic closedness of the complex Puiseux field, where conjugation pairs nonreal
roots with the same multiplicities. An odd-degree real polynomial therefore has a
root in the fixed field. We equip the real Puiseux field with its order topology
for the application of Theorem 3.23.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3

namespace RealPuiseuxClosed

private theorem exists_fixed_of_odd_card {α : Type*} (c : α → α)
    (hc : Function.Involutive c) (s : Multiset α) (hmap : s.map c = s)
    (hodd : Odd s.card) : ∃ x ∈ s, c x = x := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hodd.pos
    by_cases hfix : c x = x
    · exact ⟨x, hx, hfix⟩
    have hcx : c x ∈ s := hmap ▸ Multiset.mem_map_of_mem c hx
    have hcx' : c x ∈ s.erase x := (Multiset.mem_erase_of_ne hfix).mpr hcx
    let t := (s.erase x).erase (c x)
    have hs : x ::ₘ c x ::ₘ t = s := by
      dsimp [t]
      rw [Multiset.cons_erase hcx', Multiset.cons_erase hx]
    have ht : t.map c = t := by
      rw [← hs, Multiset.map_cons, Multiset.map_cons, hc,
        Multiset.cons_swap (c x) x] at hmap
      exact (Multiset.cons_inj_right (c x)).mp ((Multiset.cons_inj_right x).mp hmap)
    have hsize : t.card + 2 = n := by
      rw [← hcard, ← hs, Multiset.card_cons, Multiset.card_cons]
    have hodd' : Odd t.card := by
      rw [Nat.odd_iff] at hodd ⊢
      omega
    obtain ⟨y, hy, hyfix⟩ := ih t.card (by omega) t ht hodd' rfl
    exact ⟨y, hs ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy), hyfix⟩

open Polynomial in
private theorem exists_root_of_odd_degree {p : Polynomial RealPuiseux}
    (hp : Odd p.natDegree) : ∃ x, p.IsRoot x := by
  let : IsAlgClosed ComplexPuiseux := DiamondIntegral.Section5.puiseuxAlgebraicallyClosed ℂ
  let q := p.map realPuiseuxToComplexPuiseux
  have hcomp : puiseuxConj.toRingHom.comp realPuiseuxToComplexPuiseux =
      realPuiseuxToComplexPuiseux := RingHom.ext puiseuxConj_apply_realPuiseux
  have hq : q.map puiseuxConj.toRingHom = q := by
    simp only [q, map_map, hcomp]
  have hs := IsAlgClosed.splits q
  have hmap : q.roots.map puiseuxConj = q.roots := by
    exact (hs.roots_map puiseuxConj.toRingHom).symm.trans (congrArg roots hq)
  have hodd : Odd q.roots.card := by
    simpa only [← hs.natDegree_eq_card_roots, q, natDegree_map] using hp
  obtain ⟨z, hz, hzfixed⟩ := exists_fixed_of_odd_card puiseuxConj puiseuxConj_conj
    q.roots hmap hodd
  obtain ⟨x, rfl⟩ := (puiseuxConj_fixed_iff z).mp hzfixed
  have hzroot := mem_roots'.mp hz
  refine ⟨x, realPuiseuxToComplexPuiseux.injective ?_⟩
  rw [map_zero]
  simpa only [IsRoot, q, eval_map, eval₂_at_apply] using hzroot.2

end RealPuiseuxClosed

/-- The real closedness used in **Remark 3.20** and **§3.5**. The concrete field of real
Puiseux series satisfies the ordered-field criterion for `IsRealClosed`: nonnegative
elements are squares, and odd-degree polynomials have real Puiseux roots. -/
instance realPuiseuxIsRealClosed : IsRealClosed RealPuiseux :=
  IsRealClosed.of_linearOrderedField (fun {x} => (realPuiseux_nonneg_iff_isSquare x).mp)
    RealPuiseuxClosed.exists_root_of_odd_degree

namespace RealPuiseuxClosed

/-- The order topology on the real Puiseux field used to apply Theorem 3.23 in §3.5. -/
scoped instance : TopologicalSpace RealPuiseux := Preorder.topology RealPuiseux

/-- Closedness and boundedness in Theorem 3.23 use the canonical order on real series. -/
scoped instance : OrderTopology RealPuiseux := ⟨rfl⟩

end RealPuiseuxClosed

end MotivicMilnor.Section3
