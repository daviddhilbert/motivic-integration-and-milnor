import MilnorSection3.Poincare.Semialgebraic

/-!
# Quantifier elimination for real closed fields

We use the sum of the ring language and the language with a binary `≤` relation.
The structure on an ordered field interprets these symbols by its ring operations and order.
The uniform form of Tarski's quantifier elimination theorem is the hypothesis used to
derive projection and transfer for semialgebraic sets.
-/

set_option autoImplicit false

namespace MotivicMilnor.Section3

open FirstOrder FirstOrder.Language

/-- The language of ordered rings, formed by adding Mathlib's binary order relation to its
ring language. -/
abbrev orderedRingLanguage : Language := Language.ring.sum Language.order

namespace RealClosedQELanguage

/-- A ring with an order interprets the symbols of the ordered-ring language in the usual way.
The axioms relating these operations and the order are supplied separately. -/
instance orderedRingStructure (R : Type*) [Ring R] [LE R] :
    orderedRingLanguage.Structure R :=
  letI := FirstOrder.Ring.compatibleRingOfRing R
  letI := Language.orderStructure R
  Language.sumStructure Language.ring Language.order R

/-- The ordered-ring structure interprets Mathlib's order symbol as the given order. -/
instance orderedRingOrderedStructure (R : Type*) [Ring R] [LE R] :
    orderedRingLanguage.OrderedStructure R :=
  ⟨fun _ => Iff.rfl⟩

/-- A strictly monotone ring homomorphism embeds the corresponding ordered-ring structures. -/
def orderedRingEmbedding {R S : Type*} [Ring R] [Ring S] [LinearOrder R] [LinearOrder S]
    (f : R →+* S) (hf : StrictMono f) : R ↪[orderedRingLanguage] S where
  toFun := f
  inj' := hf.injective
  map_fun' := by
    intro n g x
    rcases g with r | o
    · cases r
      · exact map_add f _ _
      · exact map_mul f _ _
      · exact map_neg f _
      · exact map_zero f
      · exact map_one f
    · cases o
  map_rel' := by
    intro n r x
    rcases r with r | o
    · cases r
    · cases o
      exact hf.le_iff_le

@[simp]
theorem orderedRingEmbedding_apply {R S : Type*} [Ring R] [Ring S]
    [LinearOrder R] [LinearOrder S] (f : R →+* S) (hf : StrictMono f) (x : R) :
    orderedRingEmbedding f hf x = f x := rfl

end RealClosedQELanguage

/-- Tarski's quantifier elimination for real closed fields ([BCR, Theorem 2.2.1]), stated as a
named hypothesis. Each ordered-ring formula has a quantifier-free equivalent that works
uniformly over all real closed fields in `Type`. Free variables can also be used for parameters
by assigning their values in each field. -/
structure RealClosedQuantifierElimination : Prop where
  /-- The same quantifier-free formula works for all assignments in every real closed field. -/
  eliminate {α : Type} (φ : orderedRingLanguage.Formula α) :
    ∃ ψ : orderedRingLanguage.Formula α, ψ.IsQF ∧
      ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
        (x : α → R), φ.Realize x ↔ ψ.Realize x

end MotivicMilnor.Section3
