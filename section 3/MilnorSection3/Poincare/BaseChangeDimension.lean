import HilbertMathlib.Foundation.FieldTheory.AffineKrullDimension
import MilnorSection3.Poincare.BaseChangeEquations

/-!
# Krull dimension under field extension

Noether normalization and flatness over a field show that extending the coefficients of a
finitely generated algebra preserves its Krull dimension. In Remark 3.24, this supplies the
dimension comparison for extended affine coordinate rings.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace MotivicMilnor.Section3.BaseChangeDimension

/-- The Krull dimension of a finite-type algebra over a field is unchanged after scalar
extension to any larger field. -/
theorem ringKrullDim_tensorProduct (k K A : Type) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim (K ⊗[k] A) = ringKrullDim A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (K ⊗[k] A) := subsingleton_iff_zero_eq_one.mp (by
      change 0 = (1 : K) ⊗ₜ[k] (1 : A)
      rw [Subsingleton.elim (1 : A) 0, TensorProduct.tmul_zero])
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · obtain ⟨d, f, hf, hfinite⟩ := exists_finite_inj_algHom_of_fg k A
    let idK := AlgHom.id k K
    let fK := Algebra.TensorProduct.map idK f
    have hid : idK.Finite := RingHom.Finite.of_surjective _ Function.surjective_id
    have hfKfinite : fK.Finite := RingHom.Finite.tensorProductMap hid hfinite
    have hfK : Function.Injective fK :=
      Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
    calc
      ringKrullDim (K ⊗[k] A) = ringKrullDim (K ⊗[k] MvPolynomial (Fin d) k) :=
        (hfKfinite.to_isIntegral.ringKrullDim_eq_of_injective hfK).symm
      _ = ringKrullDim (MvPolynomial (Fin d) K) :=
        ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv k K).toRingEquiv
      _ = ringKrullDim (MvPolynomial (Fin d) k) := by
        simp
      _ = ringKrullDim A := hfinite.to_isIntegral.ringKrullDim_eq_of_injective hf

end MotivicMilnor.Section3.BaseChangeDimension

namespace MotivicMilnor.Section3.AlgebraicSets

/-- The affine algebraic set in Remark 3.24 and its extension have the same Krull
dimension. The extended coordinate ring is the scalar extension of the original ring. -/
theorem extend_dim {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
    {n : ℕ} (V : Set (Fin n → k)) : dim (extend K V) = dim V := by
  let e := (BaseChangeEquations.tensorQuotientEquiv K (vanishingIdeal V)).trans
    (Ideal.quotientEquivAlgOfEq K (vanishingIdeal_extend K V).symm)
  exact (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm.trans
    (BaseChangeDimension.ringKrullDim_tensorProduct k K (coordinateRing V))

end MotivicMilnor.Section3.AlgebraicSets
