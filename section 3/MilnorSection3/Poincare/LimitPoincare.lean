import MilnorSection3.Poincare.PuiseuxVarietyTrace
import MilnorSection3.Poincare.RealPuiseuxClosed
import MilnorSection3.Theta.Volumes

/-!
# Section 3.5 · Virtual Poincaré polynomials of Puiseux varieties

The two polynomial realizations before Remark 3.25 use the same source, the
Grothendieck ring of real Puiseux varieties defined over the real Laurent series
field. The limit realization uses motivic volume followed by the real virtual
Poincaré polynomial. The other realization forgets the field of definition and
uses the virtual Poincaré polynomial over the real Puiseux field.

For Remark 3.25 the geometric volume inverts the affine-line class. The
normalization of this class by `u` gives an extension to Laurent polynomials.
-/

set_option autoImplicit false

noncomputable section

open scoped MotivicMilnor.Section3.RealPuiseuxClosed

namespace MotivicMilnor.Section3

/-- **§3.5, before Remark 3.25**. The limit virtual Poincaré polynomial `β^lim` first
takes the valued-field trace class of a real Puiseux variety defined over `ℝ((t))`,
then applies bounded motivic volume and the real virtual Poincaré polynomial. The
source uses affine constructible presentations, and `h` supplies the realization
from Remark 3.11. -/
def betaLim (h : McCroryParusinskiTheorem) : PuiseuxVariety.KPuiseux →+* Polynomial ℤ :=
  (beta h).comp (VolPuR.comp PuiseuxVariety.vfTraceHom)

/-- **§3.5, before Remark 3.25**. The realization `β^puR` forgets the real Laurent
series field of definition and applies the virtual Poincaré polynomial over `puR`.
The named real-point comparison identifies the constructible presentation with the
quotient presentation used by Theorem 3.23. -/
def betaPuR (hpoints : PuiseuxVariety.RealPointComparison RealPuiseux)
    (h : Theorem323Hypothesis RealPuiseux) : PuiseuxVariety.KPuiseux →+* Polynomial ℤ :=
  (betaR h).comp (PuiseuxVariety.forget hpoints)

/-- **Remark 3.25**. The real virtual Poincaré polynomial extends across inversion of
the affine-line class. The affine-line normalization is an explicit hypothesis `hA`,
and the target is Mathlib's ring of Laurent polynomials over `ℤ`. -/
def betaAffineLoc (h : McCroryParusinskiTheorem)
    (hA : beta h krVarAffineClass = Polynomial.X) : KRVarAffineLoc →+* LaurentPolynomial ℤ :=
  IsLocalization.Away.lift krVarAffineClass (g := Polynomial.toLaurent.comp (beta h)) (by
    rw [RingHom.comp_apply, hA, Polynomial.toLaurent_X]
    exact LaurentPolynomial.isUnit_T 1)

/-- **Remark 3.25**, extension property. On an unlocalized real class the Laurent
realization specializes to the ordinary virtual Poincaré polynomial included in
the Laurent polynomial ring. -/
@[simp]
theorem betaAffineLoc_algebraMap (h : McCroryParusinskiTheorem)
    (hA : beta h krVarAffineClass = Polynomial.X) (x : KRVar) :
    betaAffineLoc h hA (algebraMap KRVar KRVarAffineLoc x) = Polynomial.toLaurent (beta h x) :=
  IsLocalization.Away.lift_eq _ _ x

/-- **Remark 3.25**, inverse affine-line normalization. The element `T (-1)` of
`LaurentPolynomial ℤ` represents `u⁻¹`. -/
@[simp]
theorem betaAffineLoc_inv (h : McCroryParusinskiTheorem)
    (hA : beta h krVarAffineClass = Polynomial.X) :
    betaAffineLoc h hA krVarAffineInv = LaurentPolynomial.T (-1) := by
  have hprod := congrArg (betaAffineLoc h hA) krVarAffineClass_mul_inv
  rw [map_mul, map_one, betaAffineLoc_algebraMap, hA, Polynomial.toLaurent_X] at hprod
  have hcancel : LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 =
      (1 : LaurentPolynomial ℤ) := by
    rw [← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  calc
    betaAffineLoc h hA krVarAffineInv =
        (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) * betaAffineLoc h hA krVarAffineInv := by
          rw [hcancel, one_mul]
    _ = LaurentPolynomial.T (-1) := by rw [mul_assoc, hprod, mul_one]

/-- **Remark 3.25**. The geometric limit virtual Poincaré polynomial `β^lim_g` takes
the valued-field trace class, applies geometric motivic volume, and realizes the
result in the Laurent polynomial ring. `VolPuRG` uses `𝔼_g` in the reduced residue
ring with the affine line inverted, then realizes it in `KRVarAffineLoc`. The last
map uses the affine-line normalization `hA`. -/
def betaLimG (h : McCroryParusinskiTheorem)
    (hA : beta h krVarAffineClass = Polynomial.X) : PuiseuxVariety.KPuiseux →+* LaurentPolynomial ℤ :=
  (betaAffineLoc h hA).comp (VolPuRG.comp PuiseuxVariety.vfTraceHom)

end MotivicMilnor.Section3
