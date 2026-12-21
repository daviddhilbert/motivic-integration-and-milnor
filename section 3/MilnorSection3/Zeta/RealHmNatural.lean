import MilnorSection3.Zeta.RealHm
import «section 8».PuiseuxPolynomials

/-!
# Section 3 · Laurent evaluation and the natural subrings

The integer exponents embed the Laurent polynomial ring in the Puiseux polynomial ring.
Equation (3.10) evaluates the Laurent variable at the chosen unit representing `[𝔸]`.
The natural subrings of the measured bounded RV ring are the preimages of these Laurent
polynomials under `h_m`, and their intersection is the ring of Remark 3.14.
-/

set_option autoImplicit false

noncomputable section

open LaurentPolynomial
open DiamondIntegral.Section8
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "P" => closedRealLaurentKummerGround.toPaperGround

variable {R : Type*} [CommRing R]

/-- Equation (3.10).

The coefficient ring `R` is already localized for this purpose. The input `L : Rˣ` represents
the image of `[𝔸]` as a unit. -/
def eta (L : Rˣ) : R[T;T⁻¹] →+* R := PuiseuxPolynomial.eta L

/-- Equation (3.10).

In the arbitrary target `R`, the assumption `hL` identifies the chosen unit `L` with the
image of the reduced RES affine-line class. -/
theorem eta_T (θ : ReducedRESRing P →+* R) (L : Rˣ)
    (hL : (L : R) = θ (Retraction.reducedRESAffineClass P)) :
    eta L (LaurentPolynomial.T 1) = θ (Retraction.reducedRESAffineClass P) := by
  rw [eta, PuiseuxPolynomial.eta, LaurentPolynomial.eval₂_T, zpow_one, hL]

/-- Use the Laurent subring of the arbitrary coefficient ring `R` in place of the localized
equivariant variety ring. -/
abbrev naturalRing (θ : ReducedRESRing P →+* R) (m : ℕ+) : Subring (MeasuredBoundedRVRing P) :=
  PuiseuxPolynomial.natural (hm θ m)

/-- The natural-subring condition identifies each image under `h_m` with a unique Laurent
polynomial. The ring `R` and the unit `L` play the roles of the localized target and `[𝔸]`. -/
def etaHm (θ : ReducedRESRing P →+* R) (m : ℕ+) (L : Rˣ) : naturalRing θ m →+* R :=
  PuiseuxPolynomial.etaNatural (hm θ m) L

namespace RealHmNatural

/-- Evaluation on the natural subring agrees with Laurent evaluation of its unique preimage. -/
theorem etaHm_apply_ofLaurent (θ : ReducedRESRing P →+* R) (m : ℕ+) (L : Rˣ)
    (x : naturalRing θ m) (a : R[T;T⁻¹]) (hx : hm θ m x = PuiseuxPolynomial.ofLaurent R a) :
    etaHm θ m L x = eta L a := by
  rw [etaHm, PuiseuxPolynomial.etaNatural_apply, hx, PuiseuxPolynomial.integerPart_ofLaurent, eta]

end RealHmNatural

/-- **Remark 3.14**: the intersection `⨅ m : ℕ+, naturalRing θ m` inside `MeasuredBoundedRVRing P`,
capturing measured bounded RV classes whose `hm θ m`-image has integral-power `T`-exponents for
every positive integer `m : ℕ+`. -/
def naturalRingAll (θ : ReducedRESRing P →+* R) : Subring (MeasuredBoundedRVRing P) :=
  ⨅ m : ℕ+, naturalRing θ m

end MotivicMilnor.Section3
