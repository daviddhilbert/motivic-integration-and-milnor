import MilnorSection3.Poincare.LimitPoincare
import MilnorSection3.Poincare.SmoothProjectiveConstruction

/-!
# Section 3.5 · Limit realizations over the complex and the real numbers

The limit homomorphism `β^lim` of Section 3.5 is the composition of the motivic volume with a
realization of varieties over the residue field. This file records the same construction for an
arbitrary realization, on both sides:

* `complexLimitRealization h`, for a ring homomorphism `h` out of the Grothendieck ring of complex
  varieties. For the Hodge–Deligne polynomial this is the map that Remark 3.25 compares with limit
  mixed Hodge structures;
* `realLimitRealization b`, for a ring homomorphism `b` out of the Grothendieck ring of real varieties.
  For the virtual Poincaré polynomial this is `β^lim`.

For a set defined over `ℝ((t))` in the algebraically closed ambient field, the two are read off one class
in the Grothendieck ring of varieties over `ℝ`, namely the motivic volume with its rotation action
forgotten (`limitClass`): the complex construction extends the scalars of this class to `ℂ`, and the real
construction, applied to the trace of the set on the real Puiseux series, takes its real points. The
trace does not determine the set, so `realLimitRealization` does not factor through `limitClass`. On a
smooth projective variety with constant coefficients, both return the realization of the variety itself.

The comparison theorem quoted in the first paragraph of Remark 3.25 is about the limit mixed Hodge
structure of a variety. Mathlib has no mixed Hodge structures, so that theorem is not stated here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical CategoryTheory
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section4.ResiduePurity
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

variable {A : Type*} [CommRing A]

/-- The motivic volume over `ℝ((t))`, with the action of the profinite roots of unity forgotten, as a
class in the Grothendieck ring of varieties over `ℝ`. -/
def limitClass :
    GammaGroundVFGrothendieckRing closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ →+* KVarR :=
  Phi.comp VolDelta

/-- The limit realization over `ℂ` attached to a realization `h` of complex varieties: the motivic
volume, with its real structure and its rotation action forgotten, followed by `h`. -/
def complexLimitRealization (h : KVarC →+* A) :
    GammaGroundVFGrothendieckRing closedRealLaurentKummerGround.hc
      closedRealLaurentKummerGround.B_Γ →+* A :=
  h.comp ((forgetRealForm.comp forgetRotation).comp VolDelta)

/-- The limit realization over `ℝ` attached to a realization `b` of real varieties: the real motivic
volume of the trace on the real Puiseux series, followed by `b`. -/
def realLimitRealization (b : KRVar →+* A) : PuiseuxVariety.KPuiseux →+* A :=
  b.comp (VolPuR.comp PuiseuxVariety.vfTraceHom)

/-- For the virtual Poincaré polynomial, the real limit realization is `β^lim`. -/
theorem realLimitRealization_beta (h : McCroryParusinskiTheorem) :
    realLimitRealization (beta h) = betaLim h :=
  rfl

/-- The complex limit realization is `h` of the scalar extension to `ℂ` of the limit class. -/
theorem complexLimitRealization_eq (h : KVarC →+* A) :
    complexLimitRealization h = (h.comp scalarExtension).comp limitClass := by
  have hforget : forgetRealForm.comp forgetRotation = scalarExtension.comp Phi := by
    rw [Variety.DihedralForgetful.forgetRealForm_comp_forgetRotation, diagram_3_5_right]
  rw [complexLimitRealization, limitClass, hforget]
  rfl

/-- The real motivic volume of a trace, followed by `b`, is `b` of the real points of the limit
class. -/
theorem realVolume_eq_limitClass (b : KRVar →+* A) :
    b.comp (VolPuR.comp (vfTraceRingHom closedRealPuiseuxHenselianSubstructure)) =
      (b.comp XiR).comp limitClass := by
  rw [volume_trace_square, VolReal_eq_Xi_comp_VolDelta, diagram_3_5_real]
  rfl

/-- The limit class of a smooth projective variety over `ℝ`, viewed over the Laurent series field with
constant coefficients, is the class of the variety. -/
theorem limitClass_constant (X : SmoothProjectiveRealVariety) :
    limitClass (nativeVFClass (PuiseuxVarietyTrace.formulaObject
      (Corollary327.puiseuxObject X.X).formula)) = Variety.cls X.X := by
  rw [limitClass, RingHom.comp_apply, (lemma_3_26' X).1, ← trivialRotation_cls]
  exact DFunLike.congr_fun Phi_trivialRotation (Variety.cls X.X)

/-- The complex limit realization of a smooth projective variety with constant coefficients is the
realization of its complexification. -/
theorem complexLimitRealization_constant (h : KVarC →+* A) (X : SmoothProjectiveRealVariety) :
    complexLimitRealization h (nativeVFClass (PuiseuxVarietyTrace.formulaObject
      (Corollary327.puiseuxObject X.X).formula)) =
      h (Variety.cls (Variety.ofComplex (complexify X.X).X)) := by
  rw [complexLimitRealization_eq, RingHom.comp_apply, limitClass_constant, RingHom.comp_apply,
    scalarExtension_cls]

/-- The real limit realization of a smooth projective variety with constant coefficients is the
realization of the variety. -/
theorem realLimitRealization_constant (b : KRVar →+* A) (X : SmoothProjectiveRealVariety) :
    realLimitRealization b (PuiseuxVariety.cls (Corollary327.puiseuxObject X.X)) =
      b (RealVariety.cls X.X) := by
  rw [realLimitRealization, RingHom.comp_apply, RingHom.comp_apply, lemma_3_26_real_points']

end MotivicMilnor.Section3
