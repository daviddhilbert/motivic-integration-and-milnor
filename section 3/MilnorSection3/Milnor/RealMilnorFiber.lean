import MilnorSection3.Theta.Volumes
import MilnorSection3.Variety.VirtualPoincare
import MilnorSection3.Zeta.MilnorClassComparison

/-!
# The real nonarchimedean Milnor fiber and its geometric volume

The real Puiseux trace of the Milnor fiber computes the unlocalized positive motivic
Milnor class. Geometric retraction changes the volume by the inverse affine-line
class to the power of the germ dimension.
-/

set_option autoImplicit false

noncomputable section

open Algebra.GrothendieckAddGroup
open DiamondIntegral.Section3
open DiamondIntegral.Section7
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

local notation "A₀" => DiamondIntegral.Section8.Closed.ambient
local notation "P₀" => closedRealLaurentKummerGround.toPaperGround
local notation "M₀" => closedRealPuiseuxHenselianSubstructure

namespace RealMilnorFiber

/-- The underlying object of the Milnor fiber after forgetting its volume form. -/
def ordinaryObject (C : GermChart) (hC : C.EtaleAtOrigin) :
    GammaGroundFiniteVFObject (P₀).hc (P₀).B_Γ :=
  Remark728.forgetVF (P₀).hc (P₀).context (milnorVFObject A₀ C hC)

/-- The class of the underlying Milnor fiber in `K VF_*`. -/
def ordinaryClass (C : GermChart) (hC : C.EtaleAtOrigin) :
    GammaGroundVFGrothendieckRing (P₀).hc (P₀).B_Γ :=
  of (gammaGroundVFSemiringClass (ordinaryObject C hC))

theorem ordinaryClass_eq_forget (C : GermChart) (hC : C.EtaleAtOrigin) :
    ordinaryClass C hC = forgetDiamondToVF P₀ (diamondKVFClass P₀ (milnorVFObject A₀ C hC)) :=
  (forgetDiamondToVF_class P₀ (milnorVFObject A₀ C hC)).symm

theorem boundedVolume_eq_positiveClass (C : GermChart) (hC : C.EtaleAtOrigin) :
    VolReal (ordinaryClass C hC) = positiveMotivicMilnorClass C hC := by
  rw [ordinaryClass_eq_forget]
  rfl

theorem xiAffineLoc_inv : XiAffineLoc dihedralAffineInv = krVarAffineInv := by
  have h := congrArg XiAffineLoc dihedralAffineClass_mul_inv
  rw [map_mul, map_one, XiAffineLoc_algebraMap] at h
  change algebraMap KRVar KRVarAffineLoc krVarAffineClass * XiAffineLoc dihedralAffineInv = 1 at h
  calc
    XiAffineLoc dihedralAffineInv =
        krVarAffineInv * (algebraMap KRVar KRVarAffineLoc krVarAffineClass *
          XiAffineLoc dihedralAffineInv) := by
      rw [← mul_assoc, mul_comm krVarAffineInv, krVarAffineClass_mul_inv, one_mul]
    _ = krVarAffineInv := by rw [h, mul_one]

/-- The localized real affine-line class as a unit, used for integer exponents. -/
def affineUnit : KRVarAffineLocˣ where
  val := algebraMap KRVar KRVarAffineLoc krVarAffineClass
  inv := krVarAffineInv
  val_inv := krVarAffineClass_mul_inv
  inv_val := by
    rw [mul_comm]
    exact krVarAffineClass_mul_inv

theorem affineUnit_pow_one_sub (d : ℕ) :
    (↑(affineUnit ^ (1 - (d : ℤ))) : KRVarAffineLoc) =
      krVarAffineInv ^ d * algebraMap KRVar KRVarAffineLoc krVarAffineClass := by
  rw [sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast, ← inv_pow]
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  change algebraMap KRVar KRVarAffineLoc krVarAffineClass * krVarAffineInv ^ d = _
  exact mul_comm _ _

end RealMilnorFiber

/-- Remark 3.20 constructs the real nonarchimedean Milnor fiber `𝒳¹` from the `puR`-rational
points of `𝒳`. The Lean object is the trace of the fiber in an étale chart, with no RV labels. -/
def realMilnorVFObject (C : GermChart) (hC : C.EtaleAtOrigin) : TraceVFObj M₀ :=
  (M₀).vfTraceObj (RealMilnorFiber.ordinaryObject C hC)

/-- Remark 3.20 identifies `𝒳¹` with the points of `𝒳` whose chart coordinates lie in `puR`.
The empty tuple in the second coordinate is the encoding of zero RV labels. -/
theorem realMilnorVFObject_carrier (C : GermChart) (hC : C.EtaleAtOrigin) :
    (realMilnorVFObject C hC).carrier =
      {x | x.1 ∈ milnorVFSet A₀ C ∧ ∀ i, x.1 i ∈ ambientRealPuiseuxSubfield A₀} := by
  ext x
  change (x ∈ milnorSetReal A₀ C ∧ (∀ i, (x.1 i).val ∈ (M₀).sub) ∧
      (∀ j : Fin 0, (x.2 j).val ∈ (M₀).sub)) ↔
    x.1 ∈ milnorVFSet A₀ C ∧ ∀ i, x.1 i ∈ ambientRealPuiseuxSubfield A₀
  have hchart : x ∈ milnorSetReal A₀ C ↔ x.1 ∈ milnorVFSet A₀ C := by
    change x ∈ milnorSetReal A₀ C ↔ (x.1, Fin.elim0) ∈ milnorSetReal A₀ C
    have hzero : x.2 = Fin.elim0 := funext fun i => i.elim0
    rw [show (x.1, Fin.elim0) = x from Prod.ext rfl hzero.symm]
    rfl
  constructor
  · rintro ⟨hx, hcoords, _⟩
    exact ⟨hchart.mp hx, fun i => ((M₀).fieldBase.mem_iff _).mpr (hcoords i)⟩
  · rintro ⟨hx, hcoords⟩
    exact ⟨hchart.mpr hx, fun i => ((M₀).fieldBase.mem_iff _).mp (hcoords i), fun j => j.elim0⟩

/-- Remark 3.20 computes `𝒮¹` as the Puiseux volume of the real nonarchimedean Milnor fiber.
The equality takes place in `K RVar`, before inverting the affine-line class. -/
theorem remark_3_20 (C : GermChart) (hC : C.EtaleAtOrigin) :
    positiveMotivicMilnorClass C hC =
      VolPuR (of (traceVFSemiringClass (realMilnorVFObject C hC))) := by
  have h := RingHom.congr_fun volume_trace_square (RealMilnorFiber.ordinaryClass C hC)
  change VolPuR (vfTraceRingHom M₀ (of (gammaGroundVFSemiringClass
    (RealMilnorFiber.ordinaryObject C hC)))) = VolReal (RealMilnorFiber.ordinaryClass C hC) at h
  rw [vfTraceRingHom_of, vfTraceHom_class, RealMilnorFiber.boundedVolume_eq_positiveClass] at h
  exact h.symm

/-- Remark 3.21 relates the geometric and bounded volumes of the Milnor fiber by the
factor `[𝔸]^{-d}`. Lean uses the chart dimension `C.dim`, which equals the germ dimension
for a certified chart, and maps the bounded volume into the affine-line localization. -/
theorem remark_3_21_geometricVolume (C : GermChart) (hC : C.EtaleAtOrigin) :
    VolRealG (RealMilnorFiber.ordinaryClass C hC) =
      algebraMap KRVar KRVarAffineLoc (VolReal (RealMilnorFiber.ordinaryClass C hC)) *
        krVarAffineInv ^ C.dim := by
  rw [RealMilnorFiber.ordinaryClass_eq_forget]
  have h := congrArg (fun x => XiAffineLoc (ThetaAffineLoc x))
    (remark_2_8_diamondVFObject P₀ (milnorVFObject A₀ C hC))
  simp only [map_mul, map_pow, ThetaAffineLoc_algebraMap, ThetaAffineLoc_inv,
    XiAffineLoc_algebraMap, RealMilnorFiber.xiAffineLoc_inv] at h
  set_option maxRecDepth 2048 in exact h

/-- Remark 3.21 gives the factor `[𝔸]^{-d}` for a smooth germ of dimension `d`.
A certificate identifies the chart presenting its fiber and its dimension. -/
theorem remark_3_21_geometricVolume_ofGerm (g : SmoothGerm) {C : GermChart}
    (hP : PresentsGerm g C) :
    VolRealG (RealMilnorFiber.ordinaryClass C hP.etaleAtOrigin) =
      algebraMap KRVar KRVarAffineLoc
        (VolReal (RealMilnorFiber.ordinaryClass C hP.etaleAtOrigin)) * krVarAffineInv ^ g.dim := by
  simpa only [hP.dim_eq] using remark_3_21_geometricVolume C hP.etaleAtOrigin

/-- Remark 3.21 for the class `𝒮¹`: the geometric volume of the Milnor fiber times `[𝔸]` is
`𝒮¹ [𝔸]^{1-d}`, for a smooth germ of dimension `d` presented by a certified chart. The class `𝒮¹`
is mapped into the affine-line localization. -/
theorem remark_3_21 (g : SmoothGerm) {C : GermChart} (hP : PresentsGerm g C) :
    VolRealG (RealMilnorFiber.ordinaryClass C hP.etaleAtOrigin) *
        algebraMap KRVar KRVarAffineLoc krVarAffineClass =
      algebraMap KRVar KRVarAffineLoc (positiveMotivicMilnorClass C hP.etaleAtOrigin) *
        (↑(RealMilnorFiber.affineUnit ^ (1 - (g.dim : ℤ))) : KRVarAffineLoc) := by
  rw [remark_3_21_geometricVolume_ofGerm g hP, RealMilnorFiber.boundedVolume_eq_positiveClass,
    RealMilnorFiber.affineUnit_pow_one_sub, mul_assoc]

end MotivicMilnor.Section3
