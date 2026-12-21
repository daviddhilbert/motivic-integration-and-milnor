import MilnorSection3.Poincare.BaseChangeGeometry

/-!
# Extension of scalars on the Grothendieck ring of varieties

Remark 3.24 compares the virtual Poincaré polynomial before and after extending the ground
field. The map on ordinary Grothendieck rings sends a variety class to the class of its reduced
base change. The construction uses the scissors and product presentation and works over any
field extension, including the characteristic-zero extensions of the paper.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicMilnor.Section3.Variety

variable {k : Type} [Field k] (L : Type) [Field L] [Algebra k L]

namespace BaseChange

/-- The class of the reduced base change respects the defining relations of `Variety.K`. -/
def invariant : Invariant k (K L) where
  toFun X := cls (baseChange L X)
  iso e := cls_iso (baseChangeIso L e)
  empty := (cls_iso (baseChangeEmptyIso (k := k) L)).trans (cls_emptyObject L)
  unit := (cls_iso (baseChangePointIso (k := k) L)).trans (cls_pointObject L)
  product X Y := (cls_iso (baseChangeProductIso L X Y)).trans (cls_product _ _)
  scissor h := cls_scissor (baseChange_closedOpen L h)

end BaseChange

/-- The scalar-extension map underlying **Remark 3.24**, at the level of Grothendieck rings
of varieties. The extension is represented by an algebra structure and the geometric base
change is taken with its reduced scheme structure. -/
def baseChangeHom : K k →+* K L :=
  lift (BaseChange.invariant (k := k) L)

/-- On a variety generator, the scalar-extension map underlying **Remark 3.24** returns the
class of the reduced base change. -/
@[simp]
theorem baseChangeHom_cls (X : Object k) :
    baseChangeHom L (cls X) = cls (baseChange L X) :=
  lift_cls (BaseChange.invariant L) X

end MotivicMilnor.Section3.Variety
