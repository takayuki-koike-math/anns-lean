module

public import ANNS.ChapterIII.SurfaceJacobianTransform

/-! # ANNS III.2.71–72. Changing the two local parameters -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}

namespace FieldDer

def linear (D E : FieldDer α) (a b : A) : FieldDer α where
  op :=
    { toFun := fun u => a * D u + b * E u
      map_zero' := by simp [D.zero,E.zero]
      map_add' := by
        intro u v
        simp only [FieldDer.add]
        ring }
  leibniz := by
    intro u v
    change a * D (u*v) + b * E (u*v) =
      u * (a * D v + b * E v) + v * (a * D u + b * E u)
    rw [D.mul,E.mul]
    ring
  constant := by
    intro c
    change a * D (α c) + b * E (α c) = 0
    rw [D.constant,E.constant,mul_zero,mul_zero,add_zero]

theorem linear_apply (D E : FieldDer α) (a b u : A) :
    (linear D E a b) u = a * D u + b * E u := rfl

end FieldDer

namespace Partials

variable {u v : A} (d : Partials α u v)

def det (x y : A) : A := d.dx x * d.dy y - d.dy x * d.dx y

theorem of_unit (h : IsUnit (d.det x y)) : Nonempty (Partials α x y) := by
  obtain ⟨r,hr⟩ := h.exists_right_inv
  let X := FieldDer.linear d.dx d.dy (r * d.dy y) (-(r * d.dx y))
  let Y := FieldDer.linear d.dx d.dy (-(r * d.dy x)) (r * d.dx x)
  refine ⟨X,Y,?_,?_,?_,?_⟩
  · rw [← hr]
    simp only [X,FieldDer.linear_apply,det]
    ring
  · simp only [X,FieldDer.linear_apply]
    ring
  · simp only [Y,FieldDer.linear_apply]
    ring
  · rw [← hr]
    simp only [Y,FieldDer.linear_apply,det]
    ring

end Partials

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
