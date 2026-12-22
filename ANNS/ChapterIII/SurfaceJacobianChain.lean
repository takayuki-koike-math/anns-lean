module

public import ANNS.ChapterIII.SurfaceJacobianUnique

/-! # ANNS III.2.71–72. The chain rule for the point blowup after clearing denominators -/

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
variable [IsLocalRing A] [IsLocalRing B]

variable [IsNoetherianRing B]

/-- Chain rule in the centred chart x = s, y = st. Multiplication by s
avoids using the inverse change of variables on the exceptional line. -/
theorem chain (h : Chart f x y s t) (hc : Coeff α) (e : ∀ c, f (α c) = β c)
    (d : Partials β s t) (D : FieldDer α) (a : A) :
    s * f (D a) = (s * f (D x)) * d.dx (f a) +
      (f (D y) - t * f (D x)) * d.dy (f a) := by
  have h₁ := (AlongMap.post f D).scale s
  have h₂ := ((AlongMap.pre d.dx e).scale (s * f (D x))).sum
    ((AlongMap.pre d.dy e).scale (f (D y) - t * f (D x)))
  have hx : f x ∈ maximalIdeal B := h.first.symm ▸ h.s_mem
  have hy : f y ∈ maximalIdeal B := by
    rw [h.second]
    exact Ideal.mul_mem_right _ _ h.s_mem
  refine congrFun (h₁.unique h₂ hc h.base hx hy ?_ ?_) a
  · rw [h.first,d.xx,d.yx,mul_one,mul_zero,add_zero]
  rw [h.second,d.dx.mul,d.dy.mul,d.xx,d.xy,d.yx,d.yy]
  ring

theorem chain_divided [IsDomain B] (h : Chart f x y s t) (hc : Coeff α)
    (e : ∀ c, f (α c) = β c) (d : Partials β s t) (D : FieldDer α)
    (ha : f a = s ^ (m+1) * w) :
    f (D a) = s ^ m * (f (D x) * (((m+1 : ℕ) : B) * w + s * d.dx w) +
      (f (D y) - t * f (D x)) * d.dy w) := by
  apply mul_left_cancel₀ h.nz
  rw [chain h hc e d D,ha,d.dx.mul,d.dy.mul,d.dx.pow,d.dy.pow,d.xx,d.yx]
  ring

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
