module

public import ANNS.ChapterIII.SurfaceJacobianChain

/-! # ANNS III.2.71–72. The weak transform of the Jacobian lies in the new Jacobian ideal -/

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
variable [IsNoetherianRing B] [IsDomain B]

theorem jac_transform (h : Chart f x y s t) (hc : Coeff α)
    (e : ∀ c, f (α c) = β c) (d : Partials β s t) (ha : f a = s ^ (m+1) * w) :
    Ideal.map f (jac α a) ≤ Ideal.span {s ^ m} * jac β w := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply jac_le
  · change f a ∈ Ideal.span {s ^ m} * jac β w
    exact Ideal.mem_span_singleton_mul.mpr ⟨s*w,Ideal.mul_mem_left _ _ (equation β w),
      by rw [← mul_assoc,← pow_succ,ha]⟩
  intro D
  change f (D a) ∈ Ideal.span {s ^ m} * jac β w
  apply Ideal.mem_span_singleton_mul.mpr
  refine ⟨_,?_,(chain_divided h hc e d D ha).symm⟩
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (equation β w)) (Ideal.mul_mem_left _ _ (differential d.dx w))))
      (Ideal.mul_mem_left _ _ (differential d.dy w))

theorem weak_jac (h : Chart f x y s t) (hc : Coeff α)
    (e : ∀ c, f (α c) = β c) (d : Partials β s t) (ha : f a = s ^ (m+1) * w) :
    weak f (jac α a) s m ≤ jac β w := by
  intro b hb
  obtain ⟨v,hv,he⟩ := Ideal.mem_span_singleton_mul.mp
    (jac_transform h hc e d ha (mem_residual.mp hb))
  exact (mul_left_cancel₀ (pow_ne_zero m h.nz) he) ▸ hv

/-- A singular equation with isolated Jacobian ideal has strictly smaller
Jacobian colength at every point of the strict transform. -/
theorem jac_drop (h : Chart f x y s t) (hc : Coeff α) (hf : HasFrame α)
    (e : ∀ c, f (α c) = β c) (d : Partials β s t) (ha : f a = s ^ (m+1) * w)
    (hm : Exact a (m+1)) (hn : jac α a ≠ ⊤) (hi : maximalIdeal A ≤ (jac α a).radical) :
    maximalIdeal B ≤ (jac β w).radical ∧
      Order.coheight (jac β w) + 1 ≤ Order.coheight (jac α a) := by
  have hle := weak_jac h hc e d ha
  have ho := hm.jac_order hf
  exact ⟨(h.isolated ho hi).trans (Ideal.radical_mono hle),
    (add_le_add_left (Order.coheight_anti hle) _).trans (h.drop ho hn hi)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
