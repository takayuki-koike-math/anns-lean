module

public import ANNS.ChapterIII.SurfaceJacobianChange

/-! # ANNS III.2.71–72. The exceptional parameter does not divide a strict equation -/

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

theorem Partials.independent (d : Partials α x y) (hx : x ∈ maximalIdeal A) (n : ℕ) :
    y ^ n ∉ Ideal.span {x} := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro he
    exact (show ¬ IsUnit x from hx) (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp he))
  | succ n ih =>
    intro he
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp he
    have hm : d.dy (y ^ (n+1)) ∈ Ideal.span {x} := by
      rw [hr,d.dy.mul,d.yx,mul_zero,add_zero]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    rw [d.dy.pow,d.yy,mul_one,mul_comm] at hm
    exact ih (cancel_unit (cast_unit α n) hm)

theorem strict_coprime [IsDomain B] (h : Chart f x y s t) (hβ : HasFrame β)
    (hm : Exact a m) (he : f a = s ^ m * w) : ¬ s ∣ w := by
  obtain ⟨d⟩ := hβ.pair h.above
  intro hw
  exact d.independent h.s_mem m (h.slope_order hm.mem hm.next he
    (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton.mpr hw))

theorem strict_intersection [IsDomain B] (h : Chart f x y s t)
    (hm : Exact a m) (he : f a = s ^ m * w) :
    maximalIdeal B ≤ (Ideal.span {s,w}).radical := by
  rw [h.above]
  apply Ideal.span_le.mpr
  rintro u (rfl | hu)
  · exact Ideal.le_radical (Ideal.subset_span (by simp))
  rw [Set.mem_singleton_iff] at hu
  subst u
  exact ⟨m,h.slope_order hm.mem hm.next he
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
