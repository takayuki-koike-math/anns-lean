module

public import ANNS.ChapterIII.SurfaceJacobianBasis

/-! # ANNS III.2.71–72. Any generating pair supports a dual frame -/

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

namespace Partials

variable {u v : A} (d : Partials α u v)

theorem residue_linear (D : FieldDer α) {a b : A} (he : a * x + b * y = u)
    (hx : x ∈ maximalIdeal A) (hy : y ∈ maximalIdeal A) :
    residue A (D u) = residue A a * residue A (D x) + residue A b * residue A (D y) := by
  rw [← he,D.add,D.mul,D.mul]
  simp only [map_mul,map_add,(residue_eq_zero_iff _).mpr hx,
    (residue_eq_zero_iff _).mpr hy,zero_mul,add_zero]

theorem det_unit (hu : u ∈ maximalIdeal A) (hv : v ∈ maximalIdeal A)
    (hg : maximalIdeal A = Ideal.span {x,y}) : IsUnit (d.det x y) := by
  have hx : x ∈ maximalIdeal A := by rw [hg]; exact Ideal.subset_span (by simp)
  have hy : y ∈ maximalIdeal A := by rw [hg]; exact Ideal.subset_span (by simp)
  rw [hg] at hu hv
  obtain ⟨a,b,ha⟩ := Ideal.mem_span_pair.mp hu
  obtain ⟨c,e,hc⟩ := Ideal.mem_span_pair.mp hv
  have h : (residue A a * residue A e - residue A b * residue A c) * residue A (d.det x y) =
      residue A (d.dx u) * residue A (d.dy v) - residue A (d.dy u) * residue A (d.dx v) := by
    rw [residue_linear d.dx ha hx hy,residue_linear d.dy hc hx hy,
      residue_linear d.dy ha hx hy,residue_linear d.dx hc hx hy]
    simp only [det,map_sub,map_mul]
    ring
  by_contra hn
  have hz := (residue_eq_zero_iff _).mpr (show d.det x y ∈ maximalIdeal A from hn)
  rw [hz,mul_zero,d.xx,d.xy,d.yx,d.yy,map_one,map_zero,mul_one,mul_zero,sub_zero] at h
  exact zero_ne_one h

end Partials

theorem HasFrame.pair (hf : HasFrame α) (hg : maximalIdeal A = Ideal.span {x,y}) :
    Nonempty (Partials α x y) := by
  obtain ⟨u,v,he,⟨d⟩⟩ := hf
  apply d.of_unit
  apply d.det_unit _ _ hg <;> rw [he] <;> exact Ideal.subset_span (by simp)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
