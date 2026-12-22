module

public import ANNS.ChapterIII.SurfaceDescentPeel

/-! # ANNS III.2.71–72. Bounding the order on the exceptional line by the original order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {n m k : ℕ}
    {Q : Ideal A} {J : Ideal B}
variable {f : A →+* B} {u s t : B} {x y : A}
variable [IsLocalRing A] [IsLocalRing B]

namespace Chart

/-- A unit constant term has no zero at the centre of this chart. -/
theorem unit_constant (h : Chart f x y s t) {c : A} {w : B}
    (hc : c ∉ maximalIdeal A) (hw : f c + t * w ∈ J) : J = ⊤ := by
  by_contra hn
  have hu : IsUnit c := by
    by_contra h'
    exact hc h'
  have hm := (maximalIdeal B).sub_mem (le_maximalIdeal hn hw)
    ((maximalIdeal B).mul_mem_right w h.t_mem)
  rw [add_sub_cancel_right] at hm
  exact (show ¬ IsUnit (f c) from hm) (hu.map f)

variable [IsDomain B]

/-- Evaluate a form of exact order m along y = x t and divide by s^m.
The image modulo s divides t^m in the local ring of the exceptional line. -/
theorem slope_order (h : Chart f x y s t) {z : A} {w : B}
    (hz : z ∈ maximalIdeal A ^ m) (hn : z ∉ maximalIdeal A ^ (m + 1))
    (he : f z = s ^ m * w) (hs : s ∈ J) (hw : w ∈ J) : t ^ m ∈ J := by
  induction m generalizing z w J with
  | zero =>
    rw [pow_one] at hn
    rw [pow_zero,one_mul] at he
    rw [h.unit_constant (J := J) (w := 0) hn (by simpa only [he,mul_zero,add_zero] using hw)]
    trivial
  | succ m ih =>
    obtain ⟨c,d,hd,hd'⟩ := h.peel hz
    obtain ⟨v,hv⟩ := h.divides hd
    have hw' : f c + t * v ∈ J := by
      have he' : w = f c + t * v := by
        apply mul_left_cancel₀ (pow_ne_zero (m + 1) h.nz)
        rw [← he,hd',map_add,map_mul,map_pow,h.first,map_mul,h.second,hv]
        ring
      rwa [he'] at hw
    by_cases hc : c ∈ maximalIdeal A
    · have hfc : f c ∈ J := by
        have hfc := Ideal.mem_map_of_mem f hc
        rw [h.pull_max] at hfc
        exact (Ideal.span_singleton_le_iff_mem J).mpr hs hfc
      have hv' : v ∈ residual J t := by
        apply mem_residual.mpr
        simpa only [add_sub_cancel_left] using J.sub_mem hw' hfc
      rw [pow_succ']
      exact mem_residual.mp (ih hd (h.remainder_order hd' hc hn) hv
        (mem_residual.mpr (J.mul_mem_left t hs)) hv')
    · rw [h.unit_constant hc hw']
      trivial

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
