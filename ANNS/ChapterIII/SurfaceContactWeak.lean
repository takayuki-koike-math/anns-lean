module

public import ANNS.ChapterIII.SurfaceContactPair

/-! # ANNS III.2.71–72. The divided pair has strictly smaller colength -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {a b x y z : A} {s t v w u : B}
  {f : A →+* B} {J K : Ideal A} {m n k : ℕ}
variable [IsLocalRing A] [IsLocalRing B]

omit [IsLocalRing A] [IsLocalRing B] in
theorem map_pair (ha : f a = s*w) (hb : f b = s*v) :
    Ideal.map f (Ideal.span {a,b}) ≤ Ideal.span {s} * Ideal.span {w,v} := by
  rw [Ideal.map_span,image_insert_eq,image_singleton,ha,hb]
  exact pair_le (Ideal.mem_span_singleton_mul.mpr ⟨w,pair_left _ _,rfl⟩)
    (Ideal.mem_span_singleton_mul.mpr ⟨v,pair_right _ _,rfl⟩)

theorem pair_order (ha : a ∈ maximalIdeal A) (hn : a ∉ maximalIdeal A ^ 2)
    (hb : b ∈ maximalIdeal A) : HasOrder (Ideal.span {a,b}) 1 :=
  ⟨by rw [pow_one]; exact pair_le ha hb,fun e => hn (e (pair_left _ _))⟩

theorem drop_pair [IsDomain B] (h : HasChart f)
    (hs : Ideal.map f (maximalIdeal A) = Ideal.span {s})
    (ha : a ∈ maximalIdeal A) (hn : a ∉ maximalIdeal A ^ 2)
    (hb : b ∈ maximalIdeal A) (hi : maximalIdeal A ≤ (Ideal.span {a,b}).radical)
    (he : f a = s*w) (he' : f b = s*v) :
    Order.coheight (Ideal.span {w,v}) + 1 ≤ Order.coheight (Ideal.span {a,b}) := by
  obtain ⟨x,y,u,t,c⟩ := h
  have hl := map_pair he he'
  rw [← hs,c.pull_max] at hl
  have hw : weak f (Ideal.span {a,b}) u 1 ≤ Ideal.span {w,v} := by
    intro r hr
    have hm := mem_residual.mp hr
    rw [pow_one] at hm
    obtain ⟨d,hd,heq⟩ := Ideal.mem_span_singleton_mul.mp (hl hm)
    exact (mul_left_cancel₀ c.nz heq) ▸ hd
  have ht : Ideal.span {a,b} ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (pair_le ha hb)
  exact (add_le_add_left (Order.coheight_anti hw) _).trans
    (c.drop (pair_order ha hn hb) ht hi)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
