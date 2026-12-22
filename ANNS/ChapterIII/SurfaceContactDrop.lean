module

public import ANNS.ChapterIII.SurfaceContactBoundary

/-! # ANNS III.2.71–72. Intersection with the full reduced inverse image of the boundary -/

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

omit [IsLocalRing B] in
theorem pair_total (s w v : B) :
    Ideal.span {w,s*v} ≤ boundaryPair s w v :=
  pair_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    (Ideal.mem_sup_right (Ideal.le_radical (Ideal.mem_span_singleton_self _)))

omit [IsLocalRing B] in
theorem pair_double (h : s ∣ v) :
    Ideal.span {w,v} ≤ boundaryPair s w v :=
  pair_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    (Ideal.mem_sup_right (in_boundary h))

variable [IsDomain B] {β : ℂ →+* B}

/-- When a bad intersection remains, a smooth boundary becomes singular.
For an already singular boundary the intersection number itself drops. -/
theorem boundary_drop (h : HasChart f) (hβ : HasFrame β)
    (hs : Ideal.map f (maximalIdeal A) = Ideal.span {s}) (hp : Prime s)
    (ha : a ∈ maximalIdeal A) (hn : a ∉ maximalIdeal A ^ 2)
    (hb : b ∈ maximalIdeal A) (hi : maximalIdeal A ≤ (Ideal.span {a,b}).radical)
    (he : f a = s*w) (he' : f b = s*v) (hm : maximalIdeal B ≤ Ideal.span {s,w})
    (ht : ¬ maximalIdeal B ≤ boundaryPair s w v) :
    Order.coheight (boundaryPair s w v) ≤ Order.coheight (Ideal.span {a,b}) ∧
    (b ∈ maximalIdeal A ^ 2 →
      Order.coheight (boundaryPair s w v) + 1 ≤ Order.coheight (Ideal.span {a,b})) ∧
    (b ∉ maximalIdeal A ^ 2 → (Ideal.span {s*v}).radical ≤ maximalIdeal B ^ 2) := by
  have hd := drop_pair h hs ha hn hb hi he he'
  have h₁ := add_line (show maximalIdeal B ≤ Ideal.span {w,s} by rwa [Set.pair_comm]) v
  refine ⟨(Order.coheight_anti (pair_total s w v)).trans (h₁.trans hd),?_,?_⟩
  · intro hb'
    exact (add_le_add_left (Order.coheight_anti
      (pair_double (divides_extra hs hp.ne_zero he' hb'))) _).trans hd
  intro hb'
  exact boundary_square hp (linear_boundary h hβ hs hb hb' he') hm ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
