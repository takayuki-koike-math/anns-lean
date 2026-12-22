module

public import ANNS.ChapterIII.SurfaceDescentDrop

/-! # ANNS III.2.71–72. Two parameters centred at a point on the exceptional line -/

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

/-- Centred parameters of the blowup at a smooth surface point. The residue
field condition allows descent of coefficients without choosing coefficient fields. -/
structure Chart (f : A →+* B) (x y : A) (s t : B) : Prop where
  base : maximalIdeal A = Ideal.span {x,y}
  above : maximalIdeal B = Ideal.span {s,t}
  first : f x = s
  second : f y = s * t
  nz : s ≠ 0
  coeff : ∀ b : B, ∃ a : A, b - f a ∈ maximalIdeal B

namespace Chart

theorem x_mem (h : Chart f x y s t) : x ∈ maximalIdeal A := by
  rw [h.base]
  exact Ideal.subset_span (by simp)

theorem y_mem (h : Chart f x y s t) : y ∈ maximalIdeal A := by
  rw [h.base]
  exact Ideal.subset_span (by simp)

theorem s_mem (h : Chart f x y s t) : s ∈ maximalIdeal B := by
  rw [h.above]
  exact Ideal.subset_span (by simp)

theorem t_mem (h : Chart f x y s t) : t ∈ maximalIdeal B := by
  rw [h.above]
  exact Ideal.subset_span (by simp)

theorem pull_max (h : Chart f x y s t) :
    Ideal.map f (maximalIdeal A) = Ideal.span {s} := by
  rw [h.base,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,h.first,h.second,
    Ideal.span_insert]
  exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

theorem pull_order (h : Chart f x y s t) (hq : Q ≤ maximalIdeal A ^ m) :
    Ideal.map f Q ≤ Ideal.span {s ^ m} := by
  have hd := Ideal.map_mono (f := f) hq
  rwa [Ideal.map_pow,h.pull_max,Ideal.span_singleton_pow] at hd

theorem divides (h : Chart f x y s t) {z : A} (hz : z ∈ maximalIdeal A ^ m) :
    s ^ m ∣ f z :=
  Ideal.mem_span_singleton.mp
    (h.pull_order (le_refl (maximalIdeal A ^ m)) (Ideal.mem_map_of_mem f hz))

theorem coordinates (h : Chart f x y s t) (b : B) :
    ∃ (a : A) (c d : B), b = f a + t * c + s * d := by
  obtain ⟨a,ha⟩ := h.coeff b
  rw [h.above] at ha
  obtain ⟨d,c,he⟩ := Ideal.mem_span_pair.mp ha
  refine ⟨a,c,d,?_⟩
  calc
    b = f a + (b - f a) := by ring
    _ = _ := by rw [← he]; ring

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
