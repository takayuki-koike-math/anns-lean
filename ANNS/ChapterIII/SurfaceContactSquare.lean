module

public import ANNS.ChapterIII.SurfaceContactWeak

/-! # ANNS III.2.71–72. Detecting linear boundary equations by exceptional divisibility -/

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

variable {β : ℂ →+* B}

omit [IsLocalRing B] in
theorem divides_first (hs : Ideal.map f (maximalIdeal A) = Ideal.span {s})
    (hb : b ∈ maximalIdeal A) : s ∣ f b :=
  Ideal.mem_span_singleton.mp (hs.le (Ideal.mem_map_of_mem _ hb))

omit [IsLocalRing B] in
theorem divides_extra [IsDomain B] (hs : Ideal.map f (maximalIdeal A) = Ideal.span {s})
    (hn : s ≠ 0) (he : f b = s*v) (hb : b ∈ maximalIdeal A ^ 2) : s ∣ v := by
  have hm := Ideal.mem_map_of_mem f hb
  rw [Ideal.map_pow,hs,Ideal.span_singleton_pow,he] at hm
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hm
  rw [pow_two,mul_assoc] at hr
  exact ⟨r,mul_left_cancel₀ hn hr⟩

theorem linear_boundary [IsDomain B] (h : HasChart f) (hβ : HasFrame β)
    (hs : Ideal.map f (maximalIdeal A) = Ideal.span {s})
    (hb : b ∈ maximalIdeal A) (hn : b ∉ maximalIdeal A ^ 2)
    (he : f b = s*v) : ¬ s ∣ v := by
  obtain ⟨x,y,u,t,c⟩ := h
  intro hv
  have hm : f b ∈ Ideal.span {s} ^ 2 := by
    rw [pow_two,he]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton.mpr hv)
  rw [← hs,c.pull_max,Ideal.span_singleton_pow] at hm
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hm
  have hb' : Exact b 1 := ⟨by rwa [pow_one],hn⟩
  rw [pow_two,mul_assoc] at hr
  exact strict_coprime c hβ hb' (w := u*r) (by rwa [pow_one]) (dvd_mul_right _ _)

omit [IsLocalRing B] in
theorem in_boundary (h : s ∣ v) : v ∈ (Ideal.span {s*v}).radical := by
  obtain ⟨r,hr⟩ := h
  refine ⟨2,Ideal.mem_span_singleton.mpr ⟨r,?_⟩⟩
  rw [pow_two,hr]
  ring

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
