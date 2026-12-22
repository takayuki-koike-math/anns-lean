module

public import ANNS.ChapterIII.SurfaceDescentChart

/-! # ANNS III.2.71–72. Descending a jet in the slope coordinate -/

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

/-- Clear the denominators of the slope jet of order strictly less than m. -/
theorem slope_jet (h : Chart f x y s t) (m : ℕ) (b : B) :
    ∃ (a : A) (c d : B), s ^ m * b = f a + s ^ m * (t ^ m * c + s * d) := by
  induction m generalizing b with
  | zero => exact ⟨0,b,0,by simp⟩
  | succ m ih =>
    obtain ⟨a,c,d,hb⟩ := h.coordinates b
    obtain ⟨a',c',d',hc⟩ := ih c
    refine ⟨x ^ (m + 1) * a + y * a',c',d + t * d',?_⟩
    rw [hb,map_add,map_mul,map_pow,h.first,map_mul,h.second]
    calc
      _ = s ^ (m + 1) * f a + s * t * (s ^ m * c) + s ^ (m + 1) * (s * d) := by ring
      _ = _ := by rw [hc]; ring

/-- A bound on the length along the exceptional line makes every such jet
descend modulo the line and the residual ideal. -/
theorem slope_lift (h : Chart f x y s t) (ht : t ^ m ∈ J ⊔ Ideal.span {s}) (b : B) :
    ∃ a : A, ∃ j ∈ J, ∃ d : B, s ^ m * b = f a + s ^ m * (j + s * d) := by
  obtain ⟨a,c,d,he⟩ := h.slope_jet m b
  obtain ⟨j,hj,z,hz,hz'⟩ := Submodule.mem_sup.mp ht
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hz
  exact ⟨a,j * c,J.mul_mem_right c hj,q * c + d,by rw [he,← hz']; ring⟩

/-- Repeat in the transverse parameter. -/
theorem transverse_jet (h : Chart f x y s t) (ht : t ^ m ∈ J ⊔ Ideal.span {s})
    (n : ℕ) (b : B) :
    ∃ a : A, ∃ j ∈ J, ∃ c : B, s ^ m * b = f a + s ^ m * (j + s ^ n * c) := by
  induction n with
  | zero => exact ⟨0,0,J.zero_mem,b,by simp⟩
  | succ n ih =>
    obtain ⟨a,j,hj,c,he⟩ := ih
    obtain ⟨a',j',hj',d,he'⟩ := h.slope_lift ht c
    refine ⟨a + x ^ n * a',j + s ^ n * j',J.add_mem hj (J.mul_mem_left _ hj'),d,?_⟩
    rw [he,map_add,map_mul,map_pow,h.first]
    calc
      _ = f a + s ^ m * j + s ^ n * (s ^ m * c) := by ring
      _ = _ := by rw [he']; ring

theorem lifts (h : Chart f x y s t) (ht : t ^ m ∈ J ⊔ Ideal.span {s})
    (hs : s ^ n ∈ J) : Lifts f (s ^ m) J := by
  intro b
  obtain ⟨a,j,hj,c,he⟩ := h.transverse_jet ht n b
  exact ⟨a,_,J.add_mem hj (J.mul_mem_right c hs),he⟩

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
