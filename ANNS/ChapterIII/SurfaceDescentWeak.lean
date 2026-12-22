module

public import ANNS.ChapterIII.SurfaceDescentOrderPoint

/-! # ANNS III.2.71–72. An isolated point stays isolated after removing the exceptional power -/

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

/-- The weak transform on the chart where x pulls back to s. -/
def weak (f : A →+* B) (Q : Ideal A) (s : B) (m : ℕ) : Ideal B :=
  residual (Ideal.map f Q) (s ^ m)

namespace Chart

theorem factor (h : Chart f x y s t) (ho : HasOrder Q m) :
    Ideal.map f Q = Ideal.span {s ^ m} * weak f Q s m :=
  split_factor (h.pull_order ho.bound)

theorem transverse (h : Chart f x y s t) (hq : maximalIdeal A ≤ Q.radical) (m : ℕ) :
    s ∈ (weak f Q s m).radical := by
  obtain ⟨n,hn⟩ := hq h.x_mem
  refine ⟨n,mem_residual.mpr ?_⟩
  apply Ideal.mul_mem_left
  rw [← h.first,← map_pow]
  exact Ideal.mem_map_of_mem f hn

variable [IsDomain B]

theorem along (h : Chart f x y s t) (ho : HasOrder Q m) :
    t ^ m ∈ weak f Q s m ⊔ Ideal.span {s} := by
  obtain ⟨z,hz,hn⟩ := Set.not_subset.mp (show ¬ (Q : Set A) ⊆ ↑(maximalIdeal A ^ (m + 1))
    from ho.sharp)
  obtain ⟨w,he⟩ := h.divides (ho.bound hz)
  have hw : w ∈ weak f Q s m := by
    apply mem_residual.mpr
    rw [← he]
    exact Ideal.mem_map_of_mem f hz
  exact h.slope_order (ho.bound hz) hn he
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s)) (Ideal.mem_sup_left hw)

theorem isolated (h : Chart f x y s t) (ho : HasOrder Q m)
    (hq : maximalIdeal A ≤ Q.radical) : maximalIdeal B ≤ (weak f Q s m).radical := by
  have hs := h.transverse hq m
  have hl : weak f Q s m ⊔ Ideal.span {s} ≤ (weak f Q s m).radical :=
    sup_le Ideal.le_radical ((Ideal.span_singleton_le_iff_mem _).mpr hs)
  have ht : t ∈ (weak f Q s m).radical := by
    rw [← Ideal.radical_idem]
    exact ⟨m,hl (h.along ho)⟩
  rw [h.above,Ideal.span_insert]
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hs)
    ((Ideal.span_singleton_le_iff_mem _).mpr ht)

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
