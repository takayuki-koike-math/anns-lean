module

public import ANNS.ChapterIII.SurfaceDescentJets

/-! # ANNS III.2.71–72. Expanding a two-generator power one variable at a time -/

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

theorem linear_split (h : Chart f x y s t) {z : A} (hz : z ∈ maximalIdeal A ^ (m + 1)) :
    ∃ a ∈ maximalIdeal A ^ m, ∃ b ∈ maximalIdeal A ^ m, z = x * a + y * b := by
  have he : maximalIdeal A ^ (m + 1) =
      Ideal.span {x} * maximalIdeal A ^ m ⊔ Ideal.span {y} * maximalIdeal A ^ m := by
    rw [pow_succ',← Ideal.sup_mul,← Ideal.span_insert,h.base]
  rw [he] at hz
  obtain ⟨r,hr,q,hq,hz⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hr
  obtain ⟨b,hb,rfl⟩ := Ideal.mem_span_singleton_mul.mp hq
  exact ⟨a,ha,b,hb,hz.symm⟩

/-- Isolate the pure first-coordinate term and divide the rest by y. -/
theorem peel (h : Chart f x y s t) {z : A} (hz : z ∈ maximalIdeal A ^ (m + 1)) :
    ∃ c : A, ∃ d ∈ maximalIdeal A ^ m, z = x ^ (m + 1) * c + y * d := by
  induction m generalizing z with
  | zero =>
    obtain ⟨a,_,b,hb,he⟩ := h.linear_split hz
    exact ⟨a,b,hb,by rw [pow_one,he]⟩
  | succ m ih =>
    obtain ⟨a,ha,b,hb,he⟩ := h.linear_split hz
    obtain ⟨c,d,hd,ha'⟩ := ih ha
    have hxd : x * d ∈ maximalIdeal A ^ (m + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul h.x_mem hd
    exact ⟨c,x * d + b,(maximalIdeal A ^ (m + 1)).add_mem hxd hb,
      by rw [he,ha']; ring⟩

theorem remainder_order (h : Chart f x y s t) {z c d : A}
    (he : z = x ^ (m + 1) * c + y * d) (hc : c ∈ maximalIdeal A)
    (hz : z ∉ maximalIdeal A ^ (m + 1 + 1)) : d ∉ maximalIdeal A ^ (m + 1) := by
  intro hd
  apply hz
  rw [he,pow_succ']
  apply Ideal.add_mem
  · rw [mul_comm _ c]
    exact Ideal.mul_mem_mul hc (Ideal.pow_mem_pow h.x_mem _)
  · exact Ideal.mul_mem_mul h.y_mem hd

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
