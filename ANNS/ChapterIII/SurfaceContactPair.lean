module

public import ANNS.ChapterIII.SurfaceContactLength

/-! # ANNS III.2.71–72. Contribution of the exceptional line to a smooth branch -/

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

theorem length_max (A : Type) [CommRing A] [IsLocalRing A] :
    Order.coheight (maximalIdeal A) = 1 := by
  rw [← quotient_length]
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  rw [Module.length_eq_of_surjective (R := A ⧸ maximalIdeal A)
    (S := A) (M := A ⧸ maximalIdeal A)
    (show Function.Surjective (algebraMap A (A ⧸ maximalIdeal A)) from Ideal.Quotient.mk_surjective)]
  exact Module.length_eq_one _ _

omit [IsLocalRing A] in
theorem pair_le (hx : x ∈ J) (hy : y ∈ J) : Ideal.span {x,y} ≤ J := by
  rw [Ideal.span_insert]
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    ((Ideal.span_singleton_le_iff_mem _).mpr hy)

omit [IsLocalRing A] in
theorem pair_left (x y : A) : x ∈ Ideal.span {x,y} := Ideal.subset_span (by simp)

omit [IsLocalRing A] in
theorem pair_right (x y : A) : y ∈ Ideal.span {x,y} := Ideal.subset_span (by simp)

theorem add_line (hm : maximalIdeal A ≤ Ideal.span {x,y}) (z : A) :
    Order.coheight (Ideal.span {x,y*z}) ≤ Order.coheight (Ideal.span {x,z}) + 1 := by
  have h : Ideal.span {x,y*z} ≤ Ideal.span {x,z} :=
    pair_le (pair_left _ _) (Ideal.mul_mem_left _ _ (pair_right _ _))
  have he : ∀ u ∈ Ideal.span {x,z}, ∃ c, u - z*c ∈ Ideal.span {x,y*z} := by
    intro u hu
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hu
    exact ⟨b,by rw [mul_comm z b,add_sub_cancel_right]; exact Ideal.mul_mem_left _ _ (pair_left _ _)⟩
  have hl : maximalIdeal A ≤ residual (Ideal.span {x,y*z}) z := by
    apply hm.trans
    apply pair_le
    · exact mem_residual.mpr (Ideal.mul_mem_left _ _ (pair_left _ _))
    apply mem_residual.mpr
    rw [mul_comm]
    exact pair_right _ _
  rw [split_length h (pair_right _ _) he,add_comm]
  exact add_le_add_right ((Order.coheight_anti hl).trans (length_max A).le) _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
