module

public import ANNS.ChapterII.FaceNeighborhoodSegment

/-! # ANNS II.3.117. The projection is constant on its straight-line fibers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}
variable (t : I) (z : domain K Δ)

def factor : ℝ := t.val + (1 - t.val) / mass Δ z.val

theorem factor_pos : 0 < factor Δ t z := by
  have h : 0 < mass Δ z.val := z.property
  unfold factor
  rcases t.property.2.eq_or_lt with ht|ht
  · simp [ht]
  · exact add_pos_of_nonneg_of_pos t.property.1 (div_pos (sub_pos.mpr ht) h)

theorem cut_segment (i : ι) :
    cut Δ (segment Δ t z) i = factor Δ t z * cut Δ z.val i := by
  unfold cut
  rw [height_segment,segment_apply,normalized,cut]
  rcases le_total (z.val.val i) (height Δ z.val) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_div,mul_zero,add_zero,mul_zero,
      max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h t.property.1))]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have he : t.val * z.val.val i + (1 - t.val) *
        ((z.val.val i - height Δ z.val) / mass Δ z.val) - t.val * height Δ z.val =
        factor Δ t z * (z.val.val i - height Δ z.val) := by unfold factor; ring
    rw [he,max_eq_left (mul_nonneg (factor_pos Δ t z).le (sub_nonneg.mpr h))]

theorem mass_segment : mass Δ (segment Δ t z) = factor Δ t z * mass Δ z.val := by
  obtain ⟨s,_,h⟩ := z.val.property
  rw [mass_eq Δ (x := segment Δ t z) (s := s) (by
    intro i hi; rw [cut_segment,cut_zero Δ h i hi,mul_zero]),mass_face Δ h,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ cut_segment Δ t z i)

def slide : domain K Δ := by
  refine ⟨segment Δ t z,?_⟩
  change 0 < mass Δ (segment Δ t z)
  rw [mass_segment]
  exact mul_pos (factor_pos Δ t z) z.property

theorem continuous_slide : Continuous (fun p : I × domain K Δ ↦ slide Δ p.1 p.2) :=
  (continuous_segment Δ).subtype_mk _

theorem center_slide : center Δ (slide Δ t z) = center Δ z := by
  apply Subtype.ext
  funext i
  change cut Δ (segment Δ t z) i / mass Δ (segment Δ t z) = cut Δ z.val i / mass Δ z.val
  rw [cut_segment,mass_segment,mul_div_mul_left _ _ (factor_pos Δ t z).ne']

theorem segment_slide (u : I) : segment Δ u (slide Δ t z) = segment Δ (u*t) z := by
  apply Subtype.ext
  funext i
  change u.val * (segment Δ t z).val i + (1 - u.val) * (center Δ (slide Δ t z)).val i = _
  rw [center_slide,segment_apply,segment_apply]
  change _ + _ * normalized Δ z.val i =
    u.val * t.val * z.val.val i + (1 - u.val * t.val) * normalized Δ z.val i
  ring

end ANNS.ChapterII.FaceNeighborhood
