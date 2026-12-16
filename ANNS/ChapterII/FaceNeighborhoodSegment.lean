module

public import ANNS.ChapterII.FaceNeighborhoodCenter

/-! # ANNS II.3.117. Join the projection to the identity inside each containing face. -/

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

def segment : realization K := by
  refine ⟨t.val • z.val.val + (1 - t.val) • (center Δ z).val,?_⟩
  obtain ⟨s,hs,he⟩ := z.val.property
  exact ⟨s,hs,convex_closedFace s he (same_face Δ z.property he) t.property.1
    (sub_nonneg.mpr t.property.2) (by ring)⟩

theorem segment_apply (i : ι) : (segment Δ t z).val i =
    t.val * z.val.val i + (1 - t.val) * normalized Δ z.val i := rfl

theorem continuous_segment :
    Continuous (fun p : I × domain K Δ ↦ segment Δ p.1 p.2) := by
  let a : I × domain K Δ → ℝ := fun p ↦ p.1.val
  have ha : Continuous a := continuous_subtypeVal.comp continuous_fst
  have hy : Continuous (fun p : I × domain K Δ ↦ p.2.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  exact ((ha.smul hy).add ((continuous_const.sub ha).smul
    ((continuous_normalized Δ).comp continuous_snd))).subtype_mk _

theorem segment_zero : segment Δ 0 z = center Δ z := by
  apply Subtype.ext
  funext i
  rw [segment_apply]
  change (0:ℝ) * _ + (1-0) * _ = normalized Δ z.val i
  ring

theorem segment_one : segment Δ 1 z = z.val := by
  apply Subtype.ext
  funext i
  rw [segment_apply]
  change (1:ℝ) * _ + (1-1) * _ = _
  ring

theorem segment_fixed (h : z.val ∈ carrier K Δ) : segment Δ t z = z.val := by
  apply Subtype.ext
  funext i
  rw [segment_apply,normalized,cut_fixed Δ h,mass_fixed Δ h]
  ring

theorem height_segment : height Δ (segment Δ t z) = t.val * height Δ z.val := by
  have ht := sub_nonneg.mpr t.property.2
  have hz : 0 < mass Δ z.val := z.property
  refine le_antisymm ?_ (height_mono Δ t.property.1 fun i ↦ ?_)
  · obtain ⟨ha,s,hs,he⟩ := fits Δ z.val
    refine height_le Δ ⟨mul_nonneg t.property.1 ha,s,hs,fun i hi ↦ ?_⟩
    have h : cut Δ z.val i = 0 := max_eq_right (sub_nonpos.mpr (he i hi))
    rw [segment_apply,normalized,h,zero_div,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (he i hi) t.property.1
  · rw [segment_apply]
    exact le_add_of_nonneg_right (mul_nonneg ht (div_nonneg (cut_nonneg _ _ _) hz.le))

end ANNS.ChapterII.FaceNeighborhood
