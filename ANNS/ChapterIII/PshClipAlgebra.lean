module

public import ANNS.ChapterIII.PshUpper

/-! # ANNS III.2.80. Lower truncations for the sum and maximum of two functions, allowing poles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Slice

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {U V : Set ℂ} {u v : ℂ → WithBot ℝ} {z : ℂ} {r b : ℝ}

theorem coe_clip (u : ℂ → WithBot ℝ) (b : ℝ) (z : ℂ) :
    (↑(clip b u z) : WithBot ℝ) = max (↑b) (u z) := by
  cases h : u z with
  | bot => simp [clip_bot h]
  | coe t =>
    rw [clip_coe h]
    rcases le_total t b with ht|ht
    · rw [max_eq_left ht,max_eq_left (WithBot.coe_le_coe.mpr ht)]
    rw [max_eq_right ht,max_eq_right (WithBot.coe_le_coe.mpr ht)]

theorem clip_order {a : ℝ} (hu : u z ≤ v z) : clip a u z ≤ clip a v z :=
  clip_le_iff.mpr ⟨floor_le _ _ _,hu.trans (le_clip a v z)⟩

theorem clip_add {M b d : ℝ} (hd : d ≤ M) (he : d+M ≤ b)
    (hu : u z ≤ M) (hv : v z ≤ M) :
    clip d u z + clip d v z ≤ clip b (u+v) z := by
  rcases le_total (u z) d with h|h
  · exact ((add_le_add (clip_le_iff.mpr ⟨le_rfl,h⟩)
      (clip_le_iff.mpr ⟨hd,hv⟩)).trans he).trans (floor_le _ _ _)
  rcases le_total (v z) d with k|k
  · rw [add_comm]
    exact ((add_le_add (clip_le_iff.mpr ⟨le_rfl,k⟩)
      (clip_le_iff.mpr ⟨hd,hu⟩)).trans he).trans (floor_le _ _ _)
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_add,coe_clip,coe_clip,max_eq_right h,max_eq_right k]
  exact le_clip b (u+v) z

theorem clip_scale {c : ℝ} (hc : 0 < c) (u : ℂ → WithBot ℝ) (b : ℝ) :
    clip b (scale c ∘ u) = c • clip (b/c) u := by
  funext z
  rw [Pi.smul_apply,smul_eq_mul]
  cases h : u z with
  | bot =>
    rw [clip_bot h,clip_bot (show (scale c ∘ u) z = ⊥ by simp [h,scale]),mul_div_cancel₀ _ hc.ne']
  | coe t =>
    rw [clip_coe h,clip_coe (show (scale c ∘ u) z = (↑(c*t) : WithBot ℝ) by simp [h,scale]),
      mul_max_of_nonneg _ _ hc.le,mul_div_cancel₀ _ hc.ne']

end ANNS.ChapterIII.Plurisubharmonic.Slice
