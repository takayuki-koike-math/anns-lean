module

public import ANNS.ChapterI.CarlemanGerms

/-! # Choose a small positive shift so the cutoff derivatives never meet the positive side of the phase
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}
variable {ι : Type*} [Fintype ι] {f : ι → Scalar n} {K H B s τ : ℝ}

omit [Fintype ι] in
theorem level_shift (hc : Continuous φ) {r R : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ closedBall x R,¬ ZeroNear f y → y ≠ x → φ y < 0) :
    ∃ s : ℝ,0 < s ∧ ∀ y ∈ closedBall x R,¬ ZeroNear f y → 0 < φ y + s → y ∈ ball x r := by
  let K := (closedBall x R \ {y | ZeroNear f y}) \ ball x r
  have hK : IsCompact K := ((isCompact_closedBall x R).diff (open_zero f)).diff isOpen_ball
  by_cases hn : K.Nonempty
  · obtain ⟨z,hz,hm⟩ := hK.exists_isMaxOn hn hc.continuousOn
    have he : z ≠ x := fun hz' ↦ hz.2 (by rw [hz']; exact mem_ball_self hr)
    refine ⟨-φ z,neg_pos.mpr (h z hz.1.1 hz.1.2 he),fun y hy h₀ hp ↦ ?_⟩
    by_contra h'
    exact (hm (show y ∈ K from ⟨⟨hy,h₀⟩,h'⟩)).not_gt (by linarith)
  · refine ⟨1,zero_lt_one,fun y hy h₀ _ ↦ ?_⟩
    by_contra h'
    exact hn ⟨y,⟨hy,h₀⟩,h'⟩

theorem bend_negative {c : ℝ} (hu : u x < 0) (hc : -1 < c * u x) : bend c u x < 0 := by
  unfold bend
  have h : 0 < 1 + (c/2)*u x := by linarith
  linarith only [mul_neg_of_neg_of_pos hu h]

end ANNS.Carleman
