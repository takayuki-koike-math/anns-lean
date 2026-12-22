module

public import ANNS.ChapterIII.UniformDisk

/-! # ANNS III.2.86. A decreasing sequence of compact maxima converges on the circle, including every truncated average. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Envelope

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
  {W : Set X} {g h : X → WithBot ℝ} {b : WithBot ℝ} {ι : Type*} {F : ι → X → WithBot ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
  {a v : E} {z : ℂ} {r δ : ℝ} {u : E → WithBot ℝ} {G : ι → E → WithBot ℝ}

open Mollifier

variable [ProperSpace E]

theorem moving_anti (hu : ∀ x ∈ U,UpperSemicontinuousAt u x)
    (hs : Fits U a v r δ) (hδ : 0 < δ) (hz : z ∈ closedBall 0 r) :
    Antitone (fun j ↦ movingMax u a v (radius δ j) z) := by
  intro j k hjk
  obtain ⟨y,hy,he,_⟩ := moving_attain hu (hs.mono (radius_le hδ.le k)) (radius_pos hδ k).le hz
  obtain ⟨_,_,_,hm⟩ := moving_attain hu (hs.mono (radius_le hδ.le j)) (radius_pos hδ j).le hz
  exact he.trans_le (hm y (closedBall_subset_closedBall (radius_anti hδ.le hjk) hy))

theorem moving_inf (hu : ∀ x ∈ U,UpperSemicontinuousAt u x)
    (hs : Fits U a v r δ) (hδ : 0 < δ) (hz : z ∈ closedBall 0 r) :
    (⨅ j,movingMax u a v (radius δ j) z) = u (line a v z) := by
  have h (j : ℕ) := moving_attain hu (hs.mono (radius_le hδ.le j)) (radius_pos hδ j).le hz
  apply le_antisymm
  · by_contra! he
    have ht : Continuous (fun y ↦ line y v z) := continuous_id.add continuous_const
    have hg := ht.continuousAt.eventually (hu _ (hs a (mem_closedBall_self hδ.le) hz) _ he)
    obtain ⟨t,ht',hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
    obtain ⟨j,hj⟩ := ((radius_tendsto hδ).eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht'))).exists
    obtain ⟨y,hy,hy',_⟩ := h j
    exact (show u (line y v z) < _ from hb (closedBall_subset_closedBall (le_of_lt hj) hy)).not_ge
      ((ciInf_le (OrderBot.bddBelow _) j).trans_eq hy')
  refine le_ciInf fun j ↦ ?_
  obtain ⟨_,_,_,hm⟩ := h j
  exact hm a (mem_closedBall_self (radius_pos hδ j).le)

theorem moving_limit (hu : ∀ x ∈ U,UpperSemicontinuousAt u x)
    (hs : Fits U a v r δ) (hδ : 0 < δ) (hr : 0 < r) (b : ℝ) :
    Tendsto (fun j ↦ circleAverage (clip b (movingMax u a v (radius δ j))) 0 r) atTop
      (𝓝 (circleAverage (clip b (u ∘ line a v)) 0 r)) := by
  have h := Slice.circle_tendsto (F := fun j ↦ movingMax u a v (radius δ j))
    (fun j ↦ moving_upper hu (hs.mono (radius_le hδ.le j)) (radius_pos hδ j).le)
    (fun _ hz ↦ moving_anti hu hs hδ hz) hr sphere_subset_closedBall b
  suffices he : circleAverage (clip b (fun z ↦ ⨅ j,movingMax u a v (radius δ j) z)) 0 r =
      circleAverage (clip b (u ∘ line a v)) 0 r by rwa [← he]
  apply circleAverage_congr_sphere
  rw [abs_of_pos hr]
  intro z hz
  simp only [clip,Function.comp_apply,moving_inf hu hs hδ (sphere_subset_closedBall hz)]

end ANNS.ChapterIII.Plurisubharmonic.Envelope
