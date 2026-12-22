module

public import ANNS.ChapterIII.PshAlgebra

/-! # ANNS III.2.80. A decreasing sequence may have limit −∞, even along a whole affine line. -/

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

theorem upper_inf {X : Type} [TopologicalSpace X] {W : Set X} {F : ℕ → X → WithBot ℝ}
    (hf : ∀ n, UpperSemicontinuousOn (F n) W) :
    UpperSemicontinuousOn (fun z ↦ ⨅ n, F n z) W := by
  intro z hz a ha
  obtain ⟨i,hi⟩ := (ciInf_lt_iff (OrderBot.bddBelow _)).mp ha
  filter_upwards [hf i z hz a hi] with y hy
  exact (ciInf_le (OrderBot.bddBelow _) i).trans_lt hy

variable {F : ℕ → ℂ → WithBot ℝ}

theorem clip_tendsto (hm : Antitone (fun n ↦ F n z)) (b : ℝ) :
    Tendsto (fun n ↦ clip b (F n) z) atTop (𝓝 (clip b (fun w ↦ ⨅ n, F n w) z)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n ↦ ha.trans_le (clip_order (ciInf_le (OrderBot.bddBelow _) n))
  intro a ha
  obtain ⟨hb,h⟩ := clip_lt_iff.mp ha
  obtain ⟨i,hi⟩ := (ciInf_lt_iff (OrderBot.bddBelow _)).mp h
  filter_upwards [eventually_ge_atTop i] with j hj
  exact clip_lt_iff.mpr ⟨hb,(hm hj).trans_lt hi⟩

theorem circle_tendsto (hf : ∀ n, UpperSemicontinuousOn (F n) U)
    (hm : ∀ y ∈ U, Antitone (fun n ↦ F n y))
    (hr : 0 < r) (hs : sphere z r ⊆ U) (b : ℝ) :
    Tendsto (fun n ↦ circleAverage (clip b (F n)) z r) atTop
      (𝓝 (circleAverage (clip b (fun w ↦ ⨅ n, F n w)) z r)) := by
  obtain ⟨M,hM⟩ := ((upper_clip (hf 0) b).mono hs).bddAbove_of_isCompact (isCompact_sphere _ _)
  refine circle_bounded_limit hr (fun n ↦ clip_integrable (hf n) hr.le hs b)
    (|b| + |M|) ?_ (fun y hy ↦ clip_tendsto (hm y (hs hy)) b)
  intro n y hy
  exact abs_bound (floor_le _ _ _) ((clip_order (a := b) (u := F n) (v := F 0)
    (hm y (hs hy) (Nat.zero_le n))).trans (hM (mem_image_of_mem _ hy)))

theorem decreasing (ho : IsOpen U) (hf : ∀ n, SubharmonicOn (F n) U)
    (hm : ∀ y ∈ U, Antitone (fun n ↦ F n y)) :
    SubharmonicOn (fun w ↦ ⨅ n, F n w) U := by
  apply of_disk ho (upper_inf fun n ↦ (hf n).upper)
  intro z hz r hr hs b
  have hc := circle_tendsto (fun n ↦ (hf n).upper) hm hr (sphere_subset_closedBall.trans hs) b
  exact (le_clip b _ z).trans (WithBot.coe_le_coe.mpr
    (le_of_tendsto_of_tendsto (clip_tendsto (hm z hz) b) hc
      (Eventually.of_forall fun n ↦ (hf n).circle hr hs b)))

end ANNS.ChapterIII.Plurisubharmonic.Slice
