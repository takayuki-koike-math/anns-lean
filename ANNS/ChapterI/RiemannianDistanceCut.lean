module

public import ANNS.ChapterI.RiemannianCompactBalls
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Distance cutoffs on a proper metric space and a smooth scalar bump with bounded derivative
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.RiemannianCutoff
open Metric Manifold

variable {X : Type*} [MetricSpace X] [ProperSpace X]

theorem distance_cutoff {K : Set X} (hK : IsCompact K) {L : ℝ} (hL : 0 < L) :
    ∃ f : X → ℝ,HasCompactSupport f ∧ (∀ x ∈ K,f x = 1) ∧
      ∀ x y,f x ≤ f y + L * dist x y := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨0,by simp [HasCompactSupport,tsupport],by simp [h],
      fun x y ↦ by simpa using mul_nonneg hL.le (dist_nonneg (x := x) (y := y))⟩
  let f := fun x ↦ max 0 (1 - L * infDist x K)
  refine ⟨f,HasCompactSupport.of_support_subset_isCompact
    (hK.cthickening (r := 1/L)) ?_,fun x hx ↦ ?_,fun x y ↦ ?_⟩
  · intro x hx
    have hp : 0 < 1 - L * infDist x K := by
      by_contra! hn
      exact hx (max_eq_left hn)
    rw [mem_cthickening_iff,← ENNReal.ofReal_toReal (infEDist_ne_top h)]
    unfold infDist at hp
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hL).mpr (by linarith))
  · simp [f,infDist_zero_of_mem hx]
  · have he : infDist y K ≤ infDist x K + dist x y := by
      rw [dist_comm]
      exact infDist_le_infDist_add_dist
    refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg hL.le dist_nonneg)) ?_
    linarith [mul_le_mul_of_nonneg_left he hL.le,le_max_right (0:ℝ) (1 - L * infDist y K)]

theorem plateau :
    ∃ b : ℝ → ℝ,ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ (∀ t,|t-1| ≤ 1/4 → b t = 1) ∧
      ∃ D : ℝ,0 < D ∧ ∀ t,‖fderiv ℝ b t‖ ≤ D := by
  let b : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  obtain ⟨c,hc⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (hb.continuous_fderiv (by simp))
  refine ⟨b,hb,b.zero_of_le_dist ?_,fun t ht ↦ b.one_of_mem_closedBall ?_,
    max c 1,by positivity,fun t ↦ (hc t).trans (le_max_left _ _)⟩
  · change (1:ℝ)/2 ≤ dist (0:ℝ) 1
    norm_num [Real.dist_eq]
  · rw [mem_closedBall,Real.dist_eq]
    exact ht

end ANNS.RiemannianCutoff
