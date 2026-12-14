module

public import ANNS.ChapterI.ShellError

/-! # The annular means converge at almost every point of an open domain
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

open TopologicalSpace
variable {Ω : Opens ℂ}

theorem ae_global_mean (hv : Integrable v) : ∀ᵐ x ∂volume,
    Tendsto (fun a ↦ mean a v x) (𝓝[>] 0) (𝓝 (v x)) := by
  have hr : Tendsto (fun a : ℝ ↦ √(2*a)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ((show Continuous (fun a : ℝ ↦ √(2*a)) by fun_prop).tendsto 0)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact sqrt_pos_of_pos (mul_pos zero_lt_two ha)
  obtain ⟨B,_,hb⟩ := shell_bound
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    volume hv.locallyIntegrable 1] with x hx
  have hl := hx (fun _ ↦ x) _ hr (by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mem_closedBall_self (by simp))
  have hm := hl.const_mul (2*B)
  rw [mul_zero] at hm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha using mean_error ha hv (hb a ha x)

theorem ae_local_mean (hU : IsOpen U) (hv : LocallyIntegrableOn v U) :
    ∀ᵐ x ∂volume.restrict U,Tendsto (fun a ↦ mean a v x) (𝓝[>] 0) (𝓝 (v x)) := by
  apply ae_from_local
  intro z hz
  obtain ⟨r,hr,hs⟩ := (small_discs (hU.mem_nhds hz)).exists
  let K := closedBall z r
  have hi := (hv.integrableOn_compact_subset hs (isCompact_closedBall _ _)).integrable_indicator
    measurableSet_closedBall
  refine ⟨ball z r,ball_mem_nhds _ hr,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (ae_global_mean hi)]
    with x hx hl
  rw [indicator_of_mem (ball_subset_closedBall hx) v] at hl
  refine hl.congr' ?_
  filter_upwards [shell_nhds (isOpen_ball.mem_nhds hx)] with a ha
  exact mean_congr ha.1 (fun y hy ↦ indicator_of_mem (ball_subset_closedBall (ha.2 hy)) _)

theorem halo (ha : 0 < a) (h : a < d) (z : ℂ) :
    ∀ᶠ y in 𝓝 z,disk a y ⊆ disk d z := by
  have he : √(2*a) < √(2*d) := sqrt_lt_sqrt (by positivity) (by linarith)
  filter_upwards [ball_mem_nhds z (sub_pos.mpr he)] with y hy
  exact closedBall_subset_closedBall' (by linarith [mem_ball.mp hy])

theorem local_cont (hv : LocallyIntegrableOn v U) (ha : 0 < a) (h : a < d)
    (hs : disk d z ⊆ U) : ContinuousAt (mean a v) z := by
  let K := disk d z
  have hi := (hv.integrableOn_compact_subset hs (isCompact_closedBall _ _)).integrable_indicator
    measurableSet_closedBall
  apply (global_cont hi ha).continuousAt.congr
  filter_upwards [halo ha h z] with y hy
  exact mean_congr ha (fun x hx ↦ indicator_of_mem (hy hx) _)

end Radial

end ANNS.OneVariable
