module

public import ANNS.ChapterII.CrossingCurve
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! # ANNS II.3.29. No two smooth lifts of the axes through a common point -/

@[expose] public section
noncomputable section

open Filter Topology Manifold

open scoped ContDiff

namespace ANNS.ChapterII

universe u v

namespace Crossing

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The chart argument only needs the two incoming curves. -/
theorem no_smooth_lifts {e : M → ℝ × ℝ} (he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ × ℝ) ∞ e)
    (hzero : ∀ p, (e p).1 * (e p).2 = 0)
    {a b : ℝ → M} (ha : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ a)
    (hb : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ b) (h : a 0 = b 0)
    (hx : ∀ t, e (a t) = (t,0)) (hy : ∀ t, e (b t) = (0,t)) : False := by
  let c := chartAt E (a 0)
  have hp : a 0 ∈ c.source := mem_chart_source _ _
  have hq : b 0 ∈ c.source := h ▸ hp
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source := contMDiffOn_chart
  have hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  refine no_crossing_chart (a := c ∘ a) (b := c ∘ b) (F := e ∘ c.symm)
    ?_ ?_ (congrArg c h) ?_ (fun x ↦ hzero _) ?_ ?_
  · exact ((hc.contMDiffAt (c.open_source.mem_nhds hp)).comp 0 (ha 0)).contDiffAt.differentiableAt
      (by simp)
  · exact ((hc.contMDiffAt (c.open_source.mem_nhds hq)).comp 0 (hb 0)).contDiffAt.differentiableAt
      (by simp)
  · exact ((he _).comp _ (hi.contMDiffAt (c.open_target.mem_nhds (c.map_source hp)))).contDiffAt.differentiableAt
      (by simp)
  · filter_upwards [ha.continuous.continuousAt (x := 0) (c.open_source.mem_nhds hp)] with t ht
    exact (congrArg e (c.left_inv ht)).trans (hx t)
  · filter_upwards [hb.continuous.continuousAt (x := 0) (c.open_source.mem_nhds hq)] with t ht
    exact (congrArg e (c.left_inv ht)).trans (hy t)

end Crossing

end ANNS.ChapterII
