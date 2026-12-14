module

public import ANNS.ChapterI.SmoothModelCover

/-! # The original local identifications are diffeomorphisms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothModels.Presentation

variable {ι E X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : Presentation ι E X M)

theorem smooth_piece (i : ι) : letI := A.chartedSpace
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.piece i) (A.piece i).source := by
  let := A.chartedSpace
  let := A.isManifold
  intro x hx
  let p := A.piece i x
  have hm : x ∈ (A.chart i p).source := ⟨hx,mem_chart_source E p⟩
  have ht : A.chart i p x ∈ (chartAt E p).target :=
    (chartAt E p).map_source (mem_chart_source E p)
  have h := ((show ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm (chartAt E p).target from contMDiffOn_chart_symm).contMDiffAt ((chartAt E p).open_target.mem_nhds ht)).comp x (contMDiffAt_of_mem_maximalAtlas (A.maximal i p) hm)
  apply ContMDiffAt.contMDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(A.chart i p).open_source.mem_nhds hm] with z hz
  exact ((chartAt E p).left_inv hz.2).symm

theorem smooth_inverse (i : ι) : letI := A.chartedSpace
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.piece i).symm (A.piece i).target := by
  let := A.chartedSpace
  let := A.isManifold
  intro p hp
  have hm : chartAt E p p ∈ (A.chart i p).target :=
    ⟨(chartAt E p).map_source (mem_chart_source E p),by
      change (chartAt E p).symm (chartAt E p p) ∈ (A.piece i).target
      rwa [(chartAt E p).left_inv (mem_chart_source E p)]⟩
  have h := (contMDiffAt_symm_of_mem_maximalAtlas (A.maximal i p) hm).comp p
    (contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds (mem_chart_source E p)))
  apply ContMDiffAt.contMDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with z hz
  exact congrArg (A.piece i).symm ((chartAt E p).left_inv hz).symm

end ANNS.SmoothModels.Presentation
