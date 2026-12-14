module

public import ANNS.ChapterI.NativeMetricCoordinates

/-! # I.8.3–6. Metric changes in the atlas are derived from the chart chain rule -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalGeometry

open Bundle IsManifold
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "MI" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle MI M
local notation "TI" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TC" => chartAt (ModelProd E E)



open ChartTangentMaps

variable (g : NativeMetric E M)

theorem metric_congr {x y : M} (h : x=y) (u v : TangentSpace MI x)
    (u' v' : TangentSpace MI y) (hu : u=u') (hv : v=v') :
    g.inner x u v=g.inner y u' v' := by
  subst y
  rw [hu,hv]

def overlapMap (p q : M) : OpenPartialHomeomorph E E := (chartAt E p).symm.trans (chartAt E q)

theorem smooth_change (p q : M) : ContDiffOn ℝ ∞ (overlapMap (E:=E) p q) (overlapMap (E:=E) p q).source :=
  SmoothChartLocalLp.transition_smooth _ _ (chart_mem_maximalAtlas p) (chart_mem_maximalAtlas q)

variable (p q : M) {y : E}

theorem form_transform (hy : y ∈ (overlapMap (E:=E) p q).source) (u v : E) :
    localForm g p y u v=localForm g q (overlapMap p q y)
      (fderiv ℝ (overlapMap p q) y u) (fderiv ℝ (overlapMap p q) y v) := by
  have he : (chartAt E p).symm y=(chartAt E q).symm (overlapMap p q y) :=
    ((chartAt E q).left_inv hy.2).symm
  have H := inverseTangent_transition _ _ (chart_mem_maximalAtlas p) (chart_mem_maximalAtlas q) hy
  exact metric_congr g he _ _ _ _ (congrArg (fun L ↦ L u) H) (congrArg (fun L ↦ L v) H)

theorem transition (hy : y ∈ (overlapMap (E:=E) p q).source) :
    MetricData.IsChange (coordinateMetric g p) (coordinateMetric g q) (overlapMap p q) y := by
  have hs := (smooth_change p q).contDiffAt ((overlapMap p q).open_source.mem_nhds hy)
  refine ⟨hy.1,(chartAt E q).map_source hy.2,hs,?_,?_⟩
  · let e := overlapMap (E:=E) p q
    have ht : ContDiffAt ℝ ∞ e.symm (e y) :=
      (smooth_change q p).contDiffAt (e.open_target.mem_nhds (e.map_source hy))
    have hs' : HasFDerivAt e (fderiv ℝ e y) (e.symm (e y)) := by
      rw [e.left_inv hy]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    have hd := hs'.comp (e y)
      ((ht.differentiableAt (by simp)).hasFDerivAt)
    have he : e ∘ e.symm =ᶠ[𝓝 (e y)] id :=
      eventually_of_mem (e.open_target.mem_nhds (e.map_source hy)) (fun _ h ↦ e.right_inv h)
    have H := hd.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)
    intro v
    have hv := congrArg (fun L ↦ L v) H
    exact ⟨fderiv ℝ e.symm (e y) v,hv⟩
  · filter_upwards [(overlapMap p q).open_source.mem_nhds hy] with z hz
    exact form_transform g p q hz

end ANNS.NormalGeometry
