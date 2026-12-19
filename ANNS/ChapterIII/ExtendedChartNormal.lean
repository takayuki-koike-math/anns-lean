module

public import ANNS.ChapterI.RiemannianCompactBalls

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianChartNormal). Normalize a chart with the tangent norm at its center

Use both distortion estimates for a continuous Riemannian bundle. The bound is independent of the center and of the original Euclidean chart.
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

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type*} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
variable [IsManifold 𝓘(ℝ,G) ∞ M] [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "F" => TangentSpace I

def frame (x : M) : F x ≃L[ℝ] G :=
  by
    let e := trivializationAt G (fun y : M ↦ TangentSpace I y) x
    have h : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    exact e.continuousLinearEquivAt ℝ x h

def forward (x y : M) : F y →L[ℝ] G := mfderiv I 𝓘(ℝ,G) (extChartAt I x) y
def backward (x : M) (z : G) : G →L[ℝ] F ((extChartAt I x).symm z) :=
  mfderivWithin 𝓘(ℝ,G) I (extChartAt I x).symm (range (𝓘(ℝ,G))) z

theorem eventually_forward (x : M) :
    ∀ᶠ y in 𝓝 x,‖(frame (G := G) x).symm.toContinuousLinearMap ∘L forward (G := G) x y‖ < 2 := by
  filter_upwards [eventually_norm_symmL_trivializationAt_self_comp_lt G (fun y : M ↦ F y)
    x one_lt_two,chart_source_mem_nhds G x] with y hy hy'
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hy'] at hy
  simp only [frame,Trivialization.symm_continuousLinearEquivAt_eq']
  exact hy

theorem eventually_backward (x : M) :
    ∀ᶠ z in 𝓝 (extChartAt I x x),‖backward x z ∘L (frame (G := G) x).toContinuousLinearMap‖ < 2 := by
  let e := extChartAt I x
  have hc : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e] using hc.tendsto
  have htg : e.target ∈ 𝓝 (e x) := by
    simpa [e] using extChartAt_target_mem_nhdsWithin («I» := I) x
  filter_upwards [ht.eventually (eventually_norm_symmL_trivializationAt_comp_self_lt G
    (fun y : M ↦ F y) x one_lt_two),htg] with z hz hz'
  have h : e.symm z ∈ (chartAt G x).source := by simpa [e] using e.map_target hz'
  rw [TangentBundle.symmL_trivializationAt h] at hz
  have hr : extChartAt I x (e.symm z) = z := e.right_inv hz'
  rw [hr] at hz
  simp only [frame,Trivialization.coe_continuousLinearEquivAt_eq']
  exact hz

end ANNS.ChapterIII.ExtendedCutoff
