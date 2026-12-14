module

public import ANNS.ChapterI.BundleDualTransition
public import ANNS.ChapterI.DualConnectionGauge

/-! # Smooth primal frame changes and their actual inverse identities -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (C D : CoordinateCover (E := E) (r := r) B)

def frameChange (j : C.Index) (k : D.Index) (y : E) : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) :=
  ((D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)).toContinuousLinearMap

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] in
theorem frameChange_comp_reverse (j : C.Index) (k : D.Index) {y : E}
    (hy : y ∈ (C.mixedTransition D j k).source) :
    (C.frameChange D j k y).comp (C.reverseFrameChange D j k y)=ContinuousLinearMap.id ℂ (Fin r → ℂ) := by
  have hj := C.source_subset j ((C.chart j).map_target hy.1)
  have hk : (C.chart j).symm y ∈ (D.trivialization k).baseSet := D.source_subset k hy.2
  apply ContinuousLinearMap.ext
  intro v
  change (D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)
    ((C.trivialization j).coordChangeL ℂ (D.trivialization k) ((C.chart j).symm y) v)=v
  rw [← Trivialization.symm_coordChangeL (R := ℂ) (D.trivialization k) (C.trivialization j) ⟨hj,hk⟩]
  exact ((D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)).apply_symm_apply v

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] in
theorem reverse_comp_frameChange (j : C.Index) (k : D.Index) {y : E}
    (hy : y ∈ (C.mixedTransition D j k).source) :
    (C.reverseFrameChange D j k y).comp (C.frameChange D j k y)=ContinuousLinearMap.id ℂ (Fin r → ℂ) := by
  have hj := C.source_subset j ((C.chart j).map_target hy.1)
  have hk : (C.chart j).symm y ∈ (D.trivialization k).baseSet := D.source_subset k hy.2
  apply ContinuousLinearMap.ext
  intro v
  change (C.trivialization j).coordChangeL ℂ (D.trivialization k) ((C.chart j).symm y)
    ((D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y) v)=v
  rw [← Trivialization.symm_coordChangeL (R := ℂ) (D.trivialization k) (C.trivialization j) ⟨hj,hk⟩]
  exact ((D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)).symm_apply_apply v

variable [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

theorem frameChange_smooth (j : C.Index) (k : D.Index) :
    ContDiffOn ℝ ∞ (C.frameChange D j k) (C.mixedTransition D j k).source := by
  have h := (D.reverseFrameChange_smooth C k j).comp
    (SmoothChartLocalLp.transition_smooth (C.chart j) (D.chart k) (C.chart_smooth j) (D.chart_smooth k))
    (fun y hy ↦ ((C.mixedTransition D j k).mapsTo hy))
  apply h.congr
  intro y hy
  dsimp only [Function.comp_apply,frameChange,reverseFrameChange]
  exact congrArg (fun x : M ↦ ((D.trivialization k).coordChangeL ℂ (C.trivialization j) x).toContinuousLinearMap)
    (C.mixedTransition_inverse D j k hy).symm

end ANNS.SmoothBundle.CoordinateCover
