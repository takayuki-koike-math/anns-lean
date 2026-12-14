module

public import ANNS.ChapterI.BundlePrimalTransitions
public import ANNS.ChapterI.ConnectionFromFrame

/-! # I.8.22. Gauge compatibility of the zero connection in a third frame -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] in
theorem frame_product (i j k : C.Index) {x : M} (hi : x ∈ (C.chart i).source)
    (hj : x ∈ (C.chart j).source) (hk : x ∈ (C.chart k).source) :
    ((C.trivialization j).coordChangeL ℂ (C.trivialization i) x).toContinuousLinearMap.comp
      ((C.trivialization k).coordChangeL ℂ (C.trivialization j) x).toContinuousLinearMap =
        ((C.trivialization k).coordChangeL ℂ (C.trivialization i) x).toContinuousLinearMap := by
  have hu := C.source_subset i hi
  have hv := C.source_subset j hj
  have hw := C.source_subset k hk
  apply ContinuousLinearMap.ext
  intro v
  change (C.trivialization j).coordChangeL ℂ (C.trivialization i) x
    ((C.trivialization k).coordChangeL ℂ (C.trivialization j) x v) =
      (C.trivialization k).coordChangeL ℂ (C.trivialization i) x v
  rw [Trivialization.coordChangeL_apply (R:=ℂ) _ _ ⟨hv,hu⟩,
    Trivialization.coordChangeL_apply (R:=ℂ) _ _ ⟨hw,hv⟩,
    Trivialization.coordChangeL_apply (R:=ℂ) _ _ ⟨hw,hu⟩,
    ← (C.trivialization j).symmₗ_apply (R:=ℂ) hv]
  have hr := congrFun ((C.trivialization j).coe_linearMapAt_of_mem (R:=ℂ) hv)
    ((C.trivialization k).symm x v)
  rw [← hr,(C.trivialization j).symmₗ_linearMapAt hv]

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] in
theorem triple_frame (j k i : C.Index) {y : E}
    (hy : y ∈ (C.mixedTransition C j k).source) (hi : (C.chart j).symm y ∈ (C.chart i).source) :
    (C.frameChange C j k y).comp (C.frameChange C k i (C.mixedTransition C j k y)) =
      C.frameChange C j i y ∧
    (C.reverseFrameChange C j i y).comp (C.frameChange C j k y) =
      C.reverseFrameChange C k i (C.mixedTransition C j k y) := by
  unfold frameChange reverseFrameChange
  rw [C.mixedTransition_inverse C j k hy]
  have hj := (C.chart j).map_target hy.1
  exact ⟨C.frame_product j k i hj hy.2 hi,C.frame_product i j k hi hj hy.2⟩

variable [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

open ConnectionForms

def localMatrix (j i : C.Index) :=
  fromFrame E (Fin r → ℂ) (C.frameChange C j i) (C.reverseFrameChange C j i)

theorem localMatrix_smooth (j i : C.Index) {y : E}
    (hy : y ∈ (C.mixedTransition C j i).source) :
    ContDiffAt ℝ ∞ (C.localMatrix j i) y :=
  fromFrame_smooth _ _ _ _ ((C.frameChange_smooth C j i).contDiffAt
    ((C.mixedTransition C j i).open_source.mem_nhds hy))
    ((C.reverseFrameChange_smooth C j i).contDiffAt
      ((C.mixedTransition C j i).open_source.mem_nhds hy))

theorem localMatrix_gauge (j k i : C.Index) {y : E}
    (hy : y ∈ (C.mixedTransition C j k).source) (hi : (C.chart j).symm y ∈ (C.chart i).source)
    (u : E) :
    fderiv ℝ (C.frameChange C j k) y u + (C.localMatrix j i y u).comp (C.frameChange C j k y) =
      (C.frameChange C j k y).comp (C.localMatrix k i (C.mixedTransition C j k y)
        (fderiv ℝ (C.mixedTransition C j k) y u)) := by
  have hj : y ∈ (C.mixedTransition C j i).source := ⟨hy.1,hi⟩
  have hkj : C.mixedTransition C j k y ∈ (C.mixedTransition C k i).source :=
    ⟨((C.mixedTransition C j k).mapsTo hy).1,by
      change (C.chart k).symm (C.mixedTransition C j k y) ∈ (C.chart i).source
      rw [C.mixedTransition_inverse C j k hy]
      exact hi⟩
  have h₁ := (C.mixedTransition C j i).open_source.mem_nhds hj
  have h₂ := (C.mixedTransition C k i).open_source.mem_nhds hkj
  have h₃ := (C.mixedTransition C j k).open_source.mem_nhds hy
  have ht : ContDiffOn ℝ ∞ (C.mixedTransition C j k) (C.mixedTransition C j k).source :=
    SmoothChartLocalLp.transition_smooth _ _ (C.chart_smooth j) (C.chart_smooth k)
  apply fromFrame_gauge _ _ _ _ _ _ _ _
    (((C.reverseFrameChange_smooth C j i).contDiffAt h₁).differentiableAt (by simp))
    (((C.reverseFrameChange_smooth C k i).contDiffAt h₂).differentiableAt (by simp))
    (((C.frameChange_smooth C j k).contDiffAt h₃).differentiableAt (by simp))
    ((ht.contDiffAt h₃).differentiableAt (by simp)) _
    (C.frameChange_comp_reverse C j i hj) (C.triple_frame j k i hy hi).1 u
  filter_upwards [h₁,h₃] with z hz hz'
  exact (C.triple_frame j k i hz' hz.2).2

end ANNS.SmoothBundle.CoordinateCover
