module

public import ANNS.ChapterI.AdaptedFormSmooth
public import ANNS.ChapterI.ConnectionPullback
public import ANNS.ChapterI.ComplexBundleSmoothness

/-! # Actual dual frame changes and tangent-form overlaps

The transition is the transpose of the inverse primal frame change. Its
smoothness and its action on actual dependent tangent-form coordinates are
proved from bundle trivializations and inverse-chart derivatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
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

local instance instBundleDualTransitionDualGroup : NormedAddCommGroup ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleDualTransitionDualReal : NormedSpace ℝ ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleDualTransitionDualComplex : NormedSpace ℂ ((Fin r → ℂ) →L[ℂ] ℂ) := inferInstance
local instance instBundleDualTransitionEndGroup :
    NormedAddCommGroup (((Fin r → ℂ) →L[ℂ] ℂ) →L[ℂ] ((Fin r → ℂ) →L[ℂ] ℂ)) := inferInstance
local instance instBundleDualTransitionEndReal :
    NormedSpace ℝ (((Fin r → ℂ) →L[ℂ] ℂ) →L[ℂ] ((Fin r → ℂ) →L[ℂ] ℂ)) := inferInstance

def reverseFrameChange (j : C.Index) (k : D.Index) (y : E) : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) :=
  ((C.trivialization j).coordChangeL ℂ (D.trivialization k) ((C.chart j).symm y)).toContinuousLinearMap

def dualFrameChange (j : C.Index) (k : D.Index) (y : E) :
    ((Fin r → ℂ) →L[ℂ] ℂ) →L[ℂ] ((Fin r → ℂ) →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ (Fin r → ℂ) (Fin r → ℂ) ℂ).flip (C.reverseFrameChange D j k y)

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)] in
theorem dualFrameChange_apply (j : C.Index) (k : D.Index) (y : E)
    (ℓ : (Fin r → ℂ) →L[ℂ] ℂ) (v : Fin r → ℂ) :
    C.dualFrameChange D j k y ℓ v=ℓ (C.reverseFrameChange D j k y v) := rfl

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)] in
theorem dualFormCoordinate_transition {p : ℕ}
    (η : DualFormSection (E := E) (B := B) (Fin p)) (j : C.Index) (k : D.Index)
    {y : E} (hy : y ∈ (C.mixedTransition D j k).source) :
    C.dualFormCoordinate η j y=
      ConnectionForms.coefficientAction E ((Fin r → ℂ) →L[ℂ] ℂ) p (C.dualFrameChange D j k y)
        ((D.dualFormCoordinate η k (C.mixedTransition D j k y)).compContinuousLinearMap
          (fderiv ℝ (C.mixedTransition D j k) y)) := by
  have hj := C.source_subset j ((C.chart j).map_target hy.1)
  have hk : (C.chart j).symm y ∈ (D.trivialization k).baseSet := D.source_subset k hy.2
  ext v z
  have hframe : (D.trivialization k).symmₗ ℂ ((C.chart j).symm y)
      (C.reverseFrameChange D j k y z)=(C.trivialization j).symmₗ ℂ ((C.chart j).symm y) z := by
    change (D.trivialization k).symmₗ ℂ ((C.chart j).symm y)
      ((C.trivialization j).coordChangeL ℂ (D.trivialization k) ((C.chart j).symm y) z)=_
    rw [Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨hj,hk⟩,
      ← (C.trivialization j).symmₗ_apply (R := ℂ) hj]
    have hr := congrFun ((D.trivialization k).coe_linearMapAt_of_mem (R := ℂ) hk)
      ((C.trivialization j).symmₗ ℂ ((C.chart j).symm y) z)
    rw [← hr,(D.trivialization k).symmₗ_linearMapAt hk]
  rw [ConnectionForms.coefficientAction_apply,dualFrameChange_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    dualFormCoordinate_apply,dualFormCoordinate_apply]
  rw [ChartTangentMaps.inverseTangent_transition (C.chart j) (D.chart k)
    (C.chart_smooth j) (D.chart_smooth k) hy]
  have hb := C.mixedTransition_inverse D j k hy
  erw [hb]
  rw [hframe]
  rfl

variable [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

theorem reverseFrameChange_smooth (j : C.Index) (k : D.Index) :
    ContDiffOn ℝ ∞ (C.reverseFrameChange D j k) (C.mixedTransition D j k).source := by
  have hr : ContDiffOn ℝ ∞ (fun y ↦
      ((C.trivialization j).coordChangeL ℝ (D.trivialization k) ((C.chart j).symm y) :
        (Fin r → ℂ) →L[ℝ] (Fin r → ℂ))) (C.mixedTransition D j k).source :=
    ((contMDiffOn_coordChangeL (IB := 𝓘(ℝ,E)) (C.trivialization j) (D.trivialization k)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth j)).mono inter_subset_left)
      (fun y hy ↦ ⟨C.source_subset j ((C.chart j).map_target hy.1),D.source_subset k hy.2⟩)).contDiffOn
  have hc := (ComplexBundle.recoverComplexLinearMap (Fin r → ℂ) (Fin r → ℂ)).contDiff.comp_contDiffOn hr
  apply hc.congr
  intro y hy
  have he : ((C.reverseFrameChange D j k y).restrictScalars ℝ)=
      ((C.trivialization j).coordChangeL ℝ (D.trivialization k) ((C.chart j).symm y) :
        (Fin r → ℂ) →L[ℝ] (Fin r → ℂ)) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (Trivialization.coordChangeL_apply (R := ℂ) _ _
      ⟨C.source_subset j ((C.chart j).map_target hy.1),D.source_subset k hy.2⟩ v).trans
      (Trivialization.coordChangeL_apply (R := ℝ) _ _
        ⟨C.source_subset j ((C.chart j).map_target hy.1),D.source_subset k hy.2⟩ v).symm
  dsimp only [Function.comp_apply]
  rw [← he,ComplexBundle.recoverComplexLinearMap_restrict]

theorem dualFrameChange_smooth (j : C.Index) (k : D.Index) :
    ContDiffOn ℝ ∞ (C.dualFrameChange D j k) (C.mixedTransition D j k).source := by
  exact ((ContinuousLinearMap.compL ℂ (Fin r → ℂ) (Fin r → ℂ) ℂ).flip.restrictScalars ℝ).contDiff.comp_contDiffOn
    (C.reverseFrameChange_smooth D j k)

end ANNS.SmoothBundle.CoordinateCover
