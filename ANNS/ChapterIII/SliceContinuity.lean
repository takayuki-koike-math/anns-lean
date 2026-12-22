module

public import ANNS.ChapterIII.SliceLinearity

/-! # ANNS III.2.114. Continuity of each Cauchy integral on a fixed compact stage of test functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open ANNS.SmoothVectorSupported

theorem coordinate_control (i : Fin n) (K : Compacts (H n)) (z : H n) :
    ∃ D : Set ℂ,IsCompact D ∧ ∀ w : ℂ,w ∉ D → z + w • e i ∉ (K : Set (H n)) := by
  refine ⟨(fun y : H n ↦ y i - z i) '' (K : Set (H n)),
    K.isCompact.image (by fun_prop),fun w hw hy ↦ ?_⟩
  exact hw ⟨_,hy,by simp [e]⟩

theorem solveOne_continuous (i : Fin n) (K : Compacts (H n)) (z : H n) :
    Continuous (fun φ : Space (F := ℂ) K ↦ solveOne i φ z) := by
  let : FirstCountableTopology (Space (F := ℂ) K) := firstCountable K
  let T : Space (F := ℂ) K →L[ℝ] BoundedContinuousFunction (H n) ℂ :=
    ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
  obtain ⟨D,hD,hz⟩ := coordinate_control i K z
  have hq := (kernel_L1.integrableOn_isCompact hD).norm
  simp only [solveOne_integral]
  apply continuous_const.mul
  apply Continuous.neg
  refine continuous_iff_continuousAt.mpr fun φ ↦ ?_
  refine continuousAt_of_dominated (bound := D.indicator
    (fun w ↦ ‖w⁻¹‖ * (‖T φ‖ + 1))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun ψ ↦
      (line_integrable i ψ.contDiff ψ.hasCompactSupport z).aestronglyMeasurable
  · filter_upwards [T.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖T φ‖ < ‖T φ‖ + 1 from lt_add_one _))] with ψ hψ
    filter_upwards with w
    by_cases hw : w ∈ D
    · rw [indicator_of_mem hw,norm_mul]
      exact mul_le_mul_of_nonneg_left (((T ψ).norm_coe_le_norm _).trans hψ.le) (norm_nonneg _)
    rw [indicator_of_notMem hw,ψ.zero_on_compl (hz w hw)]
    simp
  · exact (integrable_indicator_iff hD.measurableSet).mpr (hq.mul_const _)
  · filter_upwards with w
    exact (continuous_const.mul (show Continuous (fun ψ : Space (F := ℂ) K ↦
      ψ (z+w • e i)) from continuous_eval_const _)).continuousAt

end ANNS.ChapterIII.LocalDolbeault
