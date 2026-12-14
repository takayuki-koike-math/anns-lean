module

public import ANNS.ChapterI.CircleChartCompletion
public import ANNS.ChapterI.CircleEuclideanMetric

/-! # The exact circle L² normalization in the chart completion

At order zero the square partition cancels exactly, so the chart norm
is the Euclidean arclength integral, not merely an equivalent norm.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem circle_chart_zero_norm_sq (f : smoothCircle) :
    ‖(bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) 0
      (smoothFamily (bundleCover (2*Real.pi)) f)‖^2=
      ∫ t in 0..2*Real.pi,‖f.val (t : AddCircle (2*Real.pi))‖^2 := by
  rw [circle_chart_norm_sq]
  simp only [PeriodicBounds.energy,zero_add,Finset.sum_range_one,iteratedDeriv_zero]
  have hi (i : (anglePartition (2*Real.pi)).Index) :
      IntervalIntegrable (fun t ↦ ‖periodicProduct f i t‖^2) volume 0 (2*Real.pi) :=
    ((periodicProduct_smooth f i).continuous.norm.pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ ↦ hi i)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [periodicProduct,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← Finset.sum_mul,(anglePartition (2*Real.pi)).sum_sq,one_mul]

theorem circle_chart_zero_fourier_norm_sq (f : smoothCircle) :
    ‖(bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) 0
      (smoothFamily (bundleCover (2*Real.pi)) f)‖^2=(2*Real.pi)*‖smoothFourierLM 0 f‖^2 := by
  rw [circle_chart_zero_norm_sq]
  simpa only [PeriodicBounds.energy,zero_add,Finset.sum_range_one,iteratedDeriv_zero] using
    periodic_energy_fourier_norm 0 f

theorem chartFourierEquiv_zero_norm (u :
    (bundleCover (2*Real.pi)).SobolevSpace (bundlePartition (2*Real.pi)) 0) :
    ‖u‖=Real.sqrt (2*Real.pi)*‖chartFourierEquiv 0 u‖ := by
  refine ((bundleCover (2*Real.pi)).sobolevInclusion_dense (bundlePartition (2*Real.pi)) 0).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨s,rfl⟩
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv (bundleCover (2*Real.pi))).surjective s
  simp only [smoothFamilyEquiv_apply,chartFourierEquiv_inclusion]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt circle_period_pos.le]
  exact circle_chart_zero_fourier_norm_sq f

theorem unitCircleRepresentative_contMDiff
    (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))
    (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ (C.chart j).source))
    {k l : ℕ} (hlk : l < k) (u : C.SobolevSpace P k) :
    ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) l (fun z : Circle ↦
      sobolevContinuousRepresentative C P (lt_of_le_of_lt (Nat.zero_le l) hlk) u
        (unitCircleHomeomorph.symm z)) :=
  (sobolevRepresentative_contMDiff C P hlk u).comp
    (unitCircleHomeomorph_symm_contMDiff.of_le (by simp))

end ANNS.CircleStandard
