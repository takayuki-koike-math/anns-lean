module

public import ANNS.ChapterIII.KernelScaling

/-! # ANNS III.2.82. Convolution on a smaller ball, written as translated means of a single kernel. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

def smooth (s : ℝ) (f : H n → ℝ) : H n → ℝ :=
  rho s ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

theorem smooth_integral (s : ℝ) (f : H n → ℝ) (x : H n) :
    smooth s f x = ∫ y, rho s (x-y) * f y := by
  simp only [smooth,convolution_eq_swap,ContinuousLinearMap.lsmul_apply,smul_eq_mul]

theorem smooth_contDiff (hs : 0 < s) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (smooth s f) :=
  HasCompactSupport.contDiff_convolution_left _ (n := ⊤) (rho_compact hs) (rho_smooth s) hf

theorem smooth_neg (s : ℝ) (f : H n → ℝ) : smooth s (-f) = -smooth s f := by
  ext x
  simp [smooth_integral,integral_neg]

theorem smooth_unscaled (hs : 0 < s) (f : H n → ℝ) (x : H n) :
    smooth s f x = ∫ v, kernel v * f (x+s • v) := by
  simp only [smooth,convolution_def,ContinuousLinearMap.lsmul_apply,smul_eq_mul,rho,mul_assoc]
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun v ↦ kernel v * f (x - s • v)) hs.le
  simp only [smul_inv_smul₀ hs.ne',smul_eq_mul] at h
  rw [integral_const_mul,h,inv_mul_cancel_left₀ (by positivity),← (phase_preserves volume
    (w := (-1:ℂ)) (by simp)).integral_comp
    (unitAction (H n) (-1) (by simp)).toHomeomorph.measurableEmbedding]
  have hn (v : H n) : kernel (-v) = kernel v := by
    simpa using kernel_phase (w := (-1:ℂ)) (by simp) v
  simp only [neg_one_smul,hn,smul_neg,sub_neg_eq_add]

theorem smooth_ball (hs : 0 < s) (f : H n → ℝ) (x : H n) :
    smooth s f x = ∫ v in ball (0:H n) 1, kernel v * f (x+s • v) := by
  rw [smooth_unscaled hs,setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro v hv
  rw [kernel_zero (show 1 ≤ ‖v‖ by simpa [mem_ball] using hv),zero_mul]

theorem shift_mem (x : H n) (hs : 0 ≤ s) (hst : s ≤ t) {v : H n}
    (hv : v ∈ closedBall 0 1) : x+s • v ∈ closedBall x t := by
  rw [mem_closedBall_iff_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs]
  exact (mul_le_of_le_one_right hs (mem_closedBall_zero_iff.mp hv)).trans hst

theorem smooth_eqOn (hs : 0 < s) (he : EqOn f g (closedBall x s)) :
    smooth s f x = smooth s g x := by
  rw [smooth_ball hs,smooth_ball hs]
  exact setIntegral_congr_fun measurableSet_ball fun _ hv ↦
    congrArg _ (he (shift_mem x hs.le le_rfl (ball_subset_closedBall hv)))

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
