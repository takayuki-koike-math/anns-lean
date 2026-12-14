module

public import ANNS.ChapterI.SubmeanWeighted
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # From weighted submeans to the polar form of the area estimate
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

theorem SubharmonicOn.translate (hu : SubharmonicOn u U) (c : ℂ) :
    SubharmonicOn (fun z ↦ u (z + c)) ((fun z ↦ z + c) ⁻¹' U) := by
  refine ⟨hu.upper.comp (continuous_id.add continuous_const).continuousOn (fun _ h ↦ h),?_⟩
  intro z hz
  filter_upwards [hu.mean (z+c) hz] with r hr
  intro b
  convert hr b using 2
  simp only [circleAverage_def,circleMap]
  congr 2
  funext θ
  rw [add_right_comm z c]
  rfl

theorem SubharmonicOn.circle (hu : SubharmonicOn u U) (hr : 0 < r)
    (hs : closedBall c r ⊆ U) (b : ℝ) :
    clip b u c ≤ circleAverage (clip b u) c r := by
  have he : closedBall (0 : ℂ) r ⊆ (fun z ↦ z + c) ⁻¹' U := by
    intro z hz
    exact hs (by simpa [mem_closedBall,dist_eq_norm] using hz)
  have hp := (hu.translate c).poisson_clip he (mem_ball_self hr) b
  rw [← circleAverage_map_add_const]
  refine (show clip b u c = clip b (fun z ↦ u (z + c)) 0 by simp [clip]).le.trans (hp.trans_eq ?_)
  apply circleAverage_congr_sphere
  rw [abs_of_pos hr]
  intro y hy
  have e : poissonKernel 0 0 y = 1 := by
    simp [poissonKernel_def,mem_sphere_zero_iff_norm.mp hy,hr.ne']
  change poissonKernel 0 0 y * clip b u (y+c) = _
  rw [e,one_mul]

theorem circle_angular (v : ℂ → ℝ) (c : ℂ) (r : ℝ) :
    circleAverage v c r = (2 * π)⁻¹ * ∫ θ in Ioo (-π) π,v (circleMap c r θ) := by
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ ↦ v (circleMap c r θ)),
    show 2 * π + -π = π by ring,zero_add,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rfl

theorem polar_pos (h : ∀ r : ℝ,0 < r → circleAverage v c r ≥ 0) :
    0 ≤ ∫ z,v z := by
  rw [← integral_add_left_eq_self v c,
      ← Complex.integral_comp_polarCoord_symm (fun z ↦ v (c + z)),polarCoord_target]
  change 0 ≤ ∫ p in Ioi 0 ×ˢ Ioo (-π) π, p.1 • v (c + Complex.polarCoord.symm p) ∂(volume.prod volume)
  by_cases hi : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • v (c + Complex.polarCoord.symm p))
      (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume)
  · rw [setIntegral_prod _ hi]
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have e : (fun θ : ℝ ↦ (t,θ).1 • v (c + Complex.polarCoord.symm (t,θ))) =
        fun θ ↦ t * v (circleMap c t θ) := by
      funext θ
      simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_ofReal_mul_I]
    rw [e,integral_const_mul]
    have ht' := h t ht
    rw [circle_angular] at ht'
    exact mul_nonneg (le_of_lt ht) (nonneg_of_mul_nonneg_right ht' (by positivity))
  · rw [integral_undef hi]

theorem area_nonneg (h : ∀ t : ℝ,0 < t → t < r → 0 ≤ circleAverage v c t) :
    0 ≤ ∫ z in ball c r,v z := by
  rw [← integral_indicator measurableSet_ball]
  apply polar_pos (c := c)
  intro t ht
  by_cases he : t < r
  · rw [circleAverage_congr_sphere (f₂ := v) (by
      rw [abs_of_pos ht]
      exact fun z hz ↦ indicator_of_mem (show z ∈ ball c r from (mem_sphere.mp hz).trans_lt he) _)]
    exact h t ht he
  · rw [circleAverage_congr_sphere (f₂ := fun _ ↦ (0 : ℝ)) (by
      rw [abs_of_pos ht]
      exact fun z hz ↦ indicator_of_notMem (show z ∉ ball c r from
        fun hz' ↦ he ((mem_sphere.mp hz).symm.trans_lt hz')) _),circleAverage_const]

end ANNS.OneVariable
