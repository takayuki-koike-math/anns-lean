module

public import ANNSUedaBridge.CylinderSlice

/-! # ANNS III.3.12. One unit of buffer for each Cauchy estimate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open scoped ContDiff
open Complex


theorem im_sub_dist (z w : ℂ) : |z.im - w.im| ≤ dist z w := by
  simpa only [sub_im,dist_eq_norm] using abs_im_le_norm (z-w)

theorem re_sub_dist (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  simpa only [sub_re,dist_eq_norm] using abs_re_le_norm (z-w)

theorem Decay.derivative (d : Decay M b F) (h : 0 ≤ M) (t : a + 1 ≤ b) :
    Decay (3*M) a (deriv F) := by
  refine ⟨fun z hz => (d.reg z (by linarith)).deriv,fun z hz => ?_⟩
  have hq {w : ℂ} (hw : w ∈ closedBall z 1) : z.im - 1 ≤ w.im := by
    have u := (abs_le.mp ((im_sub_dist w z).trans (mem_closedBall.mp hw))).1
    linarith
  have hr : AnalyticOnNhd ℂ F (closedBall z 1) :=
    fun w hw => d.reg w (by linarith [hq hw])
  rw [← div_one (3*M*_)]
  apply norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    exact hr.differentiableOn
  intro w hw
  have hv := hq (sphere_subset_closedBall hw)
  refine (d.bound w (by linarith)).trans ?_
  calc
    _ ≤ M * Real.exp (1 + -z.im) := by gcongr; linarith
    _ ≤ 3*M * Real.exp (-z.im) := by
      rw [Real.exp_add,← mul_assoc,mul_comm M]
      gcongr
      linarith [Real.exp_one_lt_d9]

structure Jets (M : ℝ) (F : ℂ → ℂ) : Prop where
  nonneg : 0 ≤ M
  value : Decay M 0 F
  first : Decay M 0 (deriv F)
  second : Decay M 0 (deriv (deriv F))
  third : Decay M 0 (deriv (deriv (deriv F)))

theorem Decay.jets (d : Decay M 3 F) (h : 0 ≤ M) : Jets (27*M) F := by
  have e := d.derivative h (by norm_num : (2:ℝ) + 1 ≤ 3)
  have p := e.derivative (by positivity) (by norm_num : (1:ℝ) + 1 ≤ 2)
  have q := p.derivative (by positivity) (by norm_num : (0:ℝ) + 1 ≤ 1)
  exact ⟨by positivity,d.mono (by linarith) (by norm_num),e.mono (by linarith) (by norm_num),
    p.mono (by linarith) (by norm_num),q.mono (by linarith) le_rfl⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
