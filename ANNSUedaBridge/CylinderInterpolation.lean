module

public import ANNSUedaBridge.CylinderRatio

/-! # ANNS III.3.12. Interpolating an analytic translation across the overlap. -/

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


def blend (A : ℝ) (F : ℂ → ℂ) (z : ℂ) := z + rise (z.re-A) * F (z-A)

theorem blend_derivative (h : AnalyticAt ℂ F (z-A)) :
    HasFDerivAt (blend A F) (jac (valDz A F z) (valBar A F z)) z := by
  have hr := (rise_smooth.differentiable (by simp) (z.re-A)).hasDerivAt
  have hr' := hr.ofReal_comp.hasFDerivAt.comp z (reCLM.hasFDerivAt.sub_const A)
  have hf := (h.differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id' z).sub_const (A:ℂ))).hasFDerivAt.restrictScalars ℝ
  have ht := (hasFDerivAt_id (𝕜 := ℝ) z).add (hr'.mul hf)
  refine ht.congr_fderiv ?_
  apply jac_cartesian
  · simp [valBar,valDz,slopeCut]
    ring
  · simp [valBar,valDz,slopeCut]
    ring

def interpolate (A : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  if 0 < z.im then blend A F z else z

theorem interpolate_away (hx : z.re - A ≤ -2/5) (F : ℂ → ℂ) : interpolate A F z = z := by
  simp [interpolate,blend,rise_left hx]

theorem interpolate_top (hx : -3/10 ≤ z.re-A) (hy : 0 < z.im) (F : ℂ → ℂ) :
    interpolate A F z = z + F (z-A) := by
  simp [interpolate,hy,blend,rise_right hx]

theorem interpolate_small (d : Decay M 0 F) (z : ℂ) :
    ‖interpolate A F z - z‖ ≤ M * Real.exp (-z.im) := by
  have hm : 0 ≤ M := by simpa using (norm_nonneg _).trans (d.bound 0 (by simp))
  rw [interpolate]
  split
  next hy =>
    rw [blend,add_sub_cancel_left,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    · simpa using d.bound (z-A) (by simpa using hy.le)
    · rw [rise,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  simp only [sub_self,norm_zero]
  positivity

end Renormalization
end
end ANNS.ChapterIII.Dynamics
