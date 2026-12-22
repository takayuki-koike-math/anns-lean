module

public import ANNSUedaBridge.CollarSchwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # ANNS III.3.12. A compatible choice of logarithm near one. -/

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
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


theorem log_domain (h : ‖z-1‖ ≤ 1/2) : z ∈ slitPlane := by
  have t := (abs_le.mp ((abs_re_le_norm _).trans h)).1
  rw [sub_re,one_re] at t
  exact mem_slitPlane_iff.mpr (.inl (by linarith))

theorem log_valid (h : ‖z-1‖ ≤ 1/2) : exp (log z) = z :=
  exp_log (slitPlane_ne_zero (log_domain h))

theorem log_estimate (h : ‖z-1‖ ≤ 1/2) : ‖log z‖ ≤ (3/2)*‖z-1‖ := by
  simpa only [add_sub_cancel] using norm_log_one_add_half_le_self h

theorem log_offset (h : ‖z-1‖ ≤ 1/2) (hu : ‖u‖ ≤ 1) :
    log (z * exp u) = log z + u := by
  have t := (abs_im_le_norm (log z + u)).trans (norm_add_le _ _)
  have b : |(log z+u).im| < Real.pi := by linarith [log_estimate h,Real.pi_gt_three]
  convert log_exp (abs_lt.mp b).1 (abs_lt.mp b).2.le using 2
  rw [exp_add,log_valid h]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
