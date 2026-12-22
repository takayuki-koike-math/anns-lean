module

public import ANNSUedaBridge.HermanAngleRelative

/-! # ANNS III.3.11. The real axis and the imaginary displacement of the angular chart. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem Spacious.angle_axis (a : Spacious A d r) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => (discAngle A d t).re) x := by
  have h : DifferentiableOn ℂ (discAngle A d) (strip 4) := fun z p =>
    (a.angle_diff (show |z.im| < 4 from p).le).differentiableAt.differentiableWithinAt
  exact (h.analyticAt ((strip_open _).mem_nhds
    (strip_axis (by norm_num : (0:ℝ)<4) x))).re_ofReal

theorem vertical_norm (z : ℂ) : ‖z-(z.re:ℂ)‖ = |z.im| := by
  apply le_antisymm
  · simpa only [sub_re,sub_im,ofReal_re,ofReal_im,sub_self,abs_zero,zero_add,sub_zero] using
      norm_le_abs_re_add_abs_im (z-(z.re:ℂ))
  simpa only [sub_im,ofReal_im,sub_zero] using abs_im_le_norm (z-(z.re:ℂ))

theorem Spacious.angle_height (a : Spacious A d r) (i : z ∈ band 4) :
    |(discAngle A d z).im| ≤ (1/A + 2/d)*|z.im| := by
  have u := a.relative_angle i (real_mem (by norm_num) z.re)
  have v := (abs_im_le_norm _).trans u
  rw [sub_im,sub_im,a.angle_im,sub_zero,div_ofReal_im,sub_im,ofReal_im,sub_zero,
    vertical_norm] at v
  rw [add_mul,one_div,inv_mul_eq_div]
  have h := (abs_sub_abs_le_abs_sub _ _).trans v
  rw [abs_div,abs_of_pos a.pos] at h
  linarith
end Herman
end
end ANNS.ChapterIII.Dynamics
