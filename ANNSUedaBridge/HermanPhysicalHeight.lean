module

public import ANNSUedaBridge.HermanPhysicalVertical

/-! # ANNS III.3.11. Height bound for the physical angle relative to the axis. -/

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
theorem Spacious.angular_shrink (a : Spacious A d r) :
    (1/A + 2/d) * (101/100) ≤ shrink A := by
  unfold shrink
  have e : 5/4/A = 5/4*(1/A) := by ring
  rw [e]
  linarith only [a.angular_small,div_pos zero_lt_one a.pos]

theorem PeriodData.physical_height (a : PeriodData A d r F J)
    (i : z.re ∈ Icc (-1/1000) (A+1/1000)) (h : z ∈ band 2) :
    |(physicalAngle A d J z).im| ≤ shrink A * |z.im| := by
  have v := a.window_inverse i h
  have t := a.window_lower v
  rw [a.window_back (small_window i h)] at t
  have u : |(invFun J z).im| ≤ 101/100*|z.im| := by linarith [abs_nonneg z.im]
  apply (a.angle_height (band_mono (by norm_num) v.2)).trans
  have q : 0 ≤ 1/A + 2/d := by have := a.height; have := a.pos; positivity
  apply (mul_le_mul_of_nonneg_left u q).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right a.angular_shrink (abs_nonneg _)
end Herman
end
end ANNS.ChapterIII.Dynamics
