module

public import ANNSUedaBridge.HermanAngleHeight

/-! # ANNS III.3.11. The angular band and the central unit step. -/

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
theorem Spacious.angular_small (a : Spacious A d r) : 2/d ≤ 1/10000 := by
  rw [div_le_iff₀ a.height]
  linarith [a.tall]

theorem Spacious.angle_central (a : Spacious A d r) (i : z ∈ band 3) :
    discAngle A d z ∈ band (r+3) := by
  apply (a.angle_height (band_mono (by norm_num) i)).trans
  have h := div_le_self (by norm_num : (0:ℝ) ≤ 1) a.long.le
  apply (mul_le_mul_of_nonneg_right (add_le_add h a.angular_small) (abs_nonneg z.im)).trans
  change |z.im| ≤ 3 at i
  linarith [a.wide]

theorem small_step (i : z ∈ band 3) (e : ‖w-z-1‖ ≤ 1/10000) :
    w ∈ band 4 ∧ ‖w-z‖ ≤ 2 := by
  have u := (abs_im_le_norm _).trans e
  rw [sub_im,one_im,sub_zero,sub_im] at u
  have b := norm_le_norm_sub_add (w-z) 1
  rw [norm_one] at b
  change |z.im| ≤ 3 at i
  exact ⟨show |w.im| ≤ 4 by linarith [abs_sub_abs_le_abs_sub w.im z.im],by linarith⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
