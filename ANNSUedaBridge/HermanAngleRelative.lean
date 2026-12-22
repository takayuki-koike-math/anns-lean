module

public import ANNSUedaBridge.HermanAnglePositive

/-! # ANNS III.3.11. Control of relative angular displacement on the central band. -/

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
theorem angle_zero (A d : ℝ) : discAngle A d 0 = 0 := by simp [discAngle]

theorem Spacious.relative_angle (a : Spacious A d r) (i : z ∈ band 4) (j : w ∈ band 4) :
    ‖discAngle A d z - discAngle A d w - (z-w)/A‖ ≤ 2/d*‖z-w‖ := by
  have t := (band_convex (4:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun _ hz => (a.error_diff hz).differentiableAt) (fun _ => a.error_le) j i
  have e : discAngle A d z - discAngle A d w - (z-w)/A =
      angleError A d z-angleError A d w := by
    rw [sub_div,discAngle,discAngle,angleError,angleError]
    abel
  rw [e]
  exact t
end Herman
end
end ANNS.ChapterIII.Dynamics
