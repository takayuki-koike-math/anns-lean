module

public import ANNSUedaBridge.AbelEquation

/-! # ANNS III.3.16. Holomorphy of the difference limit by normal convergence. -/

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

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

namespace Control
variable (h : Control f R ε)
include h

theorem regular (hw : w ∈ Half R) : AnalyticOnNhd ℂ (potential f w) (Half R) := by
  intro z hz
  let B := ‖z - w‖ + 1
  let S := Half R ∩ ball w B
  have hS : IsOpen S := (half_open _).inter isOpen_ball
  have hzS : z ∈ S := ⟨hz,mem_ball.mpr (by rw [dist_eq_norm];exact lt_add_one _)⟩
  have hsum := tendstoUniformlyOn_tsum_nat (f := fun n x => defect f n x w) (s := S)
    (h.summable.mul_right (2*B)) (by
      intro n x hx
      apply (h.bound hx.1 hw n).trans
      have v : ‖x-w‖ ≤ B := (show ‖x-w‖ < B by rw [← dist_eq_norm];exact hx.2).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v (by norm_num)) (h.nonneg n))
  have a : AnalyticAt ℂ (fun x => ∑' n, defect f n x w) z :=
    (hsum.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun _ => DifferentiableOn.fun_sum fun i _ =>
        (h.defect_regular w i).mono inter_subset_left) hS).analyticAt (hS.mem_nhds hzS)
  exact (analyticAt_id.sub analyticAt_const).add a

theorem coordinate (hw : w ∈ Half R) :
    Coordinate (shift f) (Half R) (potential f w) :=
  ⟨h.regular hw,h.injective hw,fun _ => h.step hw⟩

end Control
end Fatou
end
end ANNS.ChapterIII.Dynamics
