module

public import ANNSUedaBridge.HardyModel

/-! # ANNS III.3.13. Bounded evaluation on the open unit disk. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℕ → ℂ}

theorem eval_norm (s : ℕ) (a : H) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖coef s a n * z^n‖) := by
  simp only [norm_mul,norm_pow]
  exact summable s a (norm_nonneg _) hz

theorem eval_sum (s : ℕ) (a : H) (z : ℂ) :
    realize s a z = ∑' n : ℕ, coef s a n * z^n := by
  unfold realize FormalMultilinearSeries.sum
  apply tsum_congr
  intro n
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm,expansion_coeff]

theorem eval_bound (s : ℕ) (a : H) (hz : ‖z‖ < 1) :
    ‖realize s a z‖ ≤ (∑' n : ℕ, ‖z‖^n) * ‖a‖ := by
  rw [eval_sum,← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (eval_norm s a hz)).trans
    ((eval_norm s a hz).tsum_le_tsum ?_ ((summable_geometric_of_lt_one
      (norm_nonneg _) hz).mul_right _))
  intro n
  rw [norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left (coef_le _ _ _) (by positivity)

def ev (s : ℕ) (hz : ‖z‖ < 1) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous ({
    toFun := fun a => realize s a z
    map_add' := by
      intro a b
      simp only [eval_sum,coef_add,add_mul]
      exact ((eval_norm s a hz).of_norm.tsum_add (eval_norm s b hz).of_norm)
    map_smul' := by
      intro c a
      simp only [eval_sum,coef_smul,RingHom.id_apply,smul_eq_mul,mul_assoc,tsum_mul_left]
  } : H →ₗ[ℂ] ℂ) _ (fun a => eval_bound s a hz)

theorem ev_apply (s : ℕ) (a : H) (hz : ‖z‖ < 1) : ev s hz a = realize s a z := rfl

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
