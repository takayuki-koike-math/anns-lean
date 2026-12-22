module

public import ANNSUedaBridge.HardyShift

/-! # ANNS III.3.13. The primitive operator and its norm bound. -/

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

theorem primitive_norm (s : ℕ) (a : H) :
    ‖encode (shift_hardy s a)‖ ≤ 2^(s+1)*‖a‖ := by
  let x := encode (shift_hardy s a)
  have t := (hasSum_nat_add_iff' 1).mpr (l2 x)
  have v : ‖x 0‖ = 0 := by rw [← norm_scale (s+1) x 0]; simp [x,shift]
  rw [Finset.sum_range_one,v] at t
  norm_num at t
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun n => ?_) t ((l2 a).mul_left _)
  rw [← mul_pow,← norm_scale (s+1) x (n+1)]
  unfold x
  rw [coef_encode]
  exact pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _)) (shift_bound s a n) _

def primitive (s : ℕ) : H →L[ℂ] H :=
  LinearMap.mkContinuous ({
    toFun := fun a => encode (shift_hardy s a)
    map_add' := fun a b => ext (s+1) fun n => by cases n <;> simp [shift,add_div]
    map_smul' := fun k a => ext (s+1) fun n => by cases n <;> simp [shift,mul_div_assoc]
  } : H →ₗ[ℂ] H) (2^(s+1)) (primitive_norm s)

@[simp] theorem coef_primitive (s : ℕ) (a : H) (n : ℕ) :
    coef (s+1) (primitive s a) n = shift (coef s a) n := coef_encode (shift_hardy s a)

@[simp] theorem prim_zero (s : ℕ) (a : H) : realize (s+1) (primitive s a) 0 = 0 := by
  rw [value,coef_primitive,shift]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
