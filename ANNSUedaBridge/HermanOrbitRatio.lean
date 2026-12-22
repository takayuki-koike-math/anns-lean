module

public import ANNSUedaBridge.HermanOrbitDivided

/-! # ANNS III.3.11. A divided difference relative to the actual interval, with no small divisor. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {α ε H r s t x y d M : ℝ} {n m k : ℕ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ} {z w : ℂ}

def sec (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (α x : ℝ) (z : ℂ) :=
  dslope (motion F α) (x:ℂ) (x + stride V x*z)

theorem Quiet.sec_deriv (a : Quiet V F α ε H) (e : ε ≤ 1)
    (x : ℝ) (b : ‖z‖ ≤ H) :
    ‖sec V F α x z - deriv (motion F α) (x:ℂ)‖ ≤ 4*(ε/H^3)*(stride V x*H) := by
  have t := a.dslope_inc x (a.disc_point e x b)
  rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (a.stride_pos x)] at t
  apply t.trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (a.stride_pos x).le)
    (by linarith [a.rate])

theorem Quiet.sec_difference (a : Quiet V F α ε H) (e : ε ≤ 1)
    (x : ℝ) (b : ‖z‖ ≤ H) :
    ‖sec V F α x z - sec V F α x 1‖ ≤ 8*(ε/H^3)*(stride V x*H) := by
  have p := a.sec_deriv e x (by rw [norm_one];exact a.one : ‖(1:ℂ)‖ ≤ H)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (deriv (motion F α) (x:ℂ)) _).trans
  rw [norm_sub_rev (deriv (motion F α) (x:ℂ))]
  linarith [a.sec_deriv e x b]

theorem sec_eq (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (α x : ℝ) (z : ℂ) :
    F (x+stride V x*z) - F x = stride V x*z * (1+sec V F α x z) := by
  have u := sub_smul_dslope (motion F α) (x:ℂ) (x + stride V x*z)
  rw [smul_eq_mul,add_sub_cancel_left] at u
  rw [sec,mul_add,u,motion,motion]
  ring

end Herman
end
end ANNS.ChapterIII.Dynamics
