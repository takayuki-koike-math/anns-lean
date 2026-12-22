module

public import ANNSUedaBridge.HermanOrbitTransport

/-! # ANNS III.3.11. Control of the change of period in units of the first fundamental interval. -/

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

def firstLength (V : CircleDeg1Liftˣ) := stride V 0
def scaled (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (z : ℂ) :=
  F (firstLength V * z) / (firstLength V:ℂ)
def discrepancy (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (z : ℂ) := scaled V F z - (z+1)

theorem Quiet.scale_pos (a : Quiet V F α ε H) : 0 < firstLength V := a.stride_pos 0

theorem Quiet.scale_hol (a : Quiet V F α ε H) (e : ε ≤ 1)
    (b : ‖z‖ ≤ H) : AnalyticAt ℂ (scaled V F) z := by
  have d := a.disc_point e 0 b
  rw [ofReal_zero,zero_add] at d
  exact ((a.data.hol _ (a.disk 0 d)).comp (f:=fun t : ℂ => firstLength V * t)
    (analyticAt_const.mul analyticAt_id)).div_const

theorem Quiet.discrepancy_eq (a : Quiet V F α ε H) (z : ℂ) :
    discrepancy V F z =
      (motion F α (firstLength V * z) - motion F α 0)/(firstLength V:ℂ) := by
  have t : F 0 = (firstLength V:ℂ) := by
    rw [firstLength,stride,sub_zero,← a.data.real,ofReal_zero]
  have j := ofReal_ne_zero.mpr a.scale_pos.ne'
  rw [discrepancy,scaled,motion,motion,t]
  field_simp
  ring

theorem Quiet.discrepancy_bound (a : Quiet V F α ε H) (e : ε ≤ 1)
    (b : ‖z‖ ≤ H) : ‖discrepancy V F z‖ ≤ 2*(ε/H^2) := by
  have d := a.disc_point e 0 b
  rw [ofReal_zero,zero_add] at d
  have i := a.increment 0 d
  rw [ofReal_zero,sub_zero,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (a.stride_pos 0)] at i
  rw [a.discrepancy_eq,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos a.scale_pos,
    div_le_iff₀ a.scale_pos]
  apply i.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (a.stride_pos 0).le) (by linarith [a.rate] : 0 ≤ 2*(ε/H^3))).trans_eq
  have u := a.height
  unfold firstLength
  field_simp

end Herman
end
end ANNS.ChapterIII.Dynamics
