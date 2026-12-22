module

public import ANNSUedaBridge.HermanOrbitSeam

/-! # ANNS III.3.11. Real values and conjugation symmetry in the normalized disks. -/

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

open scoped ComplexConjugate

theorem Quiet.restrict (a : Quiet V F α ε H) (n : ℕ) (x : ℝ) :
    F^[n] x = (((V:CircleDeg1Lift)^n) x:ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,a.data.real,pow_succ',CircleDeg1Lift.mul_apply]

theorem Quiet.transport_axis (a : Quiet V F α ε H) (x : ℝ) :
    transport V F α x =
      (((V:CircleDeg1Lift)^digit α) (firstLength V*x)-1 : ℝ)/ (firstLength V:ℂ) := by
  rw [transport,← ofReal_mul,a.restrict,ofReal_sub,ofReal_one]
  rfl

theorem Quiet.scaled_axis (a : Quiet V F α ε H) (x : ℝ) :
    scaled V F x = ((V:CircleDeg1Lift) (firstLength V*x) : ℂ) / (firstLength V:ℂ) := by
  rw [scaled,← ofReal_mul,a.data.real]

theorem Quiet.scalar_one (a : Quiet V F α ε H) : scaled V F 0 = 1 := by
  rw [scaled,mul_zero,show F 0 = (firstLength V:ℂ) by
    rw [firstLength,stride,sub_zero,← a.data.real,ofReal_zero],
    div_self (ofReal_ne_zero.mpr a.scale_pos.ne')]

theorem Quiet.disc_hol (a : Quiet V F α ε H) (e : ε ≤ 1) :
    AnalyticOnNhd ℂ (discrepancy V F) (closedBall 0 H) := fun _ h =>
  (a.scale_hol e (mem_closedBall_zero_iff.mp h)).sub (analyticAt_id.add analyticAt_const)

theorem Quiet.disc_real (a : Quiet V F α ε H) (x : ℝ) :
    conj (discrepancy V F x) = discrepancy V F x := by
  rw [discrepancy,a.scaled_axis]
  simp

end Herman
end
end ANNS.ChapterIII.Dynamics
