module

public import ANNSUedaBridge.HermanOrbitRatio

/-! # ANNS III.3.11. Divide by the next step length after cancellation of the linear term. -/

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

theorem Quiet.sec_next (a : Quiet V F α ε H) (x : ℝ) :
    (stride V ((V:CircleDeg1Lift) x):ℂ) = (stride V x:ℂ) * (1+sec V F α x 1) := by
  have j := sec_eq V F α x 1
  have b : (x:ℂ) + (stride V x:ℂ) = ((V:CircleDeg1Lift) x:ℂ) := by
    rw [stride,ofReal_sub]
    ring
  simp only [mul_one,b,a.data.real] at j
  rw [← j,stride,ofReal_sub]

def unitStep (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (x : ℝ) (z : ℂ) :=
  (F (x+stride V x*z) - F x) / (stride V ((V:CircleDeg1Lift) x):ℂ)

theorem Quiet.step_diff (a : Quiet V F α ε H) (x : ℝ) (z : ℂ) :
    unitStep V F x z - z =
      ((stride V x:ℂ) / (stride V ((V:CircleDeg1Lift) x):ℂ))*z*
        (sec V F α x z - sec V F α x 1) := by
  have d : (stride V ((V:CircleDeg1Lift) x):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (a.stride_pos _).ne'
  rw [unitStep,sec_eq V F α x z]
  field_simp
  rw [a.sec_next x]
  ring

theorem Quiet.ratio (a : Quiet V F α ε H) (e : ε ≤ 1/4) (x : ℝ) :
    ‖(stride V x:ℂ)/(stride V ((V:CircleDeg1Lift) x):ℂ)‖ ≤ 2 := by
  rw [norm_div,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (a.stride_pos _),abs_of_pos (a.stride_pos _),div_le_iff₀ (a.stride_pos _)]
  exact a.next_lower e x

end Herman
end
end ANNS.ChapterIII.Dynamics
