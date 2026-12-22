module

public import ANNSUedaBridge.CollarLog

/-! # ANNS III.3.12. A small, universally scaled copy of the child disk. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


/-- Positive exponential coordinate on the child disk. -/
def child (η : ℝ) (z : ℂ) := η * spiral z

theorem child_ne (he : 0 < η) (z : ℂ) : child η z ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr he.ne') (spiral_ne _)

theorem child_norm (he : 0 < η) (z : ℂ) :
    ‖child η z‖ = η * Real.exp (-(2*Real.pi*z.im)) := by
  rw [child,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos he,spiral_norm]

theorem child_reg (η : ℝ) (z : ℂ) : AnalyticAt ℂ (child η) z := by
  have h : Differentiable ℂ spiral := fun w => (spiral_deriv w).differentiableAt
  exact analyticAt_const.mul (h.analyticAt z)

theorem child_bounds (he : 0 < η) (hz : -3 ≤ z.im) :
    ‖child η z‖ ≤ η * Real.exp 24 ∧
    ‖child η z‖ ≤ η * Real.exp 24 * Real.exp (-z.im) := by
  rw [child_norm he, mul_assoc η (Real.exp 24) (Real.exp (-z.im)),← Real.exp_add]
  have t : -(2*Real.pi*z.im) ≤ 24 := by
    nlinarith [Real.pi_pos,Real.pi_lt_four]
  have t' : -(2*Real.pi*z.im) ≤ 24 + -z.im := by
    nlinarith [Real.pi_gt_three,Real.pi_lt_four]
  constructor <;> gcongr

def quotient (η A : ℝ) (G : ℂ → ℂ) (z : ℂ) := dslope G 0 (child η z) / rot A
def liftError (η A : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ := log (quotient η A G z) / -scale

theorem lift_period (η A : ℝ) (G : ℂ → ℂ) : Periodic (liftError η A G) 1 := by
  intro z
  rw [liftError,quotient,child,spiral_period z]
  rfl

end Renormalization
end
end ANNS.ChapterIII.Dynamics
