module

public import ANNSUedaBridge.WeldingMatching

/-! # ANNS III.3.11. Comparing the periodic parametrization with angular charts. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

open Complex (I)
variable {t : ℝ} {φ ψ : ℝ → ℂ}

/-- The parametrization used in [ABC], with period one. -/
def turn (t : ℝ) := rot (t : Angles)

theorem turn_plot (t : ℝ) : turn t = plot 1 (2*Real.pi*t) := by
  rw [plot,mul_one,turn,rot_real]

theorem turn_mem (t : ℝ) : turn t ∈ rim := rot_norm _

theorem turn_smooth : ContDiff ℝ ∞ turn := by
  rw [show turn = plot 1 ∘ (fun t : ℝ => 2*Real.pi*t) from funext turn_plot]
  exact (plot_smooth _).comp (contDiff_const.mul contDiff_id)

def chartTurn (x : ℂ) (t : ℝ) := (t + phase 1 x)/(2*Real.pi)

theorem turn_chart (hx : x ∈ rim) (t : ℝ) : turn (chartTurn x t) = plot x t := by
  have p : 2*Real.pi ≠ 0 := by positivity
  have e := plot_phase rim_one hx
  rw [plot,mul_one] at e
  rw [turn_plot,chartTurn,mul_div_cancel₀ _ p,plot,mul_one,Complex.ofReal_add,
    add_mul,Complex.exp_add,e,plot]

theorem chartTurn_smooth (x : ℂ) : ContDiff ℝ ∞ (chartTurn x) :=
  (contDiff_id.add contDiff_const).div_const _

theorem chartTurn_deriv (x : ℂ) : HasDerivAt (chartTurn x) (1/(2*Real.pi)) 0 :=
  ((hasDerivAt_id' _).add_const _).div_const _

theorem chartTurn_nonzero : 1/(2*Real.pi) ≠ 0 := by positivity

theorem turn_circle (t : ℝ) : turn t = (Circle.exp (2*Real.pi*t) : ℂ) := by
  rw [turn_plot,plot,mul_one,Circle.coe_exp]

end Welding
end
end ANNS.ChapterIII.Dynamics
