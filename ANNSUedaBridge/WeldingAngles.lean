module

public import ANNSUedaBridge.WeldingPositive

/-! # ANNS III.3.11. Parametrization of the unit circle in real coordinates. -/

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

/-- A parametrization with angular velocity one. -/
def plot (x : ℂ) (t : ℝ) := Complex.exp ((t:ℂ)*I)*x

theorem plot_mem (hx : x ∈ rim) (t : ℝ) : plot x t ∈ rim := by
  change ‖plot x t‖ = 1
  rw [plot,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact hx

@[simp] theorem plot_zero (x : ℂ) : plot x 0 = x := by simp [plot]

theorem plot_smooth (x : ℂ) : ContDiff ℝ ∞ (plot x) :=
  (Complex.contDiff_exp.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)).mul contDiff_const

theorem plot_deriv (x : ℂ) : HasDerivAt (plot x) (I*x) 0 := by
  have t := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).cexp).mul_const x
  simpa [plot] using! t

def phase (x z : ℂ) := (Complex.log (z/x)).im

theorem phase_smooth (hx : x ∈ rim) : ContDiffAt ℝ ∞ (phase x) x := by
  have h : x/x ∈ Complex.slitPlane := by rw [div_self (unit_ne hx)];exact Complex.one_mem_slitPlane
  exact Complex.imCLM.contDiff.contDiffAt.comp x
    ((Complex.contDiffAt_log h).restrict_scalars ℝ |>.comp (f:=fun z : ℂ => z/x) x
      (contDiffAt_id.div_const x))

theorem phase_zero (hx : x ∈ rim) : phase x x = 0 := by
  simp [phase,div_self (unit_ne hx)]

theorem phase_limit (hx : x ∈ rim) : Tendsto (phase x) (𝓝 x) (𝓝 0) := by
  simpa only [phase_zero hx] using (phase_smooth hx).continuousAt.tendsto

theorem plot_phase (hx : x ∈ rim) (hz : z ∈ rim) : plot x (phase x z) = z := by
  have e : (Complex.log (z/x)).re = 0 := by
    rw [Complex.log_re,norm_div,show ‖z‖ = 1 from hz,show ‖x‖ = 1 from hx,div_one,Real.log_one]
  have t := Complex.re_add_im (Complex.log (z/x))
  rw [e,Complex.ofReal_zero,zero_add] at t
  rw [plot,phase,t,Complex.exp_log (div_ne_zero (unit_ne hz) (unit_ne hx)),
    div_mul_cancel₀ _ (unit_ne hx)]

end Welding
end
end ANNS.ChapterIII.Dynamics
