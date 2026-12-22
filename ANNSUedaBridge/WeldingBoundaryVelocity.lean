module

public import ANNSUedaBridge.WeldingInjection

/-! # ANNS III.3.11. Boundary velocity as a continuous function on the circle. -/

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

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {θ : ℝ}

def velocity (f : ℂ → ℂ) (x : ℂ) := deriv (f ∘ plot x) 0

theorem smooth_plot (s : ContDiff ℝ ∞ (f ∘ turn)) (hx : x ∈ rim) :
    ContDiff ℝ ∞ (f ∘ plot x) := by
  rw [show f ∘ plot x = f ∘ turn ∘ chartTurn x by
    ext1 t; simp only [comp_apply,turn_chart hx]]
  exact s.comp (chartTurn_smooth x)

theorem velocity_plot (s : ContDiff ℝ ∞ (f ∘ turn)) (hx : x ∈ rim) (t : ℝ) :
    velocity f (plot x t) = deriv (f ∘ plot x) t := by
  have v := (smooth_plot s hx).differentiable (by simp)
  have d := (v ((0:ℝ)+t)).hasDerivAt.scomp 0 ((hasDerivAt_id' (0:ℝ)).add_const t)
  have e : f ∘ plot (plot x t) = (f ∘ plot x) ∘ fun u => u+t := by
    ext1 u; simp only [comp_apply,plot,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]
  rw [velocity,e,d.deriv,one_smul,zero_add]

theorem velocity_continuous (s : ContDiff ℝ ∞ (f ∘ turn)) : ContinuousOn (velocity f) rim := by
  intro x hx
  have t := ((smooth_plot s hx).continuous_deriv (by simp)).continuousAt.comp
    (phase_smooth hx).continuousAt
  exact t.continuousWithinAt.congr (fun z hz => by
    rw [comp_apply,← velocity_plot s hx,plot_phase hx hz]) (by
      rw [comp_apply,phase_zero hx]; rfl)

theorem RotationChart.velocity (p : RotationChart f P μ U) (s : ContDiff ℝ ∞ (f ∘ turn))
    (hx : x ∈ rim) :
    Welding.velocity f (μ*x) = Welding.velocity f x * deriv P (f x) := by
  have d : HasDerivAt P (deriv P (f x)) ((f ∘ plot x) 0) := by
    rw [comp_apply,plot_zero]
    exact (p.hol _ (p.small (rim_in hx))).hasStrictDerivAt.hasDerivAt
  have v := d.scomp 0 (((smooth_plot s hx).differentiable (by simp)) 0).hasDerivAt
  have e : f ∘ plot (μ*x) = P ∘ f ∘ plot x := by
    ext1 t
    simp only [comp_apply, p.equation _ (rim_in (plot_mem hx t))]
    congr 1
    unfold plot
    ring
  rw [Welding.velocity,e,v.deriv]
  rfl

end Welding
end
end ANNS.ChapterIII.Dynamics
