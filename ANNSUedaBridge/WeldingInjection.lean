module

public import ANNSUedaBridge.WeldingDisc

/-! # ANNS III.3.11. Extending a local immersion to the closed disk. -/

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

theorem RotationChart.injOn (p : RotationChart f P μ U) (v : Aperiodic μ)
    (c : DiffContOnCl ℂ f (ball 0 1)) (b : deriv f 0 ≠ 0) : InjOn f inside := by
  intro x hx y hy e
  have a := p.rigid v c hx hy e
  have m : inside ∈ 𝓝 (0:ℂ) := by rw [inside_ball]; exact closedBall_mem_nhds _ zero_lt_one
  have t : (fun w : ℂ => f (w*x)) =ᶠ[𝓝 0] fun w => f (w*y) := Eventually.mono m a
  have s := c.differentiableOn.differentiableAt (mem_ball_self (x:=(0:ℂ)) zero_lt_one |>
    isOpen_ball.mem_nhds)
  have h (z : ℂ) : HasDerivAt (fun w : ℂ => f (w*z)) (deriv f 0*z) 0 := by
    have i : HasDerivAt f (deriv f 0) (0*z) := by rw [zero_mul]; exact s.hasDerivAt
    simpa only [one_mul] using! (i.comp 0 ((hasDerivAt_id' (0:ℂ)).mul_const z))
  exact mul_left_cancel₀ b (((h x).congr_of_eventuallyEq t.symm).unique (h y))

theorem RotationChart.loop (p : RotationChart f P μ U) (v : Aperiodic μ)
    (c : DiffContOnCl ℂ f (ball 0 1)) (b : deriv f 0 ≠ 0)
    (q : ContDiff ℝ ∞ (f ∘ turn)) (r : ∀ s, deriv (f ∘ turn) s ≠ 0) : Loop f :=
  loop_of_turn ((p.injOn v c b).mono rim_in) q r

end Welding
end
end ANNS.ChapterIII.Dynamics
