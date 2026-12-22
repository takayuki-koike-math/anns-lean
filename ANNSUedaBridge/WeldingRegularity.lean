module

public import ANNSUedaBridge.WeldingBoundaryVelocity

/-! # ANNS III.3.11. Automatic immersion on the smooth boundary of a Siegel disc. -/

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

theorem RotationChart.stationary (p : RotationChart f P μ U) (v : Aperiodic μ)
    (s : ContDiff ℝ ∞ (f ∘ turn)) (hx : x ∈ rim) (e : Welding.velocity f x = 0)
    (hy : y ∈ rim) : Welding.velocity f y = 0 := by
  have b : ∀ n : ℕ, Welding.velocity f (μ^n*x) = 0 := by
    intro n
    induction n with
    | zero => simpa
    | succ n h =>
      rw [pow_succ', mul_assoc,p.velocity s (show μ^n*x ∈ rim from rotation_maps (rim_pow p.unit n) hx),h,zero_mul]
  have w : ContinuousOn (fun z => Welding.velocity f (z*x)) rim :=
    (velocity_continuous s).comp (continuous_id.mul continuous_const).continuousOn
      (fun _ hz => rotation_maps hz hx)
  have h := eq_of_orbit (g:=fun _ => 0) p.unit v w continuousOn_const b
    (rotation_maps hy (rotBy_inv hx))
  change Welding.velocity f (y*x⁻¹*x) = 0 at h
  rwa [mul_assoc,inv_mul_cancel₀ (unit_ne hx),mul_one] at h

theorem RotationChart.regular (p : RotationChart f P μ U) (v : Aperiodic μ)
    (s : ContDiff ℝ ∞ (f ∘ turn)) (i : InjOn f rim)
    (hx : x ∈ rim) : Welding.velocity f x ≠ 0 := by
  intro e
  have a : ∀ t, deriv (f ∘ plot 1) t = 0 := fun t =>
    (velocity_plot s rim_one t).symm.trans (p.stationary v s hx e (plot_mem rim_one t))
  have m : (-1:ℂ) ∈ rim := by simp [rim]
  have u := is_const_of_deriv_eq_zero ((smooth_plot s rim_one).differentiable (by simp))
    a 0 (phase 1 (-1))
  rw [comp_apply,comp_apply,plot_zero,plot_phase rim_one m] at u
  have := i rim_one m u
  norm_num at this

theorem RotationChart.embedding (p : RotationChart f P μ U) (v : Aperiodic μ)
    (c : DiffContOnCl ℂ f (ball 0 1)) (b : deriv f 0 ≠ 0)
    (s : ContDiff ℝ ∞ (f ∘ turn)) : Loop f := by
  have i := (p.injOn v c b).mono rim_in
  exact ⟨i,fun _ hx => (smooth_plot s hx).contDiffAt,fun _ hx => p.regular v s i hx⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
