module

public import ANNSUedaBridge.WeldingQuadratic

/-! # ANNS III.3.11. Injectivity on the entire closed Siegel disc from irrationality. -/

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

theorem scaled_inside (hx : x ∈ inside) :
    MapsTo (fun w : ℂ => w*x) inside inside := by
  intro w hw
  change ‖w*x‖ ≤ 1
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg w) hx).trans hw

theorem scaled_ball (hx : x ∈ inside) :
    MapsTo (fun w : ℂ => w*x) (ball 0 1) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg w) hx).trans_lt (mem_ball_zero_iff.mp hw)

theorem scaled_cont (p : DiffContOnCl ℂ f (ball 0 1)) (hx : x ∈ inside) :
    DiffContOnCl ℂ (fun w : ℂ => f (w*x)) (ball 0 1) := by
  refine ⟨p.differentiableOn.comp (differentiable_id.mul_const x).differentiableOn
    (scaled_ball hx),?_⟩
  have h := p.continuousOn
  rw [closure_ball _ one_ne_zero,← inside_ball] at h ⊢
  exact h.comp (continuous_id.mul continuous_const).continuousOn (scaled_inside hx)

theorem RotationChart.rigid (p : RotationChart f P μ U) (v : Aperiodic μ)
    (c : DiffContOnCl ℂ f (ball 0 1)) (hx : x ∈ inside) (hy : y ∈ inside)
    (e : f x = f y) : ∀ w ∈ inside, f (w*x) = f (w*y) := by
  have b : ∀ n : ℕ, f (μ^n*x) = f (μ^n*y) := by
    intro n
    induction n with
    | zero => simpa
    | succ n h =>
      have t := rim_in (rim_pow p.unit n)
      rw [pow_succ',mul_assoc,mul_assoc,← p.equation _ (scaled_inside hx t),
        ← p.equation _ (scaled_inside hy t),h]
  have a := scaled_cont c hx
  have j := scaled_cont c hy
  have s : rim ⊆ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,← inside_ball]; exact rim_in
  have l := eq_of_orbit p.unit v (a.continuousOn.mono s) (j.continuousOn.mono s) b
  intro w hw
  have q : ‖f (w*x) - f (w*y)‖ ≤ 0 := by
    exact boundary_bound (f := (fun w => f (w*x)) - fun w => f (w*y)) (x := w) (a.sub j) (fun z hz => by
      simp only [Pi.sub_apply,show f (z*x) = f (z*y) from l hz,sub_self,norm_zero,le_refl]) hw
  exact sub_eq_zero.mp (norm_le_zero_iff.mp q)

end Welding
end
end ANNS.ChapterIII.Dynamics
