module

public import ANNSUedaBridge.StabilityBound

/-! # ANNS III.3.11. No additional hypothesis of univalence in the quadratic parameterization. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

theorem Disc.inj (a : Disc α r h) : InjOn h (ball 0 r) := by
  intro x hx y hy e
  have p := a.ray hx
  have q := a.ray hy
  have s : rim ⊆ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,← inside_ball];exact rim_in
  have t : ∀ n : ℕ, h (rot α^n*x) = h (rot α^n*y) := by
    intro n
    rw [← a.iterate hx,← a.iterate hy,e]
  have m := eq_of_orbit (rot_norm α) ((irrational_iff α).mpr a.irrational)
    (p.continuousOn.mono s) (q.continuousOn.mono s) t
  have u : (fun w : ℂ => h (w*x)) =ᶠ[𝓝 0] (fun w => h (w*y)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    exact boundary_bound (f:=(fun w : ℂ => h (w*x)) - fun w => h (w*y)) (p.sub q)
      (fun z hz => by simp only [Pi.sub_apply,show h (z*x) = h (z*y) from m hz,
        sub_self,norm_zero,le_refl]) (ball_inside hw)
  have d (z : ℂ) : HasDerivAt (fun w : ℂ => h (w*z)) z 0 := by
    have l : HasDerivAt h 1 (0*z) := by
      rw [zero_mul,← a.lin.first]; exact a.lin.analytic.hasStrictDerivAt.hasDerivAt
    simpa only [one_mul] using! l.comp 0 ((hasDerivAt_id' (0:ℂ)).mul_const z)
  exact ((d x).congr_of_eventuallyEq u.symm).unique (d y)

end Stability
end
end ANNS.ChapterIII.Dynamics
