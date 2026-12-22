module

public import ANNSUedaBridge.AmbientDiskSupremum

/-! # ANNS III.3.10. Dense rotations imply injectivity of the normalized solution. -/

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
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
open Welding

theorem Chart.ray (w : Chart f μ U h R) (u : x ∈ eball (0:ℂ) R) :
    DiffContOnCl ℂ (fun z : ℂ => h (z*x)) (ball 0 1) := by
  have v : AnalyticOnNhd ℂ (fun z : ℂ => h (z*x)) inside :=
    fun _ t => (w.hol _ (mul_mem t u)).comp (f:=fun z => z*x) (analyticAt_id.mul analyticAt_const)
  exact ⟨v.differentiableOn.mono ball_inside,by
    rw [closure_ball _ one_ne_zero,← inside_ball]; exact v.continuousOn⟩

theorem Chart.inj (w : Chart f μ U h R) (a : Ambient f μ U) : InjOn h (eball 0 R) := by
  intro x hx y hy e
  have p := w.ray hx
  have q := w.ray hy
  have s : rim ⊆ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,← inside_ball];exact rim_in
  have t : ∀ n : ℕ, h (μ^n*x) = h (μ^n*y) := by
    intro n
    rw [← w.orbit a hx,← w.orbit a hy,e]
  have m := eq_of_orbit a.unit a.irrational (p.continuousOn.mono s) (q.continuousOn.mono s) t
  have u : (fun z : ℂ => h (z*x)) =ᶠ[𝓝 0] (fun z => h (z*y)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with v hv
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    exact boundary_bound (f:=(fun z : ℂ => h (z*x)) - fun z => h (z*y)) (p.sub q)
      (fun z hz => by simp only [Pi.sub_apply,show h (z*x) = h (z*y) from m hz,
        sub_self,norm_zero,le_refl]) (ball_inside hv)
  have d (z : ℂ) : HasDerivAt (fun v : ℂ => h (v*z)) z 0 := by
    have l : HasDerivAt h 1 (0*z) := by
      rw [zero_mul,← w.linear.first]; exact w.linear.analytic.hasStrictDerivAt.hasDerivAt
    simpa only [one_mul] using! l.comp 0 ((hasDerivAt_id' (0:ℂ)).mul_const z)
  exact ((d x).congr_of_eventuallyEq u.symm).unique (d y)
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
