module

public import ANNSUedaBridge.StabilityLift

/-! # ANNS III.3.11. The multiplier is unchanged by passage to the chart. -/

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

variable {p : Series} {u : ℂ}

theorem Disc.fixed (a : Disc α r h) (s β : ℝ) : perturb h r s β 0 = 0 := by
  have t := a.undo (mem_ball_self a.pos)
  rw [a.lin.zero] at t
  simp only [perturb,trial_real,Welding.scale,mul_zero,a.lin.zero,Quadratic.zero,t,zero_div]

theorem Disc.multiplier (a : Disc α r h) (hs : 0 < s) (lt : s < r)
    (m : Safe h r s (β:ℂ)) : deriv (perturb h r s β) 0 = rot β := by
  let F := h ∘ Welding.scale s
  let G := perturb h r s β
  have u : AnalyticAt ℂ F 0 := by
    have t : AnalyticAt ℂ h (Welding.scale s 0) := by
      rw [Welding.scale,mul_zero];exact a.lin.analytic
    exact t.comp (by unfold Welding.scale;fun_prop)
  have e : F 0 = 0 := by simp [F,Welding.scale,a.lin.zero]
  have p : HasDerivAt F (s:ℂ) 0 := by
    rw [← scale_first s a.lin];exact u.hasStrictDerivAt.hasDerivAt
  have q : HasDerivAt F (s:ℂ) (G 0) := by rw [show G 0 = 0 from a.fixed _ _];exact p
  have d : HasDerivAt G (deriv G 0) 0 :=
    (a.analytic_perturb hs lt m 0 (mem_closedBall_self zero_le_one)).hasStrictDerivAt.hasDerivAt
  have t : HasDerivAt (Quadratic.family β) (rot β) (F 0) := by
    rw [e,← Quadratic.first];exact (Quadratic.analytic β).hasStrictDerivAt.hasDerivAt
  have v : F ∘ G =ᶠ[𝓝 0] Quadratic.family β ∘ F :=
    Eventually.mono (closedBall_mem_nhds (0:ℂ) zero_lt_one) (fun _ hz => a.lifts hs m hz)
  have l := ((q.comp 0 d).congr_of_eventuallyEq v.symm).unique (t.comp 0 p)
  rw [mul_comm] at l
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') l

end Stability
end
end ANNS.ChapterIII.Dynamics
