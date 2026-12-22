module

public import ANNSUedaBridge.NewtonReduction

/-! # ANNS III.3.13(i). The change of variable and the quadratic error at the next scale. -/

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
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

theorem Arithmetic.step (a : Arithmetic μ N)
    (b : Rotation μ f r ε) (hd : 0 < d) (hd' : 5*d < r) (hr : r ≤ 1) (he : ε ≤ d)
    (hm : loss N d * ε ≤ d/2) :
    ∃ u, Near u (r-3*d) d (loss N d * ε) ∧
      Rotation μ (moved f u (r-3*d)) (r-5*d) (loss N d * ε / d * ε) := by
  have p : 0 < r := by linarith
  have h : AnalyticOnNhd ℂ (residual μ f) (closedBall 0 r) :=
    fun _ hz => (b.hol _ hz).sub (analyticAt_const.mul analyticAt_id)
  have h₀ : deriv (residual μ f) 0 = 0 := by
    have t := ((b.hol 0 (mem_closedBall_self p.le)).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' (0:ℂ)).const_mul μ)).deriv
    simpa only [b.linear,mul_one,sub_self] using! t
  obtain ⟨u,c⟩ := a.correction h (by simp [residual,b.zero]) h₀ b.size hd (by linarith) hr
  rw [show r-2*d = r-3*d+d by ring] at c
  have n : Near u (r-3*d) d (loss N d * ε) := ⟨hd,hm,c.hol,c.size⟩
  refine ⟨u,n,?_⟩
  rw [show r-5*d = r-3*d-2*d by ring]
  exact n.reduction (by linarith) a.unit b (by linarith) he c

end Newton
end
end ANNS.ChapterIII.Dynamics
