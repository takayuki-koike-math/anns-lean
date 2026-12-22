module

public import ANNSUedaBridge.NewtonChange

/-! # ANNS III.3.13(i). The holomorphic inverse on a uniform disk. -/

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

theorem Near.back (a : Near u s d M) (hz : z ∈ closedBall 0 (s-2*d)) :
    change u (inverse u s z) = z :=
  (invFunOn_pos (a.image hz)).2

theorem Near.locate (a : Near u s d M) (hz : z ∈ closedBall 0 (s-2*d)) :
    ‖inverse u s z - z‖ ≤ M := by
  have h : inverse u s z ∈ closedBall (0:ℂ) s := invFunOn_mem (a.image hz)
  have w := a.back hz
  rw [show inverse u s z - z = -u (inverse u s z) by unfold change at w;linear_combination w,norm_neg]
  exact a.size _ (a.inside h)

theorem Near.preimage (a : Near u s d M) (hz : z ∈ closedBall 0 (s-2*d)) :
    inverse u s z ∈ closedBall (0:ℂ) (s-d) := by
  rw [mem_closedBall_zero_iff]
  linarith [norm_le_norm_sub_add (inverse u s z) z,a.locate hz,a.small,
    mem_closedBall_zero_iff.mp hz,a.pos]

theorem Near.unwind (a : Near u s d M) (hw : w ∈ closedBall 0 s) :
    inverse u s (change u w) = w :=
  a.inj.leftInvOn_invFunOn hw

theorem Near.analytic (a : Near u s d M) (hz : z ∈ closedBall 0 (s-2*d)) :
    AnalyticAt ℂ (inverse u s) z := by
  have m : inverse u s z ∈ ball 0 s :=
    closedBall_subset_ball (sub_lt_self _ a.pos) (a.preimage hz)
  have h := a.reg (ball_subset_closedBall m)
  have p := a.nonsingular (ball_subset_closedBall m)
  rw [← a.back hz]
  have k := h.analyticAt_localInverse p
  have e := (h.hasStrictDerivAt.eventually_left_inverse p).self_of_nhds
  apply k.congr
  filter_upwards [h.hasStrictDerivAt.eventually_right_inverse p,
      k.continuousAt (isOpen_ball.mem_nhds (e.symm ▸ m))] with x he hx
  refine Eq.trans ?_ (congrArg (inverse u s) he)
  exact (a.unwind (ball_subset_closedBall hx)).symm

end Newton
end
end ANNS.ChapterIII.Dynamics
