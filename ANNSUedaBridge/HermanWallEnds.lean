module

public import ANNSUedaBridge.HermanWallJoin

/-! # ANNS III.3.11. The two overlap identities before correction. -/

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
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem wall_left_id (u : z.re-A ≤ -2/5) : wallJoin A d F z = z := by
  simp only [wallJoin,blend,rise_left u,ofReal_zero,zero_mul,add_zero]

theorem wall_outer_id (u : d < |z.im|) : wallJoin A d F z = z := by
  simp [wallJoin,blend,wallClip,u.not_ge]

theorem wall_inner_add (i : |z.re| < 1/12) (u : |z.im| ≤ d) :
    wallJoin A d F (z+A) = z+A+F z := by
  rw [wallJoin,blend,add_re,ofReal_re,add_sub_cancel_right,
    rise_right (by linarith [abs_lt.mp i]),ofReal_one,one_mul,add_sub_cancel_right,
    wallClip,ite_eq_left (And.intro (by linarith) u)]

theorem wall_local_id (u : d+1 < |z.im| ∨ z.re-A < -1/2) :
    wallJoin A d F =ᶠ[𝓝 z] id := by
  rcases u with u|u
  · filter_upwards [continuous_im.abs.continuousAt.eventually (lt_mem_nhds u)] with w j
    exact wall_outer_id (show d < |w.im| by change d+1 < |w.im| at j; linarith)
  filter_upwards [(continuous_re.sub continuous_const).continuousAt.eventually
    (gt_mem_nhds u)] with w j
  exact wall_left_id (show w.re-A ≤ -2/5 by change w.re-A < -1/2 at j; linarith)
end Herman
end
end ANNS.ChapterIII.Dynamics
