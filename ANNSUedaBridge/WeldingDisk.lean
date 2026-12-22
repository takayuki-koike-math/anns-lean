module

public import ANNSUedaBridge.WeldingLocal

/-! # ANNS III.3.11. Extending the interior parametrization across the whole circle. -/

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

/-- Holomorphic on the outer side, with a complex one-sided derivative along the circle. -/
def Outer (g : ℂ → ℂ) : Prop :=
  ∀ x ∈ rim, ∀ᶠ z in 𝓝 x, z ∈ outside → DifferentiableWithinAt ℂ g outside z

theorem continuation (p : DifferentiableOn ℂ f inside) (q : Outer g)
    (v : EqOn f g rim) : AnalyticOnNhd ℂ (weld f g) inside := by
  intro x hx
  rcases (show ‖x‖ ≤ 1 from hx).eq_or_lt with h|h
  · exact weld_at (Eventually.of_forall fun _ => p _) (q x h)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ ht => v ht))
  have e : DifferentiableOn ℂ (weld f g) (ball 0 1) := by
    have t : ball (0:ℂ) 1 ⊆ inside := inside_ball.symm ▸ ball_subset_closedBall
    exact (p.mono t).congr fun _ z => weld_left _ _ (t z)
  exact e.analyticOnNhd isOpen_ball _ (mem_ball_zero_iff.mpr h)

end Welding
end
end ANNS.ChapterIII.Dynamics
