module

public import ANNS.ChapterIII.PerezIterateCircle

/-! # ANNS v1.2, III.3.27. A uniform outer collar from conditions along the unit circle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

variable {g : Circle ≃ₜ Circle} {G : ℂ → ℂ} {θ : ℝ} {q : ℕ}

/-- A neighborhood of every point of the circle contains a common outer collar. -/
theorem thin {P : ℂ → Prop} (hp : ∀ z : Circle, ∀ᶠ w in 𝓝 (z:ℂ), P w) :
    ∃ r : ℝ, 1 < r ∧ ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < r → P w := by
  let V := interior {w : ℂ | P w} ∪ ball 0 1
  have hv : IsOpen V := isOpen_interior.union isOpen_ball
  have hsub : closedBall (0:ℂ) 1 ⊆ V := by
    intro w hw
    rw [mem_closedBall,dist_zero_right] at hw
    rcases hw.lt_or_eq with h|h
    · exact Or.inr (by rwa [mem_ball,dist_zero_right])
    exact Or.inl (mem_interior_iff_mem_nhds.mpr (hp ⟨w,mem_sphere_zero_iff_norm.mpr h⟩))
  obtain ⟨δ,hδ,hh⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open hv hsub
  rw [thickening_closedBall hδ zero_le_one] at hh
  refine ⟨δ+1,by linarith,fun w hw hw' ↦ ?_⟩
  have hn : w ∉ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right];exact hw.not_gt
  exact interior_subset ((hh (by rwa [mem_ball,dist_zero_right]) : w ∈ V).resolve_right hn)

theorem side_near (hG : Collar.Extends g G) (hg : PreservesUnitOrientation g)
    (hi : Irrational θ) (hrot : unitRotationNumber hg = (θ : AddCircle (1:ℝ)))
    (hq : 0 < q) (z : Circle) :
    ∀ᶠ w in 𝓝 (z:ℂ), AnalyticAt ℂ (G^[q]) w ∧ (G^[q] w / w).re < 1 := by
  have ha := circle_analytic hG q z
  have hc : ContinuousAt (fun w ↦ (G^[q] w / w).re) (z:ℂ) :=
    Complex.continuous_re.continuousAt.comp (ha.continuousAt.div continuousAt_id (Circle.coe_ne_zero z))
  exact ha.eventually_analyticAt.and
    (hc.eventually (gt_mem_nhds (circle_side hG hg hi hrot hq z)))

end ANNS.ChapterIII.Dynamics.Perez.Periodic
