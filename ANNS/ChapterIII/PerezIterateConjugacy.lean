module

public import ANNS.ChapterIII.PerezIterateCircle

/-! # ANNS v1.2, III.3.27. All intermediate iterates stay in the exterior on a sufficiently thin collar -/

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

variable {g : Circle ≃ₜ Circle} {G : ℂ → ℂ} {K : Set ℂ}
    {f h : OpenPartialHomeomorph ℂ ℂ} {r : ℝ}

/-- The conjugacy statement uses only exterior points. -/
def Step (f h : OpenPartialHomeomorph ℂ ℂ) (G : ℂ → ℂ) (w : ℂ) : Prop :=
  1 < ‖G w‖ ∧ h (G w) = f (h w)

theorem one_step (hh : Exterior K h) (hk : SiegelCompactum f K)
    (hr : 1 < r) (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (z : Circle) : ∀ᶠ w in 𝓝 (z:ℂ), 1 < ‖w‖ → Step f h G w := by
  obtain ⟨d,hd,ha⟩ := hh.map_collar hk.branches.source hk.invariant isOpen_univ (subset_univ _)
  have hc : ContinuousAt (fun w : ℂ ↦ ‖w‖) (z:ℂ) := continuousAt_id.norm
  filter_upwards [hc.eventually (gt_mem_nhds ((Circle.norm_coe z).trans_lt (lt_min hr hd)))]
    with w hw
  intro hw'
  obtain ⟨wr,wd⟩ := lt_min_iff.mp hw
  obtain ⟨_,hne,_⟩ := ha w hw' wd
  unfold Step
  rw [hext w hw' wr]
  exact ⟨hh.inverse_outside hne,h.right_inv (by rw [hh.target];exact hne)⟩

theorem iterated (hh : Exterior K h) (hk : SiegelCompactum f K) (hG : Collar.Extends g G)
    (hr : 1 < r) (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (q : ℕ) (z : Circle) : ∀ᶠ w in 𝓝 (z:ℂ), 1 < ‖w‖ →
      1 < ‖G^[q] w‖ ∧ h (G^[q] w) = f^[q] (h w) := by
  induction q with
  | zero => exact Eventually.of_forall fun _ e ↦ ⟨e,rfl⟩
  | succ q ih =>
    have hc : Tendsto (G^[q]) (𝓝 (z:ℂ)) (𝓝 ((g^[q] z : Circle):ℂ)) := by
      rw [← circle_iterate hG]
      exact (circle_analytic hG q z).continuousAt
    filter_upwards [ih,hc.eventually (one_step hh hk hr hext (g^[q] z))] with w hw hv
    intro h₁
    obtain ⟨ho,he⟩ := hw h₁
    obtain ⟨ho',he'⟩ := hv ho
    rw [iterate_succ_apply',iterate_succ_apply' f]
    exact ⟨ho',he'.trans (congrArg f he)⟩

end ANNS.ChapterIII.Dynamics.Perez.Periodic
