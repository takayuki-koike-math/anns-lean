module

public import ANNSUedaBridge.QuadraticMarmi

/-! # ANNS III.3.12. A round ball of bounded trajectories with no nonzero periodic point. -/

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

open SmallCycles
namespace RotationModel
variable {f : ℂ → ℂ} {μ : ℂ} {H : Germ} {r : ℝ} {z : ℂ} {m : ℕ}
variable (D : RotationModel f μ H r)
include D

theorem neighbourhood : H.e '' closedBall 0 r ∈ 𝓝 (0:ℂ) := by
  have e := H.e.map_nhds_eq H.zero
  rw [H.fixed] at e
  rw [← e]
  exact mem_map.mpr (mem_of_superset (closedBall_mem_nhds (0:ℂ) D.radius)
    (Set.subset_preimage_image _ _))

theorem all_rotates (hz : z ∈ closedBall (0:ℂ) r) (n : ℕ) :
    μ^n*z ∈ closedBall (0:ℂ) r := by
  rwa [mem_closedBall_zero_iff,D.norm_mul_pow,← mem_closedBall_zero_iff]

theorem no_period (hμ : Aperiodic μ) (hz : z ∈ closedBall (0:ℂ) r)
    (hm : 0 < m) (u : f^[m] (H.e z) = H.e z) : H.e z = 0 := by
  rw [D.orbit hz] at u
  have t := H.e.injOn (D.chart (D.all_rotates hz m)) (D.chart hz) u
  have he : z = 0 := by
    by_contra h
    exact hμ m hm (mul_right_cancel₀ h (t.trans (one_mul z).symm))
  rw [he,H.fixed]

theorem cleared_ball (hμ : Aperiodic μ) (ht : H.e '' closedBall 0 r ⊆ ball 0 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ ball (0:ℂ) ρ,
      (∀ m : ℕ, ‖f^[m] z‖ < 2) ∧ ∀ m : ℕ, 0 < m → f^[m] z = z → z = 0 := by
  obtain ⟨ρ,p,w⟩ := Metric.mem_nhds_iff.mp D.neighbourhood
  refine ⟨ρ,p,fun z hz => ?_⟩
  obtain ⟨w,hw,rfl⟩ := w hz
  refine ⟨fun m => ?_,fun _ hm => D.no_period hμ hw hm⟩
  rw [D.orbit hw]
  exact mem_ball_zero_iff.mp (ht ⟨_,D.all_rotates hw m,rfl⟩)

end RotationModel
end
end ANNS.ChapterIII.Dynamics
