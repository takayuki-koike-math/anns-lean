module

public import ANNSUedaBridge.DynamicsRotationDisc

/-! # ANNS III.3.11. Uniqueness of the complex derivative on the boundary circle. -/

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

def rim := {z : ℂ | ‖z‖ = 1}
def inside := {z : ℂ | ‖z‖ ≤ 1}
def outside := {z : ℂ | 1 ≤ ‖z‖}

theorem rim_sphere : rim = sphere 0 1 := by ext z; simp [rim]
theorem inside_ball : inside = closedBall 0 1 := by ext z; simp [inside,mem_closedBall]

theorem unit_ne (hz : z ∈ rim) : z ≠ 0 := by
  intro e
  simp [e,rim] at hz

theorem unit_circle (z : Circle) : (z:ℂ) ∈ rim := Circle.norm_coe z

theorem rim_compact : IsCompact rim := rim_sphere ▸ isCompact_sphere (0:ℂ) 1

theorem rim_connected : IsConnected rim := by
  rw [rim_sphere]
  exact isConnected_sphere (by rw [Complex.rank_real_complex];norm_num) _ zero_le_one

theorem rim_diff : UniqueDiffOn ℂ rim := by
  have h : rim.Nontrivial := ⟨1,by simp [rim],-1,by simp [rim],by norm_num⟩
  intro z hz
  rw [uniqueDiffWithinAt_iff_accPt]
  exact rim_connected.isPreconnected.preperfect_of_nontrivial h z hz

theorem tangent (hz : x ∈ rim) (v : f =ᶠ[𝓝[rim] x] g)
    (p : HasDerivWithinAt f d rim x) (q : HasDerivWithinAt g e rim x) : d = e :=
  (rim_diff x hz).eq_deriv _ p (q.congr_of_eventuallyEq v (v.eq_of_nhdsWithin hz))

theorem rim_in : rim ⊆ inside := fun _ h => (show _ = _ from h).le
theorem rim_out : rim ⊆ outside := fun _ h => (show _ = _ from h).ge

end Welding
end
end ANNS.ChapterIII.Dynamics
