module

public import ANNSUedaBridge.WeldingExteriorPull

/-! # ANNS III.3.11. The rotation-invariant domain and its local complement. -/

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

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

theorem unit_norm (m : μ ∈ rim) (z : ℂ) : ‖μ*z‖ = ‖z‖ := by
  rw [norm_mul,show ‖μ‖ = 1 from m,one_mul]

theorem rot_inside (m : μ ∈ rim) : MapsTo (rotBy μ) inside inside := by
  intro z hz
  change ‖μ*z‖ ≤ 1
  rw [unit_norm m]
  exact hz

theorem rot_ball (m : μ ∈ rim) : MapsTo (rotBy μ) (ball 0 1) (ball 0 1) :=
  fun z hz => mem_ball_zero_iff.mpr ((unit_norm m z).trans_lt (mem_ball_zero_iff.mp hz))

theorem ball_inside : ball (0:ℂ) 1 ⊆ inside := by
  rw [inside_ball]; exact ball_subset_closedBall

/-- We require the map to be univalent only on an open neighborhood of
the image of the closed parameter disk. -/
structure RotationChart (f P : ℂ → ℂ) (μ : ℂ) (U : Set ℂ) : Prop where
  unit : μ ∈ rim
  op : IsOpen U
  small : MapsTo f inside U
  hol : AnalyticOnNhd ℂ P U
  inj : InjOn P U
  equation : ∀ z ∈ inside, P (f z) = f (μ*z)

theorem RotationChart.surj (p : RotationChart f P μ U) : SurjOn P (domain f) (domain f) := by
  rintro _ ⟨z,hz,rfl⟩
  have b := rot_ball (rotBy_inv p.unit) hz
  refine ⟨f (μ⁻¹*z),⟨_,b,rfl⟩,?_⟩
  rw [p.equation _ (ball_inside (show μ⁻¹*z ∈ ball 0 1 from b)),
    mul_inv_cancel_left₀ (unit_ne p.unit)]

theorem RotationChart.exterior (p : RotationChart f P μ U)
    (hz : z ∈ U) (h : z ∉ domain f) : P z ∉ domain f := by
  intro a
  obtain ⟨w,hw,e⟩ := p.surj a
  have t : w ∈ U := by
    obtain ⟨x,hx,rfl⟩ := hw
    exact p.small (ball_inside hx)
  exact h (p.inj t hz e ▸ hw)

end Welding
end
end ANNS.ChapterIII.Dynamics
