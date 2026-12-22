module

public import ANNSUedaBridge.HermanOrbitAxis

/-! # ANNS III.3.11. Complex distortion up to the continued fraction digit and over the initial seam. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {α ε H r s t x y d M : ℝ} {n m k : ℕ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ} {z w : ℂ}

/-- Distortion before the passage to the new conformal coordinate.
Widths and lengths use turns, with half-width H measured in units
of the first real interval after rescaling. -/
theorem Quiet.return_segment (a : Quiet V F α ε H) (e : ε ≤ 1/4) :
    (∀ n ≤ digit α, ∀ z : ℂ, ‖z‖ ≤ H-10 →
      F^[n] (firstLength V*z) ∈ band (α*H+10) ∧
        ‖normalized V F n z - z‖ ≤ 16*(ε/H)) ∧
    overhang V α ∈ Ioo (0:ℝ) 2 ∧
    AnalyticOnNhd ℂ (transport V F α) (closedBall 0 (H-10)) ∧
    (∀ z ∈ closedBall 0 (H-10), ‖transport V F α z - (z-overhang V α)‖ ≤ 20*(ε/H)) ∧
    AnalyticOnNhd ℂ (discrepancy V F) (closedBall 0 H) ∧
    ∀ z ∈ closedBall 0 H, ‖discrepancy V F z‖ ≤ 2*(ε/H^2) :=
  ⟨fun _ l _ b => ⟨a.inside e b l,a.normal_bound e b l⟩,
    a.overhang_bounds e,fun _ h => a.transport_hol e (mem_closedBall_zero_iff.mp h),
    fun _ h => a.transport_error e (mem_closedBall_zero_iff.mp h),a.disc_hol (by linarith),
    fun _ h => a.discrepancy_bound (by linarith) (mem_closedBall_zero_iff.mp h)⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
