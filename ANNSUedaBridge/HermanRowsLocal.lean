module

public import ANNSUedaBridge.HermanRowsJoin

/-! # ANNS III.3.11. The blended map has the required differential on the frame. -/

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
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
theorem join_local (h : z ∈ frame r) : joinPeriod (r+100) F =ᶠ[𝓝 z] blend 1 F := by
  have u : Continuous (fun w : ℂ => ‖w - 1‖) := by fun_prop
  filter_upwards [u.continuousAt.eventually (gt_mem_nhds (frame_ball h))] with w j
  rw [joinPeriod,blend,blend,ofReal_one,clipped,ite_eq_left (le_of_lt j)]

theorem Slopes.local_ratio (p : Slopes N) (d : DiskJet (r+100) M F)
    (s : 1 ≤ r) (h : z ∈ frame r) :
    LocalRatio (r+100) (barSeries (r+100) F) (dzSeries (r+100) F) (joinPeriod (r+100) F) z := by
  refine ⟨valDz 1 F z,valBar 1 F z,?_,p.ratio (by linarith) d h.1 h.2.1
    (by linarith [h.2.2])⟩
  apply HasFDerivAt.congr_of_eventuallyEq _ (join_local h)
  exact blend_derivative (d.reg _ (by rw [ofReal_one]; exact (frame_ball h).le))
end Herman
end
end ANNS.ChapterIII.Dynamics
