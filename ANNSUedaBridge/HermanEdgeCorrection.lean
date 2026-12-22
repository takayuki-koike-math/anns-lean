module

public import ANNSUedaBridge.HermanEdgeSystem

/-! # ANNS III.3.11. A real-symmetric change of coordinate with size independent of the separation. -/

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
theorem Edges.correction (p : 0 < A) (a : Edges A d M F) (b : Edges A d M G)
    (m : M ≤ 1/16) : ∃ P, RealCorrection A M F G P := by
  obtain ⟨U,V,J,u,t⟩ := Edges.system p a b (by linarith)
  obtain ⟨P,hP⟩ := balanced_chart u (by linarith)
  refine ⟨P,fun z => ?_,fun z => ?_,fun z => ?_,?_⟩
  · rw [hP,add_sub_cancel_left]
    exact (balance_bound u.bound z).trans_eq (by ring)
  · rw [hP,hP,balance_period u.period z,add_right_comm]
  · rw [hP,hP,balance_real,map_add]
  intro z χ e f j h
  have w (x) := add_nonzero ((b.free.bound (fun _ => le_rfl) x).trans_lt (by linarith))
  exact (straighten (balance_nonzero u (by linarith) _) (chart_diff u hP _)
    j (h.solution t w)).differentiableAt
end Herman
end
end ANNS.ChapterIII.Dynamics
