module

public import ANNSUedaBridge.HermanVisitMinimum

/-! # ANNS III.3.11. The inverse estimates hold simultaneously at every finite level. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
theorem room (h : Irrational θ) (p : 1 ≤ D) (s : 16000*D ≤ x) (n : ℕ) :
    Room D (alpha θ n)⁻¹ (radius θ x D n) (radius θ x D (n+1)) := by
  refine ⟨p,inv_large θ h n,radius_large h p s n,radius_large h p s (n+1),?_⟩
  rw [radius_div h]
  nth_rw 1 [radius]
  linarith only [p,(scan_min h x n).2,scan_log h p s n,
    excess_next h (show 0 ≤ 2*D by linarith) n]
end Herman
end
end ANNS.ChapterIII.Dynamics
