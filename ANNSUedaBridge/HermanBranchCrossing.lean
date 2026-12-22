module

public import ANNSUedaBridge.HermanBranchEdge

/-! # ANNS III.3.11. The translated inverse is analytic and its displacement is close to one. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.crossing_value (a : PeriodData A d r F J)
    (i : z ∈ crossingRegion A d) :
    J (crossStep A d F J z-A) = edgeTarget A d F J z ∧
      AnalyticAt ℂ (crossStep A d F J) z := by
  have b := a.chart.buffer (crossing_interior a.long i).2.1
  have t : dist (edgeTarget A d F J z) (z+1-A) < 1/1000 := by
    rw [dist_eq_norm]
    exact (a.target_size i).trans_lt (by norm_num)
  refine ⟨?_,((b.inverse t).comp (a.target_value i).2).add analyticAt_const⟩
  rw [crossStep,add_sub_cancel_right,b.back t]

theorem PeriodData.crossing_size (a : PeriodData A d r F J)
    (i : z ∈ crossingRegion A d) : ‖crossStep A d F J z-(z+1)‖ ≤ 1/10000 := by
  have t := a.chart.near (crossStep A d F J z-A)
  rw [(a.crossing_value i).1,norm_sub_rev] at t
  rw [← sub_sub_sub_cancel_right (crossStep A d F J z) (z+1) (A:ℂ)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (edgeTarget A d F J z) _).trans
  linarith [a.target_size i]

theorem PeriodData.crossing_eq (a : PeriodData A d r F J)
    (i : z ∈ crossingRegion A d) :
    edgeMove A d F (J (crossStep A d F J z-A)) = J z+1-A := by
  rw [(a.crossing_value i).1,(a.target_value i).1]
end Herman
end
end ANNS.ChapterIII.Dynamics
