module

public import ANNSUedaBridge.HermanBranchCrossing

/-! # ANNS III.3.11. Characterizations of each branch by its image. -/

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
theorem PeriodData.straight_eq_of (a : PeriodData A d r F J)
    (i : z ∈ straightRegion A d) (e : J w = J z+1) : straight J z = w := by
  have b := a.chart.buffer (straight_interior i).2
  rw [straight,← e]
  apply b.undo
  rw [e,dist_eq_norm,add_sub_add_right_eq_sub]
  exact (a.chart.near z).trans_lt (by norm_num)

theorem PeriodData.crossing_eq_of (a : PeriodData A d r F J)
    (i : z ∈ crossingRegion A d) (e : edgeMove A d F (J w) = J z+1-A) :
    crossStep A d F J z = w+A := by
  obtain ⟨_,u,p⟩ := crossing_interior a.long i
  have j : edgeTarget A d F J z = J w := by
    rw [edgeTarget,← e]
    apply (a.control.buffer p).undo
    rw [e]
    exact a.edge_close z
  rw [crossStep,j]
  congr 1
  apply (a.chart.buffer u).undo
  rw [← j,dist_eq_norm]
  exact (a.target_size i).trans_lt (by norm_num)
end Herman
end
end ANNS.ChapterIII.Dynamics
