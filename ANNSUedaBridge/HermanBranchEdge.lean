module

public import ANNSUedaBridge.HermanBranchStraight

/-! # ANNS III.3.11. Solve the edge equation in the second chart. -/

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
def edgeTarget (A d : ℝ) (F J : ℂ → ℂ) (z : ℂ) :=
  invFun (edgeMove A d F) (J z+1-A)

def crossStep (A d : ℝ) (F J : ℂ → ℂ) (z : ℂ) :=
  invFun J (edgeTarget A d F J z) + A

theorem PeriodData.edge_close (a : PeriodData A d r F J) (z : ℂ) :
    dist (J z+1-A) (z+1-A) < 1/1000 := by
  rw [dist_eq_norm,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
  exact (a.chart.near z).trans_lt (by norm_num)

theorem PeriodData.target_value (a : PeriodData A d r F J)
    (i : z ∈ crossingRegion A d) :
    edgeMove A d F (edgeTarget A d F J z) = J z+1-A ∧
      AnalyticAt ℂ (edgeTarget A d F J) z := by
  obtain ⟨k,_,p⟩ := crossing_interior a.long i
  have b := a.control.buffer p
  have t := (a.chart.buffer k).reg (mem_closedBall_self (by norm_num))
  exact ⟨b.back (a.edge_close z),(b.inverse (a.edge_close z)).comp
    (f:=fun v => J v+1-A) ((t.add analyticAt_const).sub analyticAt_const)⟩

theorem PeriodData.target_size (a : PeriodData A d r F J)
    (i : z ∈ crossingRegion A d) :
    ‖edgeTarget A d F J z-(z+1-A)‖ ≤ 1/50000 := by
  have e := a.control.near (edgeTarget A d F J z)
  rw [(a.target_value i).1,norm_sub_rev] at e
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J z+1-A) _).trans
  rw [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
  linarith [a.chart.near z]
end Herman
end
end ANNS.ChapterIII.Dynamics
