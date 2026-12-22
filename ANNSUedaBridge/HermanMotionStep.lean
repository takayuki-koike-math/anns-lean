module

public import ANNSUedaBridge.HermanMotionUniform

/-! # ANNS III.3.11. Use the same edge map in both the central and outer charts. -/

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
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def edgeMove (A d : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  if |z.im| ≤ d then F z - A else z

theorem edgeMove_inner (i : |z.im| ≤ d) : edgeMove A d F z = F z-A := ite_eq_left i

theorem edgeMove_outer (i : d < |z.im|) : edgeMove A d F z = z := ite_eq_right i.not_ge

theorem MotionBound.near (h : MotionBound A d F) (z : ℂ) :
    ‖edgeMove A d F z - z‖ ≤ 1/1000000 := by
  rcases le_or_gt |z.im| d with i|i
  · rw [edgeMove_inner i,sub_sub,add_comm (A:ℂ)]
    exact h.small _ (show |z.im| ≤ d+4 by linarith)
  rw [edgeMove_outer i,sub_self,norm_zero]
  norm_num

theorem MotionBound.reg_inside (h : MotionBound A d F) (i : |z.im| < d) :
    AnalyticAt ℂ (edgeMove A d F) z := by
  apply ((h.reg z (show |z.im| ≤ d+4 by linarith)).sub (analyticAt_const (v:=(A:ℂ)))).congr
  filter_upwards [continuous_im.abs.continuousAt.eventually (gt_mem_nhds i)] with w b
  exact (edgeMove_inner (A:=A) (F:=F) (le_of_lt b)).symm

theorem edgeMove_reg_outside (i : d < |z.im|) : AnalyticAt ℂ (edgeMove A d F) z := by
  apply (analyticAt_id (z:=z)).congr
  filter_upwards [continuous_im.abs.continuousAt.eventually (lt_mem_nhds i)] with w b
  exact (edgeMove_outer (A:=A) (F:=F) b).symm
end Herman
end
end ANNS.ChapterIII.Dynamics
