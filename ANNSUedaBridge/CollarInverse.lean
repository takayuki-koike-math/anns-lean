module

public import ANNSUedaBridge.CollarPreimage

/-! # ANNS III.3.12. A local inverse with a common choice on all overlaps. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}


theorem Buffer.back (d : Buffer J z) (hw : dist w z < 1/1000) : J (invFun J w) = w :=
  invFun_eq (d.preimage hw)

theorem Buffer.inv_near (d : Buffer J z) (hw : dist w z < 1/1000) :
    ‖invFun J w - w‖ ≤ 1/10000 := by
  have e := d.near (invFun J w)
  rwa [d.back hw,norm_sub_rev] at e

theorem Buffer.inverse (d : Buffer J z) (hw : dist w z < 1/1000) :
    AnalyticAt ℂ (invFun J) w := by
  have h : dist (J (invFun J w)) z < 1/1000 := by rwa [d.back hw]
  have m := ball_subset_closedBall (d.locate h)
  have r := d.reg m
  have p := d.nonzero m
  rw [← d.back hw]
  apply (r.analyticAt_localInverse p).congr
  filter_upwards [r.hasStrictDerivAt.eventually_right_inverse p,
      isOpen_ball.mem_nhds (mem_ball.mpr h)] with x he hx
  refine Eq.trans ?_ (congrArg (invFun J) he)
  exact (d.undo (by rw [he]; exact hx)).symm

def backstep (J : ℂ → ℂ) (v : ℂ) := invFun J (J v-1)

theorem Buffer.step (d : Buffer J (v-1)) :
    J (backstep J v) = J v - 1 ∧ ‖backstep J v - (v-1)‖ ≤ 1/5000 ∧
    AnalyticAt ℂ (invFun J) (J v - 1) := by
  have h : dist (J v - 1) (v-1) < 1/1000 := by
    rw [dist_eq_norm,sub_sub_sub_cancel_right]
    exact (d.near v).trans_lt (by norm_num)
  refine ⟨d.back h,?_,d.inverse h⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J v-1) _).trans
  rw [sub_sub_sub_cancel_right]
  exact (add_le_add (d.inv_near h) (d.near v)).trans (by norm_num)

theorem Buffer.step_reg (d : Buffer J (v-1)) (hv : DifferentiableAt ℂ J v) :
    DifferentiableAt ℂ (backstep J) v :=
  d.step.2.2.differentiableAt.comp v (hv.sub_const 1)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
