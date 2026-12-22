module

public import ANNSUedaBridge.CollarLogReturn

/-! # ANNS III.3.12. A bounded periodic factor satisfying the child equation. -/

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
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


theorem Bridge.lift_action (d : Bridge η A r G F J H) (p : Upper A r w)
    (u : Upper A r (transition A F w)) (hx : w.re = 0) :
    G (child η w) * liftGauge A J H (transition A F w) =
      rot A * (child η w * liftGauge A J H w) := by
  have hy : 0 < w.im := by linarith [p.high,d.scale.height_ge]
  rw [← d.data.action w hy,← d.lift_seam p u hx]
  conv_lhs => lhs; rw [child,transition,ite_eq_left hy,spiral_add,spiral_add,spiral_real]
  rw [child]
  ring

theorem Bridge.lift_reg (d : Bridge η A r G F J H) (p : Upper A r w) :
    AnalyticAt ℂ (liftGauge A J H) w := by
  have h := (analyticAt_clog (log_domain ((d.gauge_close p).trans (by norm_num)))).comp
    (d.gauge_reg p)
  exact (analyticAt_const.mul h).cexp

theorem Bridge.lift_bounds (d : Bridge η A r G F J H) (p : Upper A r w) :
    Real.exp (-A) ≤ ‖liftGauge A J H w‖ ∧ ‖liftGauge A J H w‖ ≤ Real.exp A := by
  have b := d.gauge_close p
  have t := log_estimate (b.trans (by norm_num))
  have s : ‖(A:ℂ) * log (gauge A J H w)‖ ≤ A := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos d.scale.base]
    exact mul_le_of_le_one_right d.scale.base.le (by linarith)
  rw [liftGauge,norm_exp,Real.exp_le_exp,Real.exp_le_exp]
  exact abs_le.mp ((abs_re_le_norm _).trans s)

theorem Bridge.lift_step (d : Bridge η A r G F J H) (e : Upper A r w)
    (e' : Upper A r (w-1)) :
    liftGauge A J H (w-1) = liftGauge A J H w := by
  rw [liftGauge,liftGauge,d.gauge_step e e']

end Renormalization
end
end ANNS.ChapterIII.Dynamics
