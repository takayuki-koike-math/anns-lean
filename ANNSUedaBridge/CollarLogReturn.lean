module

public import ANNSUedaBridge.CollarSeam

/-! # ANNS III.3.12. Fixing the logarithmic branch on return to the seam. -/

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


theorem Bridge.gauge_seam (d : Bridge η A r G F J H) (p : Upper A r w)
    (u : Upper A r (transition A F w)) (hx : w.re = 0) :
    gauge A J H (transition A F w) = gauge A J H w * exp (ANNS.ChapterIV.Suspension.scale * F w / (A:ℂ)) := by
  have hy : 0 < w.im := by linarith [p.high,d.scale.height_ge]
  rw [gauge,gauge,d.pull_seam p u hx,transition,ite_eq_left hy,
    deck_add,deck_period d.scale.base w,show deck A (F w) = spiral (F w/A) from rfl,spiral_exp,
    neg_mul ANNS.ChapterIV.Suspension.scale,← mul_div_assoc,
    exp_neg,← mul_assoc,div_mul_eq_div_div,div_inv_eq_mul]

theorem Bridge.log_seam (d : Bridge η A r G F J H) (p : Upper A r w)
    (u : Upper A r (transition A F w)) (hx : w.re = 0) :
    log (gauge A J H (transition A F w)) = log (gauge A J H w) + ANNS.ChapterIV.Suspension.scale * F w / (A:ℂ) := by
  rw [d.gauge_seam p u hx]
  apply log_offset ((d.gauge_close p).trans (by norm_num))
  rw [norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos d.scale.base]
  refine (div_le_self (by positivity) d.scale.long).trans ?_
  exact (mul_le_mul scale_le (d.data.collar.transition_top (z := w)
    (by linarith [p.high,d.scale.height_ge])) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def liftGauge (A : ℝ) (J H : ℂ → ℂ) (w : ℂ) := exp (A * log (gauge A J H w))

theorem Bridge.lift_seam (d : Bridge η A r G F J H) (p : Upper A r w)
    (u : Upper A r (transition A F w)) (hx : w.re = 0) :
    liftGauge A J H (transition A F w) * spiral (F w) = liftGauge A J H w := by
  have ha := ofReal_ne_zero.mpr d.scale.base.ne'
  rw [liftGauge,liftGauge,d.log_seam p u hx,spiral_exp,← exp_add,mul_add,mul_div_cancel₀ _ ha]
  congr 1
  ring

end Renormalization
end
end ANNS.ChapterIII.Dynamics
