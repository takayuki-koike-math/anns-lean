module

public import ANNSUedaBridge.CollarRenormalization

/-! # ANNS III.3.12. An additive error independent of both the angle and the radius. -/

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


theorem log_next (h : ScaleOK η) (p : 1 ≤ A) (hr : 0 < r) :
    Real.log (nextRadius η A r) =
      Real.log η - A*(loss-Real.log A-Real.log r) - (Real.log 16+2*A) := by
  have ha := zero_lt_one.trans_le p
  have hp := opening_pos h (height A r)
  rw [nextRadius,Real.log_div hp.ne' (by positivity),
    Real.log_mul (by norm_num : (16:ℝ) ≠ 0) (Real.exp_pos _).ne',Real.log_exp,opening,
    Real.log_mul h.pos.ne' (Real.exp_pos _).ne',Real.log_exp,height,
    Real.log_mul ha.ne' hr.ne',mul_div_cancel₀ _ (by positivity : (2:ℝ)*Real.pi ≠ 0)]
  ring

def totalLoss (η : ℝ) := loss + 2 + (Real.log 16 - Real.log η)

theorem loss_nonneg (h : ScaleOK η) : 0 ≤ totalLoss η := by
  have t := Real.log_nonneg (by linarith [diameter_ge] : (1:ℝ) ≤ 100*diameter)
  unfold totalLoss loss
  linarith [Real.log_le_log h.pos (h.le.trans (by norm_num : (1:ℝ) ≤ 16))]

theorem radius_estimate (h : ScaleOK η) (p : 1 ≤ A) (hr : 0 < r) :
    Real.log A ≤ -Real.log r + Real.log (nextRadius η A r)/A + totalLoss η := by
  rw [log_next h p hr,totalLoss]
  have ha := zero_lt_one.trans_le p
  have b := Real.log_le_log h.pos (h.le.trans (by norm_num : (1:ℝ) ≤ 16))
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr b)]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
