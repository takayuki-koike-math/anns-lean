module

public import ANNSUedaBridge.FlowSeam

/-! # ANNS V.3.6. The analytic graph at the minimizing time. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
open Real

open scoped ComplexConjugate

def tangent (L : ℝ) (z w y : ℂ) : ℂ :=
  z + Complex.I * ((L:ℂ) * Complex.log (w / y) + 2 * (y * conj w) - 2 * (‖w‖:ℂ)^2)

theorem tangent_self (hw : w ≠ 0) : tangent L z w w = z := by
  simp [tangent,div_self hw,Complex.mul_conj,← Complex.sq_norm]

theorem tangent_analytic (L : ℝ) (z : ℂ) (hw : w ≠ 0) :
    AnalyticAt ℂ (tangent L z w) w := by
  have h : AnalyticAt ℂ (fun y => Complex.log (w/y)) w :=
    (show AnalyticAt ℂ (fun y => w/y) w from analyticAt_const.div analyticAt_id hw).clog
      (by simp [div_self hw])
  exact analyticAt_const.add (analyticAt_const.mul
    (((analyticAt_const.mul h).add
      (analyticAt_const.mul (analyticAt_id.mul analyticAt_const))).sub analyticAt_const))

theorem tangent_score (n : ℕ) (hw : w ≠ 0) {y : ℂ} (hy : y ≠ 0) (s : ℝ) :
    S.score L n (tangent L z w y - s*Complex.I) y = S.score L n z w - ‖y-w‖^2 - s := by
  have hc : ‖y-w‖^2 = ‖y‖^2 + ‖w‖^2 - 2*(y * conj w).re := by
    simp only [Complex.sq_norm,Complex.normSq_sub]
  have hb : (tangent L z w y).im = z.im +
      (L*(log ‖w‖ - log ‖y‖) + 2*(y * conj w).re - 2*‖w‖^2) := by
    rw [tangent,Complex.add_im,Complex.I_mul_im,Complex.sub_re,Complex.add_re,
      Complex.mul_re,Complex.log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hw)
        (norm_ne_zero_iff.mpr hy)]
    simp [two_mul,← Complex.ofReal_pow]
  unfold score time
  rw [Complex.sub_im,hb,Complex.mul_I_im,Complex.ofReal_re,hc]
  ring

end Data

end
end ANNS.ChapterIV.Suspension
