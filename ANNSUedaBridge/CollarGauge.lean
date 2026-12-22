module

public import ANNSUedaBridge.CollarBridge

/-! # ANNS III.3.12. The quotient remains uniformly inside the logarithm domain. -/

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


theorem gauge_bound {a b c : ℂ} (ha : ‖a-1‖ ≤ 1/8) (hb : ‖b-1‖ ≤ 1/100)
    (hc : ‖c‖ ≤ 1/100) : ‖a*b/(1-c)-1‖ ≤ 1/4 := by
  have t := norm_add_le (b-1) 1
  rw [sub_add_cancel,norm_one] at t
  have h := norm_add_le (1-c) c
  rw [sub_add_cancel,norm_one] at h
  have hp : 0 < ‖1-c‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp hp),norm_div,div_le_iff₀ hp,
    show a*b-(1-c) = (a-1)*b + (b-1) + c by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul]
  have e := mul_le_mul ha (show ‖b‖ ≤ 101/100 by linarith)
    (norm_nonneg _) (by norm_num)
  linarith

theorem gauge_formula (hA : 0 < A) (he : H 0 = 0) (h : deck A (invFun J w) ≠ 1) :
    gauge A J H w =
      dslope H 0 (project A (invFun J w)) * deck A (invFun J w - w) /
      (1-deck A (invFun J w)) := by
  rw [gauge,pull,← show project A (invFun J w)*dslope H 0 (project A (invFun J w)) =
    H (project A (invFun J w)) by rw [Jet.slope,he,sub_zero],project,deck_sub]
  have n := node_ne hA
  have t := sub_ne_zero.mpr h
  have u := deck_ne A w
  rw [← neg_sub (deck A _) 1]
  field_simp

theorem Bridge.gauge_close (d : Bridge η A r G F J H) (e : Upper A r w) :
    ‖gauge A J H w-1‖ ≤ 1/4 := by
  have h := d.branch e
  rw [gauge_formula d.scale.base d.chart.zero (d.scale.off h.high)]
  apply gauge_bound _ _ (d.scale.deck_small h.high)
  · exact d.chart.close _ ((d.scale.project_norm h.high).trans (half_lt_self d.scale.pos))
  · exact (deck_small d.scale.long (h.near.trans (by norm_num))).trans (by linarith [h.near])

end Renormalization
end
end ANNS.ChapterIII.Dynamics
