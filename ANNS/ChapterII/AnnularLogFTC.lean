module

public import ANNS.ChapterII.AnnularLogDerivative

/-! # ANNS Exercise II.2, Appendix p.885. The argument integral and the Chapter I winding number on a unit-valued path. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.AnnularExponential

open scoped Topology
open Set Filter MeasureTheory unitInterval ANNS.LineClass ANNS.AlgebraicTopology

/-- Parameterize the loop on any [0,b]. Only an integrable logarithmic
derivative on the interior is needed, with continuity at the endpoints
supplied by the unit-valued path. -/
theorem argument_integral (f : C(I,ℂˣ)) (hf : f 1 = f 0) {b : ℝ} (hb : 0 < b)
    (F H : ℝ → ℂ) (he : ∀ t : I, F (b * t.val) = (f t).val)
    (hd : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt F (H x) x)
    (hi : IntervalIntegrable (fun x ↦ H x / F x) volume 0 b) :
    (∫ x in (0 : ℝ)..b, H x / F x) / period =
      (winding (loopClass (basedPhase f hf)) : ℂ) := by
  obtain ⟨G,hG⟩ := path_log f
  have hh (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) b) :
      HasDerivAt (stretch G b) (H x / F x) x := by
    apply lift_derivative (hd x hx) (continuous_stretch _ _).continuousAt
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    let t : I := ⟨y / b,div_nonneg hy.1.le hb.le,(div_le_one hb).mpr hy.2.le⟩
    have ht : b * t.val = y := mul_div_cancel₀ y hb.ne'
    rw [← ht,stretch_apply _ hb,he]
    exact congrArg Units.val (hG t)
  have h₀ : stretch G b 0 = G 0 * period := by simpa using stretch_apply G hb 0
  have h₁ : stretch G b b = G 1 * period := by simpa using stretch_apply G hb 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le
    (continuous_stretch _ _).continuousOn hh hi,h₀,h₁,← sub_mul,mul_div_cancel_right₀ _ period_ne]
  exact winding_lift f hf G hG

end ANNS.ChapterII.AnnularExponential
