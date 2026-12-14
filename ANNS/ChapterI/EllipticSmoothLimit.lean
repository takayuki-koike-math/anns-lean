module

public import ANNS.ChapterI.EllipticDifferenceMoments
public import ANNS.ChapterI.EllipticBesselWeights

/-! # Smoothness of the L² limit from arbitrarily high difference bounds

Only smooth approximants are differentiated. The limit is identified almost everywhere after transferring back to the original chart.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace
variable {n : ℕ}

theorem smooth_limit_of_differences (f : ℕ → Cut n) {u : L2Chart n}
    (ht : Tendsto (fun t ↦ jet (zeroIndex n) (f t)) atTop (𝓝 u))
    (hc : ControlledDifferences (fun t ↦ (f t).val.val)) :
    ∃ g : Chart n → ℂ,ContDiff ℝ ∞ g ∧ g =ᵐ[volume] u := by
  apply smooth_chart_of_moments
  intro k
  simpa [derivativeWord] using bessel_moments (chartFourier n u)
    (derivativeWord_mem f ht hc) k []

end ANNS.EllipticLocal
