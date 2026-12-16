module

public import ANNS.ChapterII.AnnularLogContour
public import ANNS.ChapterII.AnnularLogPeriod

/-! # ANNS Exercise II.2, Appendix p.885. The two solutions give exactly the same integer, with mathlib's circle integral. -/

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

open OrderedCech.TopologicalComparison.DegreeOne SmoothSingular
attribute [local instance] sigma_plane

theorem exercise_II_2_integral (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain)
    (hn : ∀ z ∈ domain, f z ≠ 0) :
    (positive (delta (unitOfFunction f hf hn)) : ℂ) =
      -((∮ z in C(0,1), deriv f z / f z) / period) := by
  rw [circle_winding f hf hn (holomorphicMap _) (fun z ↦ (unitOfFunction_apply f hf hn z).symm)]
  change (evaluate (delta _) : ℂ) = _
  rw [evaluate_delta,Int.cast_neg]

theorem exercise_II_2_boundary_integral (f : HU) :
    (positive (delta f) : ℂ) =
      -((∮ z in C(0,1), deriv (extendUnit f) z / extendUnit f z) / period) := by
  have hn (z : ℂ) (hz : z ∈ domain) : extendUnit f z ≠ 0 := by
    rw [show extendUnit f z = _ from extendUnit_eq f ⟨z,hz⟩]
    exact Units.ne_zero _
  rw [circle_winding _ (extendUnit_holomorphic f) hn (holomorphicMap f) (extendUnit_eq f)]
  change (evaluate (delta f) : ℂ) = _
  rw [evaluate_delta,Int.cast_neg]

theorem exercise_II_2_contour (f : HU) :
    loopValue (X := plane) positiveLoop ℂ (ordinaryPeriodCohomology centers 1 (negativeClass f)) =
      -((∮ z in C(0,1), deriv (extendUnit f) z / extendUnit f z) / period) := by
  rw [exercise_II_2_positive,exercise_II_2_boundary_integral]

theorem logarithm_iff_integral (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain)
    (hn : ∀ z ∈ domain, f z ≠ 0) :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F domain ∧ ∀ z ∈ domain, Complex.exp (F z) = f z) ↔
      (∮ z in C(0,1), deriv f z / f z) = 0 := by
  have h := circle_winding f hf hn (holomorphicMap _) (fun z ↦ (unitOfFunction_apply f hf hn z).symm)
  rw [exercise_II_2_function f hf hn,← Int.cast_eq_zero (α := ℂ),← h,
    div_eq_zero_iff,or_iff_left period_ne]

end ANNS.ChapterII.AnnularExponential
