module

public import ANNS.ChapterII.ThreeArcsExponential
public import ANNS.ChapterII.AnnularLogIntegral

/-! # ANNS Exercises II.2–3. A finite Čech criterion for holomorphic logarithms and its contour formula. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open TopologicalComparison Comparison AnnularExponential
attribute [local instance] has_ext
variable {ι : Type} {W : ι → Opens X}

theorem exponential_eq_iff (r : Refinement V W) (hw : iSup W = ⊤) (f g : HU) :
    exponentialClass r f = exponentialClass r g ↔ delta f = delta g := by
  rw [← (refinedPeriod r hw ℤ).injective.eq_iff,
    exponentialPeriod,exponentialPeriod,positive.injective.eq_iff]

theorem exponential_zero_iff (r : Refinement V W) (hw : iSup W = ⊤) (f : HU) :
    exponentialClass r f = 0 ↔ delta f = 0 := by
  rw [← (refinedPeriod r hw ℤ).injective.eq_iff,exponentialPeriod,map_zero,
    ← positive.injective.eq_iff (a := delta f),map_zero]

theorem exponential_contour (r : Refinement V W) (hw : iSup W = ⊤)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain) (hn : ∀ z ∈ domain, f z ≠ 0) :
    (refinedPeriod r hw ℤ (exponentialClass r (unitOfFunction f hf hn)) : ℂ) =
      -((∮ z in C(0,1), deriv f z / f z) / ANNS.LineClass.period) := by
  rw [exponentialPeriod,exercise_II_2_integral]

theorem logarithm_iff_cech (r : Refinement V W) (hw : iSup W = ⊤)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f domain) (hn : ∀ z ∈ domain, f z ≠ 0) :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F domain ∧ ∀ z ∈ domain, Complex.exp (F z) = f z) ↔
      exponentialClass r (unitOfFunction f hf hn) = 0 := by
  rw [exercise_II_2_function f hf hn,exponential_zero_iff r hw,
    boundary_zero_iff,holomorphic_log_iff]

end ANNS.ChapterII.OrderedCech.ThreeArcs
