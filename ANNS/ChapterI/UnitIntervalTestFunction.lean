module

public import ANNS.ChapterI.CompactCylinderThom
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # A concrete smooth unit-mass test function supported in (0,1)

The chosen bump is centered at 1/2 with outer radius 1/4 and normalized
using Lebesgue measure. Thus no unit-mass kernel existence hypothesis is
needed in the compactly supported cylinder theorem.
-/

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCylinder

def unitBump : ContDiffBump (1/2 : ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

def unitKernel : TestFunction interval ℝ ⊤ :=
  ⟨unitBump.normed volume,unitBump.contDiff_normed,unitBump.hasCompactSupport_normed,by
    rw [unitBump.tsupport_normed_eq]
    intro t ht
    rw [Metric.mem_closedBall,Real.dist_eq] at ht
    change |t-1/2| ≤ 1/4 at ht
    have hs := abs_le.mp ht
    change 0 < t ∧ t < 1
    constructor <;> linarith⟩

theorem unitKernel_mass : (∫ t in (0 : ℝ)..1,unitKernel t)=1 := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (fun t ht ↦
    ⟨(unitKernel.tsupport_subset (subset_tsupport _ ht)).1,
      (unitKernel.tsupport_subset (subset_tsupport _ ht)).2.le⟩)]
  exact unitBump.integral_normed

end ANNS.CompactCylinder
