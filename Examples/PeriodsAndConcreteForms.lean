module

import ANNS.ChapterI.AngularPeriod
import ANNS.ChapterI.CircleDifferentialOperators
import ANNS.ChapterI.IndefiniteEllipticExample
import ANNS.ChapterI.WeightedL2MetricDependence
import ANNS.ChapterI.IntervalAdjointCounterexample

/-! Concrete source examples: angular period, positive metric weight, circle
symbol, and the boundary obstruction to adjointness. -/

noncomputable section
open MeasureTheory Function

example {z : ℂ} (hz : z ≠ 0) : extDeriv ANNS.AngularForm.omega z=0 :=
  ANNS.AngularForm.omega_closed hz

example : (∫ t in (0 : ℝ)..1,
    ANNS.AngularForm.omega (ANNS.AngularForm.circle t)
      (fun _ ↦ deriv ANNS.AngularForm.circle t))=(2*Real.pi : ℂ) :=
  ANNS.AngularForm.circle_integral

example : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 ANNS.WeightedL2.weightedVolume ∧
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 volume :=
  ⟨ANNS.WeightedL2.constant_mem_weightedL2,ANNS.WeightedL2.constant_not_mem_L2⟩

example (x ξ : ℝ) : ANNS.CircleOperators.symbol 2 ![0,0,fun _ ↦ 1] x ξ=(ξ : ℂ)^2 := by
  rw [ANNS.CircleOperators.secondOrder_symbol,mul_one]

example {ξ : ℝ} (hξ : ξ ≠ 0) : Bijective (ANNS.IndefiniteElliptic.symbol ξ) :=
  ANNS.IndefiniteElliptic.symbol_elliptic hξ

example : ANNS.Hilbert.innerANNS ANNS.IntervalAdjoint.unit ANNS.IntervalAdjoint.coordinate ≠
    ANNS.Hilbert.innerANNS ANNS.IntervalAdjoint.coordinate (-ANNS.IntervalAdjoint.unit) :=
  ANNS.IntervalAdjoint.inner_mismatch
