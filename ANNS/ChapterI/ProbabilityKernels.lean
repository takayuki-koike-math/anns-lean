module

public import ANNS.ChapterI.ConcentrationKernels
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Nonnegative normalized smoothing densities as probability measures

The density, unit integral and support determine an actual measure. No
concentration or convergence result is supplied by the caller.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory

namespace ANNS.ProbabilityKernels

variable {X : Type*} [MeasurableSpace X]

def measure (μ : Measure X) (θ : X → ℝ) : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal (θ x))

theorem probability (μ : Measure X) (θ : X → ℝ) (hi : Integrable θ μ)
    (hn : ∀ x,0 ≤ θ x) (hm : ∫ x,θ x ∂μ=1) : IsProbabilityMeasure (measure μ θ) := by
  constructor
  rw [measure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),hm]
  norm_num

theorem ae_support (μ : Measure X) (θ : X → ℝ) (hθ : Measurable θ) :
    ∀ᵐ x ∂measure μ θ,θ x ≠ 0 := by
  rw [measure,ae_withDensity_iff hθ.ennreal_ofReal]
  exact Eventually.of_forall (fun x hx hz ↦ hx (by rw [hz]; simp))

theorem integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (θ : X → ℝ) (hθ : Measurable θ) (hn : ∀ x,0 ≤ θ x) (F : X → E) :
    (∫ x,F x ∂measure μ θ)=∫ x,θ x • F x ∂μ := by
  rw [measure,integral_withDensity_eq_integral_toReal_smul hθ.ennreal_ofReal
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x ↦ by
    change (ENNReal.ofReal (θ x)).toReal • F x=θ x • F x
    rw [ENNReal.toReal_ofReal (hn x)])

end ANNS.ProbabilityKernels
