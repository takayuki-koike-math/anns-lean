module

public import ANNS.ChapterIII.WeightedTests

/-! # ANNS III.2.100. Each weighted coefficient is an order-zero distribution on the LF test space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Piece

variable (P : Piece p n)

theorem coefficient_bound (hg : P.L1 g) (w : Alg n) (φ : Test Ω) :
    ‖P.integral hg (φ ⊗ₜ[ℂ] w)‖ ≤
      (∫ z in P.box, ‖P.coeff g w z‖) * ‖TestFunction.toBoundedContinuousFunctionCLM ℂ φ‖ := by
  rw [integral_simple,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((P.integrable_coeff hg w).norm.mul_const _)
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((TestFunction.toBoundedContinuousFunctionCLM ℂ φ).norm_coe_le_norm _) (norm_nonneg _)

theorem continuous (hg : P.L1 g) (w : Alg n) :
    Continuous (fun φ : Test Ω ↦ P.integral hg (φ ⊗ₜ[ℂ] w)) := by
  let L := (P.integral (Ω := Ω) hg).comp (TensorProduct.mk ℂ (Test Ω) (Alg n) |>.flip w)
  change Continuous L
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero]
  refine squeeze_zero_norm (fun φ ↦ P.coefficient_bound hg w φ) ?_
  simpa only [map_zero,norm_zero,mul_zero] using (tendsto_const_nhds (x := (∫ z in P.box, ‖P.coeff g w z‖))).mul
    ((TestFunction.toBoundedContinuousFunctionCLM ℂ :
      Test Ω →L[ℂ] (H n →ᵇ ℂ)).continuous.continuousAt (x := 0)).norm

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
