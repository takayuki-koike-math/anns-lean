module

public import ANNS.ChapterIII.InducedConvergence

/-! # ANNS III.2.100. Weak convergence on test tensors of every degree -/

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

variable {G : ℕ → H n → ℝ}

theorem test_bound (h : Descent U u G) (hf : MapsTo P.F P.box U) (ha : P.Admissible u)
    (η : Field (Test Ω) n) (j : ℕ) :
    ∀ᵐ z ∂MeasureTheory.volume.restrict P.box,‖P.atPoint (G j) η z‖ ≤
      ‖P.atPoint (realValue u) η z‖ + ‖P.atPoint (G 0) η z‖ := by
  filter_upwards [ha.finite,ae_restrict_mem P.compact.measurableSet] with z hz hm
  by_cases he : J (P.L z) = 0
  · simp [atPoint,sample_zero _ he]
  simp only [atPoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,← add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.bound (hf hm) (hz he) j) (abs_nonneg _)) (norm_nonneg _)

theorem integral_tendsto (h : Descent U u G) (hf : MapsTo P.F P.box U) (ha : P.Admissible u)
    (η : Field (Test Ω) n) :
    Tendsto (fun j ↦ P.integral (P.smooth_mass h hf j) η) atTop
      (𝓝 (P.integral ha.integrable η)) := by
  change Tendsto (fun j ↦ ∫ z in P.box, P.atPoint (G j) η z) atTop
    (𝓝 (∫ z in P.box, P.atPoint (realValue u) η z))
  refine tendsto_integral_of_dominated_convergence
    (fun z ↦ ‖P.atPoint (realValue u) η z‖ + ‖P.atPoint (G 0) η z‖)
    (fun j ↦ (P.integrable_test (P.smooth_mass h hf j) η).aestronglyMeasurable)
    ((P.integrable_test ha.integrable η).norm.add
      (P.integrable_test (P.smooth_mass h hf 0) η).norm) (P.test_bound h hf ha η) ?_
  filter_upwards [ha.finite,ae_restrict_mem P.compact.measurableSet] with z hz hm
  by_cases he : J (P.L z) = 0
  · simp [atPoint,sample_zero _ he]
  exact (tendsto_const_nhds.mul
    ((Complex.continuous_ofReal.tendsto _).comp (h.limit (hf hm) (hz he)))).mul_const _

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
