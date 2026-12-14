module

public import ANNS.ChapterI.GreeneRealL2

/-! # An L² lower bound from a positive strictly superharmonic barrier
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

theorem ltwo_estimate {w : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hwf : MemLp (fun y ↦ w y * f y) 2 μ)
    (hw : ∀ y ∈ support f,|w y| ≤ c)
    (he : (∫ y,(f y)^2 ∂μ) ≤ 2 * ∫ y,(w y * f y) * g y ∂μ) :
    ‖ltwo μ f‖ ≤ 2 * c * ‖ltwo μ g‖ := by
  have hh := ltwo_bound hwf hf (c := c) (fun y ↦ by
    by_cases hy : f y = 0
    · simp [hy]
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw y hy) (abs_nonneg _))
  by_cases hz : ‖ltwo μ f‖ = 0
  · rw [hz]; positivity
  rw [← ltwo_sq hf,← inner_ltwo hwf hg] at he
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  calc
    _ = ‖ltwo μ f‖ ^ 2 := (sq _).symm
    _ ≤ 2 * ⟪ltwo μ (fun y ↦ w y * f y),ltwo μ g⟫ := he
    _ ≤ 2 * (c * ‖ltwo μ f‖ * ‖ltwo μ g‖) :=
      mul_le_mul_of_nonneg_left (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) (by norm_num)
    _ = _ := by ring

/-- If D is the weighted expression, use D(w) ≥ 1 and
D(f²) ≤ 2 f D(f). Only formal symmetry against the square is needed. -/
theorem barrier_bound {w d e : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hwf : MemLp (fun y ↦ w y * f y) 2 μ)
    (hw : ∀ y ∈ support f,|w y| ≤ c)
    (hd : ∀ y ∈ support f,1 ≤ d y)
    (he : ∀ y,w y * e y ≤ 2 * ((w y * f y) * g y))
    (hi : Integrable (fun y ↦ d y * f y ^ 2) μ) (hi' : Integrable (fun y ↦ w y * e y) μ)
    (hs : (∫ y,d y * f y ^ 2 ∂μ) = ∫ y,w y * e y ∂μ) :
    ‖ltwo μ f‖ ≤ 2 * c * ‖ltwo μ g‖ := by
  refine ltwo_estimate hc hf hg hwf hw ?_
  have hff : Integrable (fun y ↦ f y ^ 2) μ := by
    simpa only [sq,Pi.mul_def] using hf.integrable_mul hf
  calc
    _ ≤ ∫ y,d y * f y ^ 2 ∂μ := integral_mono hff hi (fun y ↦ by
      by_cases hy : f y = 0
      · simp [hy]
      · exact le_mul_of_one_le_left (sq_nonneg _) (hd y hy))
    _ = _ := hs
    _ ≤ ∫ y,2 * ((w y * f y) * g y) ∂μ :=
      integral_mono hi' ((hwf.integrable_mul hg).const_mul 2) he
    _ = _ := integral_const_mul _ _

end ANNS.GreeneWu
