module

public import ANNS.ChapterI.LelongPoincare
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # ANNS Exercise II.1(i). Local integrability of the kernel and radial truncation -/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Topology TopologicalSpace ANNS.OneVariable ANNS.OneVariable.Radial

namespace ANNS.ChapterII

open scoped ContDiff Laplacian ComplexConjugate

namespace CauchyOperator

theorem kernel_L1 : LocallyIntegrable (fun z : ℂ ↦ z⁻¹) := by
  intro z
  refine ⟨ball 0 (‖z‖+1), isOpen_ball.mem_nhds (by simp [mem_ball]),?_⟩
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
    (by rw [Complex.finrank_real_complex];decide) (by norm_num [Complex.finrank_real_complex])
  · exact Filter.Eventually.of_forall fun x ↦ by simp [Real.rpow_neg (norm_nonneg x)]
  · exact (measurable_id.inv).aestronglyMeasurable

theorem kernel_test (c : ℂ) {f : ℂ → ℂ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Integrable (fun z ↦ (z-c)⁻¹ * f z) := by
  have hi : Integrable (fun z ↦ f z * (c-z)⁻¹) :=
    hk.convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) hf kernel_L1 c
  convert hi.neg using 1
  funext z
  rw [← neg_sub c z, inv_neg, neg_mul, mul_comm]
  rfl

def weight (a : ℝ) (c z : ℂ) : ℂ := step (sqr c z / a) * (z-c)⁻¹

theorem weight_limit (c : ℂ) (φ : Test (⊤ : Opens ℂ)) :
    Tendsto (fun a ↦ ∫ z, weight a c z * φ z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, (z-c)⁻¹ * φ z)) := by
  have hn : ∀ᵐ z ∂(volume : Measure ℂ), 0 < sqr c z := by
    filter_upwards [show ∀ᵐ z ∂volume,z ≠ c by simp [ae_iff]] with z hz using
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ‖(z-c)⁻¹ * φ z‖) _ _ (kernel_test c φ.contDiff.continuous φ.hasCompactSupport).norm
  · filter_upwards [hn] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hz))] with a ha he
    have ht : 2 ≤ sqr c z / a := (le_div_iff₀ ha).mpr (by change a < sqr c z / 2 at he;linarith)
    simp [weight,step_one ht]
  · apply Filter.Eventually.of_forall
    intro a
    exact ((Complex.continuous_ofReal.comp (step_smooth.continuous.comp
      ((sqr_smooth c).continuous.div_const a))).aestronglyMeasurable.mul (kernel_test c φ.contDiff.continuous φ.hasCompactSupport).aestronglyMeasurable)
      |>.congr (Filter.Eventually.of_forall fun z ↦ (mul_assoc _ _ _).symm)
  · apply Filter.Eventually.of_forall
    intro a
    apply Filter.Eventually.of_forall
    intro z
    rw [weight,mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ step _ from Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

end CauchyOperator

end ANNS.ChapterII
