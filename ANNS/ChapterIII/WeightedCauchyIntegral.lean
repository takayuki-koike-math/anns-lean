module

public import ANNS.ChapterIII.L2SectionUnique

/-! # ANNS III.2.108. Integrating a pointwise product estimate, including vanishing factors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ANNS.ChapterIII.L2Existence


variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b : Y → ℝ} {z : Y → ℂ}

theorem square_root (ha : Integrable a μ) (hna : ∀ x, 0 ≤ a x) :
    ∃ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, f x = Real.sqrt (a x)) ∧ ‖f‖ ^ 2 = ∫ x, a x ∂μ := by
  have hm : MemLp (fun x ↦ Real.sqrt (a x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable)).mpr ?_
    simpa only [Real.sq_sqrt (hna _)] using ha
  refine ⟨hm.toLp _,hm.coeFn_toLp,?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hna x)]

theorem weighted_cauchy (hz : Integrable z μ) (ha : Integrable a μ) (hb : Integrable b μ)
    (hna : ∀ x, 0 ≤ a x) (hnb : ∀ x, 0 ≤ b x)
    (hs : ∀ᵐ x ∂μ, ‖z x‖ ^ 2 ≤ a x * b x) :
    ‖∫ x,z x ∂μ‖ ^ 2 ≤ (∫ x,a x ∂μ) * ∫ x,b x ∂μ := by
  obtain ⟨f,hf,he⟩ := square_root ha hna
  obtain ⟨g,hg,hd⟩ := square_root hb hnb
  have h : ‖∫ x,z x ∂μ‖ ≤ ⟪f,g⟫_ℝ := by
    rw [L2.inner_def]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hz.norm (L2.integrable_inner f g) ?_)
    filter_upwards [hs,hf,hg] with x hx hy hw
    rw [hy,hw,Real.inner_apply]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (hna _),Real.sq_sqrt (hnb _)]
    exact hx
  rw [← he,← hd,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (real_inner_le_norm _ _)) _

end ANNS.ChapterIII.L2Existence
