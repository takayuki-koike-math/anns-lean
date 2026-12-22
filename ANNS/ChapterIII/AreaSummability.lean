module

public import ANNS.ChapterIII.SheetPartition

/-! # ANNS III.2.99. Integrability and almost everywhere absolute summability of the sums over sheets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : Set E} {F : E → E} {v : E → ℂ}


omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem summability {G : ℕ → E → ℂ} (hi : ∀ i,Integrable (G i) μ)
    (hn : Summable fun i ↦ ∫ y, ‖G i y‖ ∂μ) :
    Integrable (fun y ↦ ∑' i,G i y) μ ∧ ∀ᵐ y ∂μ,Summable (fun i ↦ G i y) := by
  have he (i : ℕ) : ∫⁻ y, ‖G i y‖ₑ ∂μ = ‖∫ y, ‖G i y‖ ∂μ‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm,ENNReal.coe_nnreal_eq,coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg (fun y ↦ norm_nonneg (G i y)))]
    simp only [coe_nnNorm]
  have hm (i : ℕ) : AEMeasurable (fun y ↦ ‖G i y‖ₑ) μ := (hi i).aestronglyMeasurable.eNorm
  have h : ∫⁻ y, ∑' i, ‖G i y‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm,funext he]
    exact tsum_eNorm_ne_top_iff_summable_norm.mpr hn.norm
  refine ⟨⟨AEStronglyMeasurable.tsum (fun i ↦ (hi i).1),?_⟩,?_⟩
  · apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr h)
    exact lintegral_mono (fun y ↦ eNorm_tsum_le_tsum_eNorm)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h] with y hy
  exact summable_norm_iff.mp (tsum_eNorm_ne_top_iff_summable_norm.mp hy.ne)

end ANNS.ChapterIII.Slicing
