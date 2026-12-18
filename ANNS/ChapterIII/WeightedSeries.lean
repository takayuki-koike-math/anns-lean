module

public import ANNS.ChapterIII.WeightEndpoints

/-! # ANNS III.2.63. Equivalent tests in terms of every nonzero coefficient in the Appendix -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

variable {z : ι → ℂ} {γ : ι → ℝ} {φ : (ι → ℂ) → EReal} {u : (ι → ℂ) → ℂ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder

variable {P : FormalMultilinearSeries ℂ (W ι) ℂ}

theorem product_series (hγ : ∀ i, 0 ≤ γ i)
    (hP : HasFPowerSeriesAt (u ∘ (space ι)) P 0) (hb : BoundedOff φ (prodLog γ) offPlanes) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in univ.pi (fun _ : ι ↦ ball (0 : ℂ) r), density u φ v) < ⊤ ↔
      ∀ α, coefficients P α ≠ 0 → ∀ j, γ j < (α j : ℝ) + 1 := by
  have hu : AnalyticAt ℂ u 0 := by
    simpa only [Function.comp_assoc,ContinuousLinearEquiv.self_comp_symm,Function.comp_id] using
      hP.analyticAt.comp_of_eq ((space ι).symm.analyticAt 0) (map_zero _)
  filter_upwards [mini_exercise_2_63_i hγ hu hb] with r hr
  rw [hr]
  have he (j : ι) (α : ι → ℕ) : γ j < (α j : ℝ) + 1 ↔ ⌊γ j⌋₊ ≤ α j := by
    rw [← Nat.lt_succ_iff,Nat.floor_lt (hγ j),Nat.cast_succ]
  have hd (j : ι) : (⌊γ j⌋₊ : ℕ∞) ≤ emultiplicity (axis j) (germ u hu) ↔
      ∀ α, α j < ⌊γ j⌋₊ → coefficients P α = 0 :=
    pow_dvd_iff_le_emultiplicity.symm.trans (axis_power hP)
  constructor
  · exact fun h α hc j ↦ (he j α).mpr (le_of_not_gt fun hl ↦ hc ((hd j).mp (h j) α hl))
  exact fun h j ↦ (hd j).mpr fun α hl ↦ by
    by_contra hc
    exact hl.not_ge ((he j α).mp (h α hc j))

theorem ball_series [Nonempty ι] {ψ : W ι → EReal} (ha : 0 ≤ a)
    (hP : HasFPowerSeriesAt f P 0) (hb : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r, density f ψ v) < ⊤ ↔
      ∀ α, coefficients P α ≠ 0 → a < ((∑ j, α j : ℕ) : ℝ) + Fintype.card ι := by
  filter_upwards [mini_exercise_2_63_ii ha hb hP.analyticAt] with r hr
  rw [hr,mem_iff_coefficients hP]
  constructor
  · exact fun h α hc ↦ (threshold_le ha).mp (le_of_not_gt fun hl ↦ hc (h α hl))
  exact fun h α hl ↦ by
    by_contra hc
    exact hl.not_ge ((threshold_le ha).mpr (h α hc))

end ANNS.ChapterIII.WeightedIntegral
