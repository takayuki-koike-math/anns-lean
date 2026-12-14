module

public import ANNS.ChapterI.CircleChartNormFormula
public import ANNS.ChapterI.PeriodicPartitionBounds

/-! # Circle chart and Fourier Sobolev norms are equivalent

Both estimates are derived from the actual square partition. The factor
`2*pi` converting normalized Haar Fourier norms to ANNS integrals is kept.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard
local instance : Fact (0 < 2*Real.pi) := ⟨CircleSobolev.circle_period_pos⟩

def periodicWeight (i : (anglePartition (2*Real.pi)).Index) (t : ℝ) : ℂ :=
  ((anglePartition (2*Real.pi)).weight i (t : AddCircle (2*Real.pi)) : ℂ)

theorem periodicWeight_smooth (i : (anglePartition (2*Real.pi)).Index) :
    ContDiff ℝ ∞ (periodicWeight i) :=
  Complex.ofRealCLM.contDiff.comp ((contMDiff_iff_periodic_lift (2*Real.pi)).mp
    ((anglePartition (2*Real.pi)).weight i).property)

theorem periodicWeight_sum_sq (t : ℝ) : ∑ i,(periodicWeight i t)^2=1 := by
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) ((anglePartition (2*Real.pi)).sum_sq (t : AddCircle (2*Real.pi)))
  simpa only [periodicWeight,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_one] using h

theorem circle_chart_fourier_norm_sq_comparison (k : ℕ) :
    ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ f : CircleSobolev.smoothCircle,
      ‖(bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) k
        (smoothFamily (bundleCover (2*Real.pi)) f)‖^2 ≤ c*‖CircleSobolev.smoothFourierLM k f‖^2 ∧
      ‖CircleSobolev.smoothFourierLM k f‖^2 ≤ d*
        ‖(bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) k
          (smoothFamily (bundleCover (2*Real.pi)) f)‖^2 := by
  obtain ⟨c,d,hc,hd,hbound⟩ := PeriodicBounds.squarePartition_energy_comparison (2*Real.pi)
    CircleSobolev.circle_period_pos.le k periodicWeight periodicWeight_smooth periodicWeight_sum_sq
  refine ⟨c*(2*Real.pi),d/(2*Real.pi),by positivity,by positivity,?_⟩
  intro f
  have h := hbound (fun t : ℝ ↦ f.val (t : AddCircle (2*Real.pi))) (CircleSobolev.smoothCircle_contDiff f)
  change (∑ i,PeriodicBounds.energy (2*Real.pi) k (periodicProduct f i)) ≤
      c*PeriodicBounds.energy (2*Real.pi) k (fun t : ℝ ↦ f.val (t : AddCircle (2*Real.pi))) ∧
    PeriodicBounds.energy (2*Real.pi) k (fun t : ℝ ↦ f.val (t : AddCircle (2*Real.pi))) ≤
      d*∑ i,PeriodicBounds.energy (2*Real.pi) k (periodicProduct f i) at h
  rw [← circle_chart_norm_sq,periodic_energy_fourier_norm] at h
  constructor
  · simpa only [mul_assoc] using h.1
  · have H := (le_div_iff₀ CircleSobolev.circle_period_pos).mpr
      (by simpa only [mul_comm (2*Real.pi)] using h.2)
    simpa only [div_mul_eq_mul_div] using H

theorem circle_chart_fourier_norm_comparison (k : ℕ) :
    ∃ c d : ℝ,0 ≤ c ∧ 0 ≤ d ∧ ∀ f : CircleSobolev.smoothCircle,
      ‖(bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) k
        (smoothFamily (bundleCover (2*Real.pi)) f)‖ ≤ c*‖CircleSobolev.smoothFourierLM k f‖ ∧
      ‖CircleSobolev.smoothFourierLM k f‖ ≤ d*
        ‖(bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) k
          (smoothFamily (bundleCover (2*Real.pi)) f)‖ := by
  obtain ⟨c,d,hc,hd,hb⟩ := circle_chart_fourier_norm_sq_comparison k
  refine ⟨Real.sqrt c,Real.sqrt d,Real.sqrt_nonneg _,Real.sqrt_nonneg _,?_⟩
  intro f
  have h := hb f
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _))).mp
    simpa only [mul_pow,Real.sq_sqrt hc] using h.1
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg _))).mp
    simpa only [mul_pow,Real.sq_sqrt hd] using h.2

end ANNS.CircleStandard
