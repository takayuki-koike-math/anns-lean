module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-! # ANNS III.2.96. From Hausdorff measure zero to small finite partial sums of diameters. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

open Set Filter Function Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {d : ℕ} {δ ε : ℝ}

/-- Covers by sets of arbitrarily small diameter and cost, stated using
ordinary finite real sums. Singleton sets are allowed. -/
theorem small_diameters (hd : 0 < d) (hn : Measure.hausdorffMeasure d D = 0)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ t : ℕ → Set E, D ⊆ ⋃ i, t i ∧
      (∀ i, ediam (t i) ≤ ENNReal.ofReal δ) ∧
      ∀ s : Finset ℕ, ∑ i ∈ s, diam (t i) ^ d < ε := by
  rw [hausdorffMeasure_apply] at hn
  have hz := (iSup_le_iff.mp (le_of_eq hn)) (ENNReal.ofReal δ)
  have hlt := (iSup_le_iff.mp hz (ENNReal.ofReal_pos.mpr hδ)).trans_lt
    (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hc,ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨hb,ht⟩ := iInf_lt_iff.mp ht
  have he (i) : (⨆ _ : (t i).Nonempty, ediam (t i) ^ (d : ℝ)) = ediam (t i) ^ d := by
    by_cases hi : (t i).Nonempty
    · simp [hi,ENNReal.rpow_natCast]
    rw [not_nonempty_iff_eq_empty.mp hi]
    simp [hd.ne']
  simp_rw [he] at ht
  refine ⟨t,hc,hb,fun s => ?_⟩
  have hf (i) : ediam (t i) ^ d ≠ ∞ :=
    ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb i))
  have hs := (sum_le_tsum (f := fun i => ediam (t i) ^ d) s).trans_lt ht
  have hg := (ENNReal.toReal_lt_toReal
    (ne_of_lt (hs.trans_le le_top)) ENNReal.ofReal_ne_top).mpr hs
  rw [ENNReal.toReal_sum (fun i _ => hf i), ENNReal.toReal_ofReal hε.le] at hg
  simp only [ENNReal.toReal_pow] at hg
  exact hg

end ANNS.ChapterIII.RegularIntegration

