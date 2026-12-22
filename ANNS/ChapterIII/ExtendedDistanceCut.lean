module

public import ANNS.ChapterIII.ExtendedCompactBalls

/-! # ANNS III.2.107. Distance cutoffs without a connectedness or nonemptiness restriction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal


variable {M : Type*} [EMetricSpace M] [LocallyCompactSpace M] [CompleteSpace M]

theorem distance_cutoff (h : Split M) {K : Set M} (hK : IsCompact K) {L : ℝ} (hL : 0 < L) :
    ∃ f : M → ℝ, HasCompactSupport f ∧ (∀ x ∈ K, f x = 1) ∧
      ∀ x y (r : ℝ), 0 ≤ r → edist x y ≤ ENNReal.ofReal r → f x ≤ f y + L * r := by
  let f := fun x ↦ if infEDist x K = ⊤ then (0 : ℝ)
    else max 0 (1 - L * (infEDist x K).toReal)
  have h0 (x) : 0 ≤ f x := by unfold f; split <;> simp
  obtain ⟨D,hD,hc⟩ := compact_near h hK (r := 1/L) (by positivity)
  refine ⟨f,HasCompactSupport.intro hD ?_,?_,?_⟩
  · intro x hx
    unfold f
    split
    · rfl
    rename_i hn
    apply max_eq_left
    by_contra! he
    apply hx
    apply hc
    rw [← ENNReal.ofReal_toReal hn]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      ((lt_div_iff₀' hL).mpr (by linarith))
  · intro x hx
    simp [f,infEDist_zero_of_mem hx]
  · intro x y r hr hx
    by_cases hn : infEDist x K = ⊤
    · rw [show f x = 0 by simp [f,hn]]
      exact add_nonneg (h0 y) (mul_nonneg hL.le hr)
    have he : infEDist y K ≤ infEDist x K + ENNReal.ofReal r :=
      infEDist_le_infEDist_add_edist.trans (add_le_add le_rfl (by rwa [edist_comm]))
    have ht : infEDist x K + ENNReal.ofReal r ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hn,ENNReal.ofReal_ne_top⟩
    have hb := ENNReal.toReal_mono ht he
    rw [ENNReal.toReal_add hn ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr] at hb
    have hy : infEDist y K ≠ ⊤ := ne_top_of_le_ne_top ht he
    unfold f
    rw [ite_eq_right hn, ite_eq_right hy]
    refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg hL.le hr)) ?_
    linarith [mul_le_mul_of_nonneg_left hb hL.le,
      le_max_right (0:ℝ) (1 - L * (infEDist y K).toReal)]

end ANNS.ChapterIII.ExtendedCutoff
