module

public import ANNS.ChapterIII.RegularSmallDiameters

/-! # ANNS III.2.96. Strict radii with arbitrarily small sum of powers. -/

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

/-- A positive summable allocation for enlarging even the singletons in a cover. -/
theorem allowance (hε : 0 < ε) :
    ∃ u : ℕ → ℝ, (∀ i, 0 < u i) ∧ ∀ s : Finset ℕ, ∑ i ∈ s, u i ≤ ε := by
  let u := fun i : ℕ => ε / 2 * (1 / 2 : ℝ) ^ i
  have he : HasSum u ε := by
    have hs := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).mul_left (ε/2)
    convert hs using 1
    ring
  exact ⟨u,fun i => by unfold u; positivity,fun s =>
    (he.summable.sum_le_tsum s (fun i _ => by unfold u; positivity)).trans_eq he.tsum_eq⟩

/-- Strictly enlarge all diameters to radii at a summably small cost. -/
theorem radii (hd : 0 < d) (hn : Measure.hausdorffMeasure d D = 0)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (t : ℕ → Set E) (r : ℕ → ℝ), D ⊆ ⋃ i, t i ∧
      (∀ i, Bornology.IsBounded (t i) ∧ diam (t i) < r i ∧ r i < δ) ∧
      ∀ s : Finset ℕ, ∑ i ∈ s, r i ^ d < ε := by
  obtain ⟨t,ht,hb,hc⟩ := small_diameters hd hn (half_pos hδ) (half_pos hε)
  obtain ⟨u,hu,hs⟩ := allowance (half_pos hε)
  have hr (i) : ∃ r, diam (t i) < r ∧ r < δ ∧ r ^ d < diam (t i) ^ d + u i := by
    have hi : diam (t i) < δ := by
      have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb i)
      rw [ENNReal.toReal_ofReal (half_pos hδ).le] at hv
      exact hv.trans_lt (half_lt_self hδ)
    have hv : ∀ᶠ r in 𝓝 (diam (t i)), r ^ d < diam (t i) ^ d + u i :=
      ((continuousAt_id.pow d).eventually (gt_mem_nhds (lt_add_of_pos_right _ (hu i))))
    have ht' : ∀ᶠ r in 𝓝[>] (diam (t i)), diam (t i) < r := self_mem_nhdsWithin
    have ha' : ∀ᶠ r in 𝓝[>] (diam (t i)), r < δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)
    obtain ⟨r,ha,hr,hk⟩ := (ht'.and (ha'.and (hv.filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨r,ha,hr,hk⟩
  choose r h₁ h₂ h₃ using hr
  refine ⟨t,r,ht,fun i => ⟨?_,h₁ i,h₂ i⟩,fun s => ?_⟩
  · exact isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb i))
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => (h₃ i).le))
  rw [Finset.sum_add_distrib]
  exact (add_lt_add_of_lt_of_le (hc s) (hs s)).trans_eq (add_halves ε)

end ANNS.ChapterIII.RegularIntegration
