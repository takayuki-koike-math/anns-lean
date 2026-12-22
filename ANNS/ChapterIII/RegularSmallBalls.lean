module

public import ANNS.ChapterIII.RegularCoverRadii

/-! # ANNS III.2.96. Finite centered ball covers with small total cost. -/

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

/-- A finite open-ball cover centered on a compact Hausdorff null set.
The center condition keeps enlarged balls in a specified coordinate chart. -/
theorem small_balls (hd : 0 < d) (hn : Measure.hausdorffMeasure d D = 0)
    (hk : IsCompact D) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (c : s → E) (r : s → ℝ),
      (∀ i, c i ∈ D ∧ 0 < r i ∧ r i < δ) ∧
      D ⊆ ⋃ i, ball (c i) (r i) ∧ (∑ i, r i ^ d) < ε := by
  obtain he|⟨x,hx⟩ := D.eq_empty_or_nonempty
  · subst D
    refine ⟨∅,fun i => False.elim (Finset.notMem_empty _ i.property),fun _ => 0,?_⟩
    simpa using hε
  obtain ⟨t,r,ht,hr,hs⟩ := radii hd hn hδ hε
  have hc (i) : ∃ c ∈ D, ∀ y ∈ D ∩ t i, y ∈ ball c (r i) := by
    by_cases hi : (D ∩ t i).Nonempty
    · obtain ⟨c,hc,hc'⟩ := hi
      exact ⟨c,hc,fun y hy =>
        mem_ball.mpr ((dist_le_diam_of_mem (hr i).1 hy.2 hc').trans_lt (hr i).2.1)⟩
    exact ⟨x,hx,fun y hy => False.elim (hi ⟨y,hy⟩)⟩
  choose c hc hball using hc
  have hb : D ⊆ ⋃ i, ball (c i) (r i) := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hy)
    exact mem_iUnion.mpr ⟨i,hball i y ⟨hy,hi⟩⟩
  obtain ⟨s,hcover⟩ := hk.elim_finite_subcover (fun i => ball (c i) (r i))
    (fun _ => isOpen_ball) hb
  refine ⟨s,fun i => c i.val,fun i => r i.val,fun i => ⟨hc i.val,
    diam_nonneg.trans_lt (hr i.val).2.1,(hr i.val).2.2⟩,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,hb'⟩ := mem_iUnion₂.mp (hcover hy)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hb'⟩
  exact (Finset.sum_attach s (fun i => r i ^ d)).trans_lt (hs s)

end ANNS.ChapterIII.RegularIntegration
