module

public import ANNS.ChapterIII.HardySup

/-! # ANNS III.1.23. Geometric majorants for all multi-indices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical

open Hardy
variable {ι : Type} [Fintype ι]

theorem summable_prod_pi {u : ι → ℕ → ℝ} (hu : ∀ i k, 0 ≤ u i k)
    (hs : ∀ i, Summable (u i)) :
    Summable (fun a : ι → ℕ ↦ ∏ i, u i (a i)) := by
  have hn (a : ι → ℕ) : 0 ≤ ∏ i, u i (a i) := Finset.prod_nonneg fun i _ ↦ hu _ _
  refine summable_of_sum_le (c := ∏ i, ∑' k, u i k) (fun a ↦ hn a) ?_
  intro T
  let S (i : ι) := T.image (fun a ↦ a i)
  have h : T ⊆ Fintype.piFinset S := by
    intro a ha
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image_of_mem _ ha
  refine (Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ ↦ hn a)).trans ?_
  rw [← Finset.prod_univ_sum S u]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hu i k)
    (fun i _ ↦ (hs i).sum_le_tsum (S i) fun k _ ↦ hu i k)

theorem summable_geometric_multi {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (hq : ∀ i, q i < 1) :
    Summable (fun a : ι → ℕ ↦ ∏ i, q i ^ a i) :=
  summable_prod_pi (u := fun i n ↦ q i^n)
    (fun i n ↦ pow_nonneg (h0 i) n) (fun i ↦ summable_geometric_of_lt_one (h0 i) (hq i))

theorem hasSum_from_blocks {c : (ι → ℕ) → ℂ} {w : W ι} {y : ℂ}
    (hs : Summable (fun a ↦ c a * mono a w))
    (hb : HasSum (fun n ↦ block c n w) y) : HasSum (fun a ↦ c a * mono a w) y := by
  let d (a : ι → ℕ) := ∑ i, a i
  have h := hs.hasSum.tsum_fiberwise d
  have e (n : ℕ) :
      (∑' a : ↥(d ⁻¹' {n}), c a.val * mono a.val w) = block c n w := by
    have hh : d ⁻¹' {n} = ↑(indices ι n) := by
      ext a
      exact mem_indices.symm
    rw [hh]
    exact tsum_fintype _ |>.trans (Finset.sum_attach (indices ι n) (fun a ↦ c a * mono a w))
  simp_rw [e] at h
  exact (h.unique hb) ▸ hs.hasSum

end ANNS.ChapterIII.PowerSeries
