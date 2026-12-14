module

public import ANNS.ChapterI.StrictLFNeighborhoods
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # Completeness of countable strict locally convex limits

The argument follows Voigt, Theorem 10.18 (Koethe): thicken an arbitrary
Cauchy filter by zero neighborhoods, then show that the thickened filter
has a trace on a complete stage. No countability assumption is imposed on
the Cauchy filter, and boundedness of a member of that filter is not assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped Pointwise

namespace ANNS.StrictLF

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def stitched (S : ℕ → Submodule ℝ E) (V : ℕ → Set E) : Set E :=
  convexHull ℝ (⋃ n, V n ∩ (S n : Set E))

theorem stitched_absConvex (S : ℕ → Submodule ℝ E) (V : ℕ → Set E)
    (hV : ∀ n, Balanced ℝ (V n)) : AbsConvex ℝ (stitched S V) := by
  refine ⟨?_, convex_convexHull ℝ _⟩
  apply Balanced.convexHull
  apply balanced_iUnion
  intro n
  apply (hV n).inter
  intro c _ y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (S n).smul_mem c hx

theorem stitched_stage_subset (S : ℕ → Submodule ℝ E) (V : ℕ → Set E) (n : ℕ) :
    V n ∩ (S n : Set E) ⊆ stitched S V :=
  (subset_iUnion (fun n ↦ V n ∩ (S n : Set E)) n).trans (subset_convexHull ℝ _)

theorem stitched_subset_add (S : ℕ → Submodule ℝ E) (hm : Monotone S)
    (V : ℕ → Set E) (hV : Antitone V) (hV0 : ∀ n, 0 ∈ V n)
    (hVc : ∀ n, Convex ℝ (V n)) (n : ℕ) :
    stitched S V ⊆ V n + (S n : Set E) := by
  apply convexHull_min _ ((hVc n).add (S n).convex)
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  rcases le_total n k with hnk | hkn
  · exact ⟨x, hV hnk hk.1, 0, (S n).zero_mem, add_zero x⟩
  · exact ⟨0, hV0 n, x, hm hkn hk.2, zero_add x⟩

section Topology
variable [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
variable [LocallyConvexSpace ℝ E]

omit [LocallyConvexSpace ℝ E] in
theorem stitched_mem_nhds (S : ℕ → Submodule ℝ E) (hfinal : IsFinal S)
    (hcover : ∀ x : E, ∃ n, x ∈ S n) (V : ℕ → Set E)
    (hV : ∀ n, V n ∈ 𝓝 0) (hVb : ∀ n, Balanced ℝ (V n)) :
    stitched S V ∈ 𝓝 0 := by
  apply hfinal.absConvex_mem_nhds hcover (stitched_absConvex S V hVb)
  intro n
  have hn : (S n).subtype ⁻¹' V n ∈ 𝓝 (0 : S n) :=
    (S n).subtypeL.continuous.tendsto 0 (hV n)
  apply mem_of_superset hn
  intro x hx
  exact stitched_stage_subset S V n ⟨hx, x.property⟩

omit [Module ℝ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- A small-difference member exists for every zero neighborhood, for an arbitrary Cauchy filter. -/
theorem exists_small_difference {F : Filter E} (hF : Cauchy F) {V : Set E}
    (hV : V ∈ 𝓝 0) : ∃ B ∈ F, B - B ⊆ V := by
  have ht := ((IsUniformAddGroup.cauchy_iff_tendsto F).mp hF).2
  have hmem := ht hV
  change {p : E × E | p.1 - p.2 ∈ V} ∈ F ×ˢ F at hmem
  obtain ⟨B, hB, hb⟩ := F.basis_sets.prod_self.mem_iff.mp hmem
  refine ⟨B, hB, ?_⟩
  rintro x ⟨a, ha, b, hb', rfl⟩
  exact hb (show (a, b) ∈ B ×ˢ B from ⟨ha, hb'⟩)

omit [Module ℝ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- Adding the zero-neighborhood filter preserves the Cauchy property. -/
theorem cauchy_thickening {F : Filter E} (hF : Cauchy F) : Cauchy (F + 𝓝 0) := by
  have hc := (hF.prod (cauchy_nhds (a := (0 : E)))).map
    (uniformContinuous_fst.add uniformContinuous_snd)
  rw [Filter.map_prod_eq_map₂ (· + ·), Filter.map₂_add] at hc
  exact hc

omit [Module ℝ E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
theorem le_thickening (F : Filter E) : F ≤ F + 𝓝 (0 : E) := by
  intro A hA
  obtain ⟨B, hB, V, hV, hBV⟩ := Filter.mem_add.mp hA
  apply mem_of_superset hB
  intro x hx
  exact hBV ⟨x, hx, 0, mem_of_mem_nhds hV, add_zero x⟩

/-- Koethe's trace lemma: the thickened filter meets a fixed stage in every member. -/
theorem thickening_has_trace (S : ℕ → Submodule ℝ E) (hm : Monotone S)
    (hcover : ∀ x : E, ∃ n, x ∈ S n) (hfinal : IsFinal S)
    {F : Filter E} (hF : Cauchy F) :
    ∃ n, ((F + 𝓝 0) ⊓ 𝓟 (S n : Set E)).NeBot := by
  classical
  by_contra hn
  have hbad : ∀ n, ∃ B ∈ F, ∃ V ∈ 𝓝 (0 : E), AbsConvex ℝ V ∧
      ∀ b ∈ B, ∀ v ∈ V, b + v ∉ S n := by
    intro n
    have hz : (F + 𝓝 0) ⊓ 𝓟 (S n : Set E) = ⊥ :=
      Filter.not_neBot.mp (fun h ↦ hn ⟨n, h⟩)
    obtain ⟨B, hB, V, hV, hsub⟩ := Filter.mem_add.mp (Filter.inf_principal_eq_bot.mp hz)
    obtain ⟨W, hW, hWV⟩ := (nhds_hasBasis_absConvex ℝ E).mem_iff.mp hV
    exact ⟨B, hB, W, hW.1, hW.2, fun b hb v hv ↦ hsub ⟨b, hb, v, hWV hv, rfl⟩⟩
  choose B hB V hV hVa hsep using hbad
  let W (n : ℕ) : Set E := ⋂ i : Fin (n + 1), V i.val
  have hW (n : ℕ) : W n ∈ 𝓝 (0 : E) := Filter.iInter_mem.mpr (fun i ↦ hV i.val)
  have hWa (n : ℕ) : AbsConvex ℝ (W n) :=
    ⟨balanced_iInter (fun i ↦ (hVa i.val).1), convex_iInter (fun i ↦ (hVa i.val).2)⟩
  have hWsub (n : ℕ) : W n ⊆ V n := iInter_subset (fun i : Fin (n + 1) ↦ V i.val) ⟨n, by omega⟩
  have hWanti : Antitone W := by
    intro i j hij x hx
    apply mem_iInter.mpr
    intro k
    exact mem_iInter.mp hx (⟨k.val, by omega⟩ : Fin (j + 1))
  have hU : stitched S W ∈ 𝓝 (0 : E) :=
    stitched_mem_nhds S hfinal hcover W hW (fun n ↦ (hWa n).1)
  obtain ⟨A, hA, hAA⟩ := exists_small_difference hF hU
  have hne : F.NeBot := hF.1
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hA
  obtain ⟨n, han⟩ := hcover a
  obtain ⟨b, hbB, hbA⟩ := Filter.nonempty_of_mem (inter_mem (hB n) hA)
  have hab : a - b ∈ stitched S W := hAA (sub_mem_sub ha hbA)
  obtain ⟨w, hw, s, hs, hws⟩ :=
    stitched_subset_add S hm W hWanti (fun n ↦ mem_of_mem_nhds (hW n)) (fun n ↦ (hWa n).2) n hab
  apply hsep n b hbB w (hWsub n hw)
  have heq : b + w = a - s := by
    apply eq_sub_iff_add_eq.mpr
    calc
      b + w + s = b + (w + s) := by abel
      _ = b + (a - b) := congrArg (b + ·) hws
      _ = a := by abel
  rw [heq]
  exact (S n).sub_mem han hs

/-- A countable strict locally convex limit of complete embedded stages is complete. -/
theorem completeSpace (S : ℕ → Submodule ℝ E) (hm : Monotone S)
    (hcover : ∀ x : E, ∃ n, x ∈ S n) (hfinal : IsFinal S)
    (hcomplete : ∀ n, IsComplete (S n : Set E)) : CompleteSpace E := by
  constructor
  intro F hF
  obtain ⟨n, hn⟩ := thickening_has_trace S hm hcover hfinal hF
  have hc := cauchy_thickening hF
  obtain ⟨x, _, hx⟩ := hcomplete n _ (hc.mono' hn inf_le_left) inf_le_right
  have hcluster : ClusterPt x (F + 𝓝 0) :=
    (ClusterPt.of_le_nhds' hx hn).mono inf_le_left
  exact ⟨x, (le_thickening F).trans (le_nhds_of_cauchy_adhp hc hcluster)⟩

end Topology

end ANNS.StrictLF
