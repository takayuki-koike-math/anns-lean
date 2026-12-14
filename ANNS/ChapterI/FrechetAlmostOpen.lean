module

public import ANNS.ChapterI.StrictLFNeighborhoods
public import Mathlib.Topology.Baire.Absorbent
public import Mathlib.Topology.GDelta.Basic

/-! # The Baire step of ANNS I.6.46--47

A nonmeagre linear range makes the closure of every image of a zero
neighborhood a zero neighborhood. No complete metric is used at this step.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace Bornology
open scoped Pointwise

namespace ANNS.FrechetOpen

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- Absolute convexity moves any interior point to an interior point at zero. -/
theorem absConvex_mem_nhds_of_nonempty_interior {A : Set F}
    (ha : AbsConvex ℝ A) (hi : (interior A).Nonempty) : A ∈ 𝓝 (0 : F) := by
  obtain ⟨x, hx⟩ := hi
  have hnx : -x ∈ interior A := by
    apply mem_interior_iff_mem_nhds.mpr
    have hh : (fun y : F ↦ -y) ⁻¹' A ∈ 𝓝 (-x) := by
      apply continuous_neg.tendsto (-x)
      simpa only [neg_neg] using mem_interior_iff_mem_nhds.mp hx
    exact mem_of_superset hh (fun y hy ↦ ha.1.neg_mem_iff.mp hy)
  have h0 := ha.2.interior.midpoint_mem hx hnx
  simpa only [midpoint_self_neg] using mem_interior_iff_mem_nhds.mp h0

omit [TopologicalSpace E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [IsTopologicalAddGroup F] in
/-- A nonmeagre range forces every absorbent image to have closure with nonempty interior. -/
theorem image_interior_nonempty (f : E →ₗ[ℝ] F) (hf : ¬ IsMeagre (Set.range f))
    {U : Set E} (hU : Absorbent ℝ U) : (interior (closure (f '' U))).Nonempty := by
  classical
  obtain ⟨B, hB⟩ := (cobounded ℝ).exists_antitone_basis
  have hmem (n : ℕ) : (B n ∩ {a : ℝ | a ≠ 0}).Nonempty :=
    Filter.nonempty_of_mem (inter_mem (hB.mem_of_mem trivial) (eventually_ne_cobounded 0))
  choose a ha using hmem
  have hcover : Set.range f ⊆ ⋃ n, a n • (f '' U) := by
    rintro _ ⟨x, rfl⟩
    have hx : ∀ᶠ c in cobounded ℝ, x ∈ c • U := by
      simpa only [Absorbs, singleton_subset_iff] using hU x
    obtain ⟨n, hn⟩ := hB.mem_iff.mp hx
    obtain ⟨u, hu, hux⟩ := hn (ha n).1
    apply mem_iUnion.mpr
    exact ⟨n, f u, mem_image_of_mem f hu, (f.map_smul (a n) u).symm.trans (congrArg f hux)⟩
  by_contra hi
  have hnd : IsNowhereDense (f '' U) := by
    exact Set.not_nonempty_iff_eq_empty.mp hi
  apply hf
  apply IsMeagre.mono hcover
  apply isMeagre_iUnion
  intro n
  exact (Homeomorph.smulOfNeZero (a n) (ha n).2).isInducing.isMeagre_image hnd.isMeagre

/-- The almost-open property used by the complete-space approximation argument. -/
theorem closure_image_mem_nhds (f : E →ₗ[ℝ] F) (hf : ¬ IsMeagre (Set.range f))
    {U : Set E} (hU : U ∈ 𝓝 (0 : E)) : closure (f '' U) ∈ 𝓝 (0 : F) := by
  obtain ⟨V, hV, hVU⟩ := (nhds_hasBasis_absConvex ℝ E).mem_iff.mp hU
  have ha : AbsConvex ℝ (f '' V) := ⟨hV.2.1.image f, hV.2.2.linear_image f⟩
  exact mem_of_superset
    (absConvex_mem_nhds_of_nonempty_interior ha.closure
      (image_interior_nonempty f hf (absorbent_nhds_zero hV.1)))
    (closure_mono (image_mono hVU))

end ANNS.FrechetOpen
