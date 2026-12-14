module

public import ANNS.ChapterI.ManifoldInverseBox
public import ANNS.ChapterI.ProperNeighborhood

/-! # I.8.7. Locally invertible maps on a whole fiber. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.Ehresmann

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
variable {f : M → N}


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem Box.smooth {x : M} (h : Box E F f x) : ContMDiffAt J L ∞ f x := by
  obtain ⟨A,hx,_,hf,_⟩ := h
  exact hf.contMDiffAt (A.open_source.mem_nhds hx)

theorem Box.injective {x : M} (h : Box E F f x) :
    ∃ W ∈ 𝓝 x, InjOn f W := by
  obtain ⟨A,hx,he,_⟩ := h
  exact ⟨A.source,A.open_source.mem_nhds hx,fun _ ha _ hb e ↦
    A.injOn ha hb ((he ha).trans (e.trans (he hb).symm))⟩

theorem Box.right {x : M} (h : Box E F f x) :
    ∃ g : N → M, ContMDiffAt L J ∞ g (f x) ∧ ∀ᶠ y in 𝓝 (f x),f (g y)=y := by
  obtain ⟨A,hx,he,_,hg⟩ := h
  have ht : f x ∈ A.target := he hx ▸ A.map_source hx
  refine ⟨A.symm,hg.contMDiffAt (A.open_target.mem_nhds ht),?_⟩
  filter_upwards [A.open_target.mem_nhds ht] with y hy
  exact (he (A.map_target hy)).symm.trans (A.right_inv hy)

theorem Box.range {x : M} (h : Box E F f x) : f x ∈ interior (Set.range f) := by
  obtain ⟨g,_,hg⟩ := h.right
  exact mem_interior_iff_mem_nhds.mpr (hg.mono fun y hy ↦ ⟨g y,hy⟩)

end ANNS.Ehresmann
