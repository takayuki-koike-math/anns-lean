module

public import ANNS.ChapterI.RelativeSmoothing
public import ANNS.ChapterI.TubularNeighborhood

/-! # I.8.12. Whitney approximation relative to any closed smooth embedding. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "C₀" => chartAt F

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace A Z] [IsManifold 𝓘(ℝ,A) ∞ Z]
    {i : Z → M} {f : M → N}

/-- Whitney approximation. The target need not be compact or embedded, and a
smooth restriction along the given closed embedding suffices. -/
theorem whitney (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,A) J ∞ i)
    (hs : IsClosed (range i)) (hf : Continuous f) (hr : ContMDiff 𝓘(ℝ,A) L ∞ (f ∘ i)) :
    ∃ g : M → N,∃ hg : ContMDiff J L ∞ g,EqOn g f (range i) ∧
      Nonempty (ContinuousMap.HomotopyRel ⟨f,hf⟩ ⟨g,hg.continuous⟩ (range i)) := by
  apply relative hf hs
  rintro _ ⟨z,rfl⟩
  obtain ⟨U,r,hu,hd,h⟩ := NormalTube.smooth_retraction hi z
  refine ⟨U,U.isOpen.mem_nhds (hu z),(f ∘ i) ∘ r,hr.comp_contMDiffOn hd,?_⟩
  rintro _ ⟨_,w,rfl⟩
  exact congrArg (f ∘ i) (h w)

end ANNS.RelativeSmoothing
