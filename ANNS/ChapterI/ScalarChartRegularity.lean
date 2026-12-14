module

public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth

/-! # Scalar-form regularity from any actual smooth chart cover

This permits comparison of the native flat-bundle chart model with the
original scalar form model even when their adapted centers differ.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace ANNS.ManifoldExteriorDerivative

variable {E V M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace E M]
    (χ : ι → OpenPartialHomeomorph M E)
    (hχ : ∀ i,χ i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hcover : ∀ x,∃ i,x ∈ (χ i).source) {p : ℕ}

include hχ hcover in
theorem pullback_smooth_of_cover (σ : V → M) (η : Section (E := E) (M := M) p)
    {U : Set V} (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ U)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (χ i) η) (χ i).target) :
    ContDiffOn ℝ ∞ (pullback σ η) U := by
  intro x hx
  obtain ⟨i,hi⟩ := hcover (σ x)
  have hs := hσ.contMDiffAt (hU.mem_nhds hx)
  have hcomp := chart_comp_smoothAt (χ i) (hχ i) σ hi hs
  have hcoord := (hη i).contDiffAt ((χ i).open_target.mem_nhds ((χ i).map_source hi))
  exact ((FormPullback.pullback_contDiffAt _ _ hcomp hcoord).congr_of_eventuallyEq
    (pullback_eventually_chart (χ i) (hχ i) σ η hU hσ hx hi)).contDiffWithinAt

include hχ hcover in
theorem coordinate_smooth_of_cover (η : Section (E := E) (M := M) p)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (χ i) η) (χ i).target)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (coordinate d η) d.target :=
  pullback_smooth_of_cover χ hχ hcover d.symm η d.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas hd) hη

end ANNS.ManifoldExteriorDerivative
