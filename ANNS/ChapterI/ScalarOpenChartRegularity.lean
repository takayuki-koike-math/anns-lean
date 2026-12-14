module

public import ANNS.ChapterI.ScalarChartRegularity

/-! # Scalar-form regularity on arbitrary open subsets from an ambient chart cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldExteriorDerivative

variable {E V M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace E M]
    (χ : ι → OpenPartialHomeomorph M E)
    (hχ : ∀ i,χ i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hcover : ∀ x,∃ i,x ∈ (χ i).source) (W : Opens M) {p : ℕ}

def openCoordinateDomain (a : OpenPartialHomeomorph M E) : Opens E :=
  ⟨a.target ∩ a.symm ⁻¹' W,a.isOpen_inter_preimage_symm W.isOpen⟩

include hχ hcover in
theorem pullback_smoothOn_of_cover (σ : V → M) (η : Section (E := E) (M := M) p)
    {U : Set V} (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ U)
    (hmap : MapsTo σ U W)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (χ i) η) (openCoordinateDomain W (χ i))) :
    ContDiffOn ℝ ∞ (pullback σ η) U := by
  intro x hx
  obtain ⟨i,hi⟩ := hcover (σ x)
  have hs := hσ.contMDiffAt (hU.mem_nhds hx)
  have hcomp := chart_comp_smoothAt (χ i) (hχ i) σ hi hs
  have hmem : χ i (σ x) ∈ openCoordinateDomain W (χ i) :=
    ⟨(χ i).map_source hi,by
      change (χ i).symm (χ i (σ x)) ∈ W
      rw [(χ i).left_inv hi]
      exact hmap hx⟩
  have hcoord := (hη i).contDiffAt ((openCoordinateDomain W (χ i)).isOpen.mem_nhds hmem)
  exact ((FormPullback.pullback_contDiffAt _ _ hcomp hcoord).congr_of_eventuallyEq
    (pullback_eventually_chart (χ i) (hχ i) σ η hU hσ hx hi)).contDiffWithinAt

include hχ hcover in
theorem coordinate_smoothOn_of_cover (η : Section (E := E) (M := M) p)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (χ i) η) (openCoordinateDomain W (χ i)))
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (coordinate a η) (openCoordinateDomain W a) :=
  pullback_smoothOn_of_cover χ hχ hcover W a.symm η (openCoordinateDomain W a).isOpen
    ((contMDiffOn_symm_of_mem_maximalAtlas ha).mono (fun _ h ↦ h.1))
    (fun _ h ↦ h.2) hη

end ANNS.ManifoldExteriorDerivative
