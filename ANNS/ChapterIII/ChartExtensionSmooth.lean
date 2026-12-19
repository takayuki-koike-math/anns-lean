module

public import ANNS.ChapterIII.ChartTestSection

/-! # ANNS III.2.99. Smoothness at the edge of a chart by compact support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
set_option backward.defeqAttrib.useBackward true

namespace ANNS.ChapterIII.ChartTest

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldExteriorDerivative ChartScalarReconstruction

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] {k : ℕ}
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : E → E [⋀^Fin k]→L[ℝ] ℂ)




include hc in
theorem smooth (d : OpenPartialHomeomorph M E)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (he : ContDiffOn ℝ ∞ η c.target) (ht : tsupport η ⊆ c.target) (hk : HasCompactSupport η) :
    ContDiffOn ℝ ∞ (coordinate d (extend c η)) d.target := by
  intro y hy
  by_cases hx : d.symm y ∈ c.source
  · exact ((smooth_inter c hc η d hd he).contDiffAt
      ((d.symm.trans c).open_source.mem_nhds (show y ∈ (d.symm.trans c).source from
        ⟨hy,hx⟩))).contDiffWithinAt
  have hn : d.symm y ∉ c.symm '' tsupport η := by
    rintro ⟨z,hz,h⟩
    exact hx (h ▸ c.map_target (ht hz))
  have ho := (hk.isCompact.image_of_continuousOn (c.continuousOn_symm.mono ht)).isClosed.isOpen_compl
  have e : coordinate d (extend c η) =ᶠ[𝓝 y] 0 := by
    filter_upwards [(d.continuousAt_symm hy).preimage_mem_nhds (ho.mem_nhds hn)] with z hz
    ext v
    rw [coordinate,supported c η hz]
    rfl
  exact (contDiffAt_const (c := (0 : E [⋀^Fin k]→L[ℝ] ℂ))).congr_of_eventuallyEq
    e |>.contDiffWithinAt

end ANNS.ChapterIII.ChartTest
