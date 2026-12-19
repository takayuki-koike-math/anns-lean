module

public import ANNS.ChapterI.ChartScalarReconstruction

/-! # ANNS III.2.99. Extension by zero of alternating forms compactly supported inside a chart -/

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
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (η : E → E [⋀^Fin k]→L[ℝ] ℂ)


def extend : Section (E := E) (M := M) k :=
  fun x ↦ if x ∈ c.source then reconstruct c η x else 0

include hc in
theorem extend_coord {y : E} (hy : y ∈ c.target) :
    coordinate c (extend c η) y = η y := by
  rw [← coordinate_section c hc η hy]
  unfold coordinate extend
  simp only [ite_eq_left (c.map_target hy)]

theorem extend_off {x : M} (hx : x ∉ c.source) : extend c η x = 0 :=
  ite_eq_right hx

theorem supported {x : M} (hx : x ∉ c.symm '' tsupport η) : extend c η x = 0 := by
  by_cases he : x ∈ c.source
  · have h : η (c x) = 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun hm ↦ hx ⟨c x,hm,c.left_inv he⟩) |>.eq_of_nhds
    ext v
    simp [extend,he,reconstruct,h]
  exact extend_off c η he

include hc in
theorem smooth_inter (d : OpenPartialHomeomorph M E)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (he : ContDiffOn ℝ ∞ η c.target) :
    ContDiffOn ℝ ∞ (coordinate d (extend c η)) (d.symm.trans c).source := by
  let e := d.symm.trans c
  have hmaps : MapsTo e e.source c.target := fun _ hy ↦ c.map_source hy.2
  apply (FormPullback.pullback_smooth e η e.open_source
    (SmoothChartLocalLp.transition_smooth d c hd hc) he hmaps).congr
  intro y hy
  rw [coordinate_transition d c hd hc _ hy,extend_coord c hc η (hmaps hy)]
  rfl

end ANNS.ChapterIII.ChartTest
