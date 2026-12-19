module

public import ANNS.ChapterIII.ChartExtensionSmooth
public import ANNS.ChapterI.ManifoldSimplexCurrents

/-! # ANNS III.2.99. A compactly supported form with prescribed smooth expression in a chart -/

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


variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M)

include hc in
theorem exists_test (he : ContDiffOn ℝ ∞ η c.target)
    (ht : tsupport η ⊆ c.target) (hk : HasCompactSupport η) :
    ∃ f : (A.formCover (Fin k)).TestSpace K,
      ManifoldSimplexCurrents.scalarForm A f.val = extend c η := by
  let g := ofScalarSection A (extend c η)
    (fun i ↦ smooth c hc η (A.chart i) (A.modelCover.chart_smooth i) he ht hk)
  have hg : ManifoldSimplexCurrents.scalarForm A g = extend c η :=
    scalarForm_ofScalarSection _ _ _
  refine ⟨⟨g,c.symm '' tsupport η,
    hk.isCompact.image_of_continuousOn (c.continuousOn_symm.mono ht),?_⟩,hg⟩
  intro x hx
  apply (ScalarLineForms.scalarFormEquiv (TangentSpace 𝓘(ℝ,E) x) (Fin k)).injective
  rw [map_zero]
  exact (congrFun hg x).trans (supported c η hx)

end ANNS.ChapterIII.ChartTest
