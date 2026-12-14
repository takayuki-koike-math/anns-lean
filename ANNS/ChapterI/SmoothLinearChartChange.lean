module

public import ANNS.ChapterI.ManifoldRegularPoint

/-! # Changing the range model of an ambient smooth chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

variable {E M F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {S : Set M}

theorem linear_chart {A : OpenPartialHomeomorph M F}
    (ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ A A.source)
    (hi : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ A.symm A.target)
    (L : F ≃L[ℝ] K) :
    let B := A.transHomeomorph L.toHomeomorph
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K) ∞ B B.source ∧ ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ B.symm B.target := by
  exact ⟨L.contDiff.contMDiff.comp_contMDiffOn ha,
    hi.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ h ↦ h)⟩

end ANNS.SmoothSlices
