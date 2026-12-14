module

public import ANNS.ChapterI.RegularProjectionBox
public import Mathlib.Geometry.Manifold.Submersion
import all Mathlib.Geometry.Manifold.Submersion

/-! # I.8.1(i). Submersions in the mathlib manifold API -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N}

def transverse (F : Type*) {N : Type*} [NormedAddCommGroup F] [TopologicalSpace N] [ChartedSpace F N]
    (q : N) : OpenPartialHomeomorph N F :=
  (chartAt F q).transHomeomorph (Homeomorph.subRight (chartAt F q q))

omit [FiniteDimensional ℝ F] in
theorem transverse_atlas (q : N) :
    transverse F q ∈ IsManifold.maximalAtlas 𝓘(ℝ,F) ∞ N := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn contMDiffOn_chart
  · exact contMDiffOn_chart_symm.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (fun _ h ↦ h)

theorem submersion (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ x, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    Manifold.IsSubmersionOfComplement (FiberModel E F) 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  unfold Manifold.IsSubmersionOfComplement
  intro p
  let P := (projection_exists hf p (hr p)).some
  let B := P.box.transHomeomorph P.model.toHomeomorph
  have hB : B ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := by
    obtain ⟨h₁,h₂⟩ := linear_chart P.smooth P.inverse P.model
    exact B.mem_maximalAtlas_of_contMDiffOn h₁ h₂
  refine Manifold.IsSubmersionAtOfComplement.mk_of_charts P.model.symm B
    (transverse F (f p)) P.mem (mem_chart_source F (f p)) hB (transverse_atlas (f p)) P.maps ?_
  intro v hv
  have ht : v ∈ B.target := by simpa only [mfld_simps] using hv
  have hz : P.model.symm v ∈ P.box.target := ht
  change chartAt F (f p) (f (P.box.symm (P.model.symm v))) - chartAt F (f p) (f p)=_
  rw [← P.proj _ (P.box.map_target hz),P.box.right_inv hz]
  rfl

end ANNS.SmoothSlices
