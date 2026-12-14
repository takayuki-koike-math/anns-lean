module

public import ANNS.ChapterI.ManifoldSmoothGerms

/-! # Smooth compact phases with any prescribed differential, I.8.26

The covector is a continuous real-linear functional on mathlib's actual
tangent space. A linear function in a genuine smooth chart, followed by
the proved bump extension, realizes it exactly at the chosen point.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace ANNS.ManifoldSmoothGerms

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_prescribed_differential (x : M) (ξ : TangentSpace 𝓘(ℝ,E) x →L[ℝ] F) :
    ∃ f : M → F,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ∧ HasCompactSupport f ∧
      f x=0 ∧ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x=ξ := by
  let c := chartAt E x
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas E x)
  have hx : x ∈ c.source := mem_chart_source E x
  let d : TangentSpace 𝓘(ℝ,E) x ≃L[ℝ] E := (ChartTangentMaps.chart_mdifferentiable c hc).mfderiv hx
  let L : E →L[ℝ] F := ξ.comp d.symm.toContinuousLinearMap
  let g : M → F := fun y ↦ L (c y-c x)
  have hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g c.source :=
    L.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hc).sub contMDiffOn_const)
  obtain ⟨f,hf,hs,he⟩ := exists_global c.open_source hg hx
  refine ⟨f,hf,hs,?_,?_⟩
  · rw [he.eq_of_nhds]
    simp only [g,sub_self,map_zero]
  · rw [he.mfderiv_eq]
    have hd : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) c x d.toContinuousLinearMap :=
      (ChartTangentMaps.chart_mdifferentiable c hc).mdifferentiableAt hx |>.hasMFDerivAt
    have hsub := hd.sub (hasMFDerivAt_const (c x) x)
    have H := L.hasFDerivAt.hasMFDerivAt.comp x hsub
    have heD : L.comp (d.toContinuousLinearMap-0)=ξ := by
      ext v
      change ξ (d.symm (d v-0))=ξ v
      rw [sub_zero,d.symm_apply_apply]
    exact (H.congr_mfderiv heD).mfderiv

end ANNS.ManifoldSmoothGerms
