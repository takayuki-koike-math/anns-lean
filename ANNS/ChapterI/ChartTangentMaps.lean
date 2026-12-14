module

public import ANNS.ChapterI.SmoothChartLocalLp
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-! # Actual tangent maps of smooth coordinates, toward ANNS I.8.19

The chart inverse acts on actual tangent spaces. On overlaps its change rule
is derived from the manifold chain rule and the local inverse identity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace ANNS.ChartTangentMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)

include hc in
theorem chart_mdifferentiable : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩

def inverseTangent (y : E) : E →L[ℝ] TangentSpace 𝓘(ℝ,E) (c.symm y) :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y

def inverseTangentEquiv {y : E} (hy : y ∈ c.target) :
    E ≃L[ℝ] TangentSpace 𝓘(ℝ,E) (c.symm y) :=
  (chart_mdifferentiable c hc).symm.mfderiv hy

theorem inverseTangentEquiv_apply {y : E} (hy : y ∈ c.target) (v : E) :
    inverseTangentEquiv c hc hy v=inverseTangent c y v := rfl

include hc hd in
/-- The actual inverse-chart tangent maps obey the derivative overlap rule. -/
theorem inverseTangent_transition {y : E} (hy : y ∈ (c.symm.trans d).source) :
    inverseTangent c y = (inverseTangent d (c.symm.trans d y)).comp
      (fderiv ℝ (c.symm.trans d) y) := by
  let e := c.symm.trans d
  have he : DifferentiableAt ℝ e y :=
    ((SmoothChartLocalLp.transition_smooth c d hc hd).differentiableOn (by simp)).differentiableAt
      (e.open_source.mem_nhds hy)
  have hs : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) d.symm (e y) :=
    (chart_mdifferentiable d hd).mdifferentiableAt_symm (d.map_source hy.2)
  have H := mfderiv_comp y hs he.mdifferentiableAt
  have heq : d.symm ∘ e =ᶠ[𝓝 y] c.symm := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    exact d.left_inv hz.2
  rw [heq.mfderiv_eq] at H
  apply ContinuousLinearMap.ext
  intro v
  have Hv := congrArg (fun L ↦ L v) H
  rw [mfderiv_eq_fderiv] at Hv
  change inverseTangent c y v = inverseTangent d (e y) ((fderiv ℝ e y) v) at Hv
  exact Hv

end ANNS.ChartTangentMaps
