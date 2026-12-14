module

public import ANNS.ChapterI.ManifoldExteriorLocal
public import ANNS.ChapterI.SmoothFormPullback

/-! # Pullback of actual manifold tangent forms to a normed parameter space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldExteriorDerivative

variable {E V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℕ}

def pullback (σ : V → M) (η : Section (E := E) (M := M) p) :
    V → V [⋀^Fin p]→L[ℝ] ℂ :=
  fun x ↦ (η (σ x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) σ x)

theorem chart_comp_fderiv (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (σ : V → M) {x : V}
    (hx : σ x ∈ c.source) (hσ : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) σ x) :
    fderiv ℝ (c ∘ σ) x=(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (σ x)).comp
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) σ x) := by
  have H := mfderiv_comp x ((ChartTangentMaps.chart_mdifferentiable c hc).mdifferentiableAt hx) hσ
  rw [mfderiv_eq_fderiv] at H
  exact H

theorem pullback_chart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (σ : V → M)
    (η : Section (E := E) (M := M) p) {x : V}
    (hx : σ x ∈ c.source) (hσ : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) σ x) :
    pullback σ η x=FormPullback.pullback (c ∘ σ) (coordinate c η) x := by
  ext v
  simp only [pullback,FormPullback.pullback,coordinate,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hb := c.left_inv hx
  erw [hb]
  apply congrArg (η (σ x))
  funext i
  rw [chart_comp_fderiv c hc σ hx hσ]
  have H := congrArg (fun L ↦ L (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) σ x (v i)))
    ((ChartTangentMaps.chart_mdifferentiable c hc).symm_comp_deriv hx)
  exact H.symm

theorem pullback_inChart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (σ : V → M)
    (η : Section (E := E) (M := M) p) {x : V}
    (hx : σ x ∈ c.source) (hσ : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) σ x) :
    pullback σ (inChart c η) x=FormPullback.pullback (c ∘ σ) (extDeriv (coordinate c η)) x := by
  ext v
  simp only [pullback,inChart,FormPullback.pullback,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [chart_comp_fderiv c hc σ hx hσ]
  rfl

end ANNS.ManifoldExteriorDerivative
