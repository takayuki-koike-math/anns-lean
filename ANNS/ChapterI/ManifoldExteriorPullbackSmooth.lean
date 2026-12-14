module

public import ANNS.ChapterI.ManifoldExteriorPullback

/-! # Smooth pullbacks and exterior-derivative naturality for general manifolds -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.FormPullback

theorem pullback_contDiffAt {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}
    (f : V → E) (η : E → E [⋀^Fin p]→L[ℝ] ℂ) {x : V}
    (hf : ContDiffAt ℝ ∞ f x) (hη : ContDiffAt ℝ ∞ η (f x)) :
    ContDiffAt ℝ ∞ (pullback f η) x :=
  ((compContinuousLinearMap_smooth (E := E) (E' := V) (F := ℂ) (p := p)).contDiffAt.comp x
    (hf.fderiv_right (by simp))).clm_apply (hη.comp x hf)

end ANNS.FormPullback

namespace ANNS.ManifoldExteriorDerivative

variable {E V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℕ}

theorem pullback_eventually_chart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (σ : V → M)
    (η : Section (E := E) (M := M) p) {U : Set V} (hU : IsOpen U)
    (hσ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ U) {x : V} (hx : x ∈ U) (hcx : σ x ∈ c.source) :
    pullback σ η =ᶠ[𝓝 x] FormPullback.pullback (c ∘ σ) (coordinate c η) := by
  have hs := hσ.contMDiffAt (hU.mem_nhds hx)
  filter_upwards [hU.mem_nhds hx,hs.continuousAt.eventually (c.open_source.mem_nhds hcx)] with y hy hcy
  exact pullback_chart c hc σ η hcy
    ((hσ.mdifferentiableOn (by simp)).mdifferentiableAt (hU.mem_nhds hy))

theorem chart_comp_smoothAt (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (σ : V → M) {x : V}
    (hcx : σ x ∈ c.source) (hσ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ x) :
    ContDiffAt ℝ ∞ (c ∘ σ) x :=
  (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
    (c.open_source.mem_nhds hcx)).comp x hσ).contDiffAt

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

theorem pullback_smooth (σ : V → M) (η : Section (E := E) (M := M) p)
    {U : Set V} (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ U)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target) :
    ContDiffOn ℝ ∞ (pullback σ η) U := by
  intro x hx
  obtain ⟨j,hj⟩ := A.modelCover.covers (σ x)
  have hs := hσ.contMDiffAt (hU.mem_nhds hx)
  have hcomp := chart_comp_smoothAt (A.chart j) (A.modelCover.chart_smooth j) σ hj hs
  have hcoord := (hη j).contDiffAt ((A.chart j).open_target.mem_nhds ((A.chart j).map_source hj))
  exact ((FormPullback.pullback_contDiffAt _ _ hcomp hcoord).congr_of_eventuallyEq
    (pullback_eventually_chart (A.chart j) (A.modelCover.chart_smooth j) σ η hU hσ hx hj)).contDiffWithinAt

theorem pullback_d (σ : V → M) (η : Section (E := E) (M := M) p)
    {U : Set V} (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ U)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target)
    {x : V} (hx : x ∈ U) :
    extDeriv (pullback σ η) x=pullback σ (d A η) x := by
  obtain ⟨j,hj⟩ := A.modelCover.covers (σ x)
  have hs := hσ.contMDiffAt (hU.mem_nhds hx)
  have hcomp := chart_comp_smoothAt (A.chart j) (A.modelCover.chart_smooth j) σ hj hs
  have hcoord := ((hη j).differentiableOn (by simp)).differentiableAt
    ((A.chart j).open_target.mem_nhds ((A.chart j).map_source hj))
  rw [(pullback_eventually_chart (A.chart j) (A.modelCover.chart_smooth j) σ η hU hσ hx hj).extDeriv_eq,
    FormPullback.pullback_extDeriv ((A.chart j) ∘ σ) (coordinate (A.chart j) η) hcoord hcomp]
  have H := pullback_inChart (A.chart j) (A.modelCover.chart_smooth j) σ η hj
    (hs.mdifferentiableAt (by simp))
  unfold pullback at H ⊢
  rw [d_eq_inChart A η hη j hj]
  exact H.symm

end ANNS.ManifoldExteriorDerivative
