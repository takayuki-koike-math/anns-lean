module

public import ANNS.ChapterI.ManifoldSmoothPullback

/-! # The genuine manifold pullback commutes with exterior differentiation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.ManifoldFormMaps
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ) {p : ℕ}

local instance instManifoldPullbackNaturality1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldPullbackNaturality2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldPullbackNaturality3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldPullbackNaturality4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance
local instance instManifoldPullbackNaturality5 : NormedAddCommGroup (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldPullbackNaturality6 : NormedSpace ℂ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldPullbackNaturality7 : NormedSpace ℝ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldPullbackNaturality8 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := V) (Trivial N (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

theorem smoothPullback_d (f : SmoothForms (m := p) A) :
    smoothD D (smoothPullback A D τ hτ f)=smoothPullback A D τ hτ (smoothD A f) := by
  apply forms_ext D
  intro j y hy
  rw [coordinateCLM_apply D j hy,coordinateCLM_apply D j hy,smoothD_coordinate D _ j hy,
    smoothPullback_scalarForm,smoothPullback_scalarForm,smoothD_scalarForm]
  have heq : coordinate (D.chart j) (sectionPullback τ (scalarForm A f)) =ᶠ[𝓝 y]
      pullback (τ ∘ (D.chart j).symm) (scalarForm A f) := by
    filter_upwards [(D.chart j).open_target.mem_nhds hy] with z hz
    exact coordinate_sectionPullback τ hτ _ (D.chart j) (D.modelCover.chart_smooth j) hz
  rw [heq.extDeriv_eq,coordinate_sectionPullback τ hτ _ (D.chart j) (D.modelCover.chart_smooth j) hy]
  exact pullback_d A (τ ∘ (D.chart j).symm) _ (D.chart j).open_target
    (hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (D.modelCover.chart_smooth j)))
    (coordinate_smooth A f) hy

theorem smoothPullbackCLM_d :
    (smoothDCLM D).comp (smoothPullbackCLM (p := p) A D τ hτ)=
      (smoothPullbackCLM A D τ hτ).comp (smoothDCLM A) := by
  apply ContinuousLinearMap.ext
  exact smoothPullback_d A D τ hτ

end ANNS.ManifoldFormMaps
