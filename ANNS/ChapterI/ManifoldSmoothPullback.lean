module

public import ANNS.ChapterI.ManifoldFormOperators
public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth

/-! # Pullback between the genuine Fréchet spaces of manifold forms

The map is the actual tangent pullback. Smoothness, complex linearity,
continuity and the inverse-image support bound are proved.
-/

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

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace V N] {p : ℕ}

def sectionPullback (τ : N → M) (η : Section (E := E) (M := M) p) :
    Section (E := V) (M := N) p := fun x ↦
  (η (τ x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) τ x)

theorem coordinate_sectionPullback (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)
    (η : Section (E := E) (M := M) p) (c : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N) {y : V} (hy : y ∈ c.target) :
    coordinate c (sectionPullback τ η) y=pullback (τ ∘ c.symm) η y := by
  have H := mfderiv_comp y (hτ.mdifferentiable (by simp) _)
    ((ChartTangentMaps.chart_mdifferentiable c hc).mdifferentiableAt_symm hy)
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [coordinate,sectionPullback,pullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,H]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)

local instance instManifoldSmoothPullback1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothPullback2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothPullback3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothPullback4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance
local instance instManifoldSmoothPullback5 : NormedAddCommGroup (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothPullback6 : NormedSpace ℂ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothPullback7 : NormedSpace ℝ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldSmoothPullback8 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := V) (Trivial N (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

include hτ in
theorem sectionPullback_smooth (η : Section (E := E) (M := M) p)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (A.chart j) η) (A.chart j).target) (j : D.Index) :
    ContDiffOn ℝ ∞ (coordinate (D.chart j) (sectionPullback τ η)) (D.chart j).target := by
  have hs := hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (D.modelCover.chart_smooth j))
  exact (pullback_smooth A (τ ∘ (D.chart j).symm) η (D.chart j).open_target hs hη).congr
    (fun y hy ↦ coordinate_sectionPullback τ hτ η (D.chart j) (D.modelCover.chart_smooth j) hy)

def smoothPullback (f : SmoothForms (m := p) A) : SmoothForms (m := p) D :=
  ofScalarSection D (sectionPullback τ (scalarForm A f))
    (sectionPullback_smooth A D τ hτ _ (coordinate_smooth A f))

theorem smoothPullback_scalarForm (f : SmoothForms (m := p) A) :
    scalarForm D (smoothPullback A D τ hτ f)=sectionPullback τ (scalarForm A f) :=
  scalarForm_ofScalarSection D _ _

theorem scalarEvaluation_smoothPullback (f : SmoothForms (m := p) A) (x : N)
    (v : Fin p → TangentSpace 𝓘(ℝ,V) x) :
    scalarEvaluation D x v (smoothPullback A D τ hτ f)=
      scalarEvaluation A (τ x) (fun i ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) τ x (v i)) f := by
  rw [scalarEvaluation_apply,smoothPullback_scalarForm]
  rfl

def smoothPullbackLM : SmoothForms (m := p) A →ₗ[ℂ] SmoothForms (m := p) D where
  toFun := smoothPullback A D τ hτ
  map_add' f g := by
    apply scalar_ext D
    intro x v
    simp only [scalarEvaluation_smoothPullback,map_add]
  map_smul' z f := by
    apply scalar_ext D
    intro x v
    simp only [scalarEvaluation_smoothPullback,map_smul]
    rfl

def smoothPullbackCLM : SmoothForms (m := p) A →L[ℂ] SmoothForms (m := p) D where
  toLinearMap := smoothPullbackLM A D τ hτ
  cont := continuous_of_scalarEvaluations A D _ (by
    intro x v
    have he : (fun f ↦ scalarEvaluation D x v (smoothPullbackLM A D τ hτ f))=
        scalarEvaluation A (τ x) (fun i ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) τ x (v i)) :=
      funext (fun f ↦ scalarEvaluation_smoothPullback A D τ hτ f x v)
    rw [he]
    exact ContinuousLinearMap.continuous _)

theorem smoothPullback_supported {K : Set M} (f : SmoothForms (m := p) A)
    (hf : f ∈ (A.formCover (Fin p)).supported K) :
    smoothPullback A D τ hτ f ∈ (D.formCover (Fin p)).supported (τ ⁻¹' K) := by
  intro x hx
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  rw [map_zero]
  change scalarForm D (smoothPullback A D τ hτ f) x=0
  rw [smoothPullback_scalarForm]
  have hz : scalarForm A f (τ x)=0 := by
    change ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin p)).glue f (τ x))=0
    have hzero : (A.formCover (Fin p)).glue f (τ x)=0 := hf _ hx
    rw [hzero,map_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  change scalarForm A f (τ x) _=0
  rw [hz]
  rfl

end ANNS.ManifoldFormMaps
