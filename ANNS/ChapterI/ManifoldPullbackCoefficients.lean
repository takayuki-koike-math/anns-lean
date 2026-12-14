module

public import ANNS.ChapterI.ManifoldSimplexCurrents
public import ANNS.ChapterI.OrientedAtlasIntegration
public import ANNS.ChapterI.OrientedTopFormIntegral

/-! # Actual top-form pullback coefficients on a manifold source, toward I.8.21

The source and target are general manifolds. The Jacobian law is derived from
the chart tangent maps, and local integrability follows from smoothness. No
compatibility or regularity theorem is taken as an external input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ManifoldPullback
open SmoothBundle ManifoldSimplexCurrents ChartTangentMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V)

local instance instManifoldPullbackCoefficientsLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldPullbackCoefficientsLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldPullbackCoefficientsLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldPullbackCoefficientsLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) :=
  fun _ ↦ inferInstance

def form (f : SmoothForms (m := m) A) (x : N) : TangentSpace 𝓘(ℝ,V) x [⋀^Fin m]→L[ℝ] ℂ :=
  (scalarForm A f (τ x)).compContinuousLinearMap (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) τ x)

def coefficient (c : OpenPartialHomeomorph N V) (f : SmoothForms (m := m) A) (y : V) : ℂ :=
  form A τ f (c.symm y) (inverseTangent c y ∘ b)

include hτ in
theorem coefficient_eq_parameter (c : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (f : SmoothForms (m := m) A) {y : V} (hy : y ∈ c.target) :
    coefficient A τ b c f y=A.manifoldPullbackValue (τ ∘ c.symm) b (fun _ _ ↦ 1) f y := by
  have hs := (chart_mdifferentiable c hc).mdifferentiableAt_symm hy
  have ht := (hτ (c.symm y)).mdifferentiableAt (by simp)
  unfold AdaptedCenters.manifoldPullbackValue
  rw [mfderiv_comp y ht hs]
  rfl

include hτ in
theorem coefficient_continuous (c : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N) (f : SmoothForms (m := m) A) :
    ContinuousOn (coefficient A τ b c f) c.target := by
  have hs : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (τ ∘ c.symm) c.target :=
    hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)
  have hz : ContinuousOn (fun y ↦ (⟨τ (c.symm y),fun _ ↦ (1 : ℂ)⟩ :
      TotalSpace (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))) c.target :=
    (Trivial.homeomorphProd M (Fin 1 → ℂ)).symm.continuous.comp_continuousOn
      (hs.continuousOn.prodMk continuousOn_const)
  apply (A.manifoldPullbackValue_continuous (τ ∘ c.symm) b (fun _ _ ↦ 1)
    c.open_target hs hz f).congr
  exact fun y hy ↦ coefficient_eq_parameter A τ hτ b c hc f hy

theorem coefficient_mixed (c d : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (f : SmoothForms (m := m) A) {y : V} (hy : y ∈ (c.symm.trans d).source) :
    coefficient A τ b c f y=(fderiv ℝ (c.symm.trans d) y).det •
      coefficient A τ b d f (c.symm.trans d y) := by
  unfold coefficient
  rw [inverseTangent_transition c d hc hd hy]
  have hb : d.symm (c.symm.trans d y)=c.symm y := d.left_inv hy.2
  rw [hb]
  exact OrientedTopForm.pullback_coefficient b
    (((form A τ f (c.symm y)).compContinuousLinearMap (inverseTangent d (c.symm.trans d y))).toAlternatingMap)
    (fderiv ℝ (c.symm.trans d) y).toLinearMap

theorem coefficient_supported (c : OpenPartialHomeomorph N V) (f : SmoothForms (m := m) A)
    {K : Set M} (hf : f ∈ (A.formCover (Fin m)).supported K) {y : V}
    (hy : c.symm y ∉ τ ⁻¹' K) : coefficient A τ b c f y=0 := by
  unfold coefficient form scalarForm
  have hz : (A.formCover (Fin m)).glue f (τ (c.symm y))=0 := hf _ hy
  rw [hz,map_zero]
  rfl

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsLocallyFiniteMeasure μ]

include hτ in
theorem coefficient_locallyIntegrable (c : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N) (f : SmoothForms (m := m) A) :
    LocallyIntegrableOn (coefficient A τ b c f) c.target μ :=
  (coefficient_continuous A τ hτ b c hc f).locallyIntegrableOn c.open_target.measurableSet

end ANNS.ManifoldPullback
