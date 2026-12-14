module

public import ANNS.ChapterI.ManifoldPullbackCoefficients

/-! # Continuous chart integrals of actual pulled-back forms

Compact chart weights reduce the integral to a compact parameter domain.
The proved compact pullback current supplies continuity on all smooth forms.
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
open SmoothBundle ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V)

local instance instWeightedManifoldPullbackLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instWeightedManifoldPullbackLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instWeightedManifoldPullbackLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instWeightedManifoldPullbackLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) :=
  fun _ ↦ inferInstance

variable (c : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (w : N → ℝ) (hw : Continuous w) (hws : HasCompactSupport w) (hU : tsupport w ⊆ c.source)

def weightDomain : Compacts V := ⟨c '' tsupport w,hws.image_of_continuousOn (c.continuousOn.mono hU)⟩

include hU in
omit [NormedSpace ℝ V] [ChartedSpace V N] in
theorem weightDomain_subset : (weightDomain c w hws hU : Set V) ⊆ c.target := by
  rintro _ ⟨x,hx,rfl⟩
  exact c.map_source (hU hx)

def weightedVector (y : V) : Trivial M (Fin 1 → ℂ) (τ (c.symm y)) :=
  w (c.symm y) • (fun _ ↦ (1 : ℂ))

include hτ hc hw in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem weightedVector_continuous : ContinuousOn
    (fun y ↦ (⟨τ (c.symm y),weightedVector τ c w y⟩ :
      TotalSpace (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))) c.target := by
  have hs := hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)
  exact (Trivial.homeomorphProd M (Fin 1 → ℂ)).symm.continuous.comp_continuousOn
    (hs.continuousOn.prodMk ((hw.comp_continuousOn c.continuousOn_symm).smul continuousOn_const))

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsLocallyFiniteMeasure μ]

def chartCurrent : StrongDual ℂ (SmoothForms (m := m) A) :=
  A.compactManifoldCurrent (τ ∘ c.symm) b (weightedVector τ c w) c.open_target
    (hτ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc))
    (weightedVector_continuous τ hτ c hc w hw) (weightDomain c w hws hU)
    (weightDomain_subset c w hws hU) μ

theorem chartCurrent_apply (f : SmoothForms (m := m) A) :
    chartCurrent A τ hτ b c hc w hw hws hU μ f=
      OrientedAtlasIntegral.chartIntegral c μ (coefficient A τ b c f) w := by
  rw [chartCurrent,AdaptedCenters.compactManifoldCurrent_apply]
  unfold OrientedAtlasIntegral.chartIntegral
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.open_target.measurableSet
    (weightDomain_subset c w hws hU) (fun y hy ↦ ?_)]
  · apply setIntegral_congr_fun (weightDomain c w hws hU).isCompact.measurableSet
    intro y hy
    change A.manifoldPullbackValue (τ ∘ c.symm) b (weightedVector τ c w) f y=
      w (c.symm y) • coefficient A τ b c f y
    rw [coefficient_eq_parameter A τ hτ b c hc f (weightDomain_subset c w hws hU hy)]
    exact ((A.formCover (Fin m)).glue f (τ (c.symm y))
      (fun i ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) (τ ∘ c.symm) y (b i))).map_smul_of_tower _ _
  · have hz : w (c.symm y)=0 := by
      by_contra hn
      exact hy.2 ⟨c.symm y,subset_tsupport w hn,c.right_inv hy.1⟩
    rw [hz,zero_smul]

end ANNS.ManifoldPullback
