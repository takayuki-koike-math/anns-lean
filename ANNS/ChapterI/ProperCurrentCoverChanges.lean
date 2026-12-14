module

public import ANNS.ChapterI.ProperManifoldCurrents
public import ANNS.ChapterI.BundleKernelCoverChanges

/-! # Target coordinate covers do not change proper integration currents -/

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
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (A D : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ) (hp : IsProperMap τ)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    {J : Type*} (c : J → OpenPartialHomeomorph N V) (O : OrientedAtlasIntegral.OrientedCover c)

local instance instProperCurrentCoverChangesLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instProperCurrentCoverChangesLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instProperCurrentCoverChangesLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instProperCurrentCoverChangesLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) :=
  fun _ ↦ inferInstance

theorem properCurrent_change_target_cover (K L : CompactExhaustion M)
    (f : (A.formCover (Fin m)).TestSpace K) :
    properCurrent A τ hτ hp b μ c O K f=
      properCurrent D τ hτ hp b μ c O L
        ((A.formCover (Fin m)).testSpaceChangeCover (D.formCover (Fin m)) K L f) := by
  let S := (A.formCover (Fin m)).sectionCarrier f
  have hf := (A.formCover (Fin m)).sectionCarrier_supported f
  have hg : ((A.formCover (Fin m)).testSpaceChangeCover (D.formCover (Fin m)) K L f).val ∈
      (D.formCover (Fin m)).supported S :=
    ((A.formCover (Fin m)).changeCover_mem_supported (D.formCover (Fin m)) S f.val).mpr hf
  rw [properCurrent_apply A τ hτ hp b μ c O K f S hf,
    properCurrent_apply D τ hτ hp b μ c O L _ S hg]
  congr 1
  funext j y
  change coefficient A τ b (c j) f.val y=
    coefficient D τ b (c j) ((A.formCover (Fin m)).changeCover (D.formCover (Fin m)) f.val) y
  unfold coefficient form scalarForm
  rw [(A.formCover (Fin m)).changeCover_preserves_section (D.formCover (Fin m)) f.val]

end ANNS.ManifoldPullback
