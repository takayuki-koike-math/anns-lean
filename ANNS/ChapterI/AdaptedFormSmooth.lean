module

public import ANNS.ChapterI.AdaptedFormCover
public import ANNS.ChapterI.SmoothBundleSections

/-! # Finite form coordinates recover smooth sections of the original form bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.AdaptedCenters

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*}
    [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : AdaptedCenters (E := E) (Fin r → ℂ) B) (κ : Type*) [Fintype κ]

local instance instAdaptedFormSmoothLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormSmoothLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormSmoothLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormSmoothLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

theorem form_glue_contMDiff (f : (A.formCover κ).compatible) :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,DualFormBundle.Model (E := E) (Fin r → ℂ) κ)) ∞
      (fun x ↦ (⟨x,(A.formCover κ).glue f x⟩ : TotalSpace
        (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) (DualFormBundle.Fiber (E := E) B κ))) := by
  let q := DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) κ
  let qr := ModelCoordinateCover.realModelEquiv q
  have he : qr.toHomeomorph=q.toHomeomorph := by ext v; rfl
  apply (BundleModelChange.section_contMDiff_iff _ _ _ qr 𝓘(ℝ,E) ∞ _).mp
  simpa only [he] using (A.formCover κ).glue_contMDiff f

end ANNS.SmoothBundle.AdaptedCenters
