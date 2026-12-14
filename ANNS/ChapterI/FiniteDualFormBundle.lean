module

public import ANNS.ChapterI.DualFormBundle
public import ANNS.ChapterI.FiniteBundleCover

/-! # Finite complex models for the actual dual tangent-form bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.DualFormBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (B : M → Type*) [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace F B)] [FiberBundle F B]
    [VectorBundle ℂ F B] [VectorBundle ℝ F B] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]
    (κ : Type*) [Fintype κ]

local instance instFiniteDualFormBundleLocal1 : NormedAddCommGroup (Model (E := E) F κ) := inferInstance
local instance instFiniteDualFormBundleLocal2 : NormedSpace ℂ (Model (E := E) F κ) := inferInstance
local instance instFiniteDualFormBundleLocal3 : NormedSpace ℝ (Model (E := E) F κ) := inferInstance
local instance instFiniteDualFormBundleLocal4 : ∀ x,AddCommGroup (Fiber (E := E) B κ x) := fun _ ↦ inferInstance

abbrev rank := Module.finrank ℂ (Model (E := E) F κ)

def modelEquiv : Model (E := E) F κ ≃L[ℂ] (Fin (rank (E := E) F κ) → ℂ) :=
  ExteriorPairing.formModelEquiv

instance finiteTopology : TopologicalSpace (TotalSpace (Fin (rank (E := E) F κ) → ℂ) (Fiber (E := E) B κ)) :=
  BundleModelChange.totalSpaceTopology (Model (E := E) F κ) _ (Fiber (E := E) B κ)

instance finiteFiberBundle : FiberBundle (Fin (rank (E := E) F κ) → ℂ) (Fiber (E := E) B κ) :=
  BundleModelChange.fiberBundle (Model (E := E) F κ) _ (Fiber (E := E) B κ)
    (modelEquiv (E := E) F κ).toHomeomorph

instance finiteComplexVectorBundle :
    VectorBundle ℂ (Fin (rank (E := E) F κ) → ℂ) (Fiber (E := E) B κ) :=
  BundleModelChange.vectorBundle (𝕜 := ℂ) (Model (E := E) F κ) _ (Fiber (E := E) B κ) (modelEquiv (E := E) F κ)

instance finiteRealVectorBundle :
    VectorBundle ℝ (Fin (rank (E := E) F κ) → ℂ) (Fiber (E := E) B κ) :=
  SmoothBundle.ModelCoordinateCover.realVectorBundle (F := Model (E := E) F κ)
    (B := Fiber (E := E) B κ) (modelEquiv (E := E) F κ)

instance finiteSmoothVectorBundle :
    ContMDiffVectorBundle ∞ (Fin (rank (E := E) F κ) → ℂ) (Fiber (E := E) B κ) 𝓘(ℝ,E) :=
  SmoothBundle.ModelCoordinateCover.smoothVectorBundle (E := E) (F := Model (E := E) F κ)
    (B := Fiber (E := E) B κ) (modelEquiv (E := E) F κ)

end ANNS.DualFormBundle
