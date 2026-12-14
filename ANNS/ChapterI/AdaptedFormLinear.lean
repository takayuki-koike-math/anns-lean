module

public import ANNS.ChapterI.AdaptedFormCurrents
public import ANNS.ChapterI.FormCoordinateAlgebra

/-! # The linear map from locally L1 genuine forms to manifold currents -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.AdaptedCenters
open ExteriorPairing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*}
    [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : AdaptedCenters (E := E) (Fin r → ℂ) B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis (ι ⊕ κ) ℝ E)

local instance instAdaptedFormLinearLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormLinearLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormLinearLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormLinearLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

def formKernelLinear : A.coefficientCover.integrableForms ι μ →ₗ[ℂ]
    (A.formCover κ).integrableKernels μ where
  toFun α := ⟨A.formKernel b α.val,A.formKernel_locallyIntegrable b α.val μ α.property,
    A.formKernel_compatible b α.val⟩
  map_add' α β := by
    apply Subtype.ext
    funext j y
    change finiteModelKernel b (A.coefficientCover.formCoordinate (α.val+β.val) j y)=_
    rw [A.coefficientCover.formCoordinate_add,map_add]
    rfl
  map_smul' z α := by
    apply Subtype.ext
    funext j y
    change finiteModelKernel b (A.coefficientCover.formCoordinate (z • α.val) j y)=_
    rw [A.coefficientCover.formCoordinate_smul,map_smul]
    rfl

variable [T2Space M] [SigmaCompactSpace M] [Measure.IsAddHaarMeasure μ]
    (O : OrientedAtlasIntegral.OrientedCover A.chart)

def formCurrentLinear (K : CompactExhaustion M) :
    A.coefficientCover.integrableForms ι μ →ₗ[ℂ] StrongDual ℂ ((A.formCover κ).TestSpace K) :=
  ((A.formCover κ).kernelCurrentLinear μ O K).comp (A.formKernelLinear b μ)

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem formCurrentLinear_apply (K : CompactExhaustion M) (α : A.coefficientCover.integrableForms ι μ) :
    A.formCurrentLinear b μ O K α=A.formCurrent b α.val μ α.property O K := rfl

theorem formCurrentLinear_eq_iff_ae (K : CompactExhaustion M)
    (α β : A.coefficientCover.integrableForms ι μ) :
    A.formCurrentLinear b μ O K α=A.formCurrentLinear b μ O K β ↔
      ∀ j,A.coefficientCover.formCoordinate α.val j =ᵐ[μ.restrict (A.chart j).target]
        A.coefficientCover.formCoordinate β.val j :=
  A.formCurrent_eq_iff_ae b α.val μ α.property O β.val β.property K

end ANNS.SmoothBundle.AdaptedCenters
