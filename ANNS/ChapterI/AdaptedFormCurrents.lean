module

public import ANNS.ChapterI.AdaptedFormKernels

/-! # Regular currents from genuine forms on a general manifold

The test space is the actual LF space of sections of the tangent alternating
bundle with complex-dual coefficients. Its finite-coordinate realization is
proved to give the intrinsic wedge integral. Equality of currents is exactly
coordinatewise almost-everywhere equality of the original forms.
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
    (α : CoordinateCover.FormSection (E := E) (B := B) ι)

local instance instAdaptedFormCurrentsLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCurrentsLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCurrentsLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCurrentsLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hα : ∀ j,LocallyIntegrableOn (A.coefficientCover.formCoordinate α j) (A.chart j).target μ)
    (O : OrientedAtlasIntegral.OrientedCover A.chart)

def formCurrent (K : CompactExhaustion M) : StrongDual ℂ ((A.formCover κ).TestSpace K) :=
  (A.formCover κ).kernelCurrent (A.formKernel b α) μ
    (A.formKernel_locallyIntegrable b α μ hα) (A.formKernel_compatible b α) O K

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem formCurrent_apply (K : CompactExhaustion M) (f : (A.formCover κ).TestSpace K)
    (L : Compacts M) (hf : f.val ∈ (A.formCover κ).supported L) :
    A.formCurrent b α μ hα O K f=
      A.coefficientCover.formIntegral b α ((A.formCover κ).glue f.val) μ O L := by
  rw [formCurrent,CoordinateCover.kernelCurrent_apply _ _ _ _ _ _ K f L hf]
  apply OrientedAtlasIntegral.integral_congr_ae
  intro j
  filter_upwards [ae_restrict_mem (A.chart j).open_target.measurableSet] with y hy
  change finiteModelKernel b (A.coefficientCover.formCoordinate α j y)
    ((A.formCover κ).coordinateValue f.val j y)=_
  rw [A.formCover_coordinateValue κ f.val j hy]
  exact finiteModelKernel_apply b _ _

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem formCurrent_change_exhaustion (K L : CompactExhaustion M)
    (f : (A.formCover κ).TestSpace K) :
    A.formCurrent b α μ hα O L ((A.formCover κ).changeExhaustion K L f)=
      A.formCurrent b α μ hα O K f := rfl

theorem formCurrent_eq_iff_ae
    (β : CoordinateCover.FormSection (E := E) (B := B) ι)
    (hβ : ∀ j,LocallyIntegrableOn (A.coefficientCover.formCoordinate β j) (A.chart j).target μ)
    (K : CompactExhaustion M) :
    A.formCurrent b α μ hα O K=A.formCurrent b β μ hβ O K ↔
      ∀ j,A.coefficientCover.formCoordinate α j =ᵐ[μ.restrict (A.chart j).target]
        A.coefficientCover.formCoordinate β j := by
  rw [formCurrent,formCurrent,CoordinateCover.kernelCurrent_eq_iff_ae]
  constructor
  · intro h j
    filter_upwards [h j] with y hy
    exact finiteModelKernel_injective b hy
  · intro h j
    filter_upwards [h j] with y hy
    exact congrArg (finiteModelKernel b) hy

end ANNS.SmoothBundle.AdaptedCenters
