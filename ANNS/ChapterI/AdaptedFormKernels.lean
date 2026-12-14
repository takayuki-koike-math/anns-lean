module

public import ANNS.ChapterI.AdaptedFormCover
public import ANNS.ChapterI.BundleFormIntegral
public import ANNS.ChapterI.FiniteFormKernel
public import ANNS.ChapterI.BundleKernelClasses

/-! # The genuine exterior kernel has the required dual-density transition law

The law follows from the actual tangent-form wedge rule and the proved
identification of the actual test-bundle coordinates. It is not an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology MeasureTheory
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

local instance instAdaptedFormKernelsLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormKernelsLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormKernelsLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormKernelsLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

def formKernel : A.Index → E → ((Fin (DualFormBundle.rank (E := E) (Fin r → ℂ) κ) → ℂ) →L[ℂ] ℂ) :=
  fun j y ↦ finiteModelKernel b (A.coefficientCover.formCoordinate α j y)

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem formKernel_evaluation (η : CoordinateCover.DualFormSection (E := E) (B := B) κ)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    A.formKernel b α j y
      (((A.formCover κ).trivialization j).linearMapAt ℂ ((A.chart j).symm y) (η ((A.chart j).symm y)))=
      A.coefficientCover.pairedFormCoefficients b α η j y := by
  rw [A.formCover_coordinate κ η j hy]
  exact finiteModelKernel_apply b _ _

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem formKernel_compatible : (A.formCover κ).DensityKernelCompatible (A.formKernel b α) := by
  intro j k y hy v
  change y ∈ (A.chart j).target ∧ (A.chart j).symm y ∈ (A.chart k).source at hy
  let D := A.formCover κ
  let η : CoordinateCover.DualFormSection (E := E) (B := B) κ :=
    fun x ↦ (D.trivialization k).symmₗ ℂ x v
  have hj := D.source_subset j ((D.chart j).map_target hy.1)
  have hk := D.source_subset k hy.2
  have hyk := (D.chart k).map_source hy.2
  have he := (D.chart k).left_inv hy.2
  have H := A.coefficientCover.pairedFormCoefficients_compatible b α η j k y hy
  change A.coefficientCover.pairedFormCoefficients b α η j y=
    (fderiv ℝ ((A.chart j).symm.trans (A.chart k)) y).det •
      A.coefficientCover.pairedFormCoefficients b α η k ((A.chart k) ((A.chart j).symm y)) at H
  rw [← A.formKernel_evaluation b α η j hy.1,
    ← A.formKernel_evaluation b α η k hyk] at H
  have hηj : (D.trivialization j).linearMapAt ℂ ((D.chart j).symm y) (η ((D.chart j).symm y))=
      (D.trivialization k).coordChangeL ℂ (D.trivialization j) ((D.chart j).symm y) v := by
    rw [Trivialization.coordChangeL_apply _ _ ⟨hk,hj⟩,
      Trivialization.coe_linearMapAt_of_mem _ hj]
    rw [show η ((D.chart j).symm y)=(D.trivialization k).symm ((D.chart j).symm y) v from
      (D.trivialization k).symmₗ_apply (R := ℂ) hk v]
  have hηk : (D.trivialization k).linearMapAt ℂ ((D.chart k).symm ((D.chart k) ((D.chart j).symm y)))
      (η ((D.chart k).symm ((D.chart k) ((D.chart j).symm y))))=v := by
    rw [he]
    exact (D.trivialization k).linearMapAt_symmₗ hk v
  rw [hηj,hηk] at H
  exact H

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
  [BorelSpace E] in
theorem formKernel_locallyIntegrable
    (hα : ∀ j,LocallyIntegrableOn (A.coefficientCover.formCoordinate α j) (A.chart j).target μ)
    (j : A.Index) : LocallyIntegrableOn (A.formKernel b α j) (A.chart j).target μ :=
  finiteModelKernel_locallyIntegrable b (hα j)

end ANNS.SmoothBundle.AdaptedCenters
