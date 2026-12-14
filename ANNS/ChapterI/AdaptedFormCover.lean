module

public import ANNS.ChapterI.FiniteDualFormBundle
public import ANNS.ChapterI.AdaptedTangentCoordinates
public import ANNS.ChapterI.BundleFormCoordinates
public import ANNS.ChapterI.BundleChartCompactValues

/-! # Matching the actual dual-form bundle with the existing tangent-form coordinates

The coefficient and test-form covers have identical base charts. The latter
uses actual tangent and complex-dual trivializations, followed by the proved
finite complex model equivalence. Their coordinates are identified exactly.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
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
    (A : AdaptedCenters (E := E) (Fin r → ℂ) B)

@[reducible] def coefficientCover : CoordinateCover (E := E) (r := r) B where
  Index := A.Index
  countable := A.countable
  chart := A.chart
  chart_smooth := A.modelCover.chart_smooth
  trivialization := A.modelCover.trivialization
  trivialization_mem := A.modelCover.trivialization_mem
  source_subset := A.modelCover.source_subset
  covers := A.modelCover.covers
  compact := A.modelCover.compact
  compact_locally := A.modelCover.compact_locally

variable (κ : Type*) [Fintype κ]

local instance instAdaptedFormCoverLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCoverLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCoverLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instAdaptedFormCoverLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

@[reducible] def formModelCover : ModelCoordinateCover (E := E)
    (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) (DualFormBundle.Fiber (E := E) B κ) where
  Index := A.Index
  countable := A.countable
  chart := A.chart
  chart_smooth := A.modelCover.chart_smooth
  trivialization j := DualFormBundle.trivialization (E := E) (Fin r → ℂ) B κ (A.point j)
  trivialization_mem j := inferInstance
  source_subset j := by
    rw [A.chart_source,DualFormBundle.trivialization_baseSet]
  covers := A.modelCover.covers
  compact := A.modelCover.compact
  compact_locally := A.modelCover.compact_locally

@[reducible] def formCover : CoordinateCover (E := E)
    (r := DualFormBundle.rank (E := E) (Fin r → ℂ) κ) (DualFormBundle.Fiber (E := E) B κ) where
  Index := A.Index
  countable := A.countable
  chart := A.chart
  chart_smooth := A.modelCover.chart_smooth
  trivialization j := BundleModelChange.trivialization (DualFormBundle.Model (E := E) (Fin r → ℂ) κ)
    _ (DualFormBundle.Fiber (E := E) B κ)
    (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) κ).toHomeomorph
    (DualFormBundle.trivialization (E := E) (Fin r → ℂ) B κ (A.point j))
  trivialization_mem j := ⟨⟨_,(DualFormBundle.trivialization_mem (E := E) (Fin r → ℂ) B κ (A.point j)).out,rfl⟩⟩
  source_subset := (A.formModelCover κ).source_subset
  covers := A.modelCover.covers
  compact := A.modelCover.compact
  compact_locally := A.modelCover.compact_locally

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem formCover_coordinate (η : CoordinateCover.DualFormSection (E := E) (B := B) κ)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    ((A.formCover κ).trivialization j).linearMapAt ℂ ((A.chart j).symm y) (η ((A.chart j).symm y))=
      DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) κ (A.coefficientCover.dualFormCoordinate η j y) := by
  have hx := (A.chart j).map_target hy
  have hB : (A.chart j).symm y ∈ (trivializationAt (Fin r → ℂ) B (A.point j)).baseSet :=
    ((A.chart_source j) ▸ hx).2
  rw [Trivialization.coe_linearMapAt_of_mem _ ((A.formCover κ).source_subset j hx)]
  change DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) κ
      ((DualFormBundle.trivialization (E := E) (Fin r → ℂ) B κ (A.point j)
        ⟨(A.chart j).symm y,η ((A.chart j).symm y)⟩).2)=_
  apply congrArg (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) κ)
  ext v z
  rw [DualFormBundle.trivialization_apply (E := E) (Fin r → ℂ) B κ _ _ hB]
  rw [CoordinateCover.dualFormCoordinate_apply]
  dsimp only [coefficientCover,modelCover]
  rw [A.inverseTangent_eq_symmL j hy]
  rfl

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem formCover_coordinateValue (f : (A.formCover κ).compatible)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    (A.formCover κ).coordinateValue f j y=
      DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) κ
        (A.coefficientCover.dualFormCoordinate ((A.formCover κ).glue f) j y) := by
  exact ((A.formCover κ).coordinate_glue f j hy).symm.trans (A.formCover_coordinate κ _ j hy)

end ANNS.SmoothBundle.AdaptedCenters
