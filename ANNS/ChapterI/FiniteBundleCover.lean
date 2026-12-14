module

public import ANNS.ChapterI.SmoothBundleModelChange
public import ANNS.ChapterI.SmoothBundleCover
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Actual finite-dimensional bundle models enter the section-space API

Ordinary charts and trivializations with any finite complex model are changed
to a finite complex coordinate model. The original fibers are retained, and
the real smooth-bundle structure is proved to survive the model change.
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

namespace ANNS.SmoothBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : M → Type*) [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace F B)]
    [FiberBundle F B] [VectorBundle ℂ F B]

structure ModelCoordinateCover where
  Index : Type
  countable : Countable Index
  chart : Index → OpenPartialHomeomorph M E
  chart_smooth : ∀ j,chart j ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M
  trivialization : Index → Trivialization F (π F B)
  trivialization_mem : ∀ j,MemTrivializationAtlas (trivialization j)
  source_subset : ∀ j,(chart j).source ⊆ (trivialization j).baseSet
  covers : ∀ x,∃ j,x ∈ (chart j).source
  compact : ∀ j,SmoothFunctions.CompactCover (chart j).target
  compact_locally : ∀ j,(compact j).CoversLocally

namespace ModelCoordinateCover

variable {F B} (C : ModelCoordinateCover (E := E) F B) {r : ℕ} (q : F ≃L[ℂ] (Fin r → ℂ))

def toCoordinateCover :
    letI := BundleModelChange.totalSpaceTopology F (Fin r → ℂ) B
    letI := BundleModelChange.fiberBundle F (Fin r → ℂ) B q.toHomeomorph
    letI := BundleModelChange.vectorBundle F (Fin r → ℂ) B q
    CoordinateCover (E := E) (r := r) B := by
  letI := BundleModelChange.totalSpaceTopology F (Fin r → ℂ) B
  letI := BundleModelChange.fiberBundle F (Fin r → ℂ) B q.toHomeomorph
  letI := BundleModelChange.vectorBundle F (Fin r → ℂ) B q
  exact {
    Index := C.Index
    countable := C.countable
    chart := C.chart
    chart_smooth := C.chart_smooth
    trivialization j := BundleModelChange.trivialization F (Fin r → ℂ) B q.toHomeomorph (C.trivialization j)
    trivialization_mem j := ⟨⟨C.trivialization j,(C.trivialization_mem j).out,rfl⟩⟩
    source_subset := C.source_subset
    covers := C.covers
    compact := C.compact
    compact_locally := C.compact_locally }

def standardCoordinateCover [FiniteDimensional ℂ F] :
    let q := (Module.finBasis ℂ F).equivFunL
    letI := BundleModelChange.totalSpaceTopology F (Fin (Module.finrank ℂ F) → ℂ) B
    letI := BundleModelChange.fiberBundle F (Fin (Module.finrank ℂ F) → ℂ) B q.toHomeomorph
    letI := BundleModelChange.vectorBundle F (Fin (Module.finrank ℂ F) → ℂ) B q
    CoordinateCover (E := E) (r := Module.finrank ℂ F) B :=
  C.toCoordinateCover (Module.finBasis ℂ F).equivFunL

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- Restrict a model equivalence between different spaces to real scalars. -/
def realModelEquiv : F ≃L[ℝ] (Fin r → ℂ) where
  toLinearMap := (q.toContinuousLinearMap.restrictScalars ℝ).toLinearMap
  invFun := q.symm
  left_inv := q.symm_apply_apply
  right_inv := q.apply_symm_apply
  continuous_toFun := q.continuous
  continuous_invFun := q.symm.continuous

variable
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ F B]
    [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]

omit [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] [VectorBundle ℂ F B] [∀ x,Module ℂ (B x)] in
theorem realVectorBundle :
    letI := BundleModelChange.totalSpaceTopology F (Fin r → ℂ) B
    letI := BundleModelChange.fiberBundle F (Fin r → ℂ) B q.toHomeomorph
    VectorBundle ℝ (Fin r → ℂ) B := by
  let qr : F ≃L[ℝ] (Fin r → ℂ) := realModelEquiv q
  have he : qr.toHomeomorph=q.toHomeomorph := by ext v; rfl
  have h := BundleModelChange.vectorBundle (𝕜 := ℝ) F (Fin r → ℂ) B qr
  simpa only [he] using h

omit [VectorBundle ℂ F B] [∀ x,Module ℂ (B x)] in
theorem smoothVectorBundle :
    letI := BundleModelChange.totalSpaceTopology F (Fin r → ℂ) B
    letI := BundleModelChange.fiberBundle F (Fin r → ℂ) B q.toHomeomorph
    letI := realVectorBundle (B := B) q
    ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E) := by
  let qr : F ≃L[ℝ] (Fin r → ℂ) := realModelEquiv q
  have he : qr.toHomeomorph=q.toHomeomorph := by ext v; rfl
  have h := BundleModelChange.contMDiffVectorBundle (𝕜 := ℝ) F (Fin r → ℂ) B
    qr 𝓘(ℝ,E) ∞
  simpa only [he] using h

end ModelCoordinateCover
end ANNS.SmoothBundle
