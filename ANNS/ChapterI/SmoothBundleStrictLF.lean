module

public import ANNS.ChapterI.SmoothBundleTestFunctions
public import ANNS.ChapterI.StrictLFComplete

/-! # Strict LF theorems for actual compactly supported bundle sections

The fixed-support stages have their inherited topology, are complete, and
exhaust the actual compactly supported sections. Completeness and the bounded
stage theorem therefore follow from the proved general strict LF results.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) (K : CompactExhaustion M)

def testStage (n : ℕ) : Submodule ℝ (C.TestSpace K) where
  carrier := {f | f.val ∈ C.supported (K n)}
  zero_mem' := (C.supported (K n)).zero_mem
  add_mem' := (C.supported (K n)).add_mem
  smul_mem' a _ hf := (C.supported (K n)).smul_mem (a : ℂ) hf

theorem range_stageInclusion (n : ℕ) :
    Set.range (C.stageInclusion K n) = (C.testStage K n : Set (C.TestSpace K)) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact g.property
  · intro hf
    exact ⟨⟨f.val,hf⟩,rfl⟩

theorem testStage_isComplete (n : ℕ) : IsComplete (C.testStage K n : Set (C.TestSpace K)) := by
  rw [← C.range_stageInclusion K n]
  exact (C.stageInclusion_isUniformEmbedding K n).isComplete_range

theorem testStage_closed (n : ℕ) : IsClosed (C.testStage K n : Set (C.TestSpace K)) :=
  (C.testStage_isComplete K n).isClosed

theorem testStages_monotone : Monotone (C.testStage K) := by
  intro n m h f hf x hx
  exact hf x (fun h' ↦ hx (K.subset h h'))

theorem testStages_cover (f : C.TestSpace K) : ∃ n, f ∈ C.testStage K n := by
  obtain ⟨n,g,rfl⟩ := C.stage_exhaustive K f
  exact ⟨n,g.property⟩

theorem testStages_isFinal : StrictLF.IsFinal (C.testStage K) := by
  intro t htadd htsmul htlc hst
  apply (LocallyConvexFinal.topologicalSpace_le_iff (C.stageRealLM K) (t := t)).mpr
  rw [LocallyConvexFinal.originalTop,iSup_le_iff]
  intro n
  rw [← continuous_iff_coinduced_le]
  let : TopologicalSpace (C.TestSpace K) := LocallyConvexFinal.topologicalSpace (C.stageRealLM K)
  let f : C.supported (K n) → C.testStage K n := fun g ↦ ⟨C.stageInclusion K n g,g.property⟩
  have hf : @Continuous _ _ _ (induced Subtype.val
      (LocallyConvexFinal.topologicalSpace (C.stageRealLM K))) f :=
    (C.stageInclusion K n).continuous.subtype_mk _
  have hc := @Continuous.comp (C.supported (K n)) (C.testStage K n) (C.TestSpace K)
    _ _ t f (C.testStage K n).subtype (hst n) hf
  exact hc

/-- The actual compactly supported smooth bundle-section space is complete. -/
theorem testSpace_complete : CompleteSpace (C.TestSpace K) :=
  StrictLF.completeSpace (C.testStage K) (C.testStages_monotone K)
    (C.testStages_cover K) (C.testStages_isFinal K) (C.testStage_isComplete K)

/-- A bounded family of actual compactly supported sections has a common compact support. -/
theorem testSpace_bounded_subset_stage {A : Set (C.TestSpace K)}
    (hA : Bornology.IsVonNBounded ℝ A) : ∃ n, A ⊆ C.testStage K n :=
  StrictLF.bounded_subset_stage (C.testStage K) (C.testStages_monotone K)
    (C.testStages_cover K) (C.testStage_closed K) (C.testStages_isFinal K) hA

/-- Boundedness in the LF space is exactly boundedness in one inherited Fréchet stage. -/
theorem testSpace_bounded_iff (A : Set (C.TestSpace K)) :
    Bornology.IsVonNBounded ℝ A ↔ ∃ n, A ⊆ C.testStage K n ∧
      Bornology.IsVonNBounded ℝ ((C.testStage K n).subtype ⁻¹' A) :=
  StrictLF.bounded_iff (C.testStage K) (C.testStages_monotone K)
    (C.testStages_cover K) (C.testStage_closed K) (C.testStages_isFinal K) A

end ANNS.SmoothBundle.CoordinateCover
