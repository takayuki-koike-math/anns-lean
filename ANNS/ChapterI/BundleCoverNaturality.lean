module

public import ANNS.ChapterI.BundleCoverCurrents

/-! # Restriction identities for locally finite current sums -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold BigOperators Classical

namespace ANNS.BundleCoverCurrents
open SmoothBundle.CoordinateCover BundleCoverSplitting BundleOpenCurrent

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) [T2Space M]
    (U : ι → Opens M) (P : ManifoldCoverPartition.Partition (E := E) U)
    (W : Opens M) (hW : W ≤ ManifoldCoverPartition.ambient U)

theorem cut_inclusion (V : Opens M) (hVW : V ≤ W) (i : ι) (f : C.OpenTestSpace V) :
    C.openInclusion (V ⊓ U i) (W ⊓ U i) (inf_le_inf hVW le_rfl)
      (cut C U P V (hVW.trans hW) i f)=
        cut C U P W hW i (C.openInclusion V W hVW f) := by
  apply C.openTest_ext
  intro x
  change C.glue (cut C U P V (hVW.trans hW) i f).val x=
    C.glue (cut C U P W hW i (C.openInclusion V W hVW f)).val x
  rw [cut_glue,cut_glue]
  rfl

theorem weightedSum_restriction (T : ∀ i,Current C (W ⊓ U i))
    (V : Opens M) (hVW : V ≤ W) :
    restriction C V W hVW (weightedSum C U P W hW T)=
      weightedSum C U P V (hVW.trans hW)
        (fun i ↦ restriction C (V ⊓ U i) (W ⊓ U i) (inf_le_inf hVW le_rfl) (T i)) := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨K,hK,hf⟩ := f.property
  change weightedSum C U P W hW T (C.openInclusion V W hVW f)=_
  rw [weightedSum_finite C U P W hW T K (hK.trans hVW) (C.openInclusion V W hVW f) hf,
    weightedSum_finite C U P V (hVW.trans hW) _ K hK f hf]
  apply Finset.sum_congr rfl
  intro i _
  change T i (cut C U P W hW i (C.openInclusion V W hVW f))=
    T i (C.openInclusion (V ⊓ U i) (W ⊓ U i) (inf_le_inf hVW le_rfl)
      (cut C U P V (hVW.trans hW) i f))
  exact congrArg (T i) (cut_inclusion C U P W hW V hVW i f).symm

theorem weightedSum_of_restrictions (T : Current C W) :
    weightedSum C U P W hW (fun i ↦ restriction C (W ⊓ U i) W inf_le_left T)=T := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨K,hK,hf⟩ := f.property
  rw [weightedSum_finite C U P W hW _ K hK f hf]
  change (∑ i ∈ P.active K (hK.trans hW),T (cutExtension C U P W hW i f))=T f
  rw [← map_sum,sum_cutExtension C U P W hW K hK f hf]

include P hW in
theorem restrictions_injective {S T : Current C W}
    (h : ∀ i,restriction C (W ⊓ U i) W inf_le_left S=restriction C (W ⊓ U i) W inf_le_left T) : S=T := by
  rw [← weightedSum_of_restrictions C U P W hW S,← weightedSum_of_restrictions C U P W hW T]
  exact congrArg (weightedSum C U P W hW) (funext h)

end ANNS.BundleCoverCurrents
