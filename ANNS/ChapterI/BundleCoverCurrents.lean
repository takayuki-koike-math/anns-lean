module

public import ANNS.ChapterI.BundleCoverSplitting
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris

/-! # Locally finite weighted sums of actual native currents

The sum is finite on each test section, and uniformly finite on each fixed
compact-support stage. Thus it is an actual continuous functional on the
LF space, even for an infinite cover and an arbitrary current family.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold BigOperators Classical

namespace ANNS.BundleCoverCurrents
open SmoothBundle.CoordinateCover BundleCoverSplitting

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) [T2Space M]
    (U : ι → Opens M) (P : ManifoldCoverPartition.Partition (E := E) U)
    (W : Opens M) (hW : W ≤ ManifoldCoverPartition.ambient U)
    (T : ∀ i,StrongDual ℂ (C.OpenTestSpace (W ⊓ U i)))

theorem evaluation_finite (f : C.OpenTestSpace W) :
    HasFiniteSupport (fun i ↦ T i (cut C U P W hW i f)) := by
  obtain ⟨K,hK,hf⟩ := f.property
  apply (P.active K (hK.trans hW)).finite_toSet.subset
  intro i hi
  by_contra hn
  exact hi ((congrArg (T i) (cut_zero_of_not_active C U P W hW K hK f hf hn)).trans (map_zero _))

def weightedSumLM : C.OpenTestSpace W →ₗ[ℂ] ℂ where
  toFun f := ∑ᶠ i,T i (cut C U P W hW i f)
  map_add' f g := by
    simp_rw [map_add]
    exact finsum_add_distrib (evaluation_finite C U P W hW T f) (evaluation_finite C U P W hW T g)
  map_smul' z f := by
    simp_rw [map_smul,RingHom.id_apply]
    exact (smul_finsum z (fun i ↦ T i (cut C U P W hW i f))).symm

theorem weightedSumLM_finite (K : Compacts M) (hK : (K : Set M) ⊆ W)
    (f : C.OpenTestSpace W) (hf : f.val ∈ C.supported K) :
    weightedSumLM C U P W hW T f=
      ∑ i ∈ P.active K (hK.trans hW),T i (cut C U P W hW i f) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  exact hi ((congrArg (T i) (cut_zero_of_not_active C U P W hW K hK f hf hn)).trans (map_zero _))

theorem weightedSumLM_continuous : Continuous (weightedSumLM C U P W hW T) := by
  apply (C.openTest_continuous_iff W (weightedSumLM C U P W hW T)).mpr
  intro K
  have he : (fun f : C.supported K.val ↦ weightedSumLM C U P W hW T (C.openStageInclusion W K f))=
      fun f ↦ ∑ i ∈ P.active K.val (K.property.trans hW),T i (cut C U P W hW i (C.openStageInclusion W K f)) := by
    funext f
    exact weightedSumLM_finite C U P W hW T K.val K.property (C.openStageInclusion W K f) f.property
  change Continuous (fun f : C.supported K.val ↦ weightedSumLM C U P W hW T (C.openStageInclusion W K f))
  rw [he]
  apply continuous_finsetSum
  intro i _
  exact (T i).continuous.comp ((cut C U P W hW i).continuous.comp (C.openStageInclusion W K).continuous)

def weightedSum : StrongDual ℂ (C.OpenTestSpace W) :=
  ⟨weightedSumLM C U P W hW T,weightedSumLM_continuous C U P W hW T⟩

theorem weightedSum_apply (f : C.OpenTestSpace W) :
    weightedSum C U P W hW T f=∑ᶠ i,T i (cut C U P W hW i f) := rfl

theorem weightedSum_finite (K : Compacts M) (hK : (K : Set M) ⊆ W)
    (f : C.OpenTestSpace W) (hf : f.val ∈ C.supported K) :
    weightedSum C U P W hW T f=
      ∑ i ∈ P.active K (hK.trans hW),T i (cut C U P W hW i f) :=
  weightedSumLM_finite C U P W hW T K hK f hf

end ANNS.BundleCoverCurrents
