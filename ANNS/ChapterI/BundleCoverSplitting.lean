module

public import ANNS.ChapterI.ManifoldCoverPartition
public import ANNS.ChapterI.BundleOpenWeightedContinuity

/-! # Actual LF test decomposition for an arbitrary open cover

Every fixed compact support meets only finitely many effective weights.
The components are continuous multiplication operators followed by zero
extension, and their finite sum is the original native test section.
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

namespace ANNS.ManifoldCoverPartition.Partition

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {U : ι → Opens M} (P : Partition (E := E) U)

def active (K : Compacts M) (hK : (K : Set M) ⊆ ambient U) : Finset ι :=
  (P.finite_compact K hK).toFinset

theorem weight_zero_of_not_active (K : Compacts M) (hK : (K : Set M) ⊆ ambient U)
    {i : ι} (hi : i ∉ P.active K hK) {x : M} (hx : x ∈ K) : P.weight i x=0 := by
  by_contra hn
  exact hi ((P.finite_compact K hK).mem_toFinset.mpr ⟨x,hn,hx⟩)

theorem sum_active (K : Compacts M) (hK : (K : Set M) ⊆ ambient U)
    {x : M} (hx : x ∈ K) : ∑ i ∈ P.active K hK,P.weight i x=1 := by
  rw [← P.sum_one x (hK hx)]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact (P.finite_compact K hK).mem_toFinset.mpr ⟨x,hi,hx⟩

end ANNS.ManifoldCoverPartition.Partition

namespace ANNS.BundleCoverSplitting
open SmoothBundle.CoordinateCover

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) [T2Space M]
    (U : ι → Opens M) (P : ManifoldCoverPartition.Partition (E := E) U)
    (W : Opens M) (hW : W ≤ ManifoldCoverPartition.ambient U)

def cut (i : ι) : C.OpenTestSpace W →L[ℂ] C.OpenTestSpace (W ⊓ U i) :=
  C.openWeightedCLM W (P.weight i) ((P.smooth i).mono hW) (W ⊓ U i)
    (fun x hx hn ↦ P.locally_zero i x (hW hx) (fun hi ↦ hn ⟨hx,hi⟩))

theorem cut_glue (i : ι) (f : C.OpenTestSpace W) (x : M) :
    C.glue (cut C U P W hW i f).val x=P.weight i x • C.glue f.val x :=
  C.openWeightedCLM_glue _ _ _ _ _ f x

theorem cut_zero_of_not_active (K : Compacts M) (hK : (K : Set M) ⊆ W)
    (f : C.OpenTestSpace W) (hf : f.val ∈ C.supported K)
    {i : ι} (hi : i ∉ P.active K (hK.trans hW)) : cut C U P W hW i f=0 := by
  apply C.openTest_ext
  intro x
  rw [cut_glue,C.openTest_glue_zero]
  by_cases hx : x ∈ K
  · rw [P.weight_zero_of_not_active K (hK.trans hW) hi hx,zero_smul]
  · have hz : C.glue f.val x=0 := hf x hx
    rw [hz,smul_zero]

def cutExtension (i : ι) : C.OpenTestSpace W →L[ℂ] C.OpenTestSpace W :=
  (C.openInclusion (W ⊓ U i) W inf_le_left).comp (cut C U P W hW i)

theorem cutExtension_glue (i : ι) (f : C.OpenTestSpace W) (x : M) :
    C.glue (cutExtension C U P W hW i f).val x=P.weight i x • C.glue f.val x :=
  cut_glue C U P W hW i f x

theorem sum_cutExtension (K : Compacts M) (hK : (K : Set M) ⊆ W)
    (f : C.OpenTestSpace W) (hf : f.val ∈ C.supported K) :
    ∑ i ∈ P.active K (hK.trans hW),cutExtension C U P W hW i f=f := by
  apply C.openTest_ext
  intro x
  let ev := (C.globalEvaluation x).comp (C.openTestForget W)
  change ev (∑ i ∈ P.active K (hK.trans hW),cutExtension C U P W hW i f)=ev f
  rw [map_sum]
  change (∑ i ∈ P.active K (hK.trans hW),C.glue (cutExtension C U P W hW i f).val x)=C.glue f.val x
  simp_rw [cutExtension_glue]
  rw [← Finset.sum_smul]
  by_cases hx : x ∈ K
  · rw [P.sum_active K (hK.trans hW) hx,one_smul]
  · have hz : C.glue f.val x=0 := hf x hx
    rw [hz,smul_zero]

end ANNS.BundleCoverSplitting
