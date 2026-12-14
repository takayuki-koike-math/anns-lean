module

public import ANNS.ChapterI.BundleCoverNaturality
public import ANNS.ChapterI.BundleOpenCurrentMayerVietoris

/-! # Extension by zero and algebraic duals of compact tests

A partition has finite activity on the support of each test. This allows
arbitrary algebraic functionals on the individual domains in the gluing
identity. The cuts themselves are the original smooth, LF-continuous cuts.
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

namespace ANNS.AlgebraicTestDual
open SmoothBundle.CoordinateCover BundleCoverSplitting

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B)

abbrev Current (V : Opens M) := Module.Dual ℂ (C.OpenTestSpace V)

def restriction (V W : Opens M) (h : V ≤ W) : Current C W →ₗ[ℂ] Current C V :=
  (C.openInclusion V W h).toLinearMap.dualMap

variable [T2Space M]
    (U : ι → Opens M) (P : ManifoldCoverPartition.Partition (E := E) U)
    (W : Opens M) (hW : W ≤ ManifoldCoverPartition.ambient U)
    (T : ∀ i,Module.Dual ℂ (C.OpenTestSpace (W ⊓ U i)))

theorem evaluation_finite (f : C.OpenTestSpace W) :
    HasFiniteSupport (fun i ↦ T i (cut C U P W hW i f)) := by
  obtain ⟨K,hK,hf⟩ := f.property
  apply (P.active K (hK.trans hW)).finite_toSet.subset
  intro i hi
  by_contra hn
  exact hi ((congrArg (T i) (cut_zero_of_not_active C U P W hW K hK f hf hn)).trans (map_zero _))

def weightedSum : C.OpenTestSpace W →ₗ[ℂ] ℂ where
  toFun f := ∑ᶠ i,T i (cut C U P W hW i f)
  map_add' f g := by
    simp_rw [map_add]
    exact finsum_add_distrib (evaluation_finite C U P W hW T f) (evaluation_finite C U P W hW T g)
  map_smul' z f := by
    simp_rw [map_smul,RingHom.id_apply]
    exact (smul_finsum z (fun i ↦ T i (cut C U P W hW i f))).symm

theorem weightedSum_finite (K : Compacts M) (hK : (K : Set M) ⊆ W)
    (f : C.OpenTestSpace W) (hf : f.val ∈ C.supported K) :
    weightedSum C U P W hW T f=
      ∑ i ∈ P.active K (hK.trans hW),T i (cut C U P W hW i f) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  exact hi ((congrArg (T i) (cut_zero_of_not_active C U P W hW K hK f hf hn)).trans (map_zero _))

theorem weightedSum_restriction (T : ∀ i,Current C (W ⊓ U i))
    (V : Opens M) (hVW : V ≤ W) :
    restriction C V W hVW (weightedSum C U P W hW T)=
      weightedSum C U P V (hVW.trans hW)
        (fun i ↦ restriction C (V ⊓ U i) (W ⊓ U i) (inf_le_inf hVW le_rfl) (T i)) := by
  apply LinearMap.ext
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
  exact congrArg (T i) (BundleCoverCurrents.cut_inclusion C U P W hW V hVW i f).symm

theorem weightedSum_of_restrictions (T : Current C W) :
    weightedSum C U P W hW (fun i ↦ restriction C (W ⊓ U i) W inf_le_left T)=T := by
  apply LinearMap.ext
  intro f
  obtain ⟨K,hK,hf⟩ := f.property
  rw [weightedSum_finite C U P W hW _ K hK f hf]
  change (∑ i ∈ P.active K (hK.trans hW),T (cutExtension C U P W hW i f))=T f
  rw [← map_sum,sum_cutExtension C U P W hW K hK f hf]

abbrev coverUnion := ManifoldCoverPartition.ambient U

def glue (T : ∀ i,Current C (U i)) : Current C (coverUnion U) :=
  weightedSum C U P (coverUnion U) le_rfl
    (fun i ↦ restriction C (coverUnion U ⊓ U i) (U i) inf_le_right (T i))

theorem restriction_glue (T : ∀ i,Current C (U i))
    (hT : ∀ i j,restriction C (U i ⊓ U j) (U i) inf_le_left (T i)=
      restriction C (U i ⊓ U j) (U j) inf_le_right (T j)) (i : ι) :
    restriction C (U i) (coverUnion U) (le_iSup U i) (glue C U P T)=T i := by
  change restriction C (U i) (coverUnion U) (le_iSup U i)
    (weightedSum C U P (coverUnion U) le_rfl _)=_
  rw [weightedSum_restriction]
  have he : (fun j ↦ restriction C (U i ⊓ U j) (coverUnion U ⊓ U j)
      (inf_le_inf (le_iSup U i) le_rfl)
        (restriction C (coverUnion U ⊓ U j) (U j) inf_le_right (T j)))=
      fun j ↦ restriction C (U i ⊓ U j) (U i) inf_le_left (T i) := by
    funext j
    apply LinearMap.ext
    intro f
    exact congrArg (fun S : Current C (U i ⊓ U j) ↦ S f) (hT i j).symm
  rw [he,weightedSum_of_restrictions]

theorem glue_restrictions (T : Current C (coverUnion U)) :
    glue C U P (fun i ↦ restriction C (U i) (coverUnion U) (le_iSup U i) T)=T := by
  change weightedSum C U P (coverUnion U) le_rfl
    (fun i ↦ restriction C (coverUnion U ⊓ U i) (coverUnion U) inf_le_left T)=T
  exact weightedSum_of_restrictions C U P (coverUnion U) le_rfl T

include P in
theorem gluing_unique {S T : Current C (coverUnion U)}
    (h : ∀ i,restriction C (U i) (coverUnion U) (le_iSup U i) S=
      restriction C (U i) (coverUnion U) (le_iSup U i) T) : S=T := by
  rw [← glue_restrictions C U P S,← glue_restrictions C U P T]
  exact congrArg (glue C U P) (funext h)

end ANNS.AlgebraicTestDual
