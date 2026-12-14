module

public import ANNS.ChapterI.BundleCoverNaturality

/-! # Actual LF currents form a sheaf on manifold open covers

Compatible local currents have a unique global LF-continuous current.
The partition is constructed from the manifold hypotheses, and the result
does not assume distribution extension or a sheaf-gluing axiom.
-/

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
open SmoothBundle.CoordinateCover BundleOpenCurrent

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) [T2Space M]
    (U : ι → Opens M) (P : ManifoldCoverPartition.Partition (E := E) U)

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
    apply ContinuousLinearMap.ext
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

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] [SigmaCompactSpace M]

omit P in
theorem exists_unique_gluing (T : ∀ i,Current C (U i))
    (hT : ∀ i j,restriction C (U i ⊓ U j) (U i) inf_le_left (T i)=
      restriction C (U i ⊓ U j) (U j) inf_le_right (T j)) :
    ∃! S : Current C (coverUnion U),∀ i,restriction C (U i) (coverUnion U) (le_iSup U i) S=T i := by
  let P := ManifoldCoverPartition.partition (E := E) U
  refine ⟨glue C U P T,restriction_glue C U P T hT,?_⟩
  intro S hS
  apply gluing_unique C U P
  intro i
  exact (hS i).trans (restriction_glue C U P T hT i).symm

end ANNS.BundleCoverCurrents
