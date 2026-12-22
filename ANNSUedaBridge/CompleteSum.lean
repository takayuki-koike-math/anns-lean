module

public import ANNSUedaBridge.PartialEquivalence
public import ANNS.ChapterI.StrictLFComplete

/-! # ANNS IV.1.28. Fréchet partial sums and completeness of the strict LF space. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open DirectSum
namespace Sequence
variable (A : Sequence)

open scoped Sequence

scoped instance natural_uniform (n : ℕ) : UniformSpace (A.E n) :=
  IsTopologicalAddGroup.rightUniformSpace (A.E n)

scoped instance natural_add (n : ℕ) : IsUniformAddGroup (A.E n) :=
  isUniformAddGroup_of_addCommGroup

/-- The Fréchet conditions are relative to the original vector topologies. -/
structure FrechetStages : Prop where
  t2 : ∀ n,T2Space (A.E n)
  count : ∀ n,FirstCountableTopology (A.E n)
  complete : ∀ n,CompleteSpace (A.E n)

theorem block_complete (h : A.FrechetStages) (n : ℕ) : CompleteSpace (A.piece n) := by
  let _ := h.complete
  let _ : IsUniformAddGroup (A.partialSpace n) := (A.partialSpace n).toAddSubgroup.isUniformAddGroup
  apply (A.blockIso n).symm.isUniformEmbedding.isUniformInducing.completeSpace
  rw [(A.blockIso n).symm.surjective.range_eq]
  exact isComplete_univ

theorem block_countable (h : A.FrechetStages) (n : ℕ) : FirstCountableTopology (A.piece n) := by
  let _ := h.count
  exact (A.blockIso n).symm.toHomeomorph.isEmbedding.firstCountableTopology

theorem sum_complete (h : A.FrechetStages) : CompleteSpace A.SumSpace := by
  apply ANNS.StrictLF.completeSpace A.piece A.partial_mono A.partial_cover A.isFinal
  intro n
  exact completeSpace_coe_iff_isComplete.mp (A.block_complete h n)

end Sequence

end
end ANNS.ChapterIV.JetTopology
