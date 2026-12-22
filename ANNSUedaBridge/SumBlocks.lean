module

public import ANNSUedaBridge.PartialSpaces

/-! # ANNS IV.1.28. Finite products and expansion into the direct sum. -/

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

abbrev Block (n : ℕ) := ∀ i : Fin n,A.E i.val

def expand (n : ℕ) : A.Block n →L[ℂ] A.SumSpace where
  toFun x := ∑ i : Fin n,A.single i.val (x i)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' z x := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
  cont := by
    exact continuous_finsetSum _ fun i _ => (A.continuous_single _).comp (continuous_apply i)

theorem expand_value {n : ℕ} (x : A.Block n) (i : Fin n) :
    A.coord i.val (A.expand n x) = x i := by
  change A.coord i.val (∑ j : Fin n,A.single j.val (x j)) = _
  rw [map_sum,Finset.sum_eq_single i]
  · simp [A.coord_single]
  · intro j _ hj
    simp [A.coord_single,show j.val ≠ i.val from fun h => hj (Fin.ext h)]
  · simp

theorem expand_mem {n : ℕ} (x : A.Block n) : A.expand n x ∈ A.partialSpace n := by
  change (∑ i : Fin n,A.single i.val (x i)) ∈ A.partialSpace n
  apply Submodule.sum_mem
  intro i _
  exact A.partial_mono (Nat.succ_le_of_lt i.isLt) (A.single_mem i.val (x i))

end Sequence

end
end ANNS.ChapterIV.JetTopology
